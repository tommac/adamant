# Values reach the scripts through the environment and are quoted there, so none of them is read as shell code.
PYTHON ?= $(shell [ -x target/venv/bin/python ] && echo target/venv/bin/python || echo python3)
REGION ?= us-east-1
export PYTHON REGION ADMIN_CIDR VPC_ID SUBNET_ID LOCAL_BUILD
DEPLOY = "$$PYTHON" cloud/aws/deploy_ec2.py --region "$$REGION"
# The operator's network and the place in AWS have no default. LOCAL_BUILD=1 uses the image of this checkout.
WHERE = --admin-cidr "$${ADMIN_CIDR:?set ADMIN_CIDR to the network you connect from}" --vpc-id "$${VPC_ID:?set VPC_ID}" --subnet-id "$${SUBNET_ID:?set SUBNET_ID}"
LOCAL = $${LOCAL_BUILD:+--allow-local-build}

.PHONY: all build disk emulate security verify units proofs paper marketplace-check aws-ami aws-launch aws-qualify parley parley-check clean

all: build disk emulate marketplace-check

build:
	"$$PYTHON" tools/build.py

disk: build
	"$$PYTHON" tools/disk.py

emulate: disk
	"$$PYTHON" tools/check_emulation.py

# Adversarial suite, every test in its own process (tests/security/run.py -h).
security: disk
	"$$PYTHON" tests/security/run.py

marketplace-check: disk
	"$$PYTHON" cloud/aws/marketplace/verify_ami.py

# Kernel-check the committed Lean 4 proofs (needs Lean, not the BAIFAI toolchain).
proofs:
	"$$PYTHON" proof/check_committed.py

paper:
	"$$PYTHON" verify_adamant_paper.py

units:
	"$$PYTHON" tests/run_units.py

# Everything this machine can check about the image. The gate runs both suites itself, on every backend there is.
verify: disk
	"$$PYTHON" tools/release_gate.py --rerun
	"$$PYTHON" tools/check_reproducible.py
	"$$PYTHON" proof/check_committed.py --require-build
	"$$PYTHON" cloud/aws/marketplace/verify_ami.py
	"$$PYTHON" verify_adamant_paper.py
	"$$PYTHON" tests/run_units.py --no-skips

# Parley (parley/README.md), the MCP server: BAIFAI's guest compiler builds it, BAIFAI's C11 backend lowers it, BAIFAI's stock
# host runs it. The BAIFAI repository supplies all three: `make rebuild` and `make target/dripstone/aot` there. A guest failure
# or a mismatch between guest and native compiler stops the build.
BAIFAI_ROOT ?= ../baifai
PARLEY := target/parley
PARLEY_GUEST = $(BAIFAI_ROOT)/target/baifai/rebuilt.bf
PARLEY_AOT = $(BAIFAI_ROOT)/target/dripstone/aot
PARLEY_CC = $(CC) -O2 -std=gnu11 -Wall -Wextra -I$(BAIFAI_ROOT)/runtime
comma := ,
PARLEY_LD := $(if $(filter Darwin,$(shell uname)),-Wl$(comma)-U$(comma)_bf_bridge_dispatch -Wl$(comma)-stack_size$(comma)0x20000000 -Wl$(comma)-dead_strip)
# control_plane.bfc refers to functions of the router module; the linker drops what nothing reaches.
PARLEY_SRC := $(addsuffix .bfc,kernel/core kernel/capabilities kernel/supervisor kernel/plan9_ns fs/merkle_cow fs/snapshots db/kv_store \
  crypto/sha2 crypto/x25519_ed25519 crypto/chacha20_poly1305 crypto/tls13 net/firewall services/beacon/server services/runtime/app_vm \
  services/mcp/control_plane wasm/lib wasm/crypto wasm/x509 wasm/text wasm/authority wasm/hal wasm/ledger wasm/json wasm/tools parley/parley)

parley: $(PARLEY)/parley

# Every test of it, written in BAIFAI too. Takes about two minutes.
parley-check: $(PARLEY)/parley $(PARLEY)/fault $(PARLEY)/check
	$(PARLEY)/check

$(PARLEY)/parley: parley/main.bfc
$(PARLEY)/check: parley/check.bfc
$(PARLEY)/parley $(PARLEY)/check: $(PARLEY)/%: $(PARLEY_SRC) $(PARLEY_GUEST) $(PARLEY_AOT) $(BAIFAI_ROOT)/runtime/baifai_shim.c
	mkdir -p $(PARLEY)
	{ echo '!bf2 $*'; for f in $(PARLEY_SRC) $(filter parley/main.bfc parley/check.bfc,$^); do cat "$$f"; echo; done; } > $@.bfc
	$(BAIFAI_ROOT)/target/release/baifai self-build $@.bfc $@.bf --cross-check --compiler $(PARLEY_GUEST) --json > $@.json || { cat $@.json; exit 1; }
	$(PARLEY_AOT) --lib $@.bf bf_driver $@.c
	$(PARLEY_CC) $(BAIFAI_ROOT)/runtime/baifai_shim.c $@.c $(PARLEY_LD) -o $@

# The same server on a disk that can be told to fail, or to kill the process, at any one step.
$(PARLEY)/fault: $(PARLEY)/parley $(BAIFAI_ROOT)/runtime/baifai_fault.h
	$(PARLEY_CC) -DBF_FS_FAULT $(BAIFAI_ROOT)/runtime/baifai_shim.c $<.c $(PARLEY_LD) -o $@

aws-ami:
	$(DEPLOY) register-ami $(LOCAL)

aws-launch:
	$(DEPLOY) launch $(WHERE) $(LOCAL)

aws-qualify:
	$(DEPLOY) verify-live $(WHERE)

clean:
	rm -rf target/adamant target/parley target/adamant-os-arm64.raw target/adamant-os-arm64.dev.raw
