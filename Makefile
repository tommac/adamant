# Values reach the scripts through the environment and are quoted there, so none of them is read as shell code.
PYTHON ?= $(shell [ -x target/venv/bin/python ] && echo target/venv/bin/python || echo python3)
REGION ?= us-east-1
export PYTHON REGION ADMIN_CIDR VPC_ID SUBNET_ID LOCAL_BUILD
DEPLOY = "$$PYTHON" cloud/aws/deploy_ec2.py --region "$$REGION"
# The operator's network and the place in AWS have no default. LOCAL_BUILD=1 uses the image of this checkout.
WHERE = --admin-cidr "$${ADMIN_CIDR:?set ADMIN_CIDR to the network you connect from}" --vpc-id "$${VPC_ID:?set VPC_ID}" --subnet-id "$${SUBNET_ID:?set SUBNET_ID}"
LOCAL = $${LOCAL_BUILD:+--allow-local-build}

.PHONY: all build disk emulate security verify units proofs paper marketplace-check aws-ami aws-launch aws-qualify parley parley-check tasks clean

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

# Parley (parley/README.md), the MCP server. BAIFAI's guest compiler builds it. BAIFAI's own backend (toolchain/native.bfc there) then writes the
# program, together with BAIFAI's own runtime (toolchain/native_rt.bfc). No C compiler, assembler or linker takes part. It writes programs for macOS
# on ARM64 only. The BAIFAI repository supplies all three: `make rebuild target/dripstone/native` there. A guest failure or a mismatch between guest
# and native compiler stops the build.
BAIFAI_ROOT ?= ../baifai
PARLEY := target/parley
PARLEY_GUEST = $(BAIFAI_ROOT)/target/baifai/rebuilt.bf
PARLEY_NATIVE = $(BAIFAI_ROOT)/target/dripstone/native
PARLEY_RUNTIME = $(BAIFAI_ROOT)/target/dripstone/native_rt.bf
# The new program takes the name in one step: processes that still run the old one keep it.
# It may do only what is granted here: "proc" starts /bin/mkdir, and the programs that the check runs. BAIFAI 2.1.0 and older know no --allow and
# are asked again without.
PARLEY_MAY = --allow fs.read,fs.write,clock,proc
PARLEY_LINK = { $(PARLEY_NATIVE) $(1) $(PARLEY_MAY) $< $(PARLEY_RUNTIME) $@.new || $(PARLEY_NATIVE) $(1) $< $(PARLEY_RUNTIME) $@.new; } && \
  chmod +x $@.new && mv $@.new $@
# control_plane.bfc refers to functions of the router module; the backend leaves out what nothing reaches.
PARLEY_SRC := $(addsuffix .bfc,kernel/core kernel/capabilities kernel/tasks kernel/supervisor kernel/plan9_ns fs/merkle_cow fs/snapshots db/kv_store \
  crypto/sha2 crypto/x25519_ed25519 crypto/chacha20_poly1305 crypto/tls13 net/firewall services/beacon/server services/runtime/app_vm \
  services/mcp/control_plane wasm/lib wasm/crypto wasm/x509 wasm/text wasm/authority wasm/hal wasm/ledger wasm/journal wasm/json wasm/tools wasm/lineage wasm/orders wasm/papers wasm/branches wasm/handoff parley/parley)

parley: $(PARLEY)/parley

# The strict gate proves the promises of kernel/tasks.bfc for every input and runs its tests.
TASKS_SRC := kernel/plan9_ns.bfc kernel/capabilities.bfc kernel/tasks.bfc wasm/tests/tasks.bfc
tasks: target/tasks/tasks.bf
target/tasks/tasks.bf: $(TASKS_SRC) toolchain/rebuilt.bf
	mkdir -p $(@D)
	{ echo '!bf2 tasks'; cat $(TASKS_SRC); } > $@c
	BAIFAI_COMPILER=$(CURDIR)/toolchain/rebuilt.bf $(BAIFAI_ROOT)/target/release/baifai --json build-total --no-cache $@c $@ > $@.json || { cat $@.json; exit 1; }

# Every test of it, written in BAIFAI too. Takes one to two minutes.
parley-check: $(PARLEY)/parley $(PARLEY)/fault $(PARLEY)/check
	$(PARLEY)/check

$(PARLEY)/parley.bf: parley/main.bfc
$(PARLEY)/check.bf: parley/check.bfc
$(PARLEY)/parley.bf $(PARLEY)/check.bf: $(PARLEY)/%.bf: $(PARLEY_SRC) $(PARLEY_GUEST)
	mkdir -p $(PARLEY)
	{ echo '!bf2 $*'; for f in $(PARLEY_SRC) $(filter parley/main.bfc parley/check.bfc,$^); do cat "$$f"; echo; done; } > $@c
	printf '; Which program this is\nfn program_sha()->S:"%s"\n' "$$(shasum -a 256 $@c | cut -c1-64)" >> $@c
	$(BAIFAI_ROOT)/target/release/baifai self-build $@c $@.new --cross-check --compiler $(PARLEY_GUEST) --json > $(PARLEY)/$*.json || { cat $(PARLEY)/$*.json; exit 1; }
	mv $@.new $@

$(PARLEY)/parley $(PARLEY)/check: $(PARLEY)/%: $(PARLEY)/%.bf $(PARLEY_NATIVE) $(PARLEY_RUNTIME)
	$(call PARLEY_LINK,)

# The same server on a disk that can be told to fail, or to kill the process, at any one step.
$(PARLEY)/fault: $(PARLEY)/parley.bf $(PARLEY_NATIVE) $(PARLEY_RUNTIME)
	$(call PARLEY_LINK,--fault)

aws-ami:
	$(DEPLOY) register-ami $(LOCAL)

aws-launch:
	$(DEPLOY) launch $(WHERE) $(LOCAL)

aws-qualify:
	$(DEPLOY) verify-live $(WHERE)

clean:
	rm -rf target/adamant target/parley target/tasks target/adamant-os-arm64.raw target/adamant-os-arm64.dev.raw
