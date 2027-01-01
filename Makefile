# Values reach the scripts through the environment and are quoted there, so none of them is read as shell code.
PYTHON ?= $(shell [ -x target/venv/bin/python ] && echo target/venv/bin/python || echo python3)
REGION ?= us-east-1
export PYTHON REGION ADMIN_CIDR VPC_ID SUBNET_ID LOCAL_BUILD
DEPLOY = "$$PYTHON" cloud/aws/deploy_ec2.py --region "$$REGION"
# The operator's network and the place in AWS have no default. LOCAL_BUILD=1 uses the image of this checkout.
WHERE = --admin-cidr "$${ADMIN_CIDR:?set ADMIN_CIDR to the network you connect from}" --vpc-id "$${VPC_ID:?set VPC_ID}" --subnet-id "$${SUBNET_ID:?set SUBNET_ID}"
LOCAL = $${LOCAL_BUILD:+--allow-local-build}

.PHONY: all build disk emulate security verify checked gated others reproducible units proofs paper marketplace-check aws-ami aws-launch aws-qualify parley parley-check tasks bare bare-check clean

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

# The same in two halves, which GitHub runs beside each other (.github/workflows/verify.yml): one job would take longer than it may.
# The image that is built here. With `make -k` a gate that fails does not hide what the other checks say: a run there takes hours.
checked: gated others

gated: disk
	"$$PYTHON" tools/release_gate.py --rerun

others: disk
	"$$PYTHON" proof/check_committed.py --require-build
	"$$PYTHON" cloud/aws/marketplace/verify_ami.py
	"$$PYTHON" verify_adamant_paper.py
	"$$PYTHON" tests/run_units.py --no-skips --without test_reproducible

# And two more builds from clean copies, each compared with the build record and with the other. Their unit test builds twice more.
reproducible:
	"$$PYTHON" tools/check_reproducible.py
	"$$PYTHON" tests/run_units.py --no-skips test_reproducible

# Parley (parley/README.md), the MCP server. BAIFAI's guest compiler builds it. BAIFAI's own backend (toolchain/native.bfc there) then writes the
# program, together with BAIFAI's own runtime (toolchain/native_rt.bfc). No C compiler, assembler or linker takes part. It writes programs for macOS
# on ARM64 only. The BAIFAI repository supplies all three: `make rebuild target/dripstone/native` there. A guest failure or a mismatch between guest
# and native compiler stops the build.
BAIFAI_ROOT ?= ../baifai
PARLEY := target/parley
PARLEY_GUEST = $(BAIFAI_ROOT)/target/baifai/rebuilt.bf
# As in tools/build.py: an interpreted compiler needs more than the 500 million steps that BAIFAI allows by default.
COMPILE_STEPS = 5000000000
PARLEY_NATIVE = $(BAIFAI_ROOT)/target/dripstone/native
PARLEY_RUNTIME = $(BAIFAI_ROOT)/target/dripstone/native_rt.bf
# The new program takes the name in one step: processes that still run the old one keep it.
# It may do only what is granted here: "proc" starts /bin/mkdir, and the programs that the check runs. BAIFAI 2.1.0 and older know no --allow and
# are asked again without.
PARLEY_MAY = --allow fs.read,fs.write,clock,proc
PARLEY_LINK = { $(PARLEY_NATIVE) $(1) $(PARLEY_MAY) $< $(PARLEY_RUNTIME) $@.new || $(PARLEY_NATIVE) $(1) $< $(PARLEY_RUNTIME) $@.new; } && \
  chmod +x $@.new && mv $@.new $@
# control_plane.bfc refers to functions of the router module; the backend leaves out what nothing reaches.
# Everything but the front door is the same in Parley and in the program of the image.
MACHINE_SRC := $(addsuffix .bfc,kernel/core kernel/capabilities kernel/tasks kernel/nodes kernel/supervisor kernel/plan9_ns fs/merkle_cow fs/snapshots db/kv_store \
  crypto/sha2 crypto/x25519_ed25519 crypto/chacha20_poly1305 crypto/tls13 net/firewall services/beacon/server services/runtime/app_vm \
  services/mcp/control_plane wasm/lib wasm/crypto wasm/x509 wasm/text wasm/authority wasm/hal wasm/ledger wasm/journal wasm/json wasm/tools wasm/lineage wasm/orders wasm/papers wasm/branches wasm/code wasm/states wasm/handoff wasm/calls wasm/act wasm/nodes wasm/mail wasm/record wasm/catalog)
PARLEY_SRC := $(MACHINE_SRC) parley/parley.bfc

parley: $(PARLEY)/parley

# The strict gate proves the promises of kernel/tasks.bfc for every input and runs its tests.
TASKS_SRC := kernel/plan9_ns.bfc kernel/capabilities.bfc kernel/tasks.bfc kernel/nodes.bfc wasm/tests/tasks.bfc wasm/tests/nodes.bfc
tasks: target/tasks/tasks.bf
target/tasks/tasks.bf: $(TASKS_SRC) toolchain/rebuilt.bf
	mkdir -p $(@D)
	{ echo '!bf2 tasks'; cat $(TASKS_SRC); } > $@c
	BAIFAI_MAX_MEMORY=14336 BAIFAI_COMPILER=$(CURDIR)/toolchain/rebuilt.bf $(BAIFAI_ROOT)/target/release/baifai --json build-total --no-cache $@c $@ > $@.json || { cat $@.json; exit 1; }

# Every test of it, written in BAIFAI too. Takes one to two minutes.
parley-check: $(PARLEY)/parley $(PARLEY)/fault $(PARLEY)/check
	$(PARLEY)/check

$(PARLEY)/parley.bf: parley/main.bfc
$(PARLEY)/check.bf: parley/check.bfc
$(PARLEY)/parley.bf $(PARLEY)/check.bf: $(PARLEY)/%.bf: $(PARLEY_SRC) $(PARLEY_GUEST)
	mkdir -p $(PARLEY)
	{ echo '!bf2 $*'; for f in $(PARLEY_SRC) $(filter parley/main.bfc parley/check.bfc,$^); do cat "$$f"; echo; done; } > $@c
	printf '; Which program this is\nfn program_sha()->S:"%s"\n' "$$(shasum -a 256 $@c | cut -c1-64)" >> $@c
	$(BAIFAI_ROOT)/target/release/baifai self-build $@c $@.new --cross-check --compiler $(PARLEY_GUEST) --max-steps $(COMPILE_STEPS) --json > $(PARLEY)/$*.json || { cat $(PARLEY)/$*.json; exit 1; }
	mv $@.new $@

$(PARLEY)/parley $(PARLEY)/check: $(PARLEY)/%: $(PARLEY)/%.bf $(PARLEY_NATIVE) $(PARLEY_RUNTIME)
	$(call PARLEY_LINK,)

# The same server on a disk that can be told to fail, or to kill the process, at any one step.
$(PARLEY)/fault: $(PARLEY)/parley.bf $(PARLEY_NATIVE) $(PARLEY_RUNTIME)
	$(call PARLEY_LINK,--fault)

# Programs in BAIFAI for a machine without an operating system (bare/README.md). BAIFAI's own backend and runtime are used as they are, but for the
# declarations that bare/target.bfc and bare/rt.bfc replace. The result is one position-independent file that a supervisor enters at EL0.
BARE := target/bare
BARE_GUEST = { $(BAIFAI_ROOT)/target/release/baifai self-build $(1) $(2).new --cross-check --compiler $(PARLEY_GUEST) --max-steps $(COMPILE_STEPS) --json > $(2).json || { cat $(2).json; exit 1; }; } && mv $(2).new $(2)
BARE_LINK = $(PARLEY_NATIVE) --allow fs.read,files $(1) $(PARLEY_RUNTIME) $(2).new && chmod +x $(2).new && mv $(2).new $(2)
bare: $(BARE)/adamant.img $(BARE)/parley.img
$(BARE)/merge: bare/merge.bfc $(PARLEY_GUEST) $(PARLEY_NATIVE) $(PARLEY_RUNTIME)
	mkdir -p $(BARE)
	$(call BARE_GUEST,$<,$@.bf)
	$(call BARE_LINK,$@.bf,$@)
$(BARE)/native: $(BARE)/merge bare/target.bfc toolchain/native.bfc
	$(BARE)/merge toolchain/native.bfc bare/target.bfc $@.bfc
	$(call BARE_GUEST,$@.bfc,$@.bf)
	$(call BARE_LINK,$@.bf,$@)
$(BARE)/rt.bf: $(BARE)/merge bare/rt.bfc toolchain/native_rt.bfc
	$(BARE)/merge toolchain/native_rt.bfc bare/rt.bfc $(BARE)/rt.bfc
	$(call BARE_GUEST,$(BARE)/rt.bfc,$@)
$(BARE)/parley.img: $(PARLEY)/parley.bf $(BARE)/native $(BARE)/rt.bf
	$(BARE)/native $(PARLEY_MAY) $< $(BARE)/rt.bf $@

# The program of the image, and the same with messages for the tests, which also call single functions of it.
BARE_SRC := $(filter-out bare/main.bfc,$(shell $(PYTHON) -B tools/el0_program.py sources))
$(BARE)/tests.bfc: tools/el0_program.py wasm/tests/units.bfc tests/bare/units.bfc $(BARE_SRC)
	mkdir -p $(BARE)
	"$$PYTHON" -B tools/el0_program.py tests > $@.new && mv $@.new $@
# What the kernel has as checked machine code, the program calls there (tools/checked_code.py)
$(BARE)/checked.txt: $(addsuffix .bfc,$(basename $(wildcard kernel/*.bfc fs/*.bfc db/*.bfc crypto/*.bfc net/*.bfc services/*/*.bfc))) tools/checked_code.py tools/build.py tools/backend.py
	"$$PYTHON" -B tools/checked_code.py $(BARE) && touch $@
$(BARE)/adamant.img: bare/main.bfc
$(BARE)/units.img: $(BARE)/tests.bfc
$(BARE)/adamant.img $(BARE)/units.img: $(BARE)/%.img: $(BARE_SRC) $(BARE)/native $(BARE)/rt.bf $(BARE)/checked.txt
	{ echo '!bf2 $*'; for f in $(BARE_SRC) $(filter bare/main.bfc $(BARE)/tests.bfc,$^); do cat "$$f"; echo; done; } > $(BARE)/$*.bfc
	printf '; Which program this is\nfn program_sha()->S:"%s"\n' "$$(shasum -a 256 $(BARE)/$*.bfc | cut -c1-64)" >> $(BARE)/$*.bfc
	$(call BARE_GUEST,$(BARE)/$*.bfc,$(BARE)/$*.bf)
	$(BARE)/native --checked $(BARE)/checked.txt --allow fs.read,fs.write $(BARE)/$*.bf $(BARE)/rt.bf $@

# The program that makes the image and the disk (tools/forge.py), laid on the native compiler
FORGE_SRC := $(addprefix forge/,main.bfc asm.bfc arm64.bfc kernel.bfc disk.bfc)
$(BARE)/forge.img: $(FORGE_SRC) $(BARE)/native $(BARE)/rt.bf
	for f in $(FORGE_SRC); do cat "$$f"; echo; done > $(BARE)/forge_over.bfc
	$(BARE)/merge $(BARE)/native.bfc $(BARE)/forge_over.bfc $(BARE)/forge.bfc
	$(call BARE_GUEST,$(BARE)/forge.bfc,$(BARE)/forge.bf)
	$(BARE)/native --allow fs.read $(BARE)/forge.bf $(BARE)/rt.bf $@

# BAIFAI's own tools as one program, which the image runs as a job (tools/workbench.py). A module stands beside the source that names it with !use.
BOX := $(BARE)/box
$(BOX)/compiler.bf: $(PARLEY_GUEST)
	mkdir -p $(BOX)
	cp $< $@
$(BOX)/merge.bf: bare/merge.bfc $(PARLEY_GUEST)
	mkdir -p $(BOX)
	cp $< $(BOX)/merge.bfc
	$(call BARE_GUEST,$(BOX)/merge.bfc,$@)
$(BOX)/forge.bf: $(BARE)/forge.img
	mkdir -p $(BOX)
	cp $(BARE)/forge.bf $@
$(BOX)/metalc.bf: $(BARE)/merge toolchain/native.bfc metal/target.bfc metal/steps.bfc metal/names.bfc
	mkdir -p $(BOX)
	{ cat metal/target.bfc; echo; cat metal/steps.bfc; echo; cat metal/names.bfc; } > $(BOX)/metalc.over
	$(BARE)/merge toolchain/native.bfc $(BOX)/metalc.over $(BOX)/metalc.new && rm $(BOX)/metalc.over
	sed '1,/^!bf2 native/s/^!bf2 native/!bf2 metalc/' $(BOX)/metalc.new > $(BOX)/metalc.bfc && rm $(BOX)/metalc.new
	$(call BARE_GUEST,$(BOX)/metalc.bfc,$@)
$(BOX)/bf2p.bf: $(BOX)/compact.bf
$(BOX)/verifier.bf: $(BOX)/vm_host.bf
$(BOX)/compact.bf $(BOX)/vm_host.bf $(BOX)/bf2p.bf $(BOX)/verifier.bf: $(BOX)/%.bf: toolchain/baifai/%.bfc $(PARLEY_GUEST)
	mkdir -p $(BOX)
	cp $< $(BOX)/$*.bfc
	$(call BARE_GUEST,$(BOX)/$*.bfc,$@)
$(BOX)/box.bf: box/main.bfc box/make.bfc box/find.bfc $(addprefix $(BOX)/,compiler.bf compact.bf vm_host.bf bf2p.bf verifier.bf merge.bf forge.bf metalc.bf)
	{ cat box/main.bfc; echo; cat box/make.bfc; echo; cat box/find.bfc; } > $(BOX)/box.bfc
	$(call BARE_GUEST,$(BOX)/box.bfc,$@)
$(BARE)/box.img: $(BOX)/box.bf $(BARE)/native $(BARE)/rt.bf
	$(BARE)/native --allow fs.read $(BOX)/box.bf $(BARE)/rt.bf $@

# Parley's transcripts on that image, memory that runs out, runs that are ended from outside, power cuts, and 10,000 calls. BARE_CPU=hvf: on this Mac's processor.
# Then the kernel's security suites and the tests of the disk on the program of the image.
$(BARE)/tuned.img: fs/merkle_cow.bfc wasm/lib.bfc tests/bare/tuned.bfc $(BARE)/native $(BARE)/rt.bf
	{ echo '!bf2 tuned'; cat fs/merkle_cow.bfc; echo; cat wasm/lib.bfc; echo; cat tests/bare/tuned.bfc; } > $(BARE)/tuned.bfc
	$(call BARE_GUEST,$(BARE)/tuned.bfc,$(BARE)/tuned.bf)
	$(BARE)/native --plain $(BARE)/tuned.bf $(BARE)/rt.bf $(BARE)/tuned_plain.img
	$(BARE)/native $(BARE)/tuned.bf $(BARE)/rt.bf $@
bare-check: $(BARE)/parley.img $(BARE)/adamant.img $(BARE)/units.img $(BARE)/tuned.img $(BARE)/forge.img $(BARE)/box.img
	"$$PYTHON" -B tests/bare/tuned.py $(BARE)/tuned.img $(BARE)/tuned_plain.img $(BARE)/native $(BARE)/rt.bf $(BARE)/rt.bfc $(BARE)/tuned.bf
	"$$PYTHON" -B tests/bare/forge.py $(BARE)/forge.img
	"$$PYTHON" -B tests/bare/box.py $(BARE)/box.img
	"$$PYTHON" -B tests/bare/signs.py $(BARE)/native $(BARE)/checked.txt $(BARE)/adamant.bf $(BARE)/rt.bf
	"$$PYTHON" -B tests/bare/transcripts.py $<
	for t in exhaust late halves cuts calls; do "$$PYTHON" -B tests/bare/arena.py $< $$t || exit 1; done
	"$$PYTHON" -B wasm/tests/security.py $(CURDIR)/$(BARE)/units.img
	"$$PYTHON" -B tests/bare/same.py $(CURDIR)/$(BARE)/units.img
	"$$PYTHON" -B tests/bare/entries.py $(BARE)/adamant.img
	"$$PYTHON" -B tests/bare/restarts.py $(BARE)/adamant.img
	"$$PYTHON" -B tests/bare/docs.py --build $(BARE)/docs

aws-ami:
	$(DEPLOY) register-ami $(LOCAL)

aws-launch:
	$(DEPLOY) launch $(WHERE) $(LOCAL)

aws-qualify:
	$(DEPLOY) verify-live $(WHERE)

clean:
	rm -rf target/adamant target/parley target/tasks target/bare/*.img target/adamant-os-arm64.raw target/adamant-os-arm64.dev.raw
