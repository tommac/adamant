# Values reach the scripts through the environment and are quoted there, so none of them is read as shell code.
PYTHON ?= $(shell [ -x target/venv/bin/python ] && echo target/venv/bin/python || echo python3)
REGION ?= us-east-1
export PYTHON REGION ADMIN_CIDR VPC_ID SUBNET_ID LOCAL_BUILD
DEPLOY = "$$PYTHON" cloud/aws/deploy_ec2.py --region "$$REGION"
# The operator's network and the place in AWS have no default. LOCAL_BUILD=1 uses the image of this checkout.
WHERE = --admin-cidr "$${ADMIN_CIDR:?set ADMIN_CIDR to the network you connect from}" --vpc-id "$${VPC_ID:?set VPC_ID}" --subnet-id "$${SUBNET_ID:?set SUBNET_ID}"
LOCAL = $${LOCAL_BUILD:+--allow-local-build}

.PHONY: all build disk emulate security verify units proofs paper marketplace-check aws-ami aws-launch aws-qualify clean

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

aws-ami:
	$(DEPLOY) register-ami $(LOCAL)

aws-launch:
	$(DEPLOY) launch $(WHERE) $(LOCAL)

aws-qualify:
	$(DEPLOY) verify-live $(WHERE)

clean:
	rm -rf target/adamant target/adamant-os-arm64.raw target/adamant-os-arm64.dev.raw
