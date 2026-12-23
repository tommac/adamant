PYTHON ?= $(shell [ -x target/venv/bin/python ] && echo target/venv/bin/python || echo python3)
REGION ?= us-east-1

.PHONY: all build disk emulate verify marketplace-check aws-ami aws-launch aws-qualify clean

all: build disk emulate marketplace-check

build:
	$(PYTHON) tools/build.py

disk: build
	$(PYTHON) tools/disk.py

emulate: disk
	$(PYTHON) tools/check_emulation.py

marketplace-check: disk
	$(PYTHON) cloud/aws/marketplace/verify_ami.py

verify: all

aws-ami:
	$(PYTHON) cloud/aws/deploy_ec2.py --region $(REGION) register-ami

aws-launch:
	$(PYTHON) cloud/aws/deploy_ec2.py --region $(REGION) launch

aws-qualify:
	$(PYTHON) cloud/aws/deploy_ec2.py --region $(REGION) verify-live

clean:
	rm -rf target/adamant target/adamant-os-arm64.raw
