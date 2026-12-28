SHELL := /bin/bash
.SHELLFLAGS := -eo pipefail -c

BAZEL ?= bazel
BAZEL_FLAGS ?=

.PHONY: proof
proof:
	$(BAZEL) build $(BAZEL_FLAGS) //:kernel
	bazel-bin/kernel </dev/null | python3 tests/check_kernel.py
	bazel-bin/kernel </dev/null | cmp - tigstore/decisions.txt
	TIG_KERNEL="$(CURDIR)/bazel-bin/kernel" TIG_RUNNER= python3 tests/native.py

.PHONY: test
test:
	python3 tests/native.py
	python3 tests/check_kernel.py < tigstore/decisions.txt
	python3 -m unittest discover -s tests -v

.PHONY: evidence
evidence:
	python3 -m bench.report
