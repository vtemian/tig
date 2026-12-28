BAZEL ?= bazel
BAZEL_FLAGS ?=

.PHONY: proof
proof:
	$(BAZEL) build $(BAZEL_FLAGS) //:kernel
	bazel-bin/kernel | python3 tests/check_kernel.py
