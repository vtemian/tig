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

TIG_KERNEL ?= bazel-bin/kernel
TIG := $(TIG_RUNNER) $(TIG_KERNEL)

.PHONY: test-merge
test-merge: test-tree
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); t branch worker "$$base"; t branch rival "$$base"; \
	left=$$(printf one | t put main "$$base" a); right=$$(printf two | t put worker "$$base" b); \
	other=$$(printf bad | t put rival "$$base" a); \
	t merge main "$$left" "$$other" && exit 1 || test $$? = 3; \
	t branch check "$$left"; approved=$$(t merge check "$$left" "$$right"); \
	t merge main "$$left" "$$right" --require "$$left" && exit 1 || test $$? = 3; \
	test "$$(t head main)" = "$$left"; \
	test "$$(t merge main "$$left" "$$right" --require "$$approved")" = "$$approved"; \
	test "$$(t cat "$$approved" a)" = one; test "$$(t cat "$$approved" b)" = two; \
	cross=$$(t merge worker "$$right" "$$left"); \
	t merge main "$$approved" "$$cross" && exit 1 || test $$? = 3; t recover

.PHONY: test-tree
test-tree: test-store
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); printf '\000\377\n' > "$$d/data"; \
	first=$$(t put main "$$base" a/b < "$$d/data"); t cat "$$first" a/b | cmp - "$$d/data"; \
	t branch fork "$$first" >/dev/null; tip=$$(t rm main "$$first" a/b); \
	test "$$(t ls "$$tip")" = '{}'; test "$$(t head fork)" = "$$first"; \
	test "$$(t log main)" = "[\"$$base\",\"$$first\",\"$$tip\"]"; \
	t rm main "$$first" x && exit 1 || test $$? = 3; \
	test "$$(t recover)" = "{\"fork\":\"$$first\",\"main\":\"$$tip\"}"; \
	blob=$$({ printf 'blob\0'; cat "$$d/data"; } | sha256sum | cut -d' ' -f1); \
	printf 'bad' > "$$d/repo/$$blob"; t recover && exit 1 || test $$? = 1; \
	rm "$$d/repo/$$blob"; t recover && exit 1 || test $$? = 1; \
	t ls "$$first" && exit 1 || test $$? = 1; \
	test "$$(printf k157 | sha256sum | cut -c1-2)" = "$$(printf a/b | sha256sum | cut -c1-2)"; \
	printf z | t put fork "$$first" k157 && exit 1 || test $$? = 1; \
	test "$$(t head fork)" = "$$first"

.PHONY: test-store
test-store: test-codec
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); test "$$base" = "$$(t head main)"; \
	test "$$base" = "$$(t branch worker "$$base")"; \
	test "$$base" = "$$(t head worker)"; \
	t branch worker "$$base" && exit 1 || test $$? = 3; \
	if t init; then exit 1; fi; test "$$base" = "$$(t head main)"; \
	truncate -s -1 "$$d/repo/journal"; t head main && exit 1 || test $$? = 1

.PHONY: test-codec
test-codec: test-digest
	$(TIG) check-codec

.PHONY: test-digest
test-digest:
	for n in 0 1 3 55 56 63 64 65 119 120 1024 65537; do \
	  test "$$(head -c $$n /dev/zero | $(TIG) sha256)" = \
	       "$$(head -c $$n /dev/zero | sha256sum | cut -d' ' -f1)"; \
	done
	test "$$(printf abc | $(TIG) sha256)" = \
	     ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad

.PHONY: evidence
evidence:
	python3 -m bench.report
