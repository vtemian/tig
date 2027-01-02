# Included after the reference Makefile. Same fixture and writes as burst,
# in a fixed order, to measure CPU per history length without lock waits.
.PHONY: profile-replay
profile-replay:
	@$(fixture); \
	test "$$tid" = 66453a97ef8af9dafa6b444e900daf698c0a168c7bf3ebf0d38b013f72e07df0; \
	engine=tig; \
	for i in {1..100}; do test "$$(t branch r$$i "$$tid")" = "$$tid"; done; \
	test "$$(objects)" = 1278; \
	probe() { "$(PROFILE_BIN)" -d "$$d/tig" "$$@" 2>"$$d/cpu"; }; \
	for i in {1..100}; do \
	  if ((i%25==1)); then \
	    test "$$(probe head main)" = "$$tid"; echo head $$((i-1)) "$$(cat "$$d/cpu")"; \
	  fi; \
	  printf 'worker%s' "$$i" | probe put "r$$i" "$$tid" "f$$i" >"$$d/id$$i"; \
	  echo put "$$i" "$$(cat "$$d/id$$i")" "$$(cat "$$d/cpu")"; \
	done; \
	test "$$(probe head main)" = "$$tid"; echo head 100 "$$(cat "$$d/cpu")"; \
	test "$$(objects)" = 1578; \
	t recover > "$$d/refs"; \
	for i in {1..100}; do \
	  result=$$(cat "$$d/id$$i"); \
	  grep -Fq "\"r$$i\":\"$$result\"" "$$d/refs"; \
	  test "$$(t cat "$$result" f$$i)" = "worker$$i"; \
	done; \
	echo "all 100 edits verified"

# Same serial branch creations as refs. Include process CPU diagnostics at
# selected depths and check the recovered names with the production CLI.
.PHONY: profile-refs
profile-refs:
	@$(fixture); \
	test "$$tid" = 66453a97ef8af9dafa6b444e900daf698c0a168c7bf3ebf0d38b013f72e07df0; \
	engine=tig; test "$$(objects)" = 1278; \
	for ((i=1;i<=1000;i++)); do \
	  if ((i==1 || i%250==0)); then \
	    test "$$("$(PROFILE_BIN)" -d "$$d/tig" branch "r$$i" "$$tid" 2>"$$d/cpu")" = "$$tid"; \
	    grep -q '^cpu_ns ' "$$d/cpu"; \
	    echo branch "$$i" "$$(cat "$$d/cpu")"; \
	  else test "$$(t branch "r$$i" "$$tid")" = "$$tid"; fi; \
	done; \
	test "$$(objects)" = 1278; \
	t recover > "$$d/recovered"; \
	grep -oE '"r[0-9]+":"'$$tid'"' "$$d/recovered" | cut -d'"' -f2 | sort > "$$d/names"; \
	seq -f 'r%.0f' 1 1000 | sort | cmp - "$$d/names"; \
	sha256sum "$$d/tig/journal"; \
	echo "all 1000 branches verified"
