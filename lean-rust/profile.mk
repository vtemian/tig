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
