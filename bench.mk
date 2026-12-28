# Linux process driver. All repository operations go through the public CLIs.
FILES ?= 1024
BYTES ?= 4096
REFS ?= 1000
AGENTS ?= 1 10 100
ENGINES ?= tig git

define fixture
set -eu; d=$$(mktemp -d); trap 'rm -rf -- "$$d"' EXIT; \
t() { $(TIG) -d "$$d/tig" "$$@"; }; \
g() { git -C "$$d/git" "$$@"; }; \
now() { date +%s%N; }; \
disk() { du -s -B1 "$$1" | cut -f1; }; \
objects() { \
  if test "$$engine" = tig; then find "$$d/tig" -type f -name '????????????????????????????????????????????????????????????????' | wc -l; \
  else g count-objects | cut -d' ' -f1; fi; \
}; \
mkdir "$$d/git"; g init -q -b main; g config user.name benchmark; \
g config user.email bench@example.invalid; g config core.fsync committed; g config gc.auto 0; \
{ printf '{'; for ((i=1;i<=$(FILES);i++)); do \
  printf -v content '%0*d' $(BYTES) "$$i"; printf %s "$$content" > "$$d/git/f$$i"; \
  if ((i>1)); then printf ','; fi; printf '"f%s":"%s"' "$$i" "$$content"; \
done; printf '}'; } > "$$d/patch"; \
g add .; g commit -qm base; root=$$(t init); tid=$$(t snapshot main "$$root" < "$$d/patch"); \
gid=$$(g rev-parse HEAD); echo fixture $(FILES) $(BYTES) "$$tid" "$$gid" "$$(sha256sum "$$d/patch" | cut -d' ' -f1)"; \
test "$$(t cat "$$tid" f1)" = "$$(cat "$$d/git/f1")"
endef

.PHONY: refs
refs:
	@$(fixture); \
	for engine in $(ENGINES); do \
	  dir="$$d/$$engine"; before=$$(disk "$$dir"); count=$$(objects); start=$$(now); \
	  for ((i=1;i<=$(REFS);i++)); do \
	    if test "$$engine" = tig; then test "$$(t branch "r$$i" "$$tid")" = "$$tid"; \
	    else g branch "r$$i" "$$gid"; fi; \
	  done; \
	  elapsed=$$(( $$(now) - start )); after=$$(disk "$$dir"); test "$$(objects)" = "$$count"; \
	  if test "$$engine" = tig; then \
	    t recover > "$$d/recovered"; \
	    grep -oE '"r[0-9]+":"'$$tid'"' "$$d/recovered" | cut -d'"' -f2 | sort > "$$d/names"; \
	    echo journal_bytes "$$(stat -c %s "$$dir/journal")"; \
	  else \
	    g for-each-ref --format='%(refname:short) %(objectname)' refs/heads | grep " $$gid$$" | grep '^r' | cut -d' ' -f1 | sort > "$$d/names"; \
	  fi; \
	  seq -f 'r%.0f' 1 $(REFS) | sort | cmp - "$$d/names"; \
	  echo refs "$$engine" $(REFS) "$$elapsed" "$$before" "$$after" "$$count"; \
	done

.PHONY: bench sample
bench:
	@for n in $(AGENTS); do $(MAKE) --no-print-directory sample WORKERS=$$n; done

# Each worker edits one distinct existing file. Time setup separately.
sample:
	@$(fixture); n=$(WORKERS); test "$$n" -gt 0; test "$$n" -le $(FILES); \
	for engine in $(ENGINES); do \
	  dir="$$d/$$engine"; before=$$(disk "$$dir"); initial=$$(objects); start=$$(now); \
	  for ((i=1;i<=n;i++)); do \
	    if test "$$engine" = tig; then test "$$(t branch "r$$i" "$$tid")" = "$$tid"; \
	    else g worktree add -q -b "r$$i" "$$dir-w$$i" "$$gid"; fi; \
	  done; \
	  setup=$$(( $$(now) - start )); test "$$(objects)" = "$$initial"; \
	  space() { if test "$$engine" = tig; then disk "$$dir"; \
	    else du -sc -B1 "$$dir" "$$dir"-w* | tail -1 | cut -f1; fi; }; \
	  ready=$$(space); start=$$(now); \
	  for ((i=1;i<=n;i++)); do ( \
	    begin=$$(now); meter=(/usr/bin/time -f %M -o "$$d/rss$$i"); \
	    if test "$$engine" = tig; then \
	      printf 'worker%s' "$$i" | "$${meter[@]}" $(TIG) -d "$$dir" put "r$$i" "$$tid" "f$$i" > "$$d/receipt$$i"; \
	    else \
	      printf 'worker%s' "$$i" > "$$dir-w$$i/f$$i"; \
	      "$${meter[@]}" git -C "$$dir-w$$i" commit -qm "worker$$i" -- "f$$i"; \
	    fi; \
	    echo $$(( $$(now) - begin )) > "$$d/time$$i" \
	  ) & pid[i]=$$!; done; \
	  failed=0; for ((i=1;i<=n;i++)); do wait "$${pid[i]}" || failed=1; done; test $$failed = 0; \
	  elapsed=$$(( $$(now) - start )); after=$$(space); final=$$(objects); \
	  if test "$$engine" = tig; then t recover > "$$d/refs"; test "$$(t head main)" = "$$tid"; \
	  else g fsck --full --no-progress; test "$$(g rev-parse HEAD)" = "$$gid"; fi; \
	  for ((i=1;i<=n;i++)); do \
	    if test "$$engine" = tig; then \
	      result=$$(cat "$$d/receipt$$i"); grep -Fq "\"r$$i\":\"$$result\"" "$$d/refs"; \
	      test "$$(t cat "$$result" "f$$i")" = "worker$$i"; \
	    else \
	      result=$$(g rev-parse "r$$i"); test "$$(g rev-parse "$$result^")" = "$$gid"; \
	      test "$$(g show "$$result:f$$i")" = "worker$$i"; \
	    fi; \
	    echo edit "$$engine" "$$n" "$$i" "$$(cat "$$d/time$$i")" "$$(cat "$$d/rss$$i")" "$$result"; \
	  done; \
	  echo batch "$$engine" "$$n" "$$setup" "$$elapsed" "$$before" "$$ready" "$$after" "$$initial" "$$final"; \
	  if test "$$engine" = git; then for ((i=1;i<=n;i++)); do g worktree remove "$$dir-w$$i"; done; fi; \
	done
