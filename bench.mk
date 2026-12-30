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

# A Tig writer dies while staging its replacement journal (test-retry).
# Kill a Git writer after prepare, before it can commit the ref transaction.
.PHONY: faults
faults: FILES=2
faults: BYTES=32
faults: test-retry
	@$(fixture); \
	t branch side "$$tid" >/dev/null; g worktree add -q -b side "$$d/side" "$$gid"; \
	left=$$(printf left | t put main "$$tid" f1); right=$$(printf right | t put side "$$tid" f1); \
	printf left > "$$d/git/f1"; g commit -qm left -- f1; \
	printf right > "$$d/side/f1"; git -C "$$d/side" commit -qm right -- f1; \
	gl=$$(g rev-parse HEAD); gr=$$(g rev-parse side); \
	t merge main "$$left" "$$right" && exit 1 || test $$? = 3; test "$$(t head main)" = "$$left"; \
	g merge --no-edit side && exit 1 || test $$? = 1; test -n "$$(g ls-files -u)"; \
	g merge --abort; test "$$(g rev-parse HEAD)" = "$$gl"; \
	echo overlap "$$left" "$$right" "$$gl" "$$gr"; \
	g worktree remove "$$d/side"; \
	coproc GITTX { exec git -C "$$d/git" update-ref --stdin; }; writer=$$GITTX_PID; \
	printf 'start\nupdate refs/heads/main %s %s\nprepare\n' "$$gr" "$$gl" >&$${GITTX[1]}; \
	read -rt 10 started <&$${GITTX[0]}; test "$$started" = "start: ok"; \
	read -rt 10 prepared <&$${GITTX[0]}; test "$$prepared" = "prepare: ok"; \
	kill -KILL "$$writer"; wait "$$writer" && exit 1 || test $$? = 137; \
	test "$$(g rev-parse HEAD)" = "$$gl"; g fsck --full --no-progress; \
	echo interrupted git "$$gl" retained; \
	tblob=$$(printf 'blob\0left' | sha256sum | cut -d' ' -f1); gblob=$$(g rev-parse HEAD:f1); \
	tfile="$$d/tig/$$tblob"; gfile="$$d/git/.git/objects/$${gblob:0:2}/$${gblob:2}"; \
	mv "$$tfile" "$$d/t.save"; mv "$$gfile" "$$d/g.save"; \
	for fault in missing corrupt; do \
	  if test "$$fault" = corrupt; then printf bad > "$$tfile"; printf bad > "$$gfile"; fi; \
	  if t recover; then exit 1; fi; if g fsck --full --no-progress; then exit 1; fi; \
	  echo rejected "$$fault" "$$tblob" "$$gblob"; \
	done; \
	mv "$$d/t.save" "$$tfile"; mv "$$d/g.save" "$$gfile"; \
	t recover; g fsck --full --no-progress; echo restored

# One isolated branch per client. Arm every worker before a single release.
# Times are microseconds from release, including scheduling and lock waits.
WORKERS ?= 100
PROFILE ?= 0
.PHONY: test-burst-trace
test-burst-trace:
	@$(MAKE) --no-print-directory burst WORKERS=3 FILES=8 BYTES=128 ENGINES=tig PROFILE=1

# Separate child processes, outside the burst. head replays all journal
# entries. hash reads the same volume of snapshot data in one stream.
define probes
measure() { \
  local op=$$1 i; shift; TIMEFORMAT="cpu $$op $$n 5 %R %U %S"; \
  { time for ((i=1;i<=5;i++)); do "$$@" >/dev/null; done; } 2>&1; \
}; \
hash_stream() { $(TIG) sha256 <"$$d/stream"; }; \
profile() { \
  local i result; local -a paths=("$$dir/$$root" "$$dir/$$tid"); \
  for ((i=1;i<=n;i++)); do read -r result <"$$out/id$$i"; paths+=("$$dir/$$result"); done; \
  cat "$${paths[@]}" >"$$d/stream"; \
  echo replay_bytes "$$n" "$$(stat -c %s "$$dir/journal")" "$$(stat -c %s "$$d/stream")"; \
  measure head-after t head main; measure hash hash_stream; \
  test "$$(hash_stream)" = "$$(sha256sum "$$d/stream" | cut -d' ' -f1)"; \
  printf probe | strace -qq -ttt -T -e trace=openat,flock,read,close,fsync,renameat,renameat2,write \
    -o "$$d/trace" $(TIG) -d "$$dir" put main "$$tid" f1 >"$$d/probe"; \
  test "$$(t cat "$$(cat "$$d/probe")" f1)" = probe; \
  awk -v n="$$n" '{ split($$2,a,"[(]"); k=a[1]; if (k=="") next; \
    count[k]++; if (k=="read" && $$(NF-1)>0) bytes+=$$(NF-1); \
    gsub(/[<>]/,"",$$NF); seconds[k]+=$$NF } \
    END { if (!count["flock"] || !count["fsync"] || !bytes) exit 1; \
      for (k in count) print "trace", n, k, count[k], seconds[k]+0; print "read_bytes", n, bytes }' "$$d/trace"; \
}
endef

.PHONY: burst test-burst
test-burst:
	@$(MAKE) --no-print-directory burst WORKERS=4 FILES=8 BYTES=128 PROFILE=0

burst:
	@export LC_ALL=C; $(fixture); $(probes); \
	n=$(WORKERS); test "$$n" -gt 0; test "$$n" -le $(FILES); test "$$n" -le 1000; \
	test -n "$$EPOCHREALTIME"; g config index.threads 1; g config maintenance.auto false; \
	mkdir "$$d/data"; mkfifo "$$d/armed" "$$d/start"; exec 8<>"$$d/armed" 9<>"$$d/start"; \
	for ((i=1;i<=n;i++)); do printf 'worker%s' "$$i" >"$$d/data/$$i"; done; \
	for engine in $(ENGINES); do \
	  case $$engine in tig|git) ;; *) exit 2;; esac; \
	  dir="$$d/$$engine"; out="$$dir-results"; mkdir "$$out"; \
	  before=$$(disk "$$dir"); initial=$$(objects); start=$$(now); \
	  for ((i=1;i<=n;i++)); do \
	    if test "$$engine" = tig; then test "$$(t branch "r$$i" "$$tid")" = "$$tid"; \
	    else g worktree add -q -b "r$$i" "$$dir-w$$i" "$$gid"; fi; \
	  done; \
	  setup=$$(( ($$(now) - start) / 1000 )); test "$$(objects)" = "$$initial"; \
	  space() { if test "$$engine" = tig; then disk "$$dir"; \
	    else du -sc -B1 "$$dir" "$$dir"-w* | tail -1 | cut -f1; fi; }; \
	  ready=$$(space); echo setup "$$engine" "$$n" "$$setup" "$$before" "$$ready" "$$initial"; \
	  if test "$$engine" = tig && test "$(PROFILE)" = 1; then measure head-before t head main; fi; \
	  for ((i=1;i<=n;i++)); do ( \
	    meter=(/usr/bin/time -q -f '%M %U %S' -o "$$out/rss$$i"); \
	    printf x >&8; IFS= read -rt 180 -N 1 <&9; exec 8>&- 9>&-; \
	    began=$$EPOCHREALTIME; \
	    if test "$$engine" = tig; then \
	      "$${meter[@]}" $(TIG) -d "$$dir" put "r$$i" "$$tid" "f$$i" <"$$d/data/$$i" >"$$out/id$$i"; \
	    else \
	      printf 'worker%s' "$$i" >"$$dir-w$$i/f$$i"; \
	      "$${meter[@]}" git -C "$$dir-w$$i" commit -qm "worker$$i" -- "f$$i"; \
	    fi; \
	    finished=$$EPOCHREALTIME; echo "$${began/./}" "$${finished/./}" >"$$out/time$$i"; \
	  ) & pid[i]=$$!; done; \
	  IFS= read -rt 120 -N "$$n" armed <&8; test "$${#armed}" = "$$n"; \
	  mark=$$EPOCHREALTIME; mark=$${mark/./}; printf '%*s' "$$n" '' >&9; \
	  failed=0; for ((i=1;i<=n;i++)); do wait "$${pid[i]}" || failed=1; done; test $$failed = 0; \
	  after=$$(space); final=$$(objects); test "$$final" = "$$((initial+3*n))"; \
	  if test "$$engine" = tig; then t recover >"$$out/refs"; test "$$(t head main)" = "$$tid"; \
	  else g fsck --full --no-progress; test "$$(g rev-parse HEAD)" = "$$gid"; fi; \
	  last=0; first=0; latest=0; \
	  for ((i=1;i<=n;i++)); do \
	    read -r began finished <"$$out/time$$i"; test "$$began" -ge "$$mark"; test "$$finished" -gt "$$began"; \
	    if ((finished > last)); then last=$$finished; fi; \
	    if ((first == 0 || finished < first)); then first=$$finished; fi; \
	    if ((began > latest)); then latest=$$began; fi; \
	    if test "$$engine" = tig; then \
	      read -r result <"$$out/id$$i"; grep -Fq "\"r$$i\":\"$$result\"" "$$out/refs"; \
	      t cat "$$result" "f$$i" | cmp - "$$d/data/$$i"; \
	    else \
	      result=$$(g rev-parse "r$$i"); test "$$(g rev-parse "$$result^")" = "$$gid"; \
	      g show "$$result:f$$i" | cmp - "$$d/data/$$i"; \
	    fi; \
	    read -r rss user sys <"$$out/rss$$i"; \
	    echo worker "$$engine" "$$n" "$$i" "$$((began-mark))" "$$((finished-mark))" "$$rss" "$$user" "$$sys" "$$result"; \
	  done; \
	  echo burst "$$engine" "$$n" "$$((last-mark))" "$$((latest-mark))" "$$((first-mark))" "$$after" "$$final"; \
	  if test "$$engine" = tig && test "$(PROFILE)" = 1; then profile; fi; \
	  if test "$$engine" = git; then for ((i=1;i<=n;i++)); do g worktree remove "$$dir-w$$i"; done; fi; \
	done
