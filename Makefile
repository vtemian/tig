SHELL := /bin/bash
.SHELLFLAGS := -eo pipefail -c

BAZEL ?= bazel
BAZEL_FLAGS ?=

.PHONY: proof build
proof: build
	$(MAKE) test TIG_KERNEL="$(CURDIR)/tig" TIG_RUNNER=

build:
	$(BAZEL) build $(BAZEL_FLAGS) //:kernel

.PHONY: test
test: test-burst test-directory test-reserve test-races test-arguments test-input test-journal-open test-short-stage test-cleanup
	$(TIG) --help

TIG_KERNEL ?= ./tig
TIG := $(TIG_RUNNER) $(TIG_KERNEL)

# Optional Linux integration test. Trace only a fresh child in this fixture.
.PHONY: test-install-order test-sync-errors
test-install-order:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; export LC_ALL=C; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	traced() { strace -qq -s 256 -e trace=renameat,renameat2 -o "$$d/trace" \
	  $(TIG) -d "$$d/repo" "$$@"; }; \
	targets() { awk -F'"' '/^renameat/ {print $$4}' "$$d/trace"; }; \
	base=$$(t init); test "$$(printf f1 | sha256sum | cut -c1-2)" != "$$(printf f2 | sha256sum | cut -c1-2)"; \
	tip=$$(printf '%s' '{"f1":"value","f2":"value"}' | traced snapshot main "$$base"); \
	find "$$d/repo" -type f ! -name journal ! -name "$$base" -printf '%f\n' | sort >"$$d/objects"; \
	test "$$(wc -l <"$$d/objects")" = 4; \
	while read -r id; do test "$$id" = "$$(sha256sum "$$d/repo/$$id" | cut -d' ' -f1)"; done <"$$d/objects"; \
	{ cat "$$d/objects"; echo journal; } | cmp - <(targets); \
	test "$$(traced branch fork "$$tip")" = "$$tip"; printf 'journal\n' | cmp - <(targets); \
	cp "$$d/repo/journal" "$$d/prior"; \
	reject() { traced branch "$$1" "$$2" >"$$d/ack" 2>"$$d/error" && exit 1 || test $$? = "$$3"; \
	  test ! -s "$$d/ack"; printf '%s\n' "$$4" | cmp - "$$d/error"; \
	  test -z "$$(targets)"; test ! -e "$$d/repo/pending"; cmp "$$d/prior" "$$d/repo/journal"; }; \
	reject fork "$$base" 3 conflict; reject 'bad ref' "$$tip" 1 'invalid ref'; \
	reject lost "$$(printf '%064d' 0)" 1 'missing object'; \
	test "$$(t cat "$$tip" f2)" = value; test "$$(t head fork)" = "$$tip"

# Exercise each conflict source, including precedence over a malformed
# patch or guard. Trace attempted filesystem changes as well as final bytes.
.PHONY: test-conflict-io
test-conflict-io:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; export LC_ALL=C; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	inventory() { (cd "$$d/repo"; sha256sum -- *); }; \
	conflict() { \
	  inventory >"$$d/before"; \
	  for dest in "$$d/error" /dev/full; do \
	    strace -qq -s 256 -e trace=openat,renameat,renameat2,unlinkat,fsync -o "$$d/trace" \
	      $(TIG) -d "$$d/repo" "$$@" <"$$d/input" >"$$d/out" 2>"$$dest" && exit 1 || test $$? = 3; \
	    test ! -s "$$d/out"; grep -q '^openat(.*"journal"' "$$d/trace"; \
	    if grep -Eq '^(renameat2?|unlinkat|fsync)\(|^openat\(.*O_(WRONLY|RDWR|CREAT|TRUNC)' "$$d/trace"; then \
	      cat "$$d/trace" >&2; exit 1; \
	    fi; \
	    inventory | cmp - "$$d/before"; \
	  done; \
	  printf 'conflict\n' | cmp - "$$d/error"; echo "conflict checked $$1 $$2"; \
	}; \
	printf 'invalid JSON' >"$$d/input"; base=$$(t init); \
	t branch side "$$base" >/dev/null; t branch rival "$$base" >/dev/null; \
	left=$$(printf one | t put main "$$base" a); right=$$(printf two | t put side "$$base" b); \
	rival=$$(printf three | t put rival "$$base" a); \
	conflict branch main "$$base"; conflict snapshot main "$$base"; \
	conflict put absent "$$left" k; conflict rm main "$$base" a; \
	conflict merge main "$$base" "$$right" --require invalid; \
	conflict merge main "$$left" unpublished; conflict merge main "$$left" "$$rival"; \
	conflict merge main "$$left" "$$right" --require "$$left"; \
	first=$$(t merge main "$$left" "$$right"); second=$$(t merge side "$$right" "$$left"); \
	conflict merge main "$$first" "$$second"; t recover >/dev/null

test-sync-errors: test-burst-trace test-install-order test-conflict-io test-probe-errors test-lock test-parent test-replay test-prefetch test-visible
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$dir" "$$@"; }; \
	diagnostic="$$d/error"; trace_put() { \
	  printf data | strace -qq -yy -s 256 -e trace=fsync,close,renameat,renameat2,write -o "$$d/trace" "$$@" \
	    $(TIG) -d "$$dir" put main "$$base" k >"$$d/ack" 2>"$$diagnostic"; \
	}; \
	dir="$$d/control"; base=$$(t init); trace_put; tip=$$(cat "$$d/ack"); \
	test "$$(t cat "$$tip" k)" = data; test "$$(grep -c '^fsync(' "$$d/trace")" = 6; \
	order=$$(awk '/^fsync\(/ {printf (/\/pending>/ ? "F" : "D")} \
	  /^close\(.*\/pending>/ {printf "C"} \
	  /^renameat2?\(/ {printf (/"journal"/ ? "J" : "O")}' "$$d/trace"); \
	test "$$order" = FCOFCOFCODFCJD; \
	close=$$(awk '/^close\(/ {n++; if (/\/pending>/) {print n; exit}}' "$$d/trace"); \
	test -n "$$close"; \
	rename=$$(awk -F'[(]' '/^renameat2?\(/ {print $$1}' "$$d/trace" | sort -u); \
	test "$$(grep -c "^$$rename(" "$$d/trace")" = 4; \
	for event in fsync-1 fsync-2 fsync-3 fsync-4 fsync-5 fsync-6 close-$$close $$rename-{1..4}; do \
	  dir="$$d/$$event"; test "$$(t init)" = "$$base"; cp "$$dir/journal" "$$d/prior"; \
	  IFS=- read -r call nth <<< "$$event"; \
	  trace_put -e "inject=$$call:error=EIO:when=$$nth" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/ack"; test "$$(grep -c 'INJECTED' "$$d/trace")" = 1; \
	  target="$$dir/pending"; message='file sync failed'; \
	  case $$event in \
	    fsync-4) target="$$dir"; message='object directory sync failed';; \
	    fsync-6) target="$$dir"; message='uncertain commit, inspect history';; \
	    close-*) message='close failed';; \
	    renameat*) target="$$dir"; message='atomic rename failed';; \
	  esac; \
	  grep -F "<$$target>" "$$d/trace" | grep -q 'EIO .*INJECTED'; \
	  printf '%s\n' "$$message" | cmp - "$$d/error"; \
	  if test "$$event" = fsync-6; then \
	    test "$$(t head main)" = "$$tip"; test "$$(t cat "$$tip" k)" = data; \
	  else \
	    cmp "$$d/prior" "$$dir/journal"; test "$$(t head main)" = "$$base"; \
	    test "$$(printf data | t put main "$$base" k)" = "$$tip"; \
	  fi; \
	  test "$$(t recover)" = "{\"main\":\"$$tip\"}"; \
	  dir="$$d/full-$$event"; test "$$(t init)" = "$$base"; \
	  diagnostic=/dev/full trace_put -e "inject=$$call:error=EIO:when=$$nth" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/ack"; test "$$(grep -c 'EIO .*INJECTED' "$$d/trace")" = 1; \
	  grep -Eq '^write\(2</dev/full.*ENOSPC' "$$d/trace"; \
	  if test "$$event" = fsync-6; then cmp "$$d/$$event/journal" "$$dir/journal"; \
	  else cmp "$$d/prior" "$$dir/journal"; fi; echo "$$event checked"; \
	done

# Find the last sync and repository close in a successful execution
# of each writer. Compare each failed run to the same starting files.
.PHONY: test-visible
test-visible:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; export LC_ALL=C; \
	t() { $(TIG) -d "$$dir" "$$@"; }; \
	dir="$$d/seed"; root=$$(t init); old=$$(printf start | t put main "$$root" k); \
	t branch worker "$$old" >/dev/null; incoming=$$(printf side | t put worker "$$old" b); \
	tip=$$(printf ours | t put main "$$old" a); \
	reset_case() { \
	  dir="$$d/$$op-$$1"; if test "$$op" != init; then cp -R "$$d/seed" "$$dir"; fi; \
	}; \
	traced() { \
	  strace -qq -yy -s 256 -e trace=fsync,close,write,renameat,renameat2 -o "$$d/trace" "$$@" \
	    $(TIG) -d "$$dir" "$${args[@]}" <"$$d/input"; \
	}; \
	absent() { \
	  t cat "$$actual" "$$1" >"$$d/read" 2>"$$d/error" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/read"; printf 'unknown key\n' | cmp - "$$d/error"; \
	}; \
	for op in init branch put rm snapshot merge; do \
	  args=("$$op" main "$$tip"); printf 'data\0bytes\n' >"$$d/input"; ref=main; \
	  case $$op in \
	    init) args=(init);; \
	    branch) ref=other; args=(branch "$$ref" "$$old");; \
	    put|rm) args+=(k);; \
	    snapshot) printf '{"add":"value","k":null}' >"$$d/input";; \
	    merge) args+=("$$incoming");; \
	  esac; \
	  reset_case control; control="$$dir"; traced >"$$d/receipt"; \
	  test "$$(wc -c <"$$d/receipt")" = 65; test "$$(cat "$$d/receipt")" = "$$(t head "$$ref")"; \
	  t recover >"$$d/refs"; \
	  sync=$$(awk '/^fsync\(/ {n++} END {print n}' "$$d/trace"); \
	  close=$$(awk -v path="<$$dir>" '/^close\(/ {n++; if (index($$0,path)) last=n} END {print last}' "$$d/trace"); \
	  test "$$sync" -ge 2; test "$$close" -gt 0; \
	  for fault in sync diagnostic receipt close kill; do \
	    reset_case "$$fault"; \
	    case $$fault in \
	      kill) \
	        traced -e "inject=fsync:signal=SIGKILL:when=$$sync" >"$$d/out" 2>"$$d/error" && exit 1 || test $$? = 137; \
	        test ! -s "$$d/out"; grep -q 'killed by SIGKILL' "$$d/trace";; \
	      sync|diagnostic) \
	        err="$$d/error"; if test "$$fault" = diagnostic; then err=/dev/full; fi; \
	        traced -e "inject=fsync:error=EIO:when=$$sync" >"$$d/out" 2>"$$err" && exit 1 || test $$? = 1; \
	        test ! -s "$$d/out"; grep -F "<$$dir>" "$$d/trace" | grep -q '^fsync(.*EIO .*INJECTED'; \
	        if test "$$fault" = diagnostic; then grep -q '^write(2</dev/full[<>].*ENOSPC' "$$d/trace"; \
	        else printf 'uncertain commit, inspect history\n' | cmp - "$$err"; fi;; \
	      receipt) \
	        traced >/dev/full 2>"$$d/error" && exit 1 || test $$? = 1; \
	        test ! -s "$$d/error"; grep -q '^write(1</dev/full[<>].*ENOSPC' "$$d/trace";; \
	      close) \
	        traced -e "inject=close:error=EIO:when=$$close" >"$$d/out" 2>"$$d/error"; \
	        grep -F "<$$dir>" "$$d/trace" | grep -q '^close(.*EIO .*INJECTED'; \
	        test ! -s "$$d/error"; cmp "$$d/out" "$$d/receipt";; \
	    esac; \
	    cmp "$$control/journal" "$$dir/journal"; t recover | cmp - "$$d/refs"; \
	    actual=$$(t head "$$ref"); test "$$actual" = "$$(cat "$$d/receipt")"; \
	    case $$op in \
	      init) test "$$actual" = "$$root"; absent k;; \
	      branch) test "$$actual" = "$$old"; t cat "$$actual" k | cmp - <(printf start); absent a;; \
	      put) t cat "$$actual" k | cmp - "$$d/input";; \
	      rm) absent k;; \
	      snapshot) absent k; t cat "$$actual" add | cmp - <(printf value);; \
	      merge) t cat "$$actual" k | cmp - <(printf start); t cat "$$actual" b | cmp - <(printf side);; \
	    esac; \
	    if test "$$op" != init && test "$$op" != branch; then t cat "$$actual" a | cmp - <(printf ours); fi; \
	    echo "$$op $$fault checked"; \
	  done; \
	done

.PHONY: test-prefetch
test-prefetch:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; dir="$$d/repo"; \
	t() { $(TIG) -d "$$dir" "$$@"; }; \
	base=$$(t init); both=$$(printf '%s' '{"k157":"Y","a/b":"X"}' | t snapshot main "$$base"); \
	tip=$$(printf Z | t put main "$$both" k7); cp "$$dir/journal" "$$d/prior"; \
	for key in a/b k157; do test "$$(printf %s "$$key" | sha256sum | cut -c1-2)" = c1; done; \
	test "$$(printf k7 | sha256sum | cut -c1-2)" = fb; \
	shared=$$(tail -c 64 "$$dir/$$both"); last=$$(tail -c 64 "$$dir/$$tip"); \
	test "$$shared" != "$$last"; \
	missing() { local patch=$$1; shift; \
	  printf %s "$$patch" | strace -qq -yy -s 256 -e trace=openat,renameat,renameat2,unlinkat,fsync -o "$$d/trace" \
	    $(TIG) -d "$$dir" snapshot main "$$tip" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'missing object\n' | cmp - "$$d/err"; cmp "$$dir/journal" "$$d/prior"; \
	  awk -F'"' -v dir="<$$dir>" '/^openat\(/ && index($$1,dir) {print $$2} \
	    /^(renameat2?|unlinkat|fsync)\(/ {print "unexpected write"}' "$$d/trace" >"$$d/files"; \
	  printf '%s\n' journal "$$base" "$$both" "$$tip" "$$tip" "$$@" | cmp - "$$d/files"; }; \
	all='{"k7":null,"k157":null,"a/b":null}'; \
	mv "$$dir/$$shared" "$$d/first"; missing "$$all" "$$shared"; mv "$$d/first" "$$dir/$$shared"; \
	mv "$$dir/$$last" "$$d/second"; missing "$$all" "$$shared" "$$last"; \
	missing '{"k157":null,"a/b":null}' "$$shared" "$$last"; mv "$$d/second" "$$dir/$$last"; \
	cleared=$$(printf %s "$$all" | t snapshot main "$$tip"); test "$$(t ls "$$cleared")" = '{}'; t recover

.PHONY: test-replay
test-replay:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; dir="$$d/repo"; \
	t() { $(TIG) -d "$$dir" "$$@"; }; \
	traced() { strace -qq -yy -s 256 -e trace=openat,renameat,renameat2 -o "$$d/trace" \
	  $(TIG) -d "$$dir" "$$@" >"$$d/out" 2>"$$d/err"; }; \
	files() { awk -F'"' -v dir="<$$dir>" '/^openat\(/ && index($$1,dir) {print $$2} \
	  /^renameat/ {print "unexpected rename"}' "$$d/trace"; }; \
	base=$$(t init); t branch fork "$$base" >/dev/null; \
	tip=$$(printf content | t put main "$$base" k); t branch copy "$$tip" >/dev/null; \
	t branch revisit "$$base" >/dev/null; t branch latest "$$tip" >/dev/null; \
	cp "$$dir/journal" "$$d/prior"; traced head main; printf '%s\n' "$$tip" | cmp - "$$d/out"; \
	printf '%s\n' journal "$$base" "$$tip" | cmp - <(files); \
	blob=$$(printf 'blob\0content' | sha256sum | cut -d' ' -f1); \
	bucket=$$(printf 'bucket\0\001\0\0\0\0\0\0\0k@\0\0\0\0\0\0\0%s' "$$blob" | sha256sum | cut -d' ' -f1); \
	traced cat "$$tip" k; printf content | cmp - "$$d/out"; \
	printf '%s\n' journal "$$base" "$$tip" "$$tip" "$$bucket" "$$blob" | cmp - <(files); \
	traced cat "$$base" k && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	printf 'unknown key\n' | cmp - "$$d/err"; printf '%s\n' journal "$$base" "$$tip" "$$base" | cmp - <(files); \
	{ printf 'snapshot\0@\0\0\0\0\0\0\0%s' "$$base"; printf '\0%.0s' {1..8}; } >"$$d/private"; \
	orphan=$$(sha256sum "$$d/private" | cut -d' ' -f1); test ! -e "$$dir/$$orphan"; mv "$$d/private" "$$dir/$$orphan"; \
	traced cat "$$orphan" k && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	printf 'unpublished snapshot\n' | cmp - "$$d/err"; printf '%s\n' journal "$$base" "$$tip" | cmp - <(files); \
	traced ls "$$orphan" && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	printf 'unpublished snapshot\n' | cmp - "$$d/err"; printf '%s\n' journal "$$base" "$$tip" | cmp - <(files); \
	traced branch unused "$$orphan" && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	printf 'invalid publication\n' | cmp - "$$d/err"; printf '%s\n' journal "$$base" "$$tip" "$$orphan" | cmp - <(files); \
	traced branch main "$$orphan" && exit 1 || test $$? = 3; test ! -s "$$d/out"; \
	printf 'conflict\n' | cmp - "$$d/err"; printf '%s\n' journal "$$base" "$$tip" "$$orphan" | cmp - <(files); \
	mv "$$dir/$$orphan" "$$d/private"; traced branch main "$$orphan" && exit 1 || test $$? = 1; \
	printf 'missing object\n' | cmp - "$$d/err"; test ! -s "$$d/out"; cmp "$$dir/journal" "$$d/prior"; \
	traced ls "$$tip"; printf '{"k":"%s"}\n' "$$blob" | cmp - "$$d/out"; \
	printf '%s\n' journal "$$base" "$$tip" "$$tip" "$$bucket" "$$blob" | cmp - <(files); \
	mv "$$dir/$$blob" "$$d/away"; traced ls "$$tip" && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	printf 'missing object\n' | cmp - "$$d/err"; mv "$$d/away" "$$dir/$$blob"; \
	cmp "$$dir/journal" "$$d/prior"; mv "$$dir/$$base" "$$d/old"; traced head main && exit 1 || test $$? = 1; \
	printf '%s\n' journal "$$base" | cmp - <(files); test ! -s "$$d/out"; \
	printf 'missing object\n' | cmp - "$$d/err"; mv "$$d/old" "$$dir/$$base"; \
	mv "$$dir/$$tip" "$$d/later"; traced recover && exit 1 || test $$? = 1; \
	printf '%s\n' journal "$$base" "$$tip" | cmp - <(files); test ! -s "$$d/out"; \
	printf 'missing object\n' | cmp - "$$d/err"; cmp "$$dir/journal" "$$d/prior"; \
	mv "$$d/later" "$$dir/$$tip"; \
	printf 'bad' >"$$dir/journal"; traced head main && exit 1 || test $$? = 1; \
	printf 'journal\n' | cmp - <(files); test ! -s "$$d/out"; \
	printf 'unknown Tig format\n' | cmp - "$$d/err"; mv "$$d/prior" "$$dir/journal"; \
	test "$$(t head copy)" = "$$tip"; test "$$(t head fork)" = "$$base"; \
	test "$$(t head revisit)" = "$$base"; test "$$(t head latest)" = "$$tip"; \
	dir="$$d/shared"; base=$$(t init); \
	both=$$(printf '%s' '{"k2":"A","k7":"A"}' | t snapshot main "$$base"); \
	middle=$$(printf B | t put main "$$both" k2); last=$$(printf C | t put main "$$middle" k2); \
	t branch duplicate "$$last" >/dev/null; \
	blob_id() { printf 'blob\0%s' "$$1" | sha256sum | cut -d' ' -f1; }; \
	bucket_id() { printf 'bucket\0\002\0\0\0\0\0\0\0%s@\0\0\0\0\0\0\0%s' "$$1" "$$(blob_id "$$2")" | sha256sum | cut -d' ' -f1; }; \
	traced recover; test ! -s "$$d/err"; \
	printf '{"duplicate":"%s","main":"%s"}\n' "$$last" "$$last" >"$$d/expected"; \
	cmp "$$d/expected" "$$d/out"; \
	{ printf '%s\n' journal "$$base" "$$both" "$$middle" "$$last" "$$base" "$$both" "$$middle" "$$last"; \
	  printf '%s\n' "$$(bucket_id k2 A)" "$$(bucket_id k7 A)" "$$(bucket_id k2 B)" "$$(bucket_id k2 C)"; \
	  printf '%s\n' "$$(blob_id A)" "$$(blob_id B)" "$$(blob_id C)"; } | sort | cmp - <(files | sort); \
	cp "$$dir/journal" "$$d/prior"; \
	for missing in "$$(bucket_id k2 B)" "$$(blob_id B)"; do \
	  mv "$$dir/$$missing" "$$d/saved"; \
	  traced recover && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	  printf 'missing object\n' | cmp - "$$d/err"; cmp "$$dir/journal" "$$d/prior"; \
	  test "$$(files | grep -Fxc "$$missing")" = 1; test "$$(files | tail -1)" = "$$missing"; \
	  if test "$$missing" = "$$(bucket_id k2 B)"; then \
	    if files | grep -Fx "$$(blob_id B)"; then exit 1; fi; \
	    traced ls "$$middle" && exit 1 || test $$? = 1; \
	    printf 'missing object\n' | cmp - "$$d/err"; test ! -s "$$d/out"; \
	  fi; \
	  t ls "$$last" >/dev/null; test "$$(t cat "$$last" k2)" = C; \
	  mv "$$d/saved" "$$dir/$$missing"; \
	done; t recover | cmp - "$$d/expected"; cmp "$$dir/journal" "$$d/prior"

.PHONY: test-parent
test-parent:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	traced() { dir="$$d/$$1"; shift; \
	  strace -qq -yy -s 256 -e trace=mkdirat,openat,flock,fsync,close -o "$$d/trace" "$$@" \
	    $(TIG) -d "$$dir" init >"$$d/out" 2>"$$d/err"; }; \
	order() { awk -v dir="<$$dir>" -v parent="<$$d>" '/^mkdirat\(/ {printf "M"} \
	  /^flock\(/ && index($$0,dir) && /LOCK_EX/ {printf "L"} \
	  /^openat\(/ && index($$0,dir) && /"\.\."/ {printf "P"} \
	  /^fsync\(/ && index($$0,parent) {printf "S"} \
	  /^close\(/ && index($$0,parent) {printf "C"} \
	  /^close\(/ && index($$0,dir) {printf "D"} \
	  /^openat\(/ && /"pending"/ {printf "W"}' "$$d/trace"; }; \
	traced control; test -s "$$d/out"; test "$$(order)" = MLPSCWWD; mv "$$d/trace" "$$d/control.log"; \
	for call in openat fsync close; do \
	  nth=$$(awk -v call="$$call" -v parent="<$$d>" 'index($$0,call "(")==1 {n++; \
	    if (call=="openat" ? /"\.\."/ : index($$0,parent)) {print n; exit}}' "$$d/control.log"); \
	  test -n "$$nth"; traced "$$call" -e "inject=$$call:error=EIO:when=$$nth" && exit 1 || test $$? = 1; \
	  if test "$$call" = openat; then test "$$(order)" = MLPD; else test "$$(order)" = MLPSCD; fi; \
	  grep -q 'EIO .*INJECTED' "$$d/trace"; test ! -s "$$d/out"; \
	  printf 'parent directory sync failed\n' | cmp - "$$d/err"; test -z "$$(ls -A "$$dir")"; \
	done

.PHONY: test-directory test-lock
test-directory:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	refuse() { $(TIG) -d "$$1" "$$2" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf '%s\n' "$$3" | cmp - "$$d/err"; \
	  $(TIG) -d "$$1" "$$2" >"$$d/out" 2>/dev/full && exit 1 || test $$? = 1; test ! -s "$$d/out"; }; \
	refuse "$$d/missing/subdir" init 'cannot create new repository'; test ! -e "$$d/missing"; \
	refuse "$$(printf '%04096d' 0)" init 'invalid repository path'; \
	printf old >"$$d/file"; refuse "$$d/file" recover 'expected a Tig 1 directory'; printf old | cmp - "$$d/file"; \
	dir="$$d/a λ"; base=$$(umask 000; $(TIG) -d "$$dir" init); test "$$(stat -c %a "$$dir")" = 700; \
	refuse "$$dir" init 'cannot create new repository'; \
	ln -s "a λ" "$$d/alias"; test "$$($(TIG) -d "$$d/alias" head main)" = "$$base"

test-lock:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; dir="$$d/repo"; \
	base=$$($(TIG) -d "$$dir" init); cp "$$dir/journal" "$$d/prior"; \
	cmd=(head main); traced() { strace -qq -yy -s 256 -e trace=openat,flock,close,write,renameat,renameat2,unlinkat,fsync -o "$$d/trace" "$$@" \
	  $(TIG) -d "$$dir" "$${cmd[@]}" >"$$d/out" 2>"$$d/err"; }; \
	order() { awk -v dir="<$$dir>" '/^flock\(/ && index($$0,dir) && /LOCK_EX/ {printf "L"} \
	  /^openat\(/ && index($$0,dir) && /"journal"/ {printf "J"} \
	  /^close\(/ && index($$0,dir) {printf "C"} \
	  /^write\([12]</ {printf "W"}' "$$d/trace"; }; \
	traced; test "$$(order)" = LJCW; printf '%s\n' "$$base" | cmp - "$$d/out"; \
	patch_input='{'; preflight_reject() { local code=$$1 reason=$$2; shift 2; cmd=("$$@"); \
	  printf '%s' "$$patch_input" | traced && exit 1 || test $$? = "$$code"; \
	  test "$$(order)" = LJCW; test ! -s "$$d/out"; printf '%s\n' "$$reason" | cmp - "$$d/err"; \
	  test "$$(awk -v dir="<$$dir>" '/^openat\(/ && index($$0,dir ",") {++n} END{print n}' "$$d/trace")" = 2; \
	  if grep -Eq '^(renameat2?|unlinkat|fsync)\(' "$$d/trace"; then exit 1; fi; \
	  cmp "$$d/prior" "$$dir/journal"; }; \
	stale=$$(printf '%064d' 0); test "$$base" != "$$stale"; \
	for id in "$$stale" BAD; do \
	  args=(3 conflict); if test "$$id" = BAD; then args=(1 'invalid expected ID'); fi; \
	  preflight_reject "$${args[@]}" snapshot main "$$id"; \
	  preflight_reject "$${args[@]}" put main "$$id" ../bad; \
	  preflight_reject "$${args[@]}" rm main "$$id" missing; \
	  preflight_reject "$${args[@]}" merge main "$$id" bad --require bad; \
	done; preflight_reject 3 conflict rm absent "$$base" missing; \
	preflight_reject 1 'invalid JSON patch' snapshot main "$$base"; \
	patch_input='{"x":"data","\u0078":null}'; preflight_reject 1 'duplicate patch key' snapshot main "$$base"; \
	printf '%s' "$$patch_input" | traced -e inject=write:error=ENOSPC:when=1 && exit 1 || test $$? = 1; \
	test "$$(order)" = LJCW; grep -q 'ENOSPC .*INJECTED' "$$d/trace"; test ! -s "$$d/err"; \
	first=$$(printf 'blob\0first' | sha256sum | cut -d' ' -f1); \
	second=$$(printf 'blob\0second' | sha256sum | cut -d' ' -f1); \
	third=$$(printf 'blob\0third' | sha256sum | cut -d' ' -f1); \
	printf damaged >"$$dir/$$second"; \
	printf '%s' '{"c":"third","a":"first","b":"second"}' | traced && exit 1 || test $$? = 1; \
	printf 'object digest mismatch\n' | cmp - "$$d/err"; test ! -s "$$d/out"; \
	test "$$(order)" = LJCW; grep -Fq "\"$$first\"" "$$d/trace"; grep -Fq "\"$$second\"" "$$d/trace"; \
	if grep -Fq "\"$$third\"" "$$d/trace" || grep -Eq '^(renameat2?|unlinkat|fsync)\(' "$$d/trace"; then exit 1; fi; \
	test ! -e "$$dir/$$first"; printf damaged | cmp - "$$dir/$$second"; cmp "$$d/prior" "$$dir/journal"; \
	cmd=(branch main "$$base"); traced && exit 1 || test $$? = 3; \
	test "$$(order)" = LJCW; test ! -s "$$d/out"; printf 'conflict\n' | cmp - "$$d/err"; \
	traced -e inject=write:error=ENOSPC:when=1 && exit 1 || test $$? = 3; \
	test "$$(order)" = LJCW; grep -q 'ENOSPC .*INJECTED' "$$d/trace"; test ! -s "$$d/err"; test ! -s "$$d/out"; \
	cmp "$$d/prior" "$$dir/journal"; cmd=(head main); \
	traced -e inject=flock:error=EIO:when=1 && exit 1 || test $$? = 1; \
	test "$$(order)" = LCW; test ! -s "$$d/out"; grep -q 'EIO .*INJECTED' "$$d/trace"; \
	printf 'cannot acquire repository lock\n' | cmp - "$$d/err"; cmp "$$d/prior" "$$dir/journal"; \
	rm "$$dir/journal"; traced && exit 1 || test $$? = 1; test "$$(order)" = LJCW; \
	test ! -s "$$d/out"; printf 'missing journal\n' | cmp - "$$d/err"

.PHONY: test-reserve test-probe-errors
test-reserve:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); cp "$$d/repo/journal" "$$d/prior"; \
	id=$$(printf 'blob\0data' | sha256sum | cut -d' ' -f1); file="$$d/repo/$$id"; \
	reject() { printf data | t put main "$$base" k >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf '%s\n' "$$1" | cmp - "$$d/err"; cmp "$$d/prior" "$$d/repo/journal"; }; \
	ln -s ../absent "$$file"; reject 'missing object'; test -L "$$file"; unlink "$$file"; \
	mkdir "$$file"; reject 'missing object'; rmdir "$$file"; \
	printf 'blob\0bad' >"$$file"; reject 'object digest mismatch'; printf 'blob\0bad' | cmp - "$$file"; \
	printf 'blob\0data' >"$$file"; ln "$$file" "$$d/original"; \
	tip=$$(printf data | t put main "$$base" k); test "$$file" -ef "$$d/original"; \
	test "$$(t cat "$$tip" k)" = data

# ENOENT on a read or close must never authorize replacing an existing file.
test-probe-errors:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	id=$$(printf 'blob\0data' | sha256sum | cut -d' ' -f1); \
	traced() { \
	  dir="$$d/$$1"; shift; base=$$($(TIG) -d "$$dir" init); cp "$$dir/journal" "$$d/prior"; \
	  printf 'blob\0data' >"$$dir/$$id"; \
	  printf data | strace -qq -yy -e trace=read,close -o "$$d/trace" "$$@" \
	    $(TIG) -d "$$dir" put main "$$base" k >"$$d/ack" 2>"$$d/err"; \
	}; \
	traced control; test -s "$$d/ack"; mv "$$d/trace" "$$d/control.log"; \
	for call in read close; do \
	  nth=$$(awk -v call="$$call" -v id="$$id" 'index($$0,call "(")==1 {n++; if (index($$0,"/" id ">")) {print n; exit}}' "$$d/control.log"); \
	  test -n "$$nth"; traced "$$call" -e "inject=$$call:error=ENOENT:when=$$nth" && exit 1 || test $$? = 1; \
	  grep -F "<$$dir/$$id>" "$$d/trace" | grep -q 'ENOENT .*INJECTED'; \
	  test ! -s "$$d/ack"; printf 'missing object\n' | cmp - "$$d/err"; cmp "$$d/prior" "$$dir/journal"; \
	done

.PHONY: test-cleanup
test-cleanup:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); cp "$$d/repo/journal" "$$d/prior"; \
	mkdir "$$d/repo/pending"; \
	printf data | t put main "$$base" k >"$$d/ack" 2>"$$d/error" && exit 1 || test $$? = 1; \
	printf 'staging cleanup failed\n' | cmp - "$$d/error"; test ! -s "$$d/ack"; \
	cmp "$$d/prior" "$$d/repo/journal"; rmdir "$$d/repo/pending"; \
	ln -s ../absent "$$d/repo/pending"; tip=$$(printf data | t put main "$$base" k); \
	test ! -e "$$d/absent"; test ! -L "$$d/repo/pending"; test "$$(t cat "$$tip" k)" = data

# Let write return a terminal error instead of killing the writer with SIGXFSZ.
.PHONY: test-short-stage
test-short-stage:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); cp "$$d/repo/journal" "$$d/prior"; \
	error=$$( (trap '' XFSZ; printf data | prlimit --fsize=3:3 -- $(TIG) \
	  -d "$$d/repo" put main "$$base" k 2>&1 >"$$d/ack") ) && exit 1 || test $$? = 1; \
	test "$$error" = 'short write'; test ! -s "$$d/ack"; \
	test "$$(stat -c %s "$$d/repo/pending")" = 3; cmp "$$d/prior" "$$d/repo/journal"; \
	test "$$(t head main)" = "$$base"; tip=$$(printf data | t put main "$$base" k); \
	test "$$(t cat "$$tip" k)" = data; test ! -e "$$d/repo/pending"

.PHONY: test-journal-open
test-journal-open:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	reject() { \
	  t recover >"$$d/out" 2>"$$d/error" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'missing journal\n' | cmp - "$$d/error"; \
	}; \
	base=$$(t init); mv "$$d/repo/journal" "$$d/good"; reject; \
	ln -s ../good "$$d/repo/journal"; reject; unlink "$$d/repo/journal"; \
	mkdir "$$d/repo/journal"; reject; rmdir "$$d/repo/journal"; \
	mv "$$d/good" "$$d/repo/journal"; test "$$(t head main)" = "$$base"

.PHONY: test-input
test-input:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); \
	for op in put snapshot; do \
	  args=("$$op" main "$$base"); if test "$$op" = put; then args+=(k); fi; \
	  t "$${args[@]}" <"$$d" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'input error\n' | cmp - "$$d/err"; \
	  $(TIG) -d "$$d/absent" "$${args[@]}" <"$$d" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'input error\n' | cmp - "$$d/err"; test ! -e "$$d/absent"; \
	done; \
	test "$$(t head main)" = "$$base"; \
	$(TIG) sha256 <"$$d" >"$$d/out" && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	( trap '' XFSZ; prlimit --fsize=10:10 -- $(TIG) sha256 </dev/null >"$$d/short" ) \
	  && exit 1 || test $$? = 1; printf e3b0c44298 | cmp - "$$d/short"; \
	{ seq 1 2500; printf '\0\xff'; } >"$$d/payload"; \
	tip=$$(t put main "$$base" k <"$$d/payload"); t cat "$$tip" k <"$$d" | cmp - "$$d/payload"; \
	test "$$(t head main <"$$d")" = "$$tip"; \
	deleted=$$(t rm main "$$tip" k <"$$d"); test "$$(t ls "$$deleted" <"$$d")" = '{}'; \
	$(TIG) --help > /dev/full && exit 1 || test $$? = 1; \
	test "$$($(TIG) sha256 <"$$d/payload")" = "$$(sha256sum "$$d/payload" | cut -d' ' -f1)"

.PHONY: test-arguments
test-arguments:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	for word in $$'\xff' $$'start\xc0\xaf' $$'\xf0\x9f'; do \
	  $(TIG) -d "$$d/repo" init "$$word" > "$$d/out" 2> "$$d/err" && exit 1 || test $$? = 2; \
	  test ! -s "$$d/out"; test ! -s "$$d/err"; test ! -e "$$d/repo"; \
	done; \
	bad() { \
	  $(TIG) -d "$$d/missing" "$$@" <"$$d" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 2; \
	  test ! -s "$$d/out"; printf 'usage\n' | cmp - "$$d/err"; test ! -e "$$d/missing"; \
	}; \
	bad; bad unknown; bad init extra; bad put main id; bad snapshot main; \
	bad merge main base tip --require; bad merge main base tip --other id; \
	bad merge main base tip --require id extra; bad recover main; bad ls; bad -h; bad sha256; \
	$(TIG) --help >"$$d/help"; $(TIG) -h | cmp - "$$d/help"; $(TIG) | cmp - "$$d/help"; \
	( cd "$$d"; \
	  root=$$($(TIG_RUNNER) $(abspath $(TIG_KERNEL)) init); \
	  test "$$($(TIG_RUNNER) $(abspath $(TIG_KERNEL)) -d tig.db head main)" = "$$root"; \
	  test "$$($(TIG_RUNNER) $(abspath $(TIG_KERNEL)) head main)" = "$$root"; \
	); \
	base=$$($(TIG) --database "$$d/λ" init); \
	tip=$$(printf ok | $(TIG) -d "$$d/λ" put main "$$base" "a 🌱"); \
	test "$$($(TIG) -d "$$d/λ" cat "$$tip" "a 🌱")" = ok

.PHONY: test-races
test-races: test-retry
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); winner=; \
	for i in {1..12}; do \
	  t branch "w$$i" "$$base" >/dev/null; \
	  printf 'writer-%s' "$$i" > "$$d/input$$i"; \
	done; \
	for i in {1..12}; do \
	  t put main "$$base" k < "$$d/input$$i" > "$$d/out$$i" & pid[i]=$$!; \
	done; \
	for i in {1..12}; do \
	  if wait "$${pid[i]}"; then test -z "$$winner"; winner=$$i; \
	  else test $$? = 3; test ! -s "$$d/out$$i"; fi; \
	done; \
	test -n "$$winner"; tip=$$(cat "$$d/out$$winner"); \
	test "$$(t head main)" = "$$tip"; t cat "$$tip" k | cmp - "$$d/input$$winner"; \
	test "$$(t log main)" = "[\"$$base\",\"$$tip\"]"; \
	for i in {1..12}; do \
	  t put "w$$i" "$$base" k < "$$d/input$$i" > "$$d/out$$i" & pid[i]=$$!; \
	done; \
	for i in {1..12}; do wait "$${pid[i]}"; done; \
	t recover > "$$d/refs"; test "$$(t head main)" = "$$tip"; \
	{ printf '{"main":"%s"' "$$tip"; \
	  for i in 1 10 11 12 {2..9}; do printf ',"w%s":"%s"' "$$i" "$$(cat "$$d/out$$i")"; done; \
	  printf '}\n'; } | cmp - "$$d/refs"; \
	for i in {1..12}; do \
	  id=$$(cat "$$d/out$$i"); test "$$(t head "w$$i")" = "$$id"; \
	  t cat "$$id" k | cmp - "$$d/input$$i"; \
	done; echo 'Same parent: 1 commit, 11 conflicts. Independent refs: 12 commits.'; \
	winner=; for i in {1..12}; do \
	  t branch shared "$$(cat "$$d/out$$i")" >"$$d/create$$i" 2>"$$d/error$$i" & pid[i]=$$!; \
	done; \
	for i in {1..12}; do \
	  if wait "$${pid[i]}"; then test -z "$$winner"; winner=$$i; test ! -s "$$d/error$$i"; \
	    cmp "$$d/create$$i" "$$d/out$$i"; \
	  else test $$? = 3; test ! -s "$$d/create$$i"; printf 'conflict\n' | cmp - "$$d/error$$i"; fi; \
	done; \
	test -n "$$winner"; id=$$(cat "$$d/out$$winner"); test "$$(t head shared)" = "$$id"; \
	test "$$(t log shared)" = "[\"$$id\"]"; t recover >/dev/null; echo 'One branch created and 11 conflicts'

# All new objects fit under 256 bytes. The next journal cannot fit.
.PHONY: test-stale
test-stale:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; dir="$$d/repo"; \
	t() { $(TIG) -d "$$dir" "$$@"; }; \
	root=$$(t init); old=$$(printf original | t put main "$$root" k); \
	t branch side "$$old" >/dev/null; \
	printf changed | t put main "$$old" k >/dev/full && exit 1 || test $$? = 1; \
	child=$$(t head main); t cat "$$child" k | cmp - <(printf changed); \
	left=$$(printf original | t put main "$$child" k); test "$$left" != "$$old"; \
	printf '%s' "$$child" | cmp - <(dd if="$$dir/$$left" bs=1 skip=17 count=64 status=none); \
	printf '\0%.0s' {1..8} | cmp - <(dd if="$$dir/$$left" bs=1 skip=81 count=8 status=none); \
	right=$$(printf '{}' | t snapshot side "$$old"); \
	t merge main "$$left" "$$right" >/dev/full && exit 1 || test $$? = 1; \
	t recover >"$$d/refs"; tip=$$(t head main); test "$$tip" != "$$old"; test "$$tip" != "$$left"; \
	printf '%s' "$$left" | cmp - <(dd if="$$dir/$$tip" bs=1 skip=17 count=64 status=none); \
	printf '%s' "$$right" | cmp - <(dd if="$$dir/$$tip" bs=1 skip=89 count=64 status=none); \
	t ls "$$old" >"$$d/manifest"; t ls "$$left" | cmp - "$$d/manifest"; t ls "$$tip" | cmp - "$$d/manifest"; \
	cp "$$dir/journal" "$$d/before"; \
	retry() { \
	  printf 'invalid JSON' | t "$$@" >"$$d/out" 2>"$$d/error" && exit 1 || test $$? = 3; \
	  test ! -s "$$d/out"; printf 'conflict\n' | cmp - "$$d/error"; cmp "$$dir/journal" "$$d/before"; \
	}; \
	for id in "$$old" "$$child" "$$left"; do \
	  retry put main "$$id" k; retry rm main "$$id" k; retry snapshot main "$$id"; retry merge main "$$id" "$$right"; \
	done; \
	t recover | cmp - "$$d/refs"; echo 'stale retries after content restoration and merge checked'

.PHONY: test-retry
test-retry: test-patch test-stale
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; ulimit -c 0; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); cp "$$d/repo/journal" "$$d/old"; \
	if printf x | prlimit --fsize=256:256 -- $(TIG) -d "$$d/repo" put main "$$base" k > "$$d/ack"; then exit 1; fi; \
	test ! -s "$$d/ack"; cmp "$$d/old" "$$d/repo/journal"; \
	test "$$(stat -c %s "$$d/repo/pending")" = 256; \
	test "$$(t recover)" = "{\"main\":\"$$base\"}"; \
	root=$$(grep -al '^snapshot' "$$d/repo"/[0-9a-f]* | grep -v "/$$base$$"); \
	test -f "$$root"; id=$$(basename "$$root"); \
	t cat "$$id" k && exit 1 || test $$? = 1; \
	t branch leak "$$id" && exit 1 || test $$? = 1; \
	mv "$$d/repo/$$id" "$$d/root"; printf bad > "$$d/repo/$$id"; \
	printf x | t put main "$$base" k && exit 1 || test $$? = 1; \
	cmp "$$d/old" "$$d/repo/journal"; mv "$$d/root" "$$d/repo/$$id"; \
	test "$$(printf x | t put main "$$base" k)" = "$$id"; test ! -e "$$d/repo/pending"; \
	head -c -80 "$$d/repo/journal" >"$$d/accepted"; \
	printf y | t put main "$$id" k > /dev/full && exit 1 || test $$? = 1; \
	tip=$$(t head main); test "$$(t cat "$$tip" k)" = y; \
	cmp -n "$$(stat -c %s "$$d/accepted")" "$$d/accepted" "$$d/repo/journal"; \
	printf '%s' "$$id" | cmp - <(dd if="$$d/repo/$$tip" bs=1 skip=17 count=64 status=none); \
	cp "$$d/repo/journal" "$$d/superseded"; \
	( trap '' XFSZ; prlimit --fsize=17:17 -- $(TIG) -d "$$d/repo" head main > "$$d/short" ) \
	  && exit 1 || test $$? = 1; \
	printf '%.17s' "$$tip" | cmp - "$$d/short"; \
	test "$$(t log main)" = "[\"$$base\",\"$$id\",\"$$tip\"]"; \
	printf y | t put main "$$id" k > "$$d/ack" 2>"$$d/error" && exit 1 || test $$? = 3; \
	test ! -s "$$d/ack"; printf 'conflict\n' | cmp - "$$d/error"; \
	t rm main "$$id" k 2>/dev/full && exit 1 || test $$? = 3; \
	cmp "$$d/superseded" "$$d/repo/journal"; \
	t invalid 2>/dev/full && exit 1 || test $$? = 2; \
	$(TIG) --help >/dev/full && exit 1 || test $$? = 1; \
	$(TIG) sha256 </dev/null >/dev/full && exit 1 || test $$? = 1; \
	t recover

.PHONY: test-patch
test-patch: test-merge
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); t branch fork "$$base"; \
	a=$$(printf '%s' '{"x":"\ud83c\udf31","dir/y":"λ","z":"a\u0000b"}' | t snapshot main "$$base"); \
	b=$$(printf '%s' '{"z":"a\u0000b", "dir/y":"\u03bb", "x":"🌱"}' | t snapshot fork "$$base"); \
	test "$$a" = "$$b"; printf 'a\0b' > "$$d/expected"; t cat "$$a" z | cmp - "$$d/expected"; \
	test "$$(t cat "$$a" x)" = 🌱; \
	cp "$$d/repo/journal" "$$d/prior"; \
	reject_patch() { \
	  printf '%s' "$$1" | t snapshot main "$$a" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf '%s\n' "$$2" | cmp - "$$d/err"; cmp "$$d/prior" "$$d/repo/journal"; \
	}; \
	reject_patch '{"x":null,"y":"","\u0078":null}' 'duplicate patch key'; \
	reject_patch '{"\uD83C\uDF31":null,"🌱"' 'duplicate patch key'; \
	reject_patch '{"x":null "x":null}' 'invalid JSON patch'; \
	reject_patch '{"x":null} {"x":null}' 'invalid JSON patch'; \
	reject_patch '{"x":null,"\u0078' 'invalid JSON patch'; \
	for bad in '{"x":"z","\u0078":null}' '{"k":"\udfff"}' '{"k":"\ud800"}' '{"k":"\ud800\u0041"}' \
	           '{"k":"\u12z4"}' '{"k":"\u1"}' '{"k":"\v"}' '{"k":true}' '{"k":[]}' '{"k":"x",}' '{}!' '{"../bad":"v"}'; do \
	  printf '%s' "$$bad" | t snapshot main "$$a" && exit 1 || test $$? = 1; \
	done; \
	for bytes in '{"k":"\300\257"}' '{"k":"\355\240\200"}' '{"k":"\001"}' '{"k":"open'; do \
	  printf '%b' "$$bytes" | t snapshot main "$$a" && exit 1 || test $$? = 1; \
	done; \
	(( 0x$$(printf x | sha256sum | cut -c1-2) < 0x$$(printf missing | sha256sum | cut -c1-2) )); \
	cp "$$d/repo/journal" "$$d/before"; \
	printf '%s' '{"x":"transient","missing":null}' | t snapshot main "$$a" && exit 1 || test $$? = 1; \
	cmp "$$d/before" "$$d/repo/journal"; test "$$(t head main)" = "$$a"; \
	tip=$$(printf '%s' '{"x":null,"z":"c"}' | t snapshot main "$$a"); \
	test "$$(t cat "$$tip" dir/y)" = λ; t cat "$$tip" x && exit 1 || test $$? = 1; \
	empty=$$(printf ' \t{ "dir/y" : "",\n "z":null }\r\n' | t snapshot main "$$tip"); \
	t cat "$$empty" dir/y | cmp - /dev/null; t cat "$$empty" z && exit 1 || test $$? = 1; \
	mix=$$(printf '%s' '{"y":"a\u0000b","z":"","dir/y":null,"x":"a\u0000b"}' | t snapshot main "$$empty"); \
	binary=$$(printf 'blob\0a\0b' | sha256sum | cut -d' ' -f1); \
	blank=$$(printf 'blob\0' | sha256sum | cut -d' ' -f1); \
	printf '{"x":"%s","y":"%s","z":"%s"}\n' "$$binary" "$$binary" "$$blank" | cmp - <(t ls "$$mix"); \
	printf 'blob\0a\0b' | cmp - "$$d/repo/$$binary"; printf 'blob\0' | cmp - "$$d/repo/$$blank"; \
	t branch single "$$mix"; \
	put=$$(printf 'a\0b' | t put single "$$mix" z); \
	test "$$(printf '%s' '{"z":"a\u0000b"}' | t snapshot main "$$mix")" = "$$put"; \
	zero=$$(t put single "$$put" z </dev/null); \
	test "$$(printf '%s' '{"z":""}' | t snapshot main "$$put")" = "$$zero"; \
	gone=$$(t rm single "$$zero" z); \
	test "$$(printf '%s' '{"z":null}' | t snapshot main "$$zero")" = "$$gone"; \
	test "$$gone" != "$$zero"; \
	t recover

.PHONY: test-merge
test-merge: test-merge-paths
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); t branch worker "$$base"; t branch rival "$$base"; \
	left=$$(printf one | t put main "$$base" a); right=$$(printf two | t put worker "$$base" b); \
	other=$$(printf bad | t put rival "$$base" a); \
	rejected() { \
	  cp "$$d/repo/journal" "$$d/before"; \
	  for dest in "$$d/error" /dev/full; do \
	    t merge main "$$@" >"$$d/out" 2>"$$dest" && exit 1 || test $$? = 3; \
	    test ! -s "$$d/out"; cmp "$$d/before" "$$d/repo/journal"; \
	  done; \
	  printf 'conflict\n' | cmp - "$$d/error"; \
	}; \
	rejected "$$left" "$$other"; rejected "$$left" "$$(printf '%064d' 0)"; \
	t branch check "$$left"; approved=$$(t merge check "$$left" "$$right"); \
	cp "$$d/repo/journal" "$$d/prior"; \
	for invalid in '' abc; do \
	  t merge main "$$left" "$$right" --require "$$invalid" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'invalid required ID\n' | cmp - "$$d/err"; cmp "$$d/repo/journal" "$$d/prior"; \
	done; \
	t merge main "$$left" "$$right" --require "$$left" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 3; \
	test ! -s "$$d/out"; printf 'conflict\n' | cmp - "$$d/err"; cmp "$$d/repo/journal" "$$d/prior"; \
	test "$$(t head main)" = "$$left"; \
	test "$$(t merge main "$$left" "$$right" --require "$$approved")" = "$$approved"; \
	test "$$(t cat "$$approved" a)" = one; test "$$(t cat "$$approved" b)" = two; \
	cross=$$(t merge worker "$$right" "$$left"); \
	rejected "$$approved" "$$cross"; t recover

.PHONY: test-merge-paths
test-merge-paths: test-slots
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	root=$$(t init); \
	base=$$(printf '%s' '{"a/b":"old","d":"old","both":"old","same":"old"}' | t snapshot main "$$root"); \
	t branch side "$$base"; t branch erase "$$base"; \
	left=$$(printf '%s' '{"a/b":"left","local":"only","both":null,"same":"new"}' | t snapshot main "$$base"); \
	right=$$(printf '%s' '{"k157":"right","d":null,"both":null,"same":"new"}' | t snapshot side "$$base"); \
	removed=$$(t rm erase "$$base" a/b); cp "$$d/repo/journal" "$$d/before"; \
	refuse() { t merge "$$@" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 3; \
	  test ! -s "$$d/out"; printf 'conflict\n' | cmp - "$$d/err"; cmp "$$d/repo/journal" "$$d/before"; }; \
	refuse main "$$left" "$$removed"; refuse erase "$$removed" "$$left"; \
	tip=$$(t merge main "$$left" "$$right"); \
	test "$$(t cat "$$tip" local)" = only; test "$$(t cat "$$tip" same)" = new; \
	test "$$(t cat "$$tip" a/b)" = left; test "$$(t cat "$$tip" k157)" = right; \
	blob_id() { printf 'blob\0%s' "$$1" | sha256sum | cut -d' ' -f1; }; \
	printf '{"a/b":"%s","k157":"%s","local":"%s","same":"%s"}\n' \
	  "$$(blob_id left)" "$$(blob_id right)" "$$(blob_id only)" "$$(blob_id new)" | cmp - <(t ls "$$tip"); \
	for key in d both; do \
	  t cat "$$tip" "$$key" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'unknown key\n' | cmp - "$$d/err"; \
	done; t recover

.PHONY: test-slots
test-slots: test-tree
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); cp "$$d/repo/journal" "$$d/genesis"; \
	tip=$$(printf '%s' '{"k7":"B","k2":"A"}' | t snapshot main "$$base"); \
	pair() { printf '\002\0\0\0\0\0\0\0%s@\0\0\0\0\0\0\0%s' "$$1" "$$2"; }; \
	bucket() { \
	  blob=$$(printf 'blob\0%s' "$$2" | sha256sum | cut -d' ' -f1); \
	  { printf 'bucket\0'; pair "$$1" "$$blob"; } | sha256sum | cut -d' ' -f1; \
	}; \
	test "$$(printf k2 | sha256sum | cut -c1-2)" = 01; \
	test "$$(printf k7 | sha256sum | cut -c1-2)" = fb; \
	{ printf 'snapshot\0@\0\0\0\0\0\0\0%s' "$$base"; printf '\0%.0s' {1..8}; \
	  pair 01 "$$(bucket k2 A)"; pair fb "$$(bucket k7 B)"; } | cmp - "$$d/repo/$$tip"; \
	test "$$(t cat "$$tip" k2)" = A; test "$$(t cat "$$tip" k7)" = B; t recover; \
	: 'Publish an independently sealed root with one bucket under both slots.'; \
	id() { printf '@\0\0\0\0\0\0\0%s' "$$1"; }; \
	first=$$(bucket k2 A); \
	{ head -c -64 "$$d/repo/$$tip"; printf %s "$$first"; } >"$$d/root"; \
	bad=$$(sha256sum "$$d/root" | cut -d' ' -f1); mv "$$d/root" "$$d/repo/$$bad"; \
	row() { printf '\004\0\0\0\0\0\0\0main'; id "$$base"; id "$$bad"; }; \
	seal=$$({ printf 'event\0'; id "$$(tail -c 64 "$$d/genesis")"; row; } | sha256sum | cut -d' ' -f1); \
	{ head -c -80 "$$d/genesis"; row; id "$$seal"; printf '\0%.0s' {1..8}; id "$$seal"; } >"$$d/repo/journal"; \
	test "$$(t head main)" = "$$bad"; test "$$(t cat "$$bad" k2)" = A; \
	reject() { t "$$@" >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/out"; printf 'wrong bucket slot\n' | cmp - "$$d/err"; }; \
	reject cat "$$bad" k7; reject ls "$$bad"; reject recover; \
	cp "$$d/repo/journal" "$$d/before"; \
	printf C | reject put main "$$bad" k7; \
	printf '%s' '{"k2":"C","k7":null}' | reject snapshot main "$$bad"; \
	cp "$$d/repo/$$(bucket k7 B)" "$$d/repo/$$first"; \
	printf C | t put main "$$bad" k2 >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'object digest mismatch\n' | cmp - "$$d/err"; \
	rm "$$d/repo/$$first"; t rm main "$$bad" k2 >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'missing object\n' | cmp - "$$d/err"; \
	cmp "$$d/repo/journal" "$$d/before"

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
	t branch escape "$$base" >/dev/null; key=$$(printf '"\\\001\037\nλ'); \
	escaped=$$(printf abc | t put escape "$$base" "$$key"); t ls "$$escaped" >"$$d/list"; \
	value=$$(printf 'blob\0abc' | sha256sum | cut -d' ' -f1); \
	printf '{"%s":"%s"}\n' '\"\\\u0001\u001f\u000aλ' "$$value" | cmp - "$$d/list"; \
	test "$$(printf k157 | sha256sum | cut -c1-2)" = "$$(printf a/b | sha256sum | cut -c1-2)"; \
	both=$$(printf '%s' '{"k157":"other","a/b":"before"}' | t snapshot main "$$tip"); \
	test "$$(t cat "$$both" k157)" = other; test "$$(t cat "$$both" a/b)" = before; \
	other=$$(printf 'blob\0other' | sha256sum | cut -d' ' -f1); \
	back=$$(printf 'blob\0back' | sha256sum | cut -d' ' -f1); \
	mv "$$d/repo/$$other" "$$d/retained"; cp "$$d/repo/journal" "$$d/before"; \
	printf back | t put main "$$both" a/b >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'missing object\n' | cmp - "$$d/err"; \
	test ! -e "$$d/repo/$$back"; cmp "$$d/repo/journal" "$$d/before"; \
	mv "$$d/retained" "$$d/repo/$$other"; \
	two=$$(printf back | t put main "$$both" a/b); \
	test "$$(t cat "$$two" k157)" = other; test "$$(t cat "$$two" a/b)" = back; \
	one=$$(t rm main "$$two" k157); test "$$(t cat "$$one" a/b)" = back; \
	t cat "$$one" k157 >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'unknown key\n' | cmp - "$$d/err"; \
	t rm main "$$one" k157 && exit 1 || test $$? = 1; test "$$(t head main)" = "$$one"; \
	blob=$$({ printf 'blob\0'; cat "$$d/data"; } | sha256sum | cut -d' ' -f1); \
	mv "$$d/repo/$$blob" "$$d/valid"; ln -s ../valid "$$d/repo/$$blob"; \
	t cat "$$first" a/b >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'missing object\n' | cmp - "$$d/err"; \
	t recover >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; test ! -s "$$d/out"; \
	unlink "$$d/repo/$$blob"; mv "$$d/valid" "$$d/repo/$$blob"; \
	t cat "$$first" a/b | cmp - "$$d/data"; \
	printf 'blob\0\000\376\n' > "$$d/repo/$$blob"; \
	t cat "$$first" a/b >"$$d/out" 2>"$$d/err" && exit 1 || test $$? = 1; \
	test ! -s "$$d/out"; printf 'object digest mismatch\n' | cmp - "$$d/err"; \
	t recover 2>"$$d/err" && exit 1 || test $$? = 1; printf 'object digest mismatch\n' | cmp - "$$d/err"; \
	rm "$$d/repo/$$blob"; t recover && exit 1 || test $$? = 1; \
	t ls "$$first" && exit 1 || test $$? = 1; \
	printf z | t put fork "$$first" k157 && exit 1 || test $$? = 1; \
	test "$$(t head fork)" = "$$first"

# Correct addresses force the object decoder to handle bad frames.
.PHONY: test-diagnostics
test-diagnostics:
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; export LC_ALL=C; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	root=$$(t init); cp "$$d/repo/journal" "$$d/good"; \
	empty() { printf '\0%.0s' {1..8}; }; \
	id() { printf '@\0\0\0\0\0\0\0%s' "$$1"; }; \
	reject() { local message=$$1; shift; cp "$$d/repo/journal" "$$d/prior"; \
	  for dest in "$$d/error" /dev/full; do \
	    t "$$@" </dev/null >"$$d/out" 2>"$$dest" && exit 1 || test $$? = 1; \
	    test ! -s "$$d/out"; cmp "$$d/prior" "$$d/repo/journal"; \
	  done; printf '%s\n' "$$message" | cmp - "$$d/error"; }; \
	target() { local addr; addr=$$(sha256sum "$$d/body" | cut -d' ' -f1); \
	  cp "$$d/body" "$$d/repo/$$addr"; reject "$$1" branch trial "$$addr"; }; \
	printf 'blob\0x' >"$$d/body"; target 'expected snapshot'; \
	printf 'snapshot\0\007' >"$$d/body"; target 'truncated field'; \
	printf 'snapshot\0\001\0\0\0\0\0\0\0\377' >"$$d/body"; target 'invalid UTF-8'; \
	{ printf 'snapshot\0'; empty; id "$$root"; } >"$$d/body"; target 'invalid snapshot parent'; \
	pair() { printf '\002\0\0\0\0\0\0\0%s' "$$1"; id "$$root"; }; \
	{ printf 'snapshot\0'; empty; empty; pair 01; pair ZZ; } >"$$d/body"; target 'invalid bucket slot'; \
	{ printf 'snapshot\0'; empty; empty; pair 01; pair 01; } >"$$d/body"; target 'invalid or unordered entry'; \
	reject 'invalid key' rm main "$$root" ../x; reject 'unknown key' rm main "$$root" absent; \
	journal() { cat >"$$d/repo/journal"; reject "$$1" recover; }; \
	printf 'Tig 1\n' | journal 'missing journal footer'; \
	head -c -1 "$$d/good" | journal 'truncated field'; \
	{ head -c -80 "$$d/good"; printf '\001\0\0\0\0\0\0\0\377'; } | journal 'invalid UTF-8'; \
	{ head -c 14 "$$d/good"; printf 'bad '; tail -c +19 "$$d/good"; } | journal 'invalid event'; \
	{ cat "$$d/good"; printf x; } | journal 'trailing journal data'; \
	cp "$$d/good" "$$d/repo/journal"; test "$$(t recover)" = "{\"main\":\"$$root\"}"

.PHONY: test-store
test-store: test-codec test-diagnostics
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	t() { $(TIG) -d "$$d/repo" "$$@"; }; \
	base=$$(t init); test "$$base" = "$$(t head main)"; \
	empty() { printf '\0%.0s' {1..8}; }; \
	id() { printf '@\0\0\0\0\0\0\0%s' "$$1"; }; \
	{ printf 'snapshot\0'; empty; empty; } >"$$d/root"; \
	test "$$base" = "$$(sha256sum "$$d/root" | cut -d' ' -f1)"; cmp "$$d/root" "$$d/repo/$$base"; \
	genesis() { printf '\004\0\0\0\0\0\0\0main'; empty; id "$$base"; }; \
	seal=$$({ printf 'event\0'; empty; genesis; } | sha256sum | cut -d' ' -f1); \
	{ printf 'Tig 1\n'; genesis; id "$$seal"; empty; id "$$seal"; } | cmp - "$$d/repo/journal"; \
	cp "$$d/repo/journal" "$$d/initial"; \
	second=$$({ printf 'event\0'; id "$$seal"; genesis; } | sha256sum | cut -d' ' -f1); \
	{ printf 'Tig 1\n'; genesis; id "$$seal"; genesis; id "$$second"; empty; id "$$second"; } >"$$d/double"; \
	cp "$$d/double" "$$d/repo/journal"; \
	t recover >"$$d/list" 2>"$$d/error" && exit 1 || test $$? = 1; test ! -s "$$d/list"; \
	printf 'journal rejected\n' | cmp - "$$d/error"; cmp "$$d/double" "$$d/repo/journal"; \
	mv "$$d/initial" "$$d/repo/journal"; \
	test "$$base" = "$$(t branch worker "$$base")"; \
	test "$$base" = "$$(t head worker)"; \
	test "$$(t branch "$$base" "$$base")" = "$$base"; \
	tip=$$(printf content | t put "$$base" "$$base" file); \
	test "$$(t head "$$base")" = "$$tip"; test "$$(t head main)" = "$$base"; \
	test "$$(t log "$$base")" = "[\"$$base\",\"$$tip\"]"; \
	t log worker >"$$d/list"; printf '["%s"]\n' "$$base" | cmp - "$$d/list"; \
	for op in head log; do for name in missing "$$tip"; do \
	  t "$$op" "$$name" >"$$d/list" 2>"$$d/error" && exit 1 || test $$? = 1; \
	  test ! -s "$$d/list"; printf 'unknown ref\n' | cmp - "$$d/error"; \
	done; done; \
	t branch worker "$$base" && exit 1 || test $$? = 3; \
	if t init; then exit 1; fi; test "$$base" = "$$(t head main)"; \
	cp "$$d/repo/journal" "$$d/good"; printf 'W' | dd of="$$d/repo/journal" bs=1 seek=178 conv=notrunc status=none; \
	t recover 2>"$$d/error" && exit 1 || test $$? = 1; grep -q 'event seal mismatch' "$$d/error"; \
	cp "$$d/good" "$$d/repo/journal"; \
	truncate -s -1 "$$d/repo/journal"; t head main && exit 1 || test $$? = 1; \
	{ head -c -72 "$$d/good"; id "$$seal"; } > "$$d/repo/journal"; \
	t recover 2>"$$d/error" && exit 1 || test $$? = 1; grep -q 'invalid journal footer' "$$d/error"; \
	{ cat "$$d/good"; empty; } > "$$d/repo/journal"; t recover && exit 1 || test $$? = 1; \
	{ printf 'Tig 1\n'; empty; empty; } > "$$d/repo/journal"; t recover && exit 1 || test $$? = 1

.PHONY: test-codec
test-codec: test-digest
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	$(TIG) check-codec <"$$d" >"$$d/out" 2>"$$d/err"; \
	test ! -s "$$d/out"; test ! -s "$$d/err"

.PHONY: test-digest
test-digest:
	for n in 0 1 3 55 56 63 64 65 119 120 1024 65537; do \
	  test "$$(head -c $$n /dev/zero | $(TIG) sha256)" = \
	       "$$(head -c $$n /dev/zero | sha256sum | cut -d' ' -f1)"; \
	done
	test "$$(printf abc | $(TIG) sha256)" = \
	     ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
	@d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	seq 1 8000 >"$$d/source"; \
	for n in 63 64 65 4095 4096 4097 20753 32768; do \
	  head -c "$$n" "$$d/source" >"$$d/data"; \
	  test "$$($(TIG) sha256 <"$$d/data")" = "$$(sha256sum "$$d/data" | cut -d' ' -f1)"; \
	done
	@for n in 55 56 63 64 65 119 120 127 128 129 255 256 257; do \
	  test "$$(printf '%0*d' $$n 7 | tr 0 x | $(TIG) sha256)" = \
	       "$$(printf '%0*d' $$n 7 | tr 0 x | sha256sum | cut -d' ' -f1)"; \
	done

.PHONY: evidence
evidence:
	@cd evidence/current; sha256sum --check proof.sha256
	@export LC_ALL=C; p=evidence/current; \
	rev=$$(sed -n 's/^revision //p' "$$p/verification.txt"); \
	test "$$(git rev-parse "$$rev^{tree}")" = "$$(sed -n 's/^tree //p' "$$p/verification.txt")"; \
	git diff --exit-code "$$rev" -- src specs proofs BUILD.bazel MODULE.bazel .bazelversion tig; \
	find src proofs specs -type f | sort | cmp - <(cut -c67- "$$p/sources.sha256"); \
	sha256sum --quiet --check "$$p/sources.sha256"; \
	neg=$$(sed -n 's/^Negative control, theorem only at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$neg:src/hash.rt" | sed 's/used >= 56/used > 56/' | sha256sum | cut -d' ' -f1 | \
	  cmp - <(grep '  out/padbad/src/hash.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	root=$$(sed -n 's/^Root clause control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$root:src/main.rt" | sed '/^    ensures io {$$/,/^    }$$/d' | sha256sum | cut -d' ' -f1 | \
	  cmp - <(grep '  out/weakentry1/src/main.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	ambiguous=$$(sed -n 's/^Ambiguous base control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$ambiguous:src/merge.rt" | sed '/found != id/s/return 0/return found/' | sha256sum | cut -d' ' -f1 | \
	  cmp - <(grep '  out/badbase1/src/merge.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	git show "$$ambiguous:specs/Lib.antt" | sed 's/(eqb found id)) 0 (select/(eqb found id)) found (select/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/badbase1/specs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	graph=$$(sed -n 's/^Prior graph control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$graph:proofs/Closure.antt" | sed 's/Bounded (image end) → Closed (image start) events/Bounded (image end) → Closed (image start) []/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/graphhole1/proofs/Closure.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	sync_rev=$$(sed -n 's/^Sync control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$sync_rev:proofs/Barriers.antt" | sed 's/confirmed next reply response/false/g' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/unsynced1/proofs/Barriers.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	merge_rev=$$(sed -n 's/^Merge control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$merge_rev:proofs/ThreeWay.antt" | sed 's/(out ≡ theirs)/(out ≡ ours)/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/dropped1/proofs/ThreeWay.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	status_rev=$$(sed -n 's/^Conflict status control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$status_rev:proofs/Lib.antt" | sed '/^       FileConflict fd/{n;s/ 3 closed/ 1 closed/;}' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/wrongstatus1/proofs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	guard_rev=$$(sed -n 's/^Guard control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$guard_rev:src/tree.rt" | sed '/if !agrees(guard, &next)/s/Err("conflict")/Err("invalid key")/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/falseguard1/src/tree.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	branch_rev=$$(sed -n 's/^Branch control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$branch_rev:proofs/Lib.antt" | sed '/^pub branch-taken :/,/^branch-taken _ _ valid/s/Rejected (literal "conflict") 3/Rejected (literal "conflict") 1/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/wrongbranch1/proofs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	patch_rev=$$(sed -n 's/^Patch control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$patch_rev:proofs/Lib.antt" | sed '/^VisiblePatch expected parsed disk final next =/,/^visible-patch :/s/Readback final next q (payloads.update q prior edits)/Readback final next q prior/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/skipedit1/proofs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	parent_rev=$$(sed -n 's/^Parent control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$parent_rev:proofs/Lib.antt" | sed '/^VisibleMerge table rows events expected incoming guard _ final next =/,/^visible-merge :/s/ParentPair final next expected incoming/ParentPair final next expected []/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/skipsecond1/proofs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	field_rev=$$(sed -n 's/^Field control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$field_rev:src/codec.rt" | sed 's/Err("truncated field")/Err("conflict")/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/falsefield1/src/codec.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	exit_rev=$$(sed -n 's/^Exit control at \([0-9a-f]*\).*/\1/p' "$$p/verification.txt"); \
	git show "$$exit_rev:specs/Lib.antt" | sed '/^Started T.EncodingError / s/T.Finished 2/T.Finished 3/' | \
	  sha256sum | cut -d' ' -f1 | cmp - <(grep '  out/falseexit1/specs/Lib.antt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	echo "Verified source hashes at $$rev and control inputs at $$neg, $$root, $$ambiguous, $$graph, $$sync_rev, $$merge_rev, $$status_rev, $$guard_rev, $$branch_rev, $$patch_rev, $$parent_rev, $$field_rev and $$exit_rev"
	@cd evidence/native; sha256sum --check proof.sha256 runs.sha256
	@export LC_ALL=C; p=evidence/native; rev=$$(sed -n 's/^revision //p' "$$p/verification.txt"); \
	test "$$(git rev-parse "$$rev^{tree}")" = "$$(sed -n 's/^tree //p' "$$p/verification.txt")"; \
	d=$$(mktemp -d); trap 'rm -r "$$d"' EXIT; \
	git archive "$$rev" src specs proofs | tar -xf - -C "$$d"; \
	(cd "$$d"; find src proofs specs -type f | sort) | cmp - <(cut -c67- "$$p/sources.sha256"); \
	(cd "$$d"; sha256sum --quiet --check "$$OLDPWD/$$p/sources.sha256"); \
	sed 's/key != next/key == next/' "$$d/src/main.rt" | sha256sum | cut -d' ' -f1 | \
	  cmp - <(grep '  out/negative/src/main.rt$$' "$$p/verification.txt" | cut -d' ' -f1); \
	echo "Verified historical benchmark sources and negative control input at $$rev"
	@p=evidence/native; rev=$$(sed -n 's/^revision //p' "$$p/verification.txt"); \
	for f in "$$p"/{branches,edits,large,probe}.txt; do \
	  run=$$(sed -n '2p' "$$f"); test "$$(git rev-parse "$$run^{tree}")" = "$$(head -1 "$$f")"; \
	  git diff --exit-code "$$rev" "$$run" -- src specs proofs; \
	  grep -Fxq "$$(sed -n '3p' "$$f")" "$$p/verification.txt"; test "$$(tail -1 "$$f")" = 'exit 0'; \
	  if test "$$f" != "$$p/probe.txt"; then \
	    for path in Makefile bench.mk; do \
	      hash=$$(git show "$$run:$$path" | sha256sum | cut -d' ' -f1); grep -Fxq "$$hash  $$path" "$$f"; \
	    done; \
	  fi; echo "Verified run inputs at $$run"; \
	done

	@for p in evidence/aca7d9a evidence/21ce825; do \
	  (cd "$$p"; sha256sum --check runs.sha256); \
	  run=$$(sed -n '2p' "$$p/edits.txt"); test "$$p" = "evidence/$${run:0:7}"; \
	  names='branches edits large probe'; if test "$$p" = evidence/aca7d9a; then names="$$names overlap"; fi; \
	  proof() { git show "$$run:evidence/current/verification.txt"; }; \
	  rev=$$(proof | sed -n 's/^revision //p'); \
	  test "$$(git rev-parse "$$rev^{tree}")" = "$$(proof | sed -n 's/^tree //p')"; \
	  git diff --exit-code "$$rev" "$$run" -- src specs proofs BUILD.bazel MODULE.bazel .bazelversion tig; \
	  header() { git rev-parse "$$run^{tree}" "$$run"; proof | grep -E '  kernel(\.theorem)?$$'; }; \
	  receipts() { awk '/^fixture /{print} /^edit /{print $$2,$$3,$$4,$$7}' "$$1"; }; \
	  for name in $$names; do \
	    f="$$p/$$name.txt"; header | cmp - <(head -4 "$$f"); test "$$(tail -1 "$$f")" = 'exit 0'; \
	    for path in Makefile bench.mk; do \
	      hash=$$(git show "$$run:$$path" | sha256sum | cut -d' ' -f1); grep -Fxq "$$hash  $$path" "$$f"; \
	    done; \
	    if test "$$name" != probe; then \
	      prior=$$name; if test "$$prior" = overlap; then prior=large; fi; \
	      receipts "evidence/native/$$prior.txt" | cmp - <(receipts "$$f"); \
	    fi; \
	  done; echo "Verified driver, theorem and binary hashes and fixture and edit IDs at $$run"; \
	done
	@probes() { grep -E '^(fixture |overlap |interrupted |rejected |restored$$)' "$$1"; }; \
	probes evidence/aca7d9a/probe.txt | cmp - <(probes evidence/21ce825/probe.txt)
	@cd evidence/bursts; sha256sum --check profiles.sha256
	@f=evidence/bursts/profiles.txt; test "$$(grep -cx 'exit 0' "$$f")" = 7; \
	for name in origin optimized blocks; do \
	  run=$$(awk -v v=$$name '$$1=="manifest" && $$2==v {print $$3}' "$$f"); \
	  proof() { git show "$$run:evidence/current/verification.txt"; }; \
	  rev=$$(proof | sed -n 's/^revision //p'); \
	  test "$$(git rev-parse "$$rev^{tree}")" = "$$(proof | sed -n 's/^tree //p')"; \
	  git diff --exit-code "$$rev" "$$run" -- src specs proofs BUILD.bazel MODULE.bazel .bazelversion tig; \
	  proof | sed -n '1,3p;/  kernel\(\.theorem\)\?$$/p' | \
	    cmp - <(grep -A5 -Fx "manifest $$name $$run" "$$f" | tail -5); \
	  grep -Fxq "$$(proof | awk '$$2=="kernel" {print $$1}')  bin/$$name" "$$f"; \
	done; echo "Verified native profile manifests and kernel hashes"
	@cd evidence/bursts; sha256sum --check runs.sha256
	@cd evidence/bursts; driver=$$(awk '$$1=="driver"{print $$2}' profiles.txt); \
	receipts() { awk '$$1=="fixture"{print} $$1=="worker"{print $$2,$$3,$$4,$$10}' "$$1" | LC_ALL=C sort; }; \
	for f in cold.txt reverse.txt newreverse.txt newburst.txt finalone.txt finaltwo.txt; do \
	  test "$$(tail -1 "$$f")" = 'exit 0'; test "$$(grep -cx 'oom_kill 0' "$$f")" = 2; \
	  test "$$(grep -c '^worker ' "$$f")" = 2200; \
	  grep -Fxq "driver $$driver" "$$f"; \
	  for file in Makefile bench.mk; do \
	    hash=$$(git show "$$driver:$$file" | sha256sum | cut -d' ' -f1); \
	    grep -Fxq "$$hash  $$file" "$$f"; \
	  done; \
	  case "$$f" in cold*|reverse*) name=origin;; new*) name=optimized;; final*) name=blocks;; esac; \
	  run=$$(awk -v v=$$name '$$1=="manifest" && $$2==v {print $$3}' profiles.txt); \
	  grep -Fxq "manifest $$run" "$$f"; \
	  git show "$$run:evidence/current/verification.txt" | sed -n '1,2p;/  kernel\(\.theorem\)\?$$/p' | \
	    cmp - <(grep -E '^(revision |tree )' "$$f"; grep -E '  kernel(\.theorem)?$$' "$$f"); \
	  awk '$$1=="worker" {if ($$4 != ++count[$$2,$$3] || $$5 >= $$6) exit 1} \
	    END {for(n=100;n<=1000;n*=10) {if(count["tig",n]!=n || count["git",n]!=n)exit 1}}' "$$f"; \
	  receipts "$$f" | cmp - <(receipts cold.txt); \
	done; \
	for n in 100 1000; do \
	  awk -v n=$$n '$$1=="worker" && $$2=="tig" && $$3==n{print $$10}' cold.txt | sha256sum | cut -d' ' -f1 | \
	    cmp - <(awk -v n=$$n '$$1=="edits"{take=($$2==n)} take && $$2=="edits"{print $$1}' profiles.txt); \
	  awk -v n=$$n '$$1=="worker" && $$2=="git" && $$3==n && $$4==1{print $$10}' cold.txt | \
	    cmp - <(awk '$$1=="receipt"{print $$2}' profiles.txt); \
	done; echo "Verified native drivers, executables, fixtures and 13,200 worker receipts"
	@cd evidence/bursts; sha256sum --check reference.sha256; \
	test "$$(tail -1 reference.txt)" = 'exit 0'; test "$$(grep -cx 'oom_kill 0' reference.txt)" = 4; \
	inputs() { grep -E '^(manifest |revision |tree |driver )|  (kernel|kernel\.theorem|Makefile|bench\.mk)$$' "$$1"; }; \
	inputs reference.txt | cmp - <(inputs finaltwo.txt); \
	outputs() { awk '/^(fixture |overlap |interrupted |rejected |restored$$)/{print} \
	  /^edit /{print $$2,$$3,$$4,$$7} /^refs /{print $$2,$$3,$$7} /^journal_bytes /{print}' "$$@"; }; \
	outputs reference.txt | cmp - <(outputs ../21ce825/{branches,edits,probe,large}.txt); \
	awk '/^batch /{if ($$10 != $$9+3*$$3)exit 1; count++} END{if(count!=12)exit 1}' reference.txt; \
	echo "Verified native ref counts, 444 edit receipts and failure probes"

include bench.mk
