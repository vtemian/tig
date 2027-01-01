#!/usr/bin/env bash
# Relink a disposable CLI with short Linux calls. It still runs the
# production Lean interpreter, Rust code and every storage decision.
set -euo pipefail
cd "$(dirname "$0")"
source modules.sh
out=$(realpath "${TIG_LEAN_OUT:-target/native}")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cat > "$work/short.c" <<'C'
#include <errno.h>
#include <stdlib.h>
#include <unistd.h>
ssize_t __real_read(int, void *, size_t);
ssize_t __real_write(int, const void *, size_t);
ssize_t __wrap_read(int fd, void *p, size_t n) {
    static int calls;
    if (fd == 0) {
        if (!calls++) { errno = EINTR; return -1; }
        if (calls == 3 && getenv("FAIL_IN")) { errno = EIO; return -1; }
        if (n > 43) n = 43;
    }
    return __real_read(fd, p, n);
}
ssize_t __wrap_write(int fd, const void *p, size_t n) {
    static int calls;
    if (fd > 2 && getenv("SHORT_STORE")) {
        static int staged;
        if (!staged++) { errno = EINTR; return -1; }
        if (staged == 3 && getenv("STALL_STORE")) return 0;
        if (staged == 3 && getenv("FAIL_STORE")) { errno = EIO; return -1; }
        if (n > 37) n = 37;
    }
    if (fd == 1) {
        if (!calls++) { errno = EINTR; return -1; }
        if (calls == 3 && getenv("STALL_OUT")) return 0;
        if (calls == 3 && getenv("FAIL_OUT")) { errno = EIO; return -1; }
        if (n > 3) n = 3;
    }
    return __real_write(fd, p, n);
}
C
"${CC:-cc}" -O2 -Wall -Werror -c "$work/short.c" -o "$work/short.o"
objects=()
for m in "${runtime[@]}"; do objects+=("$out/$m.o"); done
leanc -Wl,--wrap=initialize_libuv,--wrap=read,--wrap=write "${objects[@]}" \
  "$out/bridge.o" "$work/short.o" "${CARGO_TARGET_DIR:-target}/release/libtig_host.a" -o "$work/tig"
export LEAN_NUM_THREADS=1
cd "$work"
python3 -c 'import sys; sys.stdout.buffer.write(bytes(range(256)) * 49)' >data
sha256sum data | cut -d' ' -f1 >expected
timeout 15 ./tig sha256 <data >answer
cmp expected answer
for fault in FAIL_IN STALL_OUT FAIL_OUT; do
    status=0
    env "$fault=1" timeout 15 ./tig sha256 <data >answer || status=$?
    test "$status" = 1
    if test "$fault" = FAIL_IN; then test ! -s answer
    else head -c3 expected | cmp - answer; fi
done
# A failed response can follow durable publication. Retry by reading.
id=$(./tig init)
status=0
FAIL_OUT=1 timeout 15 ./tig put main "$id" key <data >answer || status=$?
test "$status" = 1
tip=$(./tig head main)
test "$tip" != "$id"
printf %s "$tip" | head -c3 | cmp - answer
timeout 15 ./tig cat "$tip" key | cmp - data
# A branch writes only the replacement journal. Fail after a partial
# staging write, restart normally, then compare the retry byte for byte.
base=$("$out/tig" -d store init)
test "$("$out/tig" -d control init)" = "$base"
for fault in STALL_STORE FAIL_STORE; do
    status=0
    env SHORT_STORE=1 "$fault=1" timeout 15 ./tig -d store branch worker "$base" >answer 2>err || status=$?
    test "$status" = 1 && test ! -s answer || exit 1
    grep -Fq 'short write' err
    cmp control/journal store/journal
    "$out/tig" -d store recover >restarted
    "$out/tig" -d control recover | cmp - restarted
done
SHORT_STORE=1 timeout 15 ./tig -d store branch worker "$base" >answer
"$out/tig" -d control branch worker "$base" | cmp - answer
cmp control/journal store/journal
test "$("$out/tig" -d store head worker)" = "$base"
echo 'short transfers, journal retries, terminal failures and lost receipt checked'
