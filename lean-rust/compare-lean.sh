#!/usr/bin/env bash
# Reproduce the pinned native pair with the unmodified driver from main.
set -euo pipefail
export LC_ALL=C LEAN_NUM_THREADS=1 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_TERMINAL_PROMPT=0 GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0=core.preloadIndex GIT_CONFIG_VALUE_0=false
export GIT_AUTHOR_DATE=2026-01-01T00:00:00Z GIT_COMMITTER_DATE=2026-01-01T00:00:00Z
unset GNUMAKEFLAGS MAKEFLAGS MFLAGS MAKEFILES PYTHONOPTIMIZE
cd "$(dirname "$0")/.."
test "$(uname -sm)" = "Linux x86_64"
test -d "${TMPDIR:?use a private directory on local disk}"
test -x bin/lean && test -x bin/rattle
case "${TIG_PAIR:-journal}" in
    original) lean_sha=cce9a669741a22e807681712712a11597e61d37695847c0229eeb7e133685600 ;;
    packed) lean_sha=3a72b26388dde2e6fa9d9b0ab2946e7e9d5dbbb908e2c97a26c57eb13547b5e8 ;;
    release) lean_sha=b42c857783dc8329c62b5f67a7ed8fc9c926a00db46be91896f88bb5b5ed6e19 ;;
    lto) lean_sha=3a6583a805d39458208bc8e14df0a80c7ba891530d012c11395ca393e0ded7ec ;;
    direct) lean_sha=317337569d681dc1792fa9ba1051afcb8ee698091a7f8cb4696ee52bc4c251a1 ;;
    journal) lean_sha=ce2e8a90f217a2745f283256385d44b2a9b226423c2d7bdcfd8d7db906bc32ce ;;
    *) echo 'choose TIG_PAIR=original, packed, release, lto, direct or journal' >&2; exit 2 ;;
esac
sha256sum -c - <<PINS
32b2e8b2e292f8487a80457f6c130e73f690a5dd8247b2367c775e28d4fdce67  bin/rattle
$lean_sha  bin/lean
74880d1796f0f26723f2bed1155f419976b27f58d709af8c9f5cfc29bfda3cda  Makefile
f673ff051aac80bba9f9f5c8b360de93787f1b4bfbe070bec4633cce6c6ca64e  bench.mk
PINS
sha256sum bin/{rattle,lean} Makefile bench.mk lean-rust/{arguments.py,digest.py,parity.py,compare-lean.sh}
for file in bin/{rattle,lean}; do
    readelf -h "$file" | grep 'Machine:.*X86-64'
done
# The caller sets affinity and cgroup limits before launching each window.
taskset -pc $$
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT

record() {
    date -u -Is
    cat /proc/loadavg /proc/pressure/cpu
    df -Pk "$TMPDIR" | awk 'NR==2 {print "free_KiB", $4; if ($4 < 14*1024*1024) exit 1}'
}

driver() {
    local engine=$1
    shift
    make -j1 --no-print-directory TIG_KERNEL="$PWD/bin/$engine" TIG_RUNNER= ENGINES=tig "$@"
}

trial() {
    local engine=$1 target=$2
    echo run "$engine" "$target"
    record
    driver "$engine" FILES=1024 BYTES=4096 WORKERS=100 REFS=1000 PROFILE=0 "$target" | tee "$d/log"
    grep -q '^fixture 1024 4096 66453a97ef8af9dafa6b444e900daf698c0a168c7bf3ebf0d38b013f72e07df0 ' "$d/log"
    if test "$target" = burst; then
        grep -Eq '^setup tig 100 .* 1278$' "$d/log"
        grep -Eq '^burst tig 100 .* 1578$' "$d/log"
        awk '/^worker / {print $4}' "$d/log" | cmp - <(seq 100)
        awk '/^worker / {print $6}' "$d/log" | sort -n |
            awk 'NR==50 {p=$1} NR==95 {print "p50_p95_us",p,$1}'
    else
        grep -q '^journal_bytes 164371$' "$d/log"
        grep -Eq '^refs tig 1000 .* 1278$' "$d/log"
    fi
    # Compare exact fixture, ordered worker receipts and object counts.
    # Exclude elapsed times and allocated blocks, which can legitimately vary.
    awk '/^fixture / || /^journal_bytes / {print}
         /^worker / {print $4,$10}
         /^setup / || /^refs / {print $3,$7}
         /^burst / {print $3,$8}' "$d/log" > "$d/ids"
    if test -f "$d/first"; then cmp "$d/first" "$d/ids"; else cp "$d/ids" "$d/first"; fi
    # Every window must independently match the full receipts previously
    # established by the reference binary. See evidence/packed-{burst,refs}.txt.
    local expected
    case "$target" in
        burst) expected=3dc3e8f884e90029a22a357629cee8d22cdd630131471876694375b2f1eadb06 ;;
        refs) expected=d7971001d349ab6f1efba45d7171d0fbe85f490d5a82b4d8d7abaa89f22fe54c ;;
    esac
    sha256sum < "$d/ids" | tee "$d/receipt"
    grep -Fxq "$expected  -" "$d/receipt"
    record
    echo end "$engine" "$target"
}

case "${1:-}" in
    checks)
        record
        for engine in rattle lean; do
            echo checking "$engine"
            driver "$engine" test test-sync-errors
        done
        python3 lean-rust/arguments.py "$PWD/bin/lean"
        python3 lean-rust/digest.py "$PWD/bin/lean"
        python3 lean-rust/parity.py "$PWD/bin/rattle" "$PWD/bin/lean"
        record
        echo "native checks passed"
        ;;
    burst|refs)
        order=(rattle lean lean rattle)
        if (( $# == 1 )); then
            for engine in "${order[@]}"; do trial "$engine" "$1"; done
            echo "paired $1 results match"
        elif (( $# == 2 )) && [[ $2 =~ ^[1-4]$ ]]; then
            trial "${order[$2-1]}" "$1"
            echo "window $2 of 4 for $1 matches reference"
        else
            echo "use window 1, 2, 3 or 4 in order" >&2
            exit 2
        fi
        ;;
    *) echo "usage: $0 checks|burst|refs [window]" >&2; exit 2 ;;
esac
