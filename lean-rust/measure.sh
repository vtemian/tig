#!/usr/bin/env bash
# Run both engines with the unchanged Tig 1 process driver, in both orders.
set -euo pipefail
unset GNUMAKEFLAGS MAKEFLAGS MFLAGS MAKEFILES PYTHONOPTIMIZE
export LC_ALL=C GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_DATE=2026-01-01T00:00:00Z GIT_COMMITTER_DATE=2026-01-01T00:00:00Z
rattle=$(realpath "${1:?Rattle executable}")
rust=$(realpath "${2:?Rust executable}")
cd "$(dirname "$0")/.."
test "$(uname -m)" = x86_64
for bin in "$rattle" "$rust"; do
    test -x "$bin"
    test "$(od -An -j18 -N2 -t u2 "$bin" | tr -d ' ')" = 62
done
sha256sum "$rattle" "$rust" bench.mk Makefile
taskset -pc $$
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT

# Keep each measurement independent. The underlying targets check every
# branch via recovery and every edit receipt via cat after the timed interval.
trial() {
    local engine=$1 binary=$2 work=$3 n=$4 log="$d/trial"
    echo run "$engine" "$work" "$n"
    date -u
    cat /proc/loadavg /proc/pressure/cpu
    make -j1 --no-print-directory TIG_KERNEL="$binary" TIG_RUNNER= ENGINES=tig \
        FILES=1024 BYTES=4096 WORKERS="$n" REFS=1000 PROFILE=0 "$work" | tee "$log"
    # Check all fixture IDs, worker IDs, object counts, and journal lengths.
    awk '/^fixture/ {print} /^worker/ {print $4,$10} /^burst/ {print $3,$8}
         /^refs/ {print $3,$7} /^journal_bytes/ {print}' "$log" > "$d/ids"
    if test -f "$d/$work$n"; then
        cmp "$d/ids" "$d/$work$n"
    else
        cp "$d/ids" "$d/$work$n"
    fi
    if test "$work" = burst; then
        test "$(grep -c '^worker ' "$log")" = "$n"
        awk '/^worker/ {print $6}' "$log" | sort -n |
            awk -v n="$n" '{t[NR]=$1} END {print "p50_p95_us", t[int((50*n+99)/100)], t[int((95*n+99)/100)]}'
    else
        grep -q '^refs tig 1000 ' "$log"
    fi
    echo end "$engine" "$work" "$n"
}

for work in 1 10 100 refs; do
    if test "$work" = refs; then args=(refs 1000); else args=(burst "$work"); fi
    trial rattle "$rattle" "${args[@]}"
    trial rust "$rust" "${args[@]}"
    trial rust "$rust" "${args[@]}"
    trial rattle "$rattle" "${args[@]}"
done
echo "all paired results match"
