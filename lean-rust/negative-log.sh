#!/usr/bin/env bash
# A corrupted footer must never turn into a successful empty recovery.
# Check the proof, then substitute just the broken reader in a test ELF.
set -euo pipefail
cd "$(dirname "$0")"
source modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original" LEAN_NUM_THREADS=1
lean -DwarningAsError=true LogReader.lean
# Keeping even the first byte of the old footer violates exact append.
sed 's/(a.size - (frame "" ++ frame stamp).length)$/(& + 1)/' LogReader.lean > "$work/Bad.lean"
grep -Fq 'length) + 1)' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > trim.log 2>&1); then exit 1; fi
grep -Fq 'List.take_left' "$work/trim.log"
echo 'caught the stale footer byte in before_footer'
sed 's/| none => (readLog (unpack a)).map canonical$/| none => .ok (canonical [])/' LogReader.lean > "$work/LogReader.lean"
grep -Fq '| none => .ok (canonical [])' "$work/LogReader.lean"
(
    cd "$work"
    if lean -DwarningAsError=true LogReader.lean > proof.log 2>&1; then
        echo "logAt_exact accepted a missing footer" >&2
        exit 1
    fi
    grep -Fq 'rfl' proof.log
    grep -Fq 'readLog (unpack a)' proof.log
    # Deliberately omit the failed theorem in this disposable mutant.
    sed -i '/^theorem logAt_exact/,$d' LogReader.lean
    echo 'end Tig.Packed' >> LogReader.lean
    lean -DwarningAsError=true -c LogReader.c LogReader.lean
    "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c LogReader.c
    objects=()
    for m in "${runtime[@]}"; do
        if test "$m" != LogReader; then objects+=("$original/$m.o"); fi
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" LogReader.o "$original/bridge.o" "$lib" -o broken
    sha256sum LogReader.lean LogReader.c broken
)
repo="$work/store"
"$original/tig" -d "$repo" init > "$work/receipt"
"$original/tig" -d "$repo" recover > "$work/valid"
"$work/broken" -d "$repo" recover | cmp - "$work/valid"
truncate -s -1 "$repo/journal"
cp "$repo/journal" "$work/truncated"
status=0
"$original/tig" -d "$repo" recover > "$work/out" 2> "$work/err" || status=$?
test "$status" = 1 && test ! -s "$work/out" || exit 1
grep -Fq 'truncated field' "$work/err"
"$work/broken" -d "$repo" recover > "$work/out" 2> "$work/err"
test ! -s "$work/err"
printf '{}\n' | cmp - "$work/out"
cmp "$work/truncated" "$repo/journal"
echo 'caught false empty recovery in the packed-reader proof and executable'

# The maximum wire length must fail even with a nonempty partial field.
# Limit address space so an allocation based on the header cannot succeed.
for n in 0 1 262144; do
    { printf 'Tig 1\n'; printf '\377%.0s' {1..8}; head -c "$n" /dev/zero; } > "$repo/journal"
    cp "$repo/journal" "$work/truncated"
    status=0
    (ulimit -v 524288; exec timeout 30 "$original/tig" -d "$repo" recover) \
        > "$work/out" 2> "$work/err" || status=$?
    test "$status" = 1
    test ! -s "$work/out"
    printf 'truncated field\n' | cmp - "$work/err"
    cmp "$work/truncated" "$repo/journal"
done
echo 'rejected maximal field lengths without changing the journal'
