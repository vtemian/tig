#!/usr/bin/env bash
# Keep the bucket validation but discard its prior entries before editing.
# A valid new bucket and a successful recover must not hide a lost sibling.
set -euo pipefail
cd "$(dirname "$0")"
source modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lean -DwarningAsError=true Retention.lean
sed '/^  readBucket (← verified id bytes) tag$/c\  let _ ← readBucket (← verified id bytes) tag\n  return []' \
    Edit.lean > "$work/Edit.lean"
grep -Fq 'let _ ← readBucket' "$work/Edit.lean"
cp Merge.lean Main.lean Retention.lean "$work/"
(
    cd "$work"
    for m in Edit Merge Main; do
        lean -DwarningAsError=true -o "$m.olean" -c "$m.c" "$m.lean"
        "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c "$m.c"
    done
    for m in Reservation Links Audit Readability FreshView Readback Materialize Closure Publication \
             Restart Admission Payload Placement; do
        cp "$OLDPWD/$m.lean" .
        lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
    if lean -DwarningAsError=true Retention.lean > proof.log 2>&1; then
        echo "accepted a lost sibling" >&2
        exit 1
    fi
    # Check that the proof fails in parent_lookup, not elsewhere.
    begin=$(grep -n '^private theorem parent_lookup' Retention.lean | cut -d: -f1)
    end=$(grep -n '^theorem edit_retains' Retention.lean | cut -d: -f1)
    awk -F: -v lo="$begin" -v hi="$end" \
      '/^Retention.lean:[0-9]+:[0-9]+: error/ && $2>=lo && $2<hi {print; found=1} END{exit !found}' proof.log
    objects=()
    for m in "${runtime[@]}"; do
        case "$m" in
            Edit|Merge|Main) objects+=("$m.o") ;;
            *) objects+=("$original/$m.o") ;;
        esac
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" "$original/bridge.o" "$lib" -o broken
    sha256sum Edit.lean Edit.c broken
)
slot() { printf '%s' "$1" | sha256sum | cut -c1-2; }
test "$(slot f21)" = "$(slot f40)"
for variant in control mutated; do
    db="$work/$variant"
    writer="$original/tig"
    if test "$variant" = mutated; then writer="$work/broken"; fi
    t() { "$original/tig" -d "$db" "$@"; }
    base=$(t init)
    old=$(printf '%s' '{"f21":"one","f40":"two"}' | t snapshot main "$base")
    tip=$(printf changed | "$writer" -d "$db" put main "$old" f21)
    t recover | grep -Fq "\"main\":\"$tip\""
    test "$(t cat "$old" f40)" = two
    test "$(t cat "$tip" f21)" = changed
    if test "$variant" = control; then
        test "$(t cat "$tip" f40)" = two
    else
        t cat "$tip" f40 >"$work/out" 2>"$work/err" && exit 1 || test "$?" = 1
        test ! -s "$work/out"
        printf 'unknown key\n' | cmp - "$work/err"
    fi
done
echo 'caught a lost sibling despite successful recovery'
