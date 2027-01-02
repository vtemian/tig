#!/usr/bin/env bash
# Mutate the executable stager, keeping valid digests for the wrong bytes.
set -euo pipefail
cd "$(dirname "$0")"
source ./modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
lean -DwarningAsError=true Payload.lean
sed 's/stage batch (tagged "blob" data)/stage batch (tagged "blob" (0 :: data))/' \
    Edit.lean > "$work/Edit.lean"
grep -Fq 'tagged "blob" (0 :: data)' "$work/Edit.lean"

# Regenerate all downstream executable modules and the proofs imported by
# Payload. The earlier closure checks should still hold for a coherent tree.
cp Merge.lean Main.lean Payload.lean "$work/"
(
    cd "$work"
    for m in Edit Merge Main; do
        lean -DwarningAsError=true -o "$m.olean" -c "$m.c" "$m.lean"
        "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c "$m.c"
    done
    for m in Reservation Links Audit Readability FreshView Readback Materialize Closure Publication Restart Admission; do
        cp "$OLDPWD/$m.lean" .
        lean -DwarningAsError=true -o "$m.olean" "$m.lean"
    done
    if lean -DwarningAsError=true Payload.lean > proof.log 2>&1; then
        echo "staged_values accepted a spurious byte" >&2
        exit 1
    fi
    grep -Fq 'tagged "blob" (0 :: data)' proof.log
    grep -Fq 'Option.map blobKey' proof.log
    echo "caught the altered blob in staged_values"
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

# A structural audit alone cannot detect this. Read exact payloads with
# the unmodified reader, including an escaped NUL and non-UTF-8 binary input.
printf 'a\0\377\n' > "$work/put"
printf 'a\0b' > "$work/snapshot"
for variant in control mutated; do
    db="$work/$variant"
    writer="$original/tig"
    if test "$variant" = mutated; then writer="$work/broken"; fi
    t() { "$original/tig" -d "$db" "$@"; }
    base=$(t init)
    put=$("$writer" -d "$db" put main "$base" key < "$work/put")
    tip=$(printf '%s' '{"key":"a\u0000b"}' | "$writer" -d "$db" snapshot main "$put")
    t recover | grep -Fq "\"main\":\"$tip\""
    t cat "$put" key > "$work/read-put"
    t cat "$tip" key > "$work/read-snapshot"
    for kind in put snapshot; do
        if test "$variant" = control; then
            cmp "$work/$kind" "$work/read-$kind"
        else
            if cmp -s "$work/$kind" "$work/read-$kind"; then exit 1; fi
            { printf '\0'; cat "$work/$kind"; } | cmp - "$work/read-$kind"
        fi
    done
    deleted=$(t rm main "$tip" key)
    t cat "$deleted" key > "$work/out" 2> "$work/err" && exit 1 || test "$?" = 1
    test ! -s "$work/out"
    printf 'unknown key\n' | cmp - "$work/err"
done
echo "caught changed put and snapshot payloads despite successful recovery"
