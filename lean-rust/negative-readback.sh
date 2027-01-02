#!/usr/bin/env bash
# Run after native.sh on Linux. Only temporary copies are modified.
set -euo pipefail
cd "$(dirname "$0")"
source ./modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}

# Without the durable subset, a crash can lose the very bytes read earlier.
lean -DwarningAsError=true Readback.lean
sed 's/Extends durable disk →/Extends disk disk →/' Readback.lean > "$work/Weak.lean"
grep -Fq 'Extends disk disk →' "$work/Weak.lean"
if lean -DwarningAsError=true "$work/Weak.lean" > "$work/weak.log" 2>&1; then
    echo "lost durable files went undetected" >&2
    exit 1
fi
grep -Eq 'Extends.trans .* saved' "$work/weak.log"
echo "caught removal of durable object retention"

# The object-directory barrier must retain the entire batch. Weakening
# this to a subset still preserves old reads, but no longer guarantees
# that the visible journal can be audited after a crash.
lean -DwarningAsError=true Restart.lean
mkdir "$work/partial"
(
    cd "$work/partial"
    export LEAN_PATH="$PWD:$original"
    sed 's/crossed pre = true → kept = p.batch/crossed pre = true → kept ⊆ p.batch/' \
        "$OLDPWD/Readback.lean" > Readback.lean
    grep -Fq 'crossed pre = true → kept ⊆ p.batch' Readback.lean
    lean -DwarningAsError=true -o Readback.olean Readback.lean
    for module in Materialize Closure Publication; do
        cp "$OLDPWD/$module.lean" .
        lean -DwarningAsError=true -o "$module.olean" "$module.lean"
    done
    cp "$OLDPWD/Restart.lean" .
    if lean -DwarningAsError=true Restart.lean > partial.log 2>&1; then
        echo "post-barrier subset survived the recovery proof" >&2
        exit 1
    fi
    grep -Fq 'synced yes' partial.log
    grep -Fq '∈ p.batch' partial.log
    echo "caught incomplete installation after the directory barrier"
)

# Mutate only cat dispatch. Ignore the requested ID and read main's tip.
sed 's/\["cat",id,key\] => query (·.cat id key)/["cat",_id,key] => query fun v => do v.cat (← v.current "main") key/' \
  Main.lean > "$work/Main.lean"
grep -Fq 'v.cat (← v.current "main")' "$work/Main.lean"
cp FreshView.lean Readback.lean "$work/"
(
    cd "$work"
    lean -DwarningAsError=true -o Main.olean -c Main.c Main.lean
    lean -DwarningAsError=true -o FreshView.olean FreshView.lean
    if lean -DwarningAsError=true Readback.lean > proof.log 2>&1; then
        echo "dispatch_cat accepted the wrong snapshot" >&2
        exit 1
    fi
    grep -Eq 'rfl|definitionally equal' proof.log
    grep -Fq 'catPlan' proof.log
    "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c Main.c
    objects=()
    for module in "${runtime[@]}"; do
        if test "$module" != Main; then objects+=("$original/$module.o"); fi
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" Main.o "$original/bridge.o" "$lib" -o broken
    sha256sum Main.lean Main.c broken
)
t() { "$original/tig" -d "$work/db" "$@"; }
base=$(t init)
printf 'before\0\377\n' > "$work/before"
printf 'after\0\376\n' > "$work/after"
old=$(t put main "$base" key < "$work/before")
tip=$(t put main "$old" key < "$work/after")
t cat "$old" key | cmp - "$work/before"
t cat "$tip" key | cmp - "$work/after"
"$work/broken" -d "$work/db" cat "$tip" key | cmp - "$work/after"
"$work/broken" -d "$work/db" cat "$old" key > "$work/wrong"
cmp "$work/wrong" "$work/after"
if cmp -s "$work/wrong" "$work/before"; then exit 1; fi
echo "caught substitution of the current tip for a historical snapshot in proof and CLI"
