#!/usr/bin/env bash
# Run after native.sh on Linux. All variants live in a temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
source ./modules.sh
original=$(realpath "${TIG_LEAN_OUT:-target/native}")
lib=$(realpath "${CARGO_TARGET_DIR:-target}/release/libtig_host.a")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work:$original"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}

# Check the unmodified proof before weakening its hypothesis. Readability
# of the newest publication alone cannot justify the full traversal.
lean -DwarningAsError=true Readability.lean
sed 's/∀ event ∈ View.log v, TreeBacked/∀ event ∈ (View.log v).take 1, TreeBacked/' \
  Readability.lean > "$work/Weak.lean"
grep -Fq '(View.log v).take 1' "$work/Weak.lean"
if lean -DwarningAsError=true "$work/Weak.lean" >"$work/weak.log" 2>&1; then
    echo 'audit_complete accepted a newest-only premise' >&2
    exit 1
fi
grep -Fq 'readable e he' "$work/weak.log"
echo "caught weakened readability hypothesis"

# Conversely, break the executable by dropping historical roots. Rebuild
# the traversal, check the forward proof against it and link only the test ELF.
sed 's/unique (v.log.map Event.next)/unique ((v.log.take 1).map Event.next)/' \
  Graph.lean > "$work/Graph.lean"
grep -Fq 'unique ((v.log.take 1).map Event.next)' "$work/Graph.lean"
cp Audit.lean Main.lean "$work/"
(
    cd "$work"
    lean -DwarningAsError=true -o Graph.olean -c Graph.c Graph.lean
    if lean -DwarningAsError=true Audit.lean > audit.log 2>&1; then
        echo 'audit_all accepted a truncated traversal' >&2
        exit 1
    fi
    grep -Eq 'List.mem_map_of_mem|List.take|take 1' audit.log
    echo "caught truncated traversal in the proof"
    lean -DwarningAsError=true -o Main.olean -c Main.c Main.lean
    "${CC:-cc}" -I"$(lean --print-prefix)/include" "${generated_c_flags[@]}" -c Graph.c Main.c
    objects=()
    for module in "${runtime[@]}"; do
        case "$module" in
            Graph|Main) objects+=("$module.o") ;;
            *) objects+=("$original/$module.o") ;;
        esac
    done
    leanc -Wl,--wrap=initialize_libuv "${objects[@]}" "$original/bridge.o" "$lib" -o broken
    sha256sum Graph.lean Graph.c broken
)

# Both binaries must accept the intact graph. Then remove only an old
# payload. A current-head cat still works, while real recovery must fail.
t() { "$original/tig" -d "$work/db" "$@"; }
base=$(t init)
old=$(printf before | t put main "$base" key)
tip=$(printf after | t put main "$old" key)
blob=$(printf 'blob\0before' | sha256sum | cut -d' ' -f1)
t recover > "$work/expected"
"$work/broken" -d "$work/db" recover | cmp - "$work/expected"
mv "$work/db/$blob" "$work/saved"
test "$(t cat "$tip" key)" = after
sha256sum "$work/db"/* > "$work/before"
t recover > "$work/reply" 2> "$work/error" && exit 1 || test "$?" = 1
test ! -s "$work/reply"
printf 'missing object\n' | cmp - "$work/error"
"$work/broken" -d "$work/db" recover | cmp - "$work/expected"
sha256sum --quiet -c "$work/before"
mv "$work/saved" "$work/db/$blob"
t recover | cmp - "$work/expected"
echo "caught false recovery of a missing historical blob at the CLI"
