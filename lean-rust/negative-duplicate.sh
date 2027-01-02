#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Duplicate.lean
sed 's/edits.contains key = true →/edits.contains key = false →/' Duplicate.lean > "$work/Bad.lean"
grep -Fq 'edits.contains key = false →' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > proof.log 2>&1); then exit 1; fi
grep -Fq 'Repeated.here read seen' "$work/proof.log"
grep -Fq 'Std.TreeMap.contains' "$work/proof.log"

# A malformed patch cannot take precedence over a stale CAS token.
lean -DwarningAsError=true Preflight.lean
sed 's/then "conflict" else parseError/then parseError else "conflict"/' \
    Preflight.lean > "$work/BadOrder.lean"
grep -Fq 'then parseError else "conflict"' "$work/BadOrder.lean"
if (cd "$work" && lean BadOrder.lean > order.log 2>&1); then exit 1; fi
grep -Fq 'Probe.fail "conflict"' "$work/order.log"
grep -Fq 'Probe.fail e' "$work/order.log"
grep -Fq 'is not definitionally equal' "$work/order.log"

t() { "$LEAN_PATH/tig" -d "$work/db" "$@"; }
state() { (cd "$work/db" && sha256sum -- *); }
tip=$(t init)
state > "$work/before"
reject() {
    local rc=0
    printf '%s\377' "$1" | t snapshot main "$2" > "$work/out" 2> "$work/err" || rc=$?
    test "$rc" = "$3"
    test ! -s "$work/out"
    printf '%s\n' "$4" | cmp - "$work/err"
    state | cmp - "$work/before"
}
repeat='{"x":"data","other":null,"\u0078"'
reject "$repeat" "$tip" 1 'duplicate patch key'
reject '{"x":"data","other":nul,"\u0078"' "$tip" 1 'invalid JSON patch'
reject "$repeat" "$(printf '%064d' 0)" 3 'conflict'
echo 'caught inverted membership and CAS priority, verified all three CLI errors'
