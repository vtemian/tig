#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Walking on a different descriptor would still be read-only.
lean -DwarningAsError=true Walking.lean
sed '0,/⟨.close,f.value,\[\]⟩/s//⟨.close,f.value + 1,[]⟩/' Walking.lean > "$work/BadWalk.lean"
grep -Fq '⟨.close,f.value + 1,[]⟩' "$work/BadWalk.lean"
if (cd "$work" && lean BadWalk.lean > walk.log 2>&1); then exit 1; fi
grep -Fq 'could not unify the conclusion of `Walk.opened good`' "$work/walk.log"
grep -Fq 'op := Op.close, fd := f.value + 1' "$work/walk.log"
grep -Fq 'op := Op.close, fd := f.value,' "$work/walk.log"
echo 'caught closing a different descriptor'
