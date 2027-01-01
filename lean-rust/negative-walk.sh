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

# The prepared bytes and the bytes read at authorization must coincide.
lean -DwarningAsError=true Production.lean
sed 's/overlay f new key = some raw/overlay f new key = some (0 :: raw)/' \
  Production.lean > "$work/BadBytes.lean"
grep -Fq 'overlay f new key = some (0 :: raw)' "$work/BadBytes.lean"
if (cd "$work" && lean BadBytes.lean > bytes.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/bytes.log"
grep -Fxq '  overlay f b key = some (0 :: encoded)' "$work/bytes.log"
grep -Fxq '  overlay f b key = some encoded' "$work/bytes.log"
echo 'caught a changed byte sequence at authorization'

lean -DwarningAsError=true ObjectWalk.lean
sed 's/] ⟨.close,f.value,\[\]⟩/] ⟨.close,dir,[]⟩/' ObjectWalk.lean > "$work/BadClose.lean"
grep -Fq '] ⟨.close,dir,[]⟩' "$work/BadClose.lean"
if (cd "$work" && lean BadClose.lean > active.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/active.log"
grep -Fq 'Loading.close good' "$work/active.log"
grep -Fq 'op := Op.close, fd := f.value' "$work/active.log"
echo 'caught closing the directory instead of the active object'
