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

lean -DwarningAsError=true Pointed.lean
sed 's/items.lookup path = some blob/items.lookup key = some blob/' Pointed.lean > "$work/BadSearch.lean"
grep -Fq 'items.lookup key = some blob' "$work/BadSearch.lean"
if (cd "$work" && lean BadSearch.lean > search.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/search.log"
grep -Fq 'List.lookup path items = some id' "$work/search.log"
grep -Fq 'List.lookup key items = some id' "$work/search.log"
echo 'caught a bucket ID used as a path in the active search'

lean -DwarningAsError=true PlannerWalk.lean
sed 's/g.any (fun key => !hexWord 64 key) = false/g.any (fun key => !hexWord 64 key) = true/' \
  PlannerWalk.lean > "$work/BadPrecheck.lean"
grep -Fq 'g.any (fun key => !hexWord 64 key) = true' "$work/BadPrecheck.lean"
if (cd "$work" && lean BadPrecheck.lean > precheck.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/precheck.log"
grep -Fq 'Option.any (fun key => !hexWord 64 key) g = true' "$work/precheck.log"
echo 'caught a pending merge with a malformed required ID'

lean -DwarningAsError=true GraphEdit.lean
sed 's/Pair g row.next id other/Pair g row.next other id/' GraphEdit.lean > "$work/BadParents.lean"
grep -Fq 'Pair g row.next other id' "$work/BadParents.lean"
if (cd "$work" && lean BadParents.lean > parents.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/parents.log"
grep -Fq 'Authenticated g p.row.next { first := id, second := other' "$work/parents.log"
grep -Fq 'Authenticated g p.row.next { first := other, second := id' "$work/parents.log"
echo 'caught swapped parents on the installed edit'

lean -DwarningAsError=true NumericReach.lean
sed 's/ids ++ \[r.first,r.second\]/ids ++ [r.first,r.first]/' NumericReach.lean > "$work/BadEdge.lean"
grep -Fq 'ids ++ [r.first,r.first]' "$work/BadEdge.lean"
if (cd "$work" && lean BadEdge.lean > edge.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/edge.log"
grep -Fq 'i ∈ ids ∨ i = e.first ↔ i ∈ ids ∨ i = e.first ∨ i = e.second' "$work/edge.log"
echo 'caught a duplicated first parent in the numeric ancestry scan'

lean -DwarningAsError=true NumericBase.lean
sed 's/if found ≠ 0 ∧ found ≠ i/if found ≠ 0 ∧ found = i/' NumericBase.lean > "$work/BadBase.lean"
grep -Fq 'if found ≠ 0 ∧ found = i' "$work/BadBase.lean"
if (cd "$work" && lean BadBase.lean > base.log 2>&1); then exit 1; fi
grep -Fq 'error: `grind` failed' "$work/base.log"
grep -Fq 'right : found = i' "$work/base.log"
echo 'caught rejection of a repeated base instead of two distinct bases'

lean -DwarningAsError=true ExecutableBase.lean
sed 's/Tig.base v.log x y).toOption/Tig.base v.log x x).toOption/' ExecutableBase.lean > "$work/BadTips.lean"
grep -Fq 'Tig.base v.log x x).toOption' "$work/BadTips.lean"
if (cd "$work" && lean BadTips.lean > tips.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/tips.log"
grep -Fq 'base (a.id x) (a.id y) (numbered a v) = token a (Except.toOption (Tig.base v.log x x))' "$work/tips.log"
echo 'caught a duplicated left tip at the executable merge base boundary'
