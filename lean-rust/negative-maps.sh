#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Check both arbitrary bytes and the reference returned to a CLI reader.
lean -DwarningAsError=true WireMaps.lean
sed 's/index WireEvent.name WireEvent.next events.reverse/index WireEvent.name WireEvent.expected events.reverse/' \
  WireMaps.lean > "$work/BadRefs.lean"
grep -Fq 'index WireEvent.name WireEvent.expected events.reverse' "$work/BadRefs.lean"
if (cd "$work" && lean BadRefs.lean > refs.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/refs.log"
grep -Fq 'WireEvent.expected events.reverse)[q]?.getD initial = lastID q initial events' "$work/refs.log"
grep -Fxq '  some (utf8 b.fst.expected)' "$work/refs.log"
grep -Fxq '  Option.map utf8 (some b.fst.next)' "$work/refs.log"
echo 'caught CAS inputs substituted for current reference values'

# The distinct miss vector is built from target IDs.
lean -DwarningAsError=true WireCache.lean
sed 's/ids ++ \[r.next\]/ids ++ [r.expected]/' WireCache.lean > "$work/BadMiss.lean"
grep -Fq 'ids ++ [r.expected]' "$work/BadMiss.lean"
if (cd "$work" && lean BadMiss.lean > miss.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/miss.log"
grep -Fq '⊢ r.next ∈ ids' "$work/miss.log"
grep -Fq '∨ r.next = r.expected' "$work/miss.log"
echo 'caught miss IDs taken from the wrong field'

# The failed physical read cannot be charged to a cache hit.
lean -DwarningAsError=true Attached.lean
sed 's/idx.lookup r.next = none ∧$/idx.lookup r.next ≠ none ∧/' Attached.lean > "$work/BadHit.lean"
grep -Fq 'idx.lookup r.next ≠ none ∧' "$work/BadHit.lean"
if (cd "$work" && lean BadHit.lean > hit.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/hit.log"
grep -Fxq '  List.lookup r.next idx = none' "$work/hit.log"
grep -Fxq '  List.lookup r.next idx ≠ none' "$work/hit.log"
echo 'caught a failed read attributed to an already cached target'

# The failed target has no prior publication in the decoded prefix.
lean -DwarningAsError=true WireOpening.lean
sed 's/∧ key ∉ rs.map Entry.next/∧ key ∈ rs.map Entry.next/' WireOpening.lean > "$work/BadPrior.lean"
grep -Fq '∧ key ∈ rs.map Entry.next' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'absent : List.lookup r.next idx = none' "$work/prior.log"
grep -Fxq '⊢ (a.index seed).id r.next ∈ List.map Entry.next (entries (a.index seed) bs)' "$work/prior.log"
echo 'caught a failed target wrongly listed in the prior rows'
