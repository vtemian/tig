#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Recording a path instead of its object ID loses a reachable name.
lean -DwarningAsError=true BothImages.lean
sed 's/entries.map Prod.snd/entries.map Prod.fst/' BothImages.lean > "$work/BadNames.lean"
grep -Fq 'entries.map Prod.fst' "$work/BadNames.lean"
if (cd "$work" && lean BadNames.lean > names.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/names.log"
grep -Fxq '  List.Mem p.snd (List.map Prod.fst items)' "$work/names.log"
grep -Fxq '  hexWord 64 p.fst = true' "$work/names.log"
echo 'caught a path used instead of the blob ID'

# Parent order matters even if both targets are published.
lean -DwarningAsError=true Applied.lean
sed 's/3,a.parentID s.first,a.parentID s.second/3,a.parentID s.second,a.parentID s.first/' \
  Applied.lean > "$work/BadParents.lean"
grep -Fq '3,a.parentID s.second,a.parentID s.first' "$work/BadParents.lean"
if (cd "$work" && lean BadParents.lean > parents.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/parents.log"
grep -Fxq '⊢ a.parentID s.first = a.parentID s.second ∧ a.parentID s.second = a.parentID s.first' "$work/parents.log"
echo 'caught reversed snapshot parents'

# An extra increment must disagree with the actual dictionary lookup.
lean -DwarningAsError=true Witness.lean
sed 's/some x.key/some (x.key + 1)/' Witness.lean > "$work/BadKeys.lean"
grep -Fq 'some (x.key + 1)' "$work/BadKeys.lean"
if (cd "$work" && lean BadKeys.lean > keys.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/keys.log"
grep -Fxq '⊢ some (a.code x.key + 1) = some (a.code x.key)' "$work/keys.log"
echo 'caught a shifted candidate key'

# The edit witness must include the staging calls for its input blobs.
lean -DwarningAsError=true EditsApplied.lean
sed 's/Certified dir (xs.flatMap Trial.calls ++ t) f p/Certified dir t f p/' \
  EditsApplied.lean > "$work/BadTrace.lean"
grep -Fq '    Certified dir t f p := by' "$work/BadTrace.lean"
if (cd "$work" && lean BadTrace.lean > trace.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/trace.log"
grep -Fxq '  (List.flatMap Trial.calls xs ++ List.flatMap Trial.calls ys).Sublist t' "$work/trace.log"
echo 'caught missing blob staging calls'

# The referenced branch target must be an entry in the prior log.
lean -DwarningAsError=true WritersApplied.lean
sed 's/c.code p.row.next ∈/c.code p.row.expected ∈/' \
  WritersApplied.lean > "$work/BadBranch.lean"
grep -Fq 'c.code p.row.expected ∈' "$work/BadBranch.lean"
if (cd "$work" && lean BadBranch.lean > branch.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/branch.log"
grep -Fxq '  (e.next == p.row.next) = true' "$work/branch.log"
grep -Fxq '  (e.next == p.row.expected) = true' "$work/branch.log"
echo 'caught a branch lookup using the expected field'
