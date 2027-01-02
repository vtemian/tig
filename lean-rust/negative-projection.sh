#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true FixedApproval.lean
sed 's/candidates space xs ms = candidates b xs ms/candidates space xs ms = (candidates b xs ms).map fun x => { x with prior := 0 }/' \
  FixedApproval.lean > "$work/BadPrior.lean"
grep -Fq 'x with prior := 0' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/prior.log"
grep -Fxq '⊢ Permit.ofTrial b x m ::' "$work/prior.log"
grep -Fq 'prior := 0' "$work/prior.log"
echo 'caught a candidate losing its prior token under extension'

lean -DwarningAsError=true FixedDisk.lean
sed 's/) ids b.sealOf := by/) ids space.sealOf := by/' FixedDisk.lean > "$work/BadSeals.lean"
grep -Fq ') ids space.sealOf := by' "$work/BadSeals.lean"
if (cd "$work" && lean BadSeals.lean > seals.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/seals.log"
grep -Fxq '  e.calculated = Disk.digest b.sealOf e' "$work/seals.log"
grep -Fxq '  e.calculated = Disk.digest space.sealOf e' "$work/seals.log"
echo 'caught a change of seal function after approval'

lean -DwarningAsError=true OrderedTrials.lean
sed 's/(xs ++ ys)/(ys ++ xs)/' OrderedTrials.lean > "$work/BadTrials.lean"
grep -Fq '(ys ++ xs)' "$work/BadTrials.lean"
if (cd "$work" && lean BadTrials.lean > trials.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/trials.log"
grep -Fxq '  Trial.Series dir [] (xs ++ ys) p.batch' "$work/trials.log"
grep -Fxq '  Trial.Series dir [] (ys ++ xs) p.batch' "$work/trials.log"
echo 'caught a snapshot trial before the blob prefix'
