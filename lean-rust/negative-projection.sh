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
