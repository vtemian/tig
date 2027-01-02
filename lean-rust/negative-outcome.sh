#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true ConflictCause.lean
sed 's/Reviewed dir v name id work 2/Reviewed dir v name id work 0/' ConflictCause.lean > "$work/BadBusy.lean"
grep -Fq 'Reviewed dir v name id work 0' "$work/BadBusy.lean"
if (cd "$work" && lean BadBusy.lean > busy.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/busy.log"
grep -Fxq '  BranchDecision.Reviewed dir v name id work 2' "$work/busy.log"
grep -Fxq '  BranchDecision.Reviewed dir v name id work 0' "$work/busy.log"
echo 'caught a branch conflict attributed to a generic refusal'
