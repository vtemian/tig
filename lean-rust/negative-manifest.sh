#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Check the order of decoded groups before the final sort.
lean -DwarningAsError=true ManifestTrace.lean
sed 's/(prior ++ \[items\])/([items] ++ prior)/' ManifestTrace.lean > "$work/BadGroups.lean"
grep -Fq '([items] ++ prior)' "$work/BadGroups.lean"
if (cd "$work" && lean BadGroups.lean > groups.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/groups.log"
grep -Fq '(items :: (prior ++ rest))' "$work/groups.log"
grep -Fq '(prior ++ items :: rest)' "$work/groups.log"
echo 'caught reversed accumulation in the manifest'
