#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Mistaking the first occurrence for the last must fail for both
# deletion and reinsertion, as well as the universal effect theorem.
lean -DwarningAsError=true PathEffects.lean
sed 's/(edits.reverse.lookup q).getD prior/(edits.lookup q).getD prior/' \
  PathEffects.lean > "$work/Bad.lean"
grep -Fq '(edits.lookup q).getD prior' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/errors"
grep -Fxq '  all_effects run q' "$work/errors"
test "$(grep -Fc 'did not evaluate to `true`' "$work/errors")" -eq 2
echo 'caught first-write lookup for deletion and reinsertion'
