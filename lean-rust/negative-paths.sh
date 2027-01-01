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

# Equal files must not create an incoming edit.
lean -DwarningAsError=true Choices.lean
sed 's/if x == y then 1 else numeric/if x == y then 2 else numeric/' \
  Choices.lean > "$work/BadSide.lean"
grep -Fq 'if x == y then 2 else numeric' "$work/BadSide.lean"
if (cd "$work" && lean BadSide.lean > side 2>&1); then exit 1; fi
grep -Fq 'error: `grind` failed' "$work/side"
grep -Fq 'if x = y then 2' "$work/side"
grep -Fq 'if x = y then 1 else if x = b then 2' "$work/side"
grep -Fxq '⊢ False' "$work/side"
echo 'caught an incoming change for identical files'
