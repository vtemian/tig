#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An absent slot is a successful query with no path, even if the
# caller cannot read other objects in this repository.
lean -DwarningAsError=true Query.lean
sed 's/| none => some \[\]/| none => none/' Query.lean > "$work/Bad.lean"
grep -Fq '| none => none' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/errors"
grep -Fq 'List.lookup q m) none = some none' "$work/errors"
echo 'caught a missing slot treated as a failed disk query'

# Keeping the previous observation on a matching slot loses deletions.
lean -DwarningAsError=true BuiltValues.lean
sed 's/if slot q = tag then items.lookup q else v/if slot q = tag then v else v/' \
  BuiltValues.lean > "$work/BadStep.lean"
grep -Fq 'if slot q = tag then v else v' "$work/BadStep.lean"
if (cd "$work" && lean BadStep.lean > step 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rfl` failed' "$work/step"
grep -Fxq 'case erase.a.isTrue' "$work/step"
echo 'caught a removed slot carrying the stale value'

# A patch must change the previous payload at the matching path.
lean -DwarningAsError=true Payloads.lean
sed 's/if q = path then data else prior/if q = path then prior else prior/' \
  Payloads.lean > "$work/BadValue.lean"
grep -Fq 'if q = path then prior else prior' "$work/BadValue.lean"
if (cd "$work" && lean BadValue.lean > value 2>&1); then exit 1; fi
grep -Fq 'error: `grind` failed' "$work/value"
grep -Fq '¬prior =' "$work/value"
grep -Fq ' : q = k' "$work/value"
echo 'caught a patch retaining the previous payload'
