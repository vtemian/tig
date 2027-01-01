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

lean -DwarningAsError=true ManifestExact.lean
sed 's/some (m.lookup q)/some (m.lookup (slot q))/' ManifestExact.lean > "$work/BadPath.lean"
grep -Fq 'some (m.lookup (slot q))' "$work/BadPath.lean"
if (cd "$work" && lean BadPath.lean > path.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rewrite` failed' "$work/path.log"
grep -Fq 'List.lookup (slot q) m' "$work/path.log"
echo 'caught slot lookup in place of full path lookup'

lean -DwarningAsError=true FlattenStep.lean
sed 's/| none => prior/| none => none/' FlattenStep.lean > "$work/BadPrior.lean"
grep -Fq '| none => none' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/prior.log"
grep -Fq '(extend acc []) = overlay' "$work/prior.log"
echo 'caught loss of a previous value outside the new bucket'
