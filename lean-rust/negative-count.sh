#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Count-only validation must account for each decoded pair.
lean -DwarningAsError=true RoundTrip.lean
sed 's/count (start+1) key rest n/count start key rest n/' RoundTrip.lean > "$work/Bad.lean"
grep -Fq 'count start key rest n' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: omega could not prove the goal' "$work/errors"
grep -Fq 'List.length tree' "$work/errors"
echo 'caught a slot counter that skipped an accepted pair'
