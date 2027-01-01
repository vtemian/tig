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

# Apply the count lemma at the changed initial value too. Failure must
# occur when comparing a successful width to the decoded tree length.
lean -DwarningAsError=true CodecSummary.lean
sed -e 's/count 0 "" data data.length/count 1 "" data data.length/' \
  -e 's/count_exact 0 "" data/count_exact 1 "" data/' CodecSummary.lean > "$work/BadWidth.lean"
grep -Fq 'count 1 "" data data.length' "$work/BadWidth.lean"
grep -Fq 'count_exact 1 "" data' "$work/BadWidth.lean"
if (cd "$work" && lean BadWidth.lean > width 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/width"
grep -Fxq 'case ok.ok.ok.isFalse.ok' "$work/width"
grep -Fxq '⊢ False' "$work/width"
echo 'caught a snapshot summary whose slot count starts at one'
