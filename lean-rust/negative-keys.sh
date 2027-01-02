#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An off-by-one key must break both the loop and the final snapshot.
lean -DwarningAsError=true BatchKeys.lean
sed 's/table id = some x.key/table id = some (x.key+1)/' BatchKeys.lean > "$work/Bad.lean"
grep -Fq 'table id = some (x.key+1)' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fxq '  table id = some (x.key + 1)' "$work/errors"
grep -Fxq '  table (utf8 x.key) = some (a.code x.key + 1)' "$work/errors"
grep -Fq 'table (utf8 p.row.next) = some (a.code p.row.next)' "$work/errors"
echo 'caught a shifted token in both the trial series and final snapshot'

# Checking every path must exclude a shifted incoming bucket slot.
lean -DwarningAsError=true Realize.lean
sed 's/let n := (Slots.parse key).getD 0/let n := (Slots.parse key).getD 0 + 1/' \
  Realize.lean > "$work/BadSlot.lean"
grep -Fq 'let n := (Slots.parse key).getD 0 + 1' "$work/BadSlot.lean"
if (cd "$work" && lean BadSlot.lean > slots 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/slots"
grep -Fq 'p ∈ entries → pathSlot p.fst = n + 1' "$work/slots"
echo 'caught a shifted incoming slot in the decoded bucket'
