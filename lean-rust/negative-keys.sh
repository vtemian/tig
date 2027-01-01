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
