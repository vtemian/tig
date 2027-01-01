#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true DecisionAt.lean
sed 's/Decision row.name row.expected later/Decision row.name row.next later/' \
  DecisionAt.lean > "$work/BadRetry.lean"
grep -Fq 'Decision row.name row.next later' "$work/BadRetry.lean"
if (cd "$work" && lean BadRetry.lean > retry.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/retry.log"
grep -Fxq '  utf8 row.next = utf8 row.next' "$work/retry.log"
grep -Fxq '  utf8 row.expected = utf8 row.next' "$work/retry.log"
echo 'caught a conflict claim on the new ID'
