#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An unsuccessful final sync must never authorize a success receipt.
lean -DwarningAsError=true Recording.lean
sed 's/if r.errno == 0 then .ok/if r.errno != 0 then .ok/' \
  Recording.lean > "$work/BadSync.lean"
grep -Fq 'if r.errno != 0 then .ok' "$work/BadSync.lean"
if (cd "$work" && lean BadSync.lean > sync.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/sync.log"
grep -Fxq 'failed : (r.errno == 0) = false' "$work/sync.log"
grep -Fxq '⊢ r.errno = 0' "$work/sync.log"
echo 'caught a receipt for a failed directory sync'
