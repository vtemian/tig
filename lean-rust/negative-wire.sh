#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An appended event selects its target, not its CAS input.
lean -DwarningAsError=true WireIndex.lean
sed 's/if q = e.name then e.next else x/if q = e.name then e.expected else x/' \
  WireIndex.lean > "$work/BadHead.lean"
grep -Fq 'if q = e.name then e.expected else x' "$work/BadHead.lean"
if (cd "$work" && lean BadHead.lean > head.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/head.log"
grep -Fq '⊢ (if q = e.name then e.expected' "$work/head.log"
grep -Fq 'if q = e.name then e.next' "$work/head.log"
echo 'caught the old ID used for an appended event'
