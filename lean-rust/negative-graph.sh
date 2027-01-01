#!/usr/bin/env bash
# An absent child cannot meet the blob-kind requirement.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Logical.lean
sed 's/if b = 0 then 0 else/if b = 0 then 1 else/' Logical.lean > "$work/BadGraph.lean"
grep -Fq 'if b = 0 then 1 else' "$work/BadGraph.lean"
if (cd "$work" && lean BadGraph.lean > bad.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/bad.log"
grep -Fq 'ok : check c db i b ≠ 0' "$work/bad.log"
grep -Fq 'gone : db x.snd = 0' "$work/bad.log"
grep -Fxq '⊢ False' "$work/bad.log"
echo 'caught a missing graph child mistaken for a blob'
