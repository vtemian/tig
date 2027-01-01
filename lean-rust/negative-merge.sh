#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true MergeSource.lean
sed 's/Manifest dir v x second/Manifest dir v y second/' MergeSource.lean > "$work/BadInput.lean"
grep -Fq 'Manifest dir v y second' "$work/BadInput.lean"
if (cd "$work" && lean BadInput.lean > input.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/input.log"
grep -Fq 'Listing.Manifest dir v x m left' "$work/input.log"
grep -Fq 'Listing.Manifest dir v y m left' "$work/input.log"
echo 'caught the right operand substituted for the left manifest'
