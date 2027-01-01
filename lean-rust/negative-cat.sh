#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An available object must return the actual bytes on disk.
lean -DwarningAsError=true Available.lean
sed 's/answer = .ok (some raw)/answer = .ok none/' Available.lean > "$work/Bad.lean"
grep -Fq 'answer = .ok none' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/errors"
grep -Fxq '  answer = Except.ok (some raw)' "$work/errors"
grep -Fxq '  answer = Except.ok none' "$work/errors"
echo 'caught a present object reported as missing'
