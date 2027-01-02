#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Retaining the old seal must not justify decoding the next suffix.
lean -DwarningAsError=true LogCodec.lean
sed 's/(rows ++ \[r\]) (r.seal prior) := by/(rows ++ [r]) prior := by/' \
  LogCodec.lean > "$work/Bad.lean"
grep -Fq '(rows ++ [r]) prior := by' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/errors"
grep -Fq 'readRows prior suffix fuel = Except.ok more' "$work/errors"
grep -Fq 'match readRows (r.seal prior) suffix n with' "$work/errors"
echo 'caught a journal continuation starting at the previous seal'
