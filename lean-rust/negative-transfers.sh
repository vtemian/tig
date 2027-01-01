#!/usr/bin/env bash
# The accepted prefix comes before the pending buffer.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true PartialIO.lean
sed 's/bytesOut pre ++ unpack buf = q.bytes/unpack buf ++ bytesOut pre = q.bytes/' \
  PartialIO.lean > "$work/BadPartial.lean"
grep -Fq 'unpack buf ++ bytesOut pre = q.bytes' "$work/BadPartial.lean"
if (cd "$work" && lean BadPartial.lean > bad.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/bad.log"
grep -Fq 'bytesOut pre ++ unpack' "$work/bad.log"
grep -Fxq '  unpack buf ++ bytesOut pre = q.bytes' "$work/bad.log"
echo 'caught reordered accepted and pending buffers'
