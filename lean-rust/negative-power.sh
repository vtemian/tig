#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Keeping the old journal in the live slot contradicts publication.
lean -DwarningAsError=true BarrierEffect.lean
sed 's/replaced (s.2.1,f) (p.bytes,f) sync/replaced (s.2.1,f) (s.2.1,f) sync/' \
  BarrierEffect.lean > "$work/BadLive.lean"
grep -Fq 'replaced (s.2.1,f) (s.2.1,f) sync' "$work/BadLive.lean"
if (cd "$work" && lean BadLive.lean > live.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/live.log"
grep -Fq 'Change.published (Extends.trans prior grow)' "$work/live.log"
grep -Fq 'Change s (advance image before s (Phase.published' "$work/live.log"
echo 'caught a journal rename leaving the old live version in place'
