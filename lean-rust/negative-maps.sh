#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Check both arbitrary bytes and the reference returned to a CLI reader.
lean -DwarningAsError=true WireMaps.lean
sed 's/index WireEvent.name WireEvent.next events.reverse/index WireEvent.name WireEvent.expected events.reverse/' \
  WireMaps.lean > "$work/BadRefs.lean"
grep -Fq 'index WireEvent.name WireEvent.expected events.reverse' "$work/BadRefs.lean"
if (cd "$work" && lean BadRefs.lean > refs.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/refs.log"
grep -Fq 'WireEvent.expected events.reverse)[q]?.getD initial = lastID q initial events' "$work/refs.log"
grep -Fxq '  some (utf8 b.fst.expected)' "$work/refs.log"
grep -Fxq '  Option.map utf8 (some b.fst.next)' "$work/refs.log"
echo 'caught CAS inputs substituted for current reference values'
