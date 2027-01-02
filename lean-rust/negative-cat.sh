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

# The leaf must be authenticated independently of the bucket.
lean -DwarningAsError=true CatTrace.lean
sed 's/some (address leaf)/some (address node)/' CatTrace.lean > "$work/BadCat.lean"
grep -Fq 'items.lookup q = some (address node)' "$work/BadCat.lean"
if (cd "$work" && lean BadCat.lean > cat.log 2>&1); then exit 1; fi
grep -Fq 'error: invalid `▸` notation' "$work/cat.log"
grep -Fq ' = some (address node)' "$work/cat.log"
grep -Fq 'address leaf = ' "$work/cat.log"
echo 'caught a bucket address used in place of its leaf'

# Both absent-slot and absent-path branches must report unknown key.
lean -DwarningAsError=true Contents.lean
sed 's/none => .error "unknown key"/none => .ok []/' Contents.lean > "$work/BadReply.lean"
grep -Fq 'none => .ok []' "$work/BadReply.lean"
if (cd "$work" && lean BadReply.lean > reply.log 2>&1); then exit 1; fi
test "$(grep -Fxc '  Except.error "unknown key" = reply none' "$work/reply.log")" = 2
echo 'caught a missing path returned as an empty file'

# The empty token cannot stand for a published name.
lean -DwarningAsError=true NamedAccess.lean
sed 's/published i (entries (a.index seed) bs) ≠ 0/published 0 (entries (a.index seed) bs) ≠ 0/' \
  NamedAccess.lean > "$work/BadName.lean"
grep -Fq 'published 0 (entries (a.index seed) bs) ≠ 0' "$work/BadName.lean"
if (cd "$work" && lean BadName.lean > name.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/name.log"
grep -Fxq 'nonzero : 0 ≠ 0' "$work/name.log"
echo 'caught a publication test on token zero'
