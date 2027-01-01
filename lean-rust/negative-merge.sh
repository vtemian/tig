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

lean -DwarningAsError=true TwoPass.lean
sed 's/if c = 2 then alter/if c = 1 then alter/' TwoPass.lean > "$work/BadSave.lean"
grep -Fq 'if c = 1 then alter' "$work/BadSave.lean"
if (cd "$work" && lean BadSave.lean > save.log 2>&1); then exit 1; fi
grep -Fq 'error: `grind` failed' "$work/save.log"
grep -Fq 'yes : c = 1' "$work/save.log"
echo 'caught a change saved for the wrong merge decision'

lean -DwarningAsError=true Revision.lean
sed 's/if items.isEmpty then none else some (address (bucket items))/if items.isEmpty then some (address (bucket items)) else none/' \
  Revision.lean > "$work/BadEmpty.lean"
grep -Fq 'if items.isEmpty then some (address (bucket items)) else none' "$work/BadEmpty.lean"
if (cd "$work" && lean BadEmpty.lean > empty.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/empty.log"
grep -Fq 'if items = [] then some (address (bucket items)) else none' "$work/empty.log"
grep -Fq 'if items = [] then none else some (address (bucket items))' "$work/empty.log"
echo 'caught an empty bucket retained by the root'

lean -DwarningAsError=true BuildOrder.lean
sed 's/let raw := p.2.map (tagged "blob")/let raw := p.2.map (tagged "tree")/' BuildOrder.lean > "$work/BadTag.lean"
grep -Fq 'let raw := p.2.map (tagged "tree")' "$work/BadTag.lean"
if (cd "$work" && lean BadTag.lean > tag.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/tag.log"
grep -Fq 'key (some (address (tagged "tree"' "$work/tag.log"
grep -Fq 'key (some (address (tagged "blob"' "$work/tag.log"
echo 'caught a blob compiled with the tree tag'
