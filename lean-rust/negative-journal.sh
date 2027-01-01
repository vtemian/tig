#!/usr/bin/env bash
# The final sequence number cannot authenticate the journal by itself.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Observations.lean
sed 's/p.2 == tail.2/p.2 == p.2/' Observations.lean > "$work/BadAnchor.lean"
grep -Fq 'p.2 == p.2' "$work/BadAnchor.lean"
if (cd "$work" && lean BadAnchor.lean > anchor.log 2>&1); then exit 1; fi
grep -Fq 'error: `grind` failed' "$work/anchor.log"
grep -Fq '¬(cursor rs).snd = snd' "$work/anchor.log"
grep -Fq '!recover (1, 9) [firstRow] [2]' "$work/anchor.log"
grep -Fq 'did not evaluate to `true`' "$work/anchor.log"
echo 'caught a journal marker with the right count but a different seal'

# A checked commit must advance the seal as well as the sequence number.
lean -DwarningAsError=true Disk.lean
sed 's/(e.seq,e.stamp)/(e.seq,e.previous)/' Disk.lean > "$work/BadDisk.lean"
grep -Fq '(e.seq,e.previous)' "$work/BadDisk.lean"
if (cd "$work" && lean BadDisk.lean > disk.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/disk.log"
grep -Fq 'cursor (durable d new e).rows = (durable d new e).marker' "$work/disk.log"
echo 'caught a commit retaining the previous seal'

# A row's next ID cannot come before its expected ID in the seal.
lean -DwarningAsError=true Seals.lean
sed 's/field (a.bytesOf expected) ++ field (a.bytesOf next)/field (a.bytesOf next) ++ field (a.bytesOf expected)/' \
  Seals.lean > "$work/BadSeal.lean"
grep -Fq 'field (a.bytesOf next) ++ field (a.bytesOf expected)' "$work/BadSeal.lean"
if (cd "$work" && lean BadSeal.lean > seal.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/seal.log"
grep -Fq 'field (utf8 b.fst.next) ++ field (utf8 b.fst.expected)' "$work/seal.log"
grep -Fq 'b.fst.seal (lastSeal' "$work/seal.log"
echo 'caught exchanged IDs in the seal calculation'

# Look up a different footer than the stamp in the packed view.
lean -DwarningAsError=true Rebuilt.lean
sed 's/utf8 v.image.stamp/utf8 (v.image.stamp ++ "0")/' Rebuilt.lean > "$work/BadMarker.lean"
grep -Fq 'utf8 (v.image.stamp ++ "0")' "$work/BadMarker.lean"
if (cd "$work" && lean BadMarker.lean > marker.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/marker.log"
grep -Fq '⊢ (cursor (entries (a.index seed) v.rows.reverse)).snd =' "$work/marker.log"
grep -Fq 'lastSeal "" (List.map Prod.fst v.rows) ++ "0"' "$work/marker.log"
echo 'caught a changed footer lookup at recovery'

# A success receipt before the linearization point would be lost.
lean -DwarningAsError=true Receipts.lean
sed 's/unchanged : Outcome c hash d e false d/unchanged : Outcome c hash d e true d/' \
  Receipts.lean > "$work/BadReceipt.lean"
grep -Fq 'unchanged : Outcome c hash d e true d' "$work/BadReceipt.lean"
if (cd "$work" && lean BadReceipt.lean > receipt.log 2>&1); then exit 1; fi
grep -Fq 'error: Alternative `unchanged` has not been provided' "$work/receipt.log"
echo 'caught acknowledgement without publication'
