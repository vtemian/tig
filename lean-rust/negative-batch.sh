#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Misclassify a freshly staged blob as a bucket.
lean -DwarningAsError=true Prefixes.lean
sed 's/Permit.Layout := ⟨raw,1,0,\[\]⟩/Permit.Layout := ⟨raw,2,0,[]⟩/' \
  Prefixes.lean > "$work/BadBlob.lean"
grep -Fq 'Permit.Layout := ⟨raw,2,0,[]⟩' "$work/BadBlob.lean"
if (cd "$work" && lean BadBlob.lean > blob.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/blob.log"
grep -Fxq 'decoded : a.decode x.raw = { kind := 1 }' "$work/blob.log"
grep -Fxq '⊢ False' "$work/blob.log"
echo 'caught a blob submitted as a bucket'

# A retained edge must use the exact ID returned by its reservation.
lean -DwarningAsError=true Origins.lean
sed 's/tree.lookup tag = some id$/tree.lookup tag = some (id ++ id)/' \
  Origins.lean > "$work/BadEdge.lean"
grep -Fq 'tree.lookup tag = some (id ++ id)' "$work/BadEdge.lean"
if (cd "$work" && lean BadEdge.lean > edge.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/edge.log"
grep -Fq 'congrArg some (Numbered.Trial.proposed ran).left' "$work/edge.log"
grep -Eq 'address \(bucket .+\) \+\+ address \(bucket .+\)' "$work/edge.log"
echo 'caught a different ID for a retained bucket'

# Authentication of a bucket also fixes the order of its entries.
lean -DwarningAsError=true EarlierLinks.lean
sed 's/items = entries ∧/items = entries.reverse ∧/' EarlierLinks.lean > "$work/BadOrder.lean"
grep -Fq 'items = entries.reverse ∧' "$work/BadOrder.lean"
if (cd "$work" && lean BadOrder.lean > order.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/order.log"
grep -Fxq '  items = items.reverse' "$work/order.log"
echo 'caught a reversed bucket in a later image'

# The declared edge must agree with the child in the preceding index.
lean -DwarningAsError=true SlotPrefix.lean
sed 's/pathSlot e.1,1,0/pathSlot e.1,2,0/' SlotPrefix.lean > "$work/BadChild.lean"
grep -Fq 'pathSlot e.1,2,0' "$work/BadChild.lean"
if (cd "$work" && lean BadChild.lean > child.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/child.log"
grep -Fq '(pathSlot p.fst, 1, 0)) items = List.map (fun e => (pathSlot e.fst, 2, 0)) items' "$work/child.log"
echo 'caught a bucket edge with an incorrect child type'

# The intrinsic tag of a bucket cannot be replaced by zero.
lean -DwarningAsError=true TreePrefix.lean
sed 's/slotNumber e.1,2,slotNumber e.1/slotNumber e.1,2,0/' TreePrefix.lean > "$work/BadTag.lean"
grep -Fq 'slotNumber e.1,2,0' "$work/BadTag.lean"
if (cd "$work" && lean BadTag.lean > tag.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/tag.log"
grep -Fxq '⊢ slotNumber e.fst = 0' "$work/tag.log"
echo 'caught a snapshot edge losing the bucket tag'
