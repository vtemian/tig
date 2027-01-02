#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# An unrelated read cannot witness the snapshot named by the journal.
lean -DwarningAsError=true Reach.lean
sed 's/rs = true → Root dir t id)/rs = true → Root dir t "")/' Reach.lean > "$work/Bad.lean"
grep -Fq 'rs = true → Root dir t "")' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > errors 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/errors"
grep -Fxq '  TreeBacked f ""' "$work/errors"
grep -Fxq '  TreeBacked f r.next' "$work/errors"
echo 'caught a scan of the wrong published object'

# Certifying paths instead of blob IDs must break cache hits and the
# handoff from the inner loop to the checked bucket.
lean -DwarningAsError=true Scan.lean
sed 's/(fun p => Blob dir t p.2)/(fun p => Blob dir t p.1)/' Scan.lean > "$work/BadHit.lean"
grep -Fq '(fun p => Blob dir t p.1)' "$work/BadHit.lean"
if (cd "$work" && lean BadHit.lean > hits 2>&1); then exit 1; fi
grep -Fxq '  item.snd ∈ a.blobs' "$work/hits"
grep -Fxq '  item.fst ∈ a.blobs' "$work/hits"
grep -Fq 'x ∈ items → Blob dir t x.fst' "$work/hits"
grep -Fq 'p ∈ items → Blob dir t p.snd' "$work/hits"
echo 'caught a path substituted for the blob ID on hits and fresh reads'
