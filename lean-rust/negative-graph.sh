#!/usr/bin/env bash
# An absent child cannot meet the blob-kind requirement.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Logical.lean
sed 's/if b = 0 then 0 else/if b = 0 then 1 else/' Logical.lean > "$work/BadGraph.lean"
grep -Fq 'if b = 0 then 1 else' "$work/BadGraph.lean"
if (cd "$work" && lean BadGraph.lean > bad.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/bad.log"
grep -Fq 'ok : check c db i b ≠ 0' "$work/bad.log"
grep -Fq 'gone : db x.snd = 0' "$work/bad.log"
grep -Fxq '⊢ False' "$work/bad.log"
echo 'caught a missing graph child mistaken for a blob'

# Physical availability alone cannot make a snapshot visible.
lean -DwarningAsError=true Layers.lean
sed 's/(fun i => occurs i rs)/(fun i => occurs i rs || has i)/' Layers.lean > "$work/BadLayers.lean"
grep -Fq 'occurs i rs || has i' "$work/BadLayers.lean"
if (cd "$work" && lean BadLayers.lean > layer.log 2>&1); then exit 1; fi
grep -Fq '⊢ occurs i rs = true' "$work/layer.log"
grep -Fq 'index (fun x => x == 7) orphan [] 7 == 0' "$work/layer.log"
grep -Fq 'did not evaluate to `true`' "$work/layer.log"
echo 'caught a visible unlisted snapshot in the logical index'

# Look up a different byte string for the digest of the same file.
lean -DwarningAsError=true Reconstructed.lean
sed 's/a.lookup (utf8 (address raw))/a.lookup (utf8 (address raw) ++ [0])/' \
  Reconstructed.lean > "$work/BadIndex.lean"
grep -Fq 'a.lookup (utf8 (address raw) ++ [0])' "$work/BadIndex.lean"
if (cd "$work" && lean BadIndex.lean > index.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/index.log"
grep -Fxq '⊢ (a.lookup (utf8 (address raw) ++ [0])).getD 0 = a.code id' "$work/index.log"
echo 'caught a changed digest key in the numeric codec'

# Physical reuse only permits a different prior when the slot is absent.
lean -DwarningAsError=true Granted.lean
sed 's/db k = 0 → Prepared/db k ≠ 0 → Prepared/' Granted.lean > "$work/BadReuse.lean"
grep -Fq 'db k ≠ 0 → Prepared' "$work/BadReuse.lean"
if (cd "$work" && lean BadReuse.lean > reuse.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/reuse.log"
grep -Fq 'prior := 0, proposed := b' "$work/reuse.log"
grep -Fq 'prior := db k, proposed := b' "$work/reuse.log"
echo 'caught physical reuse overriding an occupied logical slot'

# All paths in an empty bucket align vacuously, but it is never valid.
lean -DwarningAsError=true Slots.lean
sed 's/!xs.isEmpty \&\& xs.all/xs.all/' Slots.lean > "$work/BadSlots.lean"
grep -Fq 'def fits (n : Nat) (xs : Items) := xs.all' "$work/BadSlots.lean"
if (cd "$work" && lean BadSlots.lean > slots.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rfl` failed' "$work/slots.log"
grep -Fq '⊢ (check n [] == 1) = fits n []' "$work/slots.log"
echo 'caught slot validation allowing empty buckets'

# Losing the body token on insertion must break the new binding.
lean -DwarningAsError=true Reserving.lean
sed 's/write (a.codec g) db (a.code key) (a.code key)$/write (a.codec g) db (a.code key) 0/' \
  Reserving.lean > "$work/BadBody.lean"
grep -Fq 'write (a.codec g) db (a.code key) 0' "$work/BadBody.lean"
if (cd "$work" && lean BadBody.lean > body.log 2>&1); then exit 1; fi
grep -Fq 'could not unify the conclusion of `Storage.lookup`' "$work/body.log"
grep -Fxq '  next a g db x.key (a.code x.key) = a.code x.key' "$work/body.log"
echo 'caught a reservation discarding the body token'
