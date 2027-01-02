#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

# Misclassify a validated bucket edge as a blob.
lean -DwarningAsError=true CheckPrefixes.lean
sed 's/fun tag => (tag,2,tag)/fun tag => (tag,1,tag)/' CheckPrefixes.lean > "$work/BadEdge.lean"
grep -Fq 'fun tag => (tag,1,tag)' "$work/BadEdge.lean"
if (cd "$work" && lean BadEdge.lean > edge.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/edge.log"
grep -Fxq 'tag : Slots.parse (utf8 key) = some (slotNumber key)' "$work/edge.log"
grep -Fxq '⊢ False' "$work/edge.log"
echo 'caught a blob substituted for the checked bucket kind'

# The blob cache uses the ID, even when two paths share one file.
lean -DwarningAsError=true ScanVisits.lean
sed 's/if a.blobs.contains item.2 then/if a.blobs.contains item.1 then/' ScanVisits.lean > "$work/BadBlob.lean"
grep -Fq 'if a.blobs.contains item.1 then' "$work/BadBlob.lean"
if (cd "$work" && lean BadBlob.lean > blob.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rewrite` failed' "$work/blob.log"
grep -Fq 'if a.blobs.contains item.fst = true then' "$work/blob.log"
grep -Fq 'if a.blobs.contains item.snd = true then pure a' "$work/blob.log"
echo 'caught a blob cache keyed by path instead of ID'

# The historical scan consumes target IDs, including superseded values.
lean -DwarningAsError=true AuditTrace.lean
sed 's/unique (v.log.map Event.next)/unique (v.log.map Event.name)/' AuditTrace.lean > "$work/BadRoots.lean"
grep -Fq 'unique (v.log.map Event.name)' "$work/BadRoots.lean"
if (cd "$work" && lean BadRoots.lean > roots.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/roots.log"
grep -Fxq '⊢ e.next = e.name' "$work/roots.log"
echo 'caught branch names substituted for historical snapshot IDs'

# The order inside each JSON field matters even with identical keys.
lean -DwarningAsError=true WireAnswer.lean
sed 's/quote p.1 ++ 58 :: quote p.2/quote p.2 ++ 58 :: quote p.1/' WireAnswer.lean > "$work/BadJson.lean"
grep -Fq 'quote p.2 ++ 58 :: quote p.1' "$work/BadJson.lean"
if (cd "$work" && lean BadJson.lean > json.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `rfl` failed' "$work/json.log"
grep -Fxq '⊢ jsonObject v.refs =' "$work/json.log"
grep -Fq 'quote p.snd ++ 58 :: quote p.fst' "$work/json.log"
echo 'caught keys and values exchanged in recovery JSON'

# Diagnostics must not contaminate the command output.
lean -DwarningAsError=true TraceFailure.lean
sed 's/emit 2 (line (utf8 e)) 1/emit 1 (line (utf8 e)) 1/' TraceFailure.lean > "$work/BadFd.lean"
grep -Fq 'emit 1 (line (utf8 e)) 1' "$work/BadFd.lean"
if (cd "$work" && lean BadFd.lean > fd.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/fd.log"
grep -Fxq '⊢ emit 2 (line (utf8 e)) 1 = emit 1 (line (utf8 e)) 1' "$work/fd.log"
echo 'caught stderr redirected to stdout'

lean -DwarningAsError=true Planning.lean
sed 's/t = \[\] ∧ out = .error "conflict"/t = [] ∧ out = .error "invalid publication"/' \
  Planning.lean > "$work/BadGuard.lean"
grep -Fq 'out = .error "invalid publication"' "$work/BadGuard.lean"
if (cd "$work" && lean BadGuard.lean > guard.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/guard.log"
grep -Fq 't = [] ∧ out = Except.error "conflict"' "$work/guard.log"
grep -Fq 't = [] ∧ out = Except.error "invalid publication"' "$work/guard.log"
echo 'caught guard rejection reported as invalid publication'

lean -DwarningAsError=true CandidateNames.lean
sed 's/(prior ++ checked)/(checked ++ prior)/' CandidateNames.lean > "$work/BadPrior.lean"
grep -Fq '(checked ++ prior)' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/prior.log"
grep -Fq '++ List.map (fun x => some x.key) prior' "$work/prior.log"
echo 'caught new candidates prepended to the earlier batch'

lean -DwarningAsError=true ReplayCursor.lean
sed 's/(ids ++ \[r.next\])/(r.next :: ids)/' ReplayCursor.lean > "$work/BadOrder.lean"
grep -Fq '(r.next :: ids)' "$work/BadOrder.lean"
if (cd "$work" && lean BadOrder.lean > order.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/order.log"
grep -Fq '(put table r) (ids ++ [r.next]) (t ++ u)' "$work/order.log"
grep -Fq '(put table r) (r.next :: ids) (t ++ u)' "$work/order.log"
echo 'caught reversed target insertion order during replay'
