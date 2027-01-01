#!/usr/bin/env bash
# Change only the absence rule in the proposed input contract.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Probed.lean
sed 's/batch.lookup key = none → f.errno = 2 →/batch.lookup key = none → f.errno = 13 →/' \
    Probed.lean > "$work/BadErrno.lean"
grep -Fq 'batch.lookup key = none → f.errno = 13 →' "$work/BadErrno.lean"
if (cd "$work" && lean BadErrno.lean > proof.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/proof.log"
grep -Fq 'Probed.missing f valid cache absent' "$work/proof.log"
grep -Fq 'f.errno = 13' "$work/proof.log"
grep -Fq 'f.errno = 2' "$work/proof.log"
echo 'caught EACCES substituted for ENOENT on the exact object open'

# A successful write of zero bytes on a nonempty request is EIO.
lean -DwarningAsError=true Terminal.lean
sed 's/out.errno = 5/out.errno = 0/' Terminal.lean > "$work/BadTerminal.lean"
grep -Fq 'out.errno = 0))' "$work/BadTerminal.lean"
if (cd "$work" && lean BadTerminal.lean > terminal.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/terminal.log"
grep -Fq 'errno := 5' "$work/terminal.log"
grep -Fq '}.errno = 0' "$work/terminal.log"
echo 'caught success substituted for EIO on a non-progressing write'

# Swap the prior tokens for insertion and reuse in the candidate projection.
lean -DwarningAsError=true Candidates.lean
sed 's/if x.reused then key else 0/if x.reused then 0 else key/' Candidates.lean > "$work/BadTrial.lean"
grep -Fq 'if x.reused then 0 else key' "$work/BadTrial.lean"
if (cd "$work" && lean BadTrial.lean > trial.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/trial.log"
grep -Fxq 'case false' "$work/trial.log"
grep -Fxq 'case true' "$work/trial.log"
grep -Fq 'ok : Ran dir x' "$work/trial.log"
echo 'caught inversion of reuse and insertion for a staged candidate'

# Stage an empty bucket and omit a nonempty one in the trace contract.
lean -DwarningAsError=true TreeTrials.lean
sed 's/if p.2.isEmpty then none else some/if !p.2.isEmpty then none else some/' \
    TreeTrials.lean > "$work/BadTree.lean"
grep -Fq 'if !p.2.isEmpty then none else some' "$work/BadTree.lean"
if (cd "$work" && lean BadTree.lean > tree.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/tree.log"
grep -Fq 'empty : items = []' "$work/tree.log"
grep -Fq 'more [bucket items]' "$work/tree.log"
echo 'caught inversion of empty bucket staging'

# A candidate snapshot must equal the proposed new head.
lean -DwarningAsError=true Permit.lean
sed 's/x.key != next/x.key == next/' Permit.lean > "$work/BadPermit.lean"
grep -Fq 'x.key == next' "$work/BadPermit.lean"
if (cd "$work" && lean BadPermit.lean > permit.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/permit.log"
grep -Fq 'wrong : x.key ≠ e.next' "$work/permit.log"
grep -Fq '⊢ row x = 0' "$work/permit.log"
grep -Fq 'ran : Trial.Ran dir x' "$work/permit.log"
echo 'caught inversion of the root ID requirement in authorization'

# Skip the immediate successor when numbering the publication.
lean -DwarningAsError=true Checked.lean
sed 's/e.seq = past.length + 1/e.seq = past.length + 2/' Checked.lean > "$work/BadFields.lean"
grep -Fq 'e.seq = past.length + 2' "$work/BadFields.lean"
if (cd "$work" && lean BadFields.lean > fields.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/fields.log"
grep -Fq 'p.prior.rows.reverse).length + 1' "$work/fields.log"
grep -Fq 'congrArg Nat.succ seq' "$work/fields.log"
echo 'caught a skipped sequence number in the publication frame'

# A readable object under the wrong digest is not a missing file.
lean -DwarningAsError=true Decoded.lean
sed 's/e = "object digest mismatch"/e = "missing object"/' Decoded.lean > "$work/BadDecode.lean"
grep -Fq 'address raw ≠ id ∧ e = "missing object"' "$work/BadDecode.lean"
if (cd "$work" && lean BadDecode.lean > decode.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/decode.log"
grep -Fq '"object digest mismatch" = "missing object"' "$work/decode.log"
echo 'caught missing object substituted for a digest mismatch'

# Ask the tree for a literal path instead of its bucket slot.
lean -DwarningAsError=true Prefetch.lean
sed 's/tree.lookup (slot x.1)/tree.lookup x.1/' Prefetch.lean > "$work/BadFetch.lean"
grep -Fq 'filterMap fun x => tree.lookup x.1' "$work/BadFetch.lean"
if (cd "$work" && lean BadFetch.lean > fetch.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch: After simplification' "$work/fetch.log"
grep -Eq 'List.lookup path[^ ]* tree = some key' "$work/fetch.log"
echo 'caught path substituted for the slot in prefetch'

lean -DwarningAsError=true StoreInput.lean
sed 's/if used then n else 0/if used then 0 else n/' StoreInput.lean > "$work/BadPrior.lean"
grep -Fq 'if used then 0 else n' "$work/BadPrior.lean"
if (cd "$work" && lean BadPrior.lean > prior.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/prior.log"
grep -Fq 'after := after }.reused = true then 0' "$work/prior.log"
grep -Fq 'else (d.intern (utf8 key)).snd.code key' "$work/prior.log"
echo 'caught a reused object marked as newly staged'

lean -DwarningAsError=true DirectoryInput.lean
sed 's/(.ask ⟨.close,dir,\[\]⟩/(.ask ⟨.close,dir+1,[]⟩/' DirectoryInput.lean > "$work/BadClose.lean"
grep -Fq '(.ask ⟨.close,dir+1,[]⟩' "$work/BadClose.lean"
if (cd "$work" && lean BadClose.lean > close.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/close.log"
grep -Fq 'Script.call Op.close dir' "$work/close.log"
grep -Fq 'op := Op.close, fd := dir + 1' "$work/close.log"
echo 'caught closing a different descriptor after parent sync failed'
