#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true DecisionAt.lean
sed 's/Decision row.name row.expected later/Decision row.name row.next later/' \
  DecisionAt.lean > "$work/BadRetry.lean"
grep -Fq 'Decision row.name row.next later' "$work/BadRetry.lean"
if (cd "$work" && lean BadRetry.lean > retry.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/retry.log"
grep -Fxq '  utf8 row.next = utf8 row.next' "$work/retry.log"
grep -Fxq '  utf8 row.expected = utf8 row.next' "$work/retry.log"
echo 'caught a conflict claim on the new ID'

lean -DwarningAsError=true GenesisDecision.lean
sed 's/GenesisCode b dir pending before review p.target 1/GenesisCode b dir pending before review p.target 0/' \
  GenesisDecision.lean > "$work/BadGenesis.lean"
grep -Fq 'GenesisCode b dir pending before review p.target 0' "$work/BadGenesis.lean"
if (cd "$work" && lean BadGenesis.lean > genesis.log 2>&1); then exit 1; fi
grep -Fq 'expected result type of cast' "$work/genesis.log"
grep -Fq 'dir pending before review p.target 0' "$work/genesis.log"
grep -Fxq '  code View.blank row p.target none = 1' "$work/genesis.log"
echo 'caught a recorded genesis authorized by a refusal'

lean -DwarningAsError=true ConflictFiles.lean
sed 's/Tx.Readback f y q right/Tx.Readback f x q right/' ConflictFiles.lean > "$work/BadFile.lean"
grep -Fq 'Tx.Readback f x q right' "$work/BadFile.lean"
if (cd "$work" && lean BadFile.lean > file.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/file.log"
grep -Fxq '  Tx.Readback f y q z' "$work/file.log"
grep -Fxq '  Tx.Readback f x q z' "$work/file.log"
echo 'caught a conflict evaluated against the same parent twice'

lean -DwarningAsError=true EditRejection.lean
sed 's/required ≠ key/required = key/' EditRejection.lean > "$work/BadGuard.lean"
grep -Fq 'required = key' "$work/BadGuard.lean"
if (cd "$work" && lean BadGuard.lean > guard.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/guard.log"
grep -Fxq '  required ≠ key' "$work/guard.log"
grep -Fxq '  required = key' "$work/guard.log"
echo 'caught a conflict claim on the exact requested target'

lean -DwarningAsError=true PatchStage.lean
sed 's/Rejected answer out exit e 1/Rejected answer out exit e 3/' PatchStage.lean > "$work/BadPatch.lean"
grep -Fq 'Rejected answer out exit e 3' "$work/BadPatch.lean"
if (cd "$work" && lean BadPatch.lean > patch.log 2>&1); then exit 1; fi
grep -Fxq '  Ordinary.parse op data e bad' "$work/patch.log"
grep -Fxq '  (Planning.failed_blob fail).right.right' "$work/patch.log"
grep -Fxq '  status e = 1' "$work/patch.log"
grep -Fxq '  status e = 3' "$work/patch.log"
echo 'caught a conflict claim on malformed input and failed blob staging'

lean -DwarningAsError=true MergeStage.lean
sed 's/Mismatch dir v id other g/Mismatch dir v id other none/' MergeStage.lean > "$work/BadMerge.lean"
grep -Fq 'Mismatch dir v id other none' "$work/BadMerge.lean"
if (cd "$work" && lean BadMerge.lean > merge.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/merge.log"
grep -Fxq '  Mismatch dir v id other g [] changes tail' "$work/merge.log"
grep -Fxq '  Mismatch dir v id other none [] changes tail' "$work/merge.log"
echo 'caught a mismatched guard with the request erased'

lean -DwarningAsError=true CliPreflight.lean
sed 's/answer = .ok (Existing.reply v)/answer = .ok []/' CliPreflight.lean > "$work/BadAudit.lean"
grep -Fq 'answer = .ok []' "$work/BadAudit.lean"
if (cd "$work" && lean BadAudit.lean > audit.log 2>&1); then exit 1; fi
grep -Fq 'error: Type mismatch' "$work/audit.log"
grep -Fq 'answer = Except.ok (WireMaps.object' "$work/audit.log"
grep -Fxq '  answer = Except.ok []' "$work/audit.log"
echo 'caught a blank reply instead of the recovered reference map'
