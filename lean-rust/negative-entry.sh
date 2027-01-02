#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

lean -DwarningAsError=true IRSafety.lean
sed 's/^      n ∈ saved → At table n/      n ∈ n::saved → At table n/' IRSafety.lean > "$work/ForgedCallback.lean"
grep -Fq 'n ∈ n::saved → At table n' "$work/ForgedCallback.lean"
if (cd "$work" && lean ForgedCallback.lean > ForgedCallback.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/ForgedCallback.log"
grep -Fq '∈ n✝ :: saved✝' "$work/ForgedCallback.log"
grep -Fq 'ih.right.right' "$work/ForgedCallback.log"
echo 'caught an indirect call to an unregistered closure'

lean -DwarningAsError=true EntryIR.lean
sed -e 's/CompilerCheck.bindings$/CompilerCheck.bindings.map fun p => if p.2 == "tig_call" then (p.1,"tig_wrong") else p/' \
  -e 's/1019 compiled = true/1019 compiled = false/' \
  -e '/^theorem main_safe/,$d' EntryIR.lean > "$work/BadSymbol.lean"
echo 'end Tig.IRSafety' >> "$work/BadSymbol.lean"
grep -Fq '"tig_wrong"' "$work/BadSymbol.lean"
grep -Fq 'check bindings 1019 compiled = false' "$work/BadSymbol.lean"
(cd "$work" && lean -DwarningAsError=true BadSymbol.lean)
echo 'checked rejection of an incorrect external symbol'

sed 's/| .partialApp n => .capture (resolve n)/| .partialApp _ => .capture rows.size/' EntryIR.lean > "$work/BadClosure.lean"
grep -Fq '| .partialApp _ => .capture rows.size' "$work/BadClosure.lean"
if (cd "$work" && lean BadClosure.lean > BadClosure.log 2>&1); then exit 1; fi
grep -Fq 'error: Tactic `decide` proved that the proposition' "$work/BadClosure.log"
grep -Fq 'check bindings 1019 compiled = true' "$work/BadClosure.log"
grep -Fq 'is false' "$work/BadClosure.log"
echo 'caught a captured target outside the table'

lean -DwarningAsError=true ClaimIO.lean
sed 's/| .returned code v => Ends given w code v/| .returned _ v => Ends given w 0 v/' ClaimIO.lean > "$work/LostResult.lean"
grep -Fq '| .returned _ v => Ends given w 0 v' "$work/LostResult.lean"
if (cd "$work" && lean LostResult.lean > LostResult.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/LostResult.log"
grep -Fq 'program.Runs t code' "$work/LostResult.log"
grep -Fq 'program.Runs t 0' "$work/LostResult.log"
grep -Fq 'Exited t 0' "$work/LostResult.log"
echo 'caught an exit clause discarding the status'

lean -DwarningAsError=true EntryClaim.lean
sed 's/mayPanic := false/mayPanic := true/' EntryClaim.lean > "$work/PermitPanic.lean"
grep -Fq 'mayPanic := true' "$work/PermitPanic.lean"
if (cd "$work" && lean PermitPanic.lean > PermitPanic.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/PermitPanic.log"
grep -Fq '(mainGuarantee w).mayPanic = false' "$work/PermitPanic.log"
grep -Fq '(mainGuarantee w).mayPanic = (tig args w).mayPanic' "$work/PermitPanic.log"
echo 'caught an entry contract allowing user panic'
