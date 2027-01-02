#!/usr/bin/env bash
# The accepted prefix comes before the pending buffer.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true PartialIO.lean
sed 's/bytesOut pre ++ unpack buf = q.bytes/unpack buf ++ bytesOut pre = q.bytes/' \
  PartialIO.lean > "$work/BadPartial.lean"
grep -Fq 'unpack buf ++ bytesOut pre = q.bytes' "$work/BadPartial.lean"
if (cd "$work" && lean BadPartial.lean > bad.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/bad.log"
grep -Fq 'bytesOut pre ++ unpack' "$work/bad.log"
grep -Fxq '  unpack buf ++ bytesOut pre = q.bytes' "$work/bad.log"
echo 'caught reordered accepted and pending buffers'

lean -DwarningAsError=true Received.lean
sed 's/unpack acc ++ buffer.take r.value.toNat/unpack acc ++ buffer.take (r.value.toNat + 1)/' \
  Received.lean > "$work/BadRead.lean"
grep -Fq 'buffer.take (r.value.toNat + 1)' "$work/BadRead.lean"
if (cd "$work" && lean BadRead.lean > read.log 2>&1); then exit 1; fi
grep -Fq 'Did not find an occurrence of the pattern' "$work/read.log"
grep -Fxq '  List.take r.value.toNat buffer' "$work/read.log"
grep -Fq 'bytesIn pre ++ List.take (r.value.toNat + 1) buffer' "$work/read.log"
echo 'caught consuming past the initialized read prefix'

lean -DwarningAsError=true Emitted.lean
sed 's/fd = 1 ∧/fd = 2 ∧/' Emitted.lean > "$work/BadEmit.lean"
grep -Fq 'fd = 2 ∧' "$work/BadEmit.lean"
if (cd "$work" && lean BadEmit.lean > emit.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/emit.log"
grep -Fxq '  1 = 2' "$work/emit.log"
echo 'caught checksum redirected to stderr'

lean -DwarningAsError=true Replacement.lean
sed 's/(⟨.sync,fd,\[\]⟩,sync),(⟨.close,fd,\[\]⟩,closed)/(⟨.close,fd,[]⟩,closed),(⟨.sync,fd,[]⟩,sync)/' \
  Replacement.lean > "$work/BadSync.lean"
grep -Fq '(⟨.close,fd,[]⟩,closed),(⟨.sync,fd,[]⟩,sync)' "$work/BadSync.lean"
if (cd "$work" && lean BadSync.lean > sync.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/sync.log"
grep -Fq 'Step.flush) close' "$work/sync.log"
grep -Fq 'op := Op.sync' "$work/sync.log"
echo 'caught closing a temporary file before sync'

lean -DwarningAsError=true OrderedInstall.lean
sed 's/Replacement.Installed dir "journal"/Replacement.Installed dir "pending"/' \
  OrderedInstall.lean > "$work/BadLeaf.lean"
grep -Fq 'Replacement.Installed dir "pending"' "$work/BadLeaf.lean"
if (cd "$work" && lean BadLeaf.lean > leaf.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/leaf.log"
grep -Fq 'replace "journal" p.bytes' "$work/leaf.log"
grep -Fq 'replace "pending" p.bytes' "$work/leaf.log"
echo 'caught a journal replacement targeting the pending file'

lean -DwarningAsError=true DispatchIO.lean
sed 's/Transfer.bytesOut prior ++ bytes/bytes ++ Transfer.bytesOut prior/' \
  DispatchIO.lean > "$work/BadDispatch.lean"
grep -Fq '= bytes ++ Transfer.bytesOut prior' "$work/BadDispatch.lean"
if (cd "$work" && lean BadDispatch.lean > dispatch.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/dispatch.log"
grep -Fq '= Transfer.bytesOut prior ++ bytes' "$work/dispatch.log"
grep -Fq '= bytes ++ Transfer.bytesOut prior' "$work/dispatch.log"
echo 'caught prepending a command reply to earlier output'

lean -DwarningAsError=true RootClaim.lean
sed 's/Exited t code ∧ Invoked given t code/Exited t 0 ∧ Invoked given t code/' \
  RootClaim.lean > "$work/BadClaim.lean"
grep -Fq 'Exited t 0 ∧ Invoked given t code' "$work/BadClaim.lean"
if (cd "$work" && lean BadClaim.lean > claim.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/claim.log"
grep -Fxq '  Exited t code' "$work/claim.log"
grep -Fxq '  Exited t 0' "$work/claim.log"
echo 'caught a guarantee claiming success for every exit'
