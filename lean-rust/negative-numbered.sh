#!/usr/bin/env bash
# Flip the guarded comparison in the numeric port only.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(realpath "${TIG_LEAN_OUT:-target/native}")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean -DwarningAsError=true Numbered.lean
sed 's/required != r.next then 3/required == r.next then 3/' Numbered.lean > "$work/Bad.lean"
grep -Fq 'required == r.next then 3' "$work/Bad.lean"
if (cd "$work" && lean Bad.lean > proof.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/proof.log"
grep -Fq 'guardEq' "$work/proof.log"
echo 'caught the inverted numeric guard in decision_exact'

# Assign the next unused token one past the slot actually appended.
lean -DwarningAsError=true Intern.lean
sed 's/then some a.names.length else/then some (a.names.length + 1) else/' Intern.lean > "$work/BadIndex.lean"
grep -Fq 'then some (a.names.length + 1) else' "$work/BadIndex.lean"
if (cd "$work" && lean BadIndex.lean > index.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/index.log"
grep -Fq 'miss : a.lookup key = none' "$work/index.log"
echo 'caught the incorrect slot in the forward and reverse lookup proof'

# A correct forward map must not mask a wrong read from the reverse table.
lean -DwarningAsError=true Reachable.lean
sed 's/let name ← a.names\[i\]?/let name ← a.names[i+1]?/' Reachable.lean > "$work/BadRead.lean"
grep -Fq 'let name ← a.names[i+1]?' "$work/BadRead.lean"
if (cd "$work" && lean BadRead.lean > read.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/read.log"
grep -Fq 'b.names[a.code key + 1]?' "$work/read.log"
echo 'caught the off-by-one object lookup in Source.read'

# A parent must select the intrinsic slot decoded from the bucket.
lean -DwarningAsError=true Edges.lean
sed 's/e.1 == e.2.2$/e.1 != e.2.2/' Edges.lean > "$work/BadEdge.lean"
grep -Fq 'e.1 != e.2.2' "$work/BadEdge.lean"
if (cd "$work" && lean BadEdge.lean > edge.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/edge.log"
grep -Fq '⊢ False' "$work/edge.log"
echo 'caught the inverted child slot comparison in Root.valid'

# A collision must not be reported as a successful reuse.
lean -DwarningAsError=true Storage.lean
sed 's/else if old == proposed then 1 else 0/else if old == proposed then 1 else 1/' Storage.lean > "$work/BadStorage.lean"
grep -Fq 'old == proposed then 1 else 1' "$work/BadStorage.lean"
if (cd "$work" && lean BadStorage.lean > storage.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/storage.log"
grep -Fq 'eq : ¬old = raw' "$work/storage.log"
echo 'caught false reuse of unequal object bytes in decision_exact'

# Break the numeric fold without changing the prior single-stage proof.
lean -DwarningAsError=true Installations.lean
sed 's/(a.code (address p.2)) (body p.2)/(a.code (address p.2) + 1) (body p.2)/' \
    Installations.lean > "$work/BadInstall.lean"
grep -Fq '(a.code (address p.2) + 1)' "$work/BadInstall.lean"
if (cd "$work" && lean BadInstall.lean > install.log 2>&1); then exit 1; fi
grep -Fq 'error: unsolved goals' "$work/install.log"
grep -Fq 'nz : a.code p.fst ≠ 0' "$work/install.log"
grep -Fq '⊢ False' "$work/install.log"
echo 'caught a shifted calculated key in the numeric installation sequence'

# Promote the live image before sync, and keep the old one after sync.
lean -DwarningAsError=true NumericSessions.lean
sed 's/if sync then next else db.1/if sync then db.1 else next/' \
    NumericSessions.lean > "$work/BadSync.lean"
grep -Fq 'if sync then db.1 else next' "$work/BadSync.lean"
if (cd "$work" && lean BadSync.lean > sync.log 2>&1); then exit 1; fi
grep -Fq 'error: Application type mismatch' "$work/sync.log"
grep -Fq 'And.intro ih.left' "$work/sync.log"
grep -Fq 'And.intro next' "$work/sync.log"
echo 'caught inversion of the object sync condition in Changes.exact'
