# What was checked

The [model](DESIGN.md) projects the log onto one ref, newest first. An event
is a pair of expected and next tokens. Zero stands for an absent ref. Each
successful transaction appends one event globally, so it extends exactly
one projection. This projection and single-writer serialization are
assumptions of the proofs about the database.

## Claims

The [Rattle kernel](src/main.rt) has three total functions. Each has an
AnTT postcondition for both its decision and the value of the resulting
slot. The [specifications](specs/Lib.antt) model tokens as natural numbers.
The [proofs](proofs/Lib.antt) include the following laws.

| Law | Meaning |
| --- | --- |
| immutable, occupied | Inserting at an occupied address never replaces the value. |
| independent, disjoint-values, overlapping | Each one-sided path change survives. Different changes on both sides conflict. Apply pointwise, with absence a value. |
| stale, dirty, competition | Reject stale or unclean proposals. After a successful change to a fresh tip, the same expectation cannot win again immediately. |
| commit, prefix-valid | An accepted legal event preserves validity. Every older prefix of a valid log is valid. |
| acknowledged, ancestry | Every extension contains the acknowledged event, with a chain of legal edges from its snapshot to the later tip. |
| recovery, crash, reject-gap | Replay from absence reconstructs the tip of a valid retained prefix. A mismatched next expectation fails. |
| merge-labels, ref-labels | Local equality-class renaming preserves merge and publication decisions. |

The predicate `legal` is a parameter. To infer first-parent reachability,
instantiate it with a relation requiring a valid new snapshot, with its
first parent equal to the old nonzero tip for updates. The adapter must
establish legality. The crash law permits losing any suffix. Combining
it with acknowledged membership **requires** that durable storage never
loses an acknowledged event. No theorem forces a disk to honor a flush.

## Executable boundary

A call sees at most three distinct IDs. The kernel enumerates representatives
and prints three decision rows. No digest is truncated. The adapter compares
complete IDs or typed bytes, looks up the action and applies it in SQLite.

* Merge uses base 0 and labels for ours and theirs in order of appearance.
  Row index is 3 × ours + theirs. Zero means conflict, 1 keeps ours, 2 takes theirs.
* Insert uses 2 × occupied + identical. Zero rejects, 1 reuses, 2 inserts.
* Publish uses 2 × mismatch + clean. Only 1 accepts. Replay uses this same row.

The [table](tigstore/decisions.txt) lets ARM64 execute these decisions.
Formatting, enumeration, indexing and applying them are tested separately.
The output protocol of main has no functional proof. No proof covers the
Python adapter, path iteration, whole-tree merge, DAG traversal, event
encoding, object closure, hashing, SQLite or physical durability. The
seeded model test, CLI races, SIGKILL tests and Git comparisons are empirical.

## Reproduce

Use a trusted x86-64 Linux AVX2 environment with GCC, rustup and Bazelisk
available as bazel. Bootstrap is expensive. See the [build guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md)
and [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

```sh
git clone https://github.com/anthropics/rattle.git ../rattle
git -C ../rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd ../rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd ../rattle/rattle && ./bootstrap.sh)
make proof
make test
```

[Recorded hashes and stdout](evidence/proof.json) distinguish the benchmark
kernel and the later stronger contracts. Both emitted the same table.
The recorded runs used the compiler's [direct commands](evidence/commands.txt)
with read-only cached dependencies. No fresh bootstrap or clean Bazel build
was performed. In that transcript, `rt` is the upstream Rattle folder,
`calls` the generated call table source folder, `inputs` the external
Rattle Bazel output directory and `out/r4bb5479` a new extraction of the
three Tig input directories. The command lines are relative to that layout.
Theorem used `--untracked` as in upstream's Bazel rules, so freshness relies
on isolated outputs and explicit source hashes. Verdict linked the standard
library theorems with fallback disabled. No foreign code, extra axioms,
unproved modules, trial checks or proof holes were used for acceptance.
As a [negative control](evidence/negative.txt), changing the immutable law
to require the new value instead of the old one failed at the theorem step.

These are results under the research preview's trusted base, including its
front end, AnTT, semantics, machine assumptions, bootstrap and cached inputs.
The test host ran Linux 6.8. Upstream models Linux 6.18 behavior. Neither the
hashes nor successful execution demonstrate machine-model equivalence.
