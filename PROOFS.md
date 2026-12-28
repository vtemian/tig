# What Tig proves

The [Rattle kernel](src/main.rt) checks object rows, decides publication,
resolves individual paths and reconstructs refs from a sealed journal.
Its total functions have [AnTT contracts](specs/Lib.antt), including loop
[invariants](proofs/Invariants.antt) for arbitrary finite input slices.
The proof starts at **decoded rows**. It ends at a state transition or
recovered answer in the [reference model](DESIGN.md).

## Representation

* The immutable object index maps a complete address to a typed payload.
  A codec supplies the digest of each payload, its kind, its bucket slot,
  the ordered parent pair and a list of tagged child addresses. Zero
  denotes absence. For buckets each tag is the path hash slot. For
  snapshots it is the slot naming the bucket. A blob has no children.
* The global journal is ordered newest first for proof and recovery.
  Each entry contains a command `(ref, expected, next)`, an observation
  of the object at next `(kind, first, second, bucket count)` and a frame
  `(sequence, previous seal, seal, calculated seal)`. The adapter supplies
  previous from the immediately older row. The calculated seal is the
  typed digest of the canonical encoding of previous and the command.
  A separate durable marker holds the latest sequence and seal.
* The model projects the journal onto any ref as pairs of expected and
  next IDs. Its replay starts from absence, checks expectations in
  chronological order and returns a tip or failure. A successful update
  requires the previous head as first parent. A new ref requires an
  earlier publication of its origin, except for the empty main genesis.
  Ref deletion, reset and object collection are absent.

## Machine-checked laws

| Source | Result |
| --- | --- |
| [Storage](proofs/Storage.antt) | A successful object check binds the key to the calculated digest and checks shape and typed links. An occupied key can only reuse the original bytes. |
| [Graph](proofs/Graph.antt) | Resolve each decoded child address in the object map. `scan` and `rescan` relate all row checks to hash and link closure. `batch` preserves that invariant and every occupied map entry across staged writes. |
| [Journal](proofs/Journal.antt) | Check sequence and seals, CAS, required result ID, genesis and parentage. `valid` instantiates the reference event predicate with concrete target lookups. `append` preserves audit and leaves other heads unchanged. |
| [Disk](proofs/Disk.antt) | `commit` joins batch and journal preservation. `parents` locates an introduction with every nonzero parent already published. `sound` and `restart` give both directions between successful scans and a consistent nonempty store under faithful decoding and enumeration. |
| [Crash](proofs/Crash.antt) | `survived` proves that every finite continuation after a receipt retains its event, preserves the object map at acknowledgement, passes recovery and has a first-parent chain from the receipt to the latest tip. |
| [Model bridge](proofs/Lib.antt) | `refinement` and `post-crash` equate recovered heads with reference replay for every ref, including absent names. `retry` rejects a competing proposal against the superseded value. Path laws cover one-sided edits, equal edits and conflicting changes. |

The initial empty map and log satisfy `Consistent`. The first accepted
proposal must create genesis. For a live writer the two indexed queries
for head and earlier publication must equal the corresponding folds
over the prior log. An accepted guard can be erased when replaying a
durable entry. A waiting stale writer gets a conflict. No fairness or
progress guarantee follows from these safety laws.

The crash model exposes either the old state or the entire new map,
event and tail. A rejection or crash before commit can leave the old
state. An applied transaction can lose its response. Only an applied
transaction can return a receipt. The induction derives receipt retention
from these step rules. Replacing an entire database with a valid older
copy falls outside those rules and can pass recovery.

## Trusted boundary

1. **Bytes and queries.** [Python](tigstore/objects.py) decodes canonical
   UTF-8 keys and JSON, supplies SHA-256 and slot calculations, and maps
   addresses to rows. Assume deterministic decoding and collision-free
   names on this workload. `Bound`, `Digests` and `Exact` express the
   target lookup, seal oracle and complete snapshot enumeration. Recovery
   also requires exactly one check per stored object in the same read
   transaction. Normal writes start from a valid store. They can miss
   unrelated pre-existing damage.
2. **Transport.** The [adapter](tigstore/kernel.py) interns full strings
   and typed bytes by equality for each invocation, with 0 for absence
   and 1 for main. IDs may be renumbered between calls. Assume those
   local names preserve identity and equality and that the adapter sends
   the intended words and consumes the matching answers. The little-endian
   u64 protocol, allocation, I/O, dispatch and executable selection are
   outside the functional proof. Empty input prints the historical test
   vector. Runtime decisions use the binary protocol. A failed process or
   wrong output length aborts the operation.
3. **Application.** The [writer](tigstore/repo.py) stages only blobs,
   buckets and the proposed tip, applies exactly the checked insertions,
   appends one event and updates the marker under BEGIN IMMEDIATE. Assume
   correct SQL effects, serialized writers and acknowledgement only
   after commit. [Merge](tigstore/merge.py) base selection, complete path
   traversal, edit application, CLI output and the SQLite implementation
   are unproved. Direct SQL or low-level object writes can violate these
   assumptions.
4. **Machine.** Trust the pinned research compiler, AnTT, libraries,
   bootstrap inputs, execution platform and the upstream
   [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
   Assume SQLite rollback journaling with synchronous EXTRA, working
   locks and a local filesystem and device honoring flushes and barriers.
   No theorem verifies SQLite, QEMU, hardware or power-loss durability.

### Optimized writer

The [profiled adapter](PROFILING.md) starts a fresh kernel before
requesting the lock. The process waits for input. The writer reads the
head, journal, tail and object observations in the transaction. It sends
the preflight, child-first object checks and publication request together,
resolving the target against the proposed rows before inserting anything.
A stale request takes a preflight-only path. Merge planning still uses
its own path decisions. Every successful write requires every relevant
answer and a successful commit.

Before writer admission, the adapter may compute a bucket slot from
its bytes. It looks up addresses and kinds again inside the transaction
and reuses the slot only for a bucket with exactly equal bytes. It never
caches authorization. [Adapter tests](tests/test_batch.py) compare split
and combined replies, reject extra staged snapshots and exercise failed
children, changed bytes and superseded heads. These checks cover trusted
Python behavior empirically. The proof boundary remains decoded rows.

## Reproduce

Use x86-64 Linux with AVX2, GCC, rustup and Bazelisk available as bazel.
The [upstream build](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md)
is expensive. From the Tig checkout use a fresh sibling directory.

```sh
git clone https://github.com/anthropics/rattle.git ../rattle
git -C ../rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd ../rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd ../rattle/rattle && ./bootstrap.sh)
make proof
make test
make evidence
```

For ARM64 tests, transfer the trusted Linux verdict executable from the
x86-64 build. Set `TIG_KERNEL` and `TIG_RUNNER` to absolute paths.

```sh
export TIG_KERNEL="$PWD/../kernel"
export TIG_RUNNER="$(command -v qemu-x86_64-static)"
export QEMU_CPU=max
make test
```

## Evidence

[Recorded digests](evidence/refinement.json) distinguish the measured
runtime at [100643b](https://github.com/vtemian/tig/tree/100643b283f19cef1f180c198b4dccbf2bb87e0d)
and the additional whole-state proofs at
[6473def](https://github.com/vtemian/tig/tree/6473def876a5920973a95dcd8bdfc863f6647107).
The Rattle implementation, contracts and CLI match. The executables have
different hashes. Use the corresponding run for each result.

The proof run used `git archive` of the kernel inputs and
[direct compiler commands](evidence/refined-commands.txt) with read-only
cached dependencies on x86-64 Linux. In those commands `rt` denotes the
pinned Rattle directory, `calls` the generated call table sources,
`inputs` the cached compiler, checked logic and libraries, and
`out/verified` the isolated extraction. Theorem used `--untracked` with
fresh outputs and explicit source hashes. Verdict linked the library
theorems with `--no-fallback`. There was no fresh bootstrap or clean
Bazel build. No added axioms, foreign implementations, unproved modules,
trial checks or proof holes were used. Inverting the first-parent
comparison [failed at the parentage contract](evidence/refined-negative.txt).

The [test revision](https://github.com/vtemian/tig/tree/51f1b524125d663ce34b599ae6db72eb226a9263)
passed five executable test groups and 26 tests on ARM64 Linux through
QEMU. These include seeded differential histories, races, resealed
invalid journals, a killed writer with a lost reply and corruption
checks. They provide empirical evidence. The [benchmarks](BENCHMARK.md)
measure behavior and costs separately. The [older record](evidence/proof.json)
documents the earlier decision-table prototype.

The [profile record](evidence/profile/manifest.json) pins the timed
executable from 6473def. All profile revisions have identical Rattle
source, specs and proofs. A fresh native theorem and no-fallback verdict
run on the extracted ddb5568 inputs used the same compiler and commands
above with `out/optimized` as the output directory. It passed and produced
a different executable digest. The final adapter and audit at
[3abfb23](https://github.com/vtemian/tig/tree/3abfb23cd33cd4e84c8d32d2cd0be20bcf4f5f17)
passed all five executable tests and 39 suite tests with this second
binary on Spark. No timing comparison mixes the two binaries.
