# Tig 1 in Lean with a Rust host

Run [native.sh](native.sh) for the implementation in which **Lean executes
the full CLI**. It owns command parsing, JSON, SHA-256, snapshots, journal
replay, CAS, three-way merges, recovery, file installation order and exit
status. Rust implements the Linux operations that Lean requests through a
small C adapter. Both the Rattle product and the earlier Rust CLI remain
available independently.

The [coverage map](COVERAGE.md) connects the Lean theorems to the Rattle
contracts and records the assumptions for each comparison. The unchanged Rattle launcher at
the repository root still runs Rattle. Use a disposable repository under
the [same storage assumptions](../DESIGN.md).

## Build and try the executable Lean CLI

Use Linux, Lean 4.24.0 including `leanc`, a C compiler and Rust 1.96.0
with Cargo. The host uses the version of libc pinned in
[host/Cargo.lock](host/Cargo.lock). The build checks proofs before linking
the CLI. It compiles generated C with the release options in Lean's
`lean.mk` and disables strict aliasing for those translation units. Run `bash proof.sh` to check the Lean files independently.
The script enables Lean 4.24 module imports for the standard-library loop
proof in [StringLoop](StringLoop.lean). This flag only affects that proof
file. The CLI continues to use the standard UTF-8 implementation.

```sh
set -eu
cd lean-rust
./native.sh
bin="$PWD/target/native/tig"
db="$(mktemp -d)/demo"
t() { "$bin" -d "$db" "$@"; }
root=$(t init)
base=$(printf '%s' '{"README":"first"}' | t snapshot main "$root")
t branch worker "$base"
left=$(printf second | t put main "$base" README)
right=$(printf new | t put worker "$base" src/agent)
t branch candidate "$left"
approved=$(t merge candidate "$left" "$right")
tip=$(t merge main "$left" "$right" --require "$approved")
test "$tip" = "$approved"
test "$(t cat "$tip" src/agent)" = new
t ls "$tip"
t log main
t recover
```

All commands in `--help` work, including `rm`, `head` and binary `put`.
The default directory is `tig.db`. The two diagnostics `check-codec` and
`sha256` take no database option. Malformed commands exit 2. A conflict
exits 3 without publishing. On exit 1 or a lost response, use `log REF`
to locate the immediate successor of the expected ID and inspect its
contents. Later writes may already have moved the head again. See the
[API failure contract](../API.md#failures).

## Check the executable and its proofs

Run these commands from the checkout root after the build above. The
Linux fault tests require permission to trace a child with strace.
The cross-binary test starts 100 contending writers. Use an otherwise
available machine. Set `RATTLE` to the absolute path of the reference
Linux ELF or a launcher for that ELF.

```sh
set -eu
bin="$PWD/lean-rust/target/native/tig"
make -j1 TIG_KERNEL="$bin" TIG_RUNNER= ENGINES=tig test test-sync-errors
python3 lean-rust/arguments.py "$bin"
python3 lean-rust/digest.py "$bin"
./lean-rust/transfers.sh
python3 lean-rust/parity.py "${RATTLE:?set RATTLE}" "$bin"
./lean-rust/negative-native.sh
./lean-rust/negative-recovery.sh
./lean-rust/negative-readback.sh
./lean-rust/negative-patch.sh
./lean-rust/negative-retention.sh
./lean-rust/negative-log.sh
./lean-rust/negative-root.sh
./lean-rust/negative-argv.sh
./lean-rust/negative-graph.sh
./lean-rust/negative-walk.sh
./lean-rust/negative-merge.sh
./lean-rust/negative-access.sh
./lean-rust/negative-batch.sh
./lean-rust/negative-images.sh
./lean-rust/negative-sync.sh
./lean-rust/negative-power.sh
./lean-rust/negative-preflight.sh
./lean-rust/negative-outcome.sh
./lean-rust/negative-projection.sh
./lean-rust/negative-receipts.sh
./lean-rust/negative-history.sh
./lean-rust/negative-keys.sh
./lean-rust/negative-count.sh
./lean-rust/negative-compress.sh
./lean-rust/negative-scan.sh
./lean-rust/negative-paths.sh
./lean-rust/negative-query.sh
./lean-rust/negative-cat.sh
./lean-rust/negative-wire.sh
./lean-rust/negative-maps.sh
./lean-rust/negative-manifest.sh
./lean-rust/negative-footer.sh
./lean-rust/negative-journal.sh
./lean-rust/negative-transfers.sh
./lean-rust/negative-ir.sh
./lean-rust/negative-entry.sh
./lean-rust/negative-input.sh
./lean-rust/negative-stages.sh
./lean-rust/negative-duplicate.sh
./lean-rust/negative-numbered.sh
make -j1 TIG_KERNEL="$bin" TIG_RUNNER= ENGINES=tig \
    FILES=1024 BYTES=4096 WORKERS=100 REFS=1000 PROFILE=0 burst refs
```

[Main.lean](Main.lean) calls the interpreter in [Transport.lean](Transport.lean).
[transfers.sh](transfers.sh) injects interrupts, short reads and writes,
a zero write, terminal errors and a partial receipt after publication.
The native build links the Linux host and static Lean runtime with the
unused libuv initializer disabled. Otherwise its startup pipe write can
consume an injected failure intended for the CLI's first write.
[negative-native.sh](negative-native.sh) removes the merge guard in a
temporary copy, checks that the dispatch proof fails, and runs an
intentionally broken binary against the normal lost-receipt test. The
production binary is left in place. [negative-recovery.sh](negative-recovery.sh)
checks that weakening the readability premise and restricting recovery to
the newest root both break the proofs. It removes a superseded payload
in a disposable repository and confirms that the mutant reports success
while the original CLI rejects the damaged store.
[negative-readback.sh](negative-readback.sh) checks durable file
retention, rejects an incomplete batch after the directory sync and catches
a `cat` command that reads the latest version instead of the requested
historical binary payload.
[negative-patch.sh](negative-patch.sh) adds a spurious byte before hashing
each payload in a test build. The store passes recovery, but the staging
proof and exact `put` and `snapshot` readback checks reject the change.
[negative-retention.sh](negative-retention.sh) drops prior entries from
a dirty bucket while keeping its validation. Recovery and the new write
succeed. The retention proof fails and `cat` detects a missing sibling at
the new ID. The old ID still returns the sibling's bytes.

[negative-log.sh](negative-log.sh) breaks the packed reader's fallback.
It checks the proof failure and a false successful recovery when the
footer is truncated. It also checks a maximum 64-bit length with zero,
one and 262,144 available bytes under a 512 MiB virtual memory limit.
The packed parser checks bounds before slicing. Its list fallback in
[Fields.lean](Fields.lean) grows a buffer one available byte at a time
and can copy a truncated field before rejecting it. This keeps the
allocation proportional to the bytes present. Computing the remaining
list length at every field would repeatedly traverse the entire suffix.

[negative-root.sh](negative-root.sh) drops the
interpreter's result in `main`. Both the root proof and a malformed CLI
invocation detect the substituted success status. A separate mutation
substitutes a fabricated successful reply for the one returned by the
interpreter. The proof of request order must reject it. Another test
shifts the descriptor inside the transfer loop and requires the proof
of the individual calls to fail. [negative-argv.sh](negative-argv.sh)
shifts the argv index in the adapter contract. This must break the
proof that every raw argument came from the requested index.
[negative-graph.sh](negative-graph.sh) treats an absent child as a
blob. The proof that every linked child exists must fail. A second
mutation admits all available files as roots. This must break both the
membership proof and an example with an unlisted snapshot. Appending
a zero byte to the computed address must break numeric lookup after
reopening the store. [negative-journal.sh](negative-journal.sh)
disables comparison with the footer seal. This must break the
recovery theorem and a one-row journal with the right count and
wrong seal. A second mutation retains the previous seal after a commit
and must fail the consistency proof. Reversing the expected and new IDs
in the numeric seal calculation must break agreement with the wire bytes.
Changing the packed footer stamp used for lookup must break agreement
with the replay cursor. Allowing an acknowledgement without publication
must break the receipt preservation proof. [negative-graph.sh](negative-graph.sh) also
reverses the condition that permits reuse of a physically present file
which is logically absent. Permitting an empty bucket must break
agreement with the slot check. Replacing the proposed body token
with zero must break the proof that the reservation binds its key.
[negative-walk.sh](negative-walk.sh) shifts the descriptor for close.
The proof of the complete read sequence must fail. Adding a byte to
the produced snapshot must also fail the authorization readback proof.
[negative-merge.sh](negative-merge.sh) exchanges a merge operand while
retaining its original read trace. [negative-access.sh](negative-access.sh)
checks the target cache, read failures, diagnostics and replay order.
[negative-batch.sh](negative-batch.sh) gives a staged blob the bucket
type. The proof of agreement with the actual decoder must fail.
Doubling the ID of a retained bucket must break the tree proof.
Reversing its entries must break the link proof in a later image.
A bucket pointing to another bucket must fail the child type proof.
Zeroing its intrinsic slot must break the snapshot edge proof.
[negative-images.sh](negative-images.sh) collects path spellings instead
of blob IDs. This must break the proof that all children have names.
Swapping the snapshot parents must break the target observation proof.
Incrementing a candidate key must break its dictionary lookup proof.
Removing the blob staging calls must break the edit trace proof.
Looking up the expected field in place of a branch target must also fail.
[negative-sync.sh](negative-sync.sh) reverses the final sync test.
This must break the proof that the receipt agrees with its result.
Reporting a persistence failure as a conflict must fail the CLI proof.
Returning the old ID must also break the durable receipt proof.
[negative-power.sh](negative-power.sh) keeps the old journal live after
rename. This must break the proof of the transition under lock.
[negative-preflight.sh](negative-preflight.sh) changes a stale retry to
request the winner's new ID. It also checks numeric review, conflicting
paths, parse errors and exact recovery output.
[negative-outcome.sh](negative-outcome.sh) changes the branch decision,
substitutes usage for conflict, counts an incomplete write as a complete
reply and keeps the executable name in the decoded command. Each mutation
must break its respective theorem.
[negative-projection.sh](negative-projection.sh) changes the prior
token, seal function, trial order and the image used for replay.
[negative-receipts.sh](negative-receipts.sh) changes the journal bytes,
submitted tree, stdin requirement, merge guard, shared branch index,
initial database and absence of the new branch name. Each case must fail at the changed requirement.
[negative-footer.sh](negative-footer.sh) assumes the old seal can be used
after appending a row. This must break the proof for the next suffix.
[negative-scan.sh](negative-scan.sh) changes the object required by a
successful scan. The proof of historical graph closure must fail.
[negative-paths.sh](negative-paths.sh) selects the first operation on
a path. Both deletion and reinsertion must expose the error.
[negative-wire.sh](negative-wire.sh) makes a newly appended event
select the old ID. The last-ID equation must fail.
[negative-cat.sh](negative-cat.sh) substitutes a missing file for a
present object. That must break the proof about available reads.
A bucket digest substituted for a leaf must break successful lookup.
Returning empty bytes for a missing key must break both absence cases.
[negative-query.sh](negative-query.sh) treats an absent slot as a failed
read. The theorem for successful path observations must fail.
[negative-count.sh](negative-count.sh) skips an increment after an accepted
pair. The decoded root length must no longer follow from the slot count.
[negative-compress.sh](negative-compress.sh) advances the digest cursor
one byte too far. The available input must no longer justify the step.
[negative-keys.sh](negative-keys.sh) shifts one candidate key by one.
Both the trial induction and the snapshot conclusion must fail.
[negative-history.sh](negative-history.sh) assigns the first parent
token to the second parent. This must break the ancestry proof.
Using the second parent in the proof about stale IDs must also fail.
Selecting the expected ID as the reloaded tip must break head lookup.
A missing installed snapshot must break the path extension proof.
Treating a visible rename as durable too early must fail the crash proof.
[negative-transfers.sh](negative-transfers.sh)
reverses the accepted and pending parts of a write. The proof of the
original byte order at every intermediate call must fail. It also checks
input counts, output destinations, staging order and exit classification.
[negative-entry.sh](negative-entry.sh) tests the fault model, foreign
binding names, captured targets, exit status and panic clause of the
entry claim. The claim combines source IO with control flow extracted
from the actual Lean compiler IR. It assumes faithful extraction and
lowering and correct runtime and host primitives.
[negative-ir.sh](negative-ir.sh) checks both a mismatched `Array.push`
symbol and a conditional panic introduced at the executable entry point.
[negative-input.sh](negative-input.sh) replaces ENOENT with EACCES in
the rule for proving an object absent. It also checks a failed write,
object reuse, empty buckets, root IDs, sequence numbers, digest errors
and path routing. [negative-stages.sh](negative-stages.sh) puts the
bucket reservation before its child checks. Both the single-step and
ordered trace proofs must reject the change.
[negative-duplicate.sh](negative-duplicate.sh) reverses the membership
test for a repeated key. The CLI cases check malformed input on either
side of a duplicate, a stale ID and the unchanged store after each error.
[negative-numbered.sh](negative-numbered.sh) inverts the required ID
comparison in the numeric model. The equivalence to the string-based
publication decision must fail. A second mutation assigns an incorrect
slot to a newly interned name and breaks the lookup proof. Further
mutations change the slot read back from the dictionary and invert
the comparison of a parent slot with a decoded bucket's slot.

See the [journal verification record](evidence/journal-checks.txt) for the
tested source, compiler, host, generated C and binary hashes. Verify the
source manifest from this directory. The generated C comparison uses the
pinned compiler and its ARM64 build environment.

```sh
sha256sum -c evidence/journal-source.sha256
(cd target/native && sha256sum -c ../../evidence/journal-c.sha256)
bash proof.sh > target/checked.log
python3 reference.py target/checked.log ..
python3 reference.py target/checked.log .. --remaining --require-complete
python3 test_reference.py
```

The index checks names and dependencies against the pinned Rattle
sources. The second invocation lists every open or partial signature
from the [individual comparisons](statements.map) and fails if any remain.
The [coverage map](COVERAGE.md) details the statement boundaries. The [earlier verification record](evidence/lean-checks.txt)
and its [19-file C manifest](evidence/lean-c.sha256) belong to the original
build at `a60d813`. Use the [28-file C manifest](evidence/journal-c.sha256)
for the current native build.

### Cross-link from Linux ARM64

After `./native.sh`, use [cross-linux.sh](cross-linux.sh) to build the
measured x86-64 version. Use the same clang and LLD 19 from the Lean
toolchain, a cached copy of the locked libc dependency and extracted
SDKs matching the [recorded hashes](evidence/lto-checks.txt). Point
`TIG_X86_LEAN` to the Lean directory containing `include` and `lib`.
Point `TIG_X86_STD` to the Rust target root containing `lib/rustlib`.
Set `TIG_X86_WORK` to a new directory on the build host. Run
`./cross-linux.sh` from `lean-rust/`. The script uses offline Cargo
and optimizes the generated C at link time. It exports the executable
`tig` alongside input, object and binary SHA-256 manifests.
Run that binary on native x86-64 Linux.

## Native x86-64 comparison with executable Lean

The timed workload starts 100 CLI writers on a common signal. Each
edits a different file on its own branch of the same freshly built
1,024 × 4,096-byte fixture. We compare the mean time until **all 100
edits complete**. The first and fourth trials use Rattle. The middle
two use the indicated Lean executable with the Rust host.

| Paired trials with all receipts | Rattle mean (s) | Lean mean (s) | Lean / Rattle |
| --- | ---: | ---: | ---: |
| [Original](evidence/lean-native-burst.txt) | 7.930 | 28.242 | 3.562 |
| [Packed reader](evidence/packed-burst.txt) | 7.628 | 9.102 | 1.193 |
| [Release flags](evidence/release-burst.txt) | 7.618 | 7.926 | 1.040 |
| [Direct ID encoder](evidence/direct-burst.txt) | 8.971 | 8.436 | 0.940 |
| [Packed journal](evidence/journal-burst.txt) | 7.697 | 7.609 | 0.989 |

The packed journal used the same two binaries as the latest branch
trials below. All four windows passed, with matching receipts, recovery
and payloads. Each engine finished first once in paired order. The
mean difference of 0.087 s was smaller than the spread of either
engine's trials. The 1.13% advantage in this sample is inconclusive.

| Packed journal in trial order | Setup (s) | p50 (s) | p95 (s) | Last completion (s) |
| --- | ---: | ---: | ---: | ---: |
| Rattle | 2.670 | 3.405 | 7.167 | 7.611 |
| Lean | 3.083 | 3.849 | 7.520 | 7.923 |
| Lean | 3.093 | 3.564 | 6.884 | 7.296 |
| Rattle | 2.711 | 3.625 | 7.332 | 7.783 |

Mean per-run p50 was higher in Lean (3.706 s vs 3.515 s), while p95
was lower (7.202 s vs 7.249 s). The whole job averaged 6.607 CPU
seconds in Lean and 6.753 in Rattle including setup and verification.
The [four complete logs](evidence/journal-burst.txt) preserve worker
times, IDs and CPU throttling in order. The capacity gate delayed
the fourth trial until a competing job finished.

The direct ID encoder met the mean completion target **in this series**.
Lean took 5.96% less elapsed time on average. Rattle finished first
in the first pair and Lean finished first in the second. The Rattle
runs differed by 1.262 s, more than the 0.535 s difference between the
means. Two samples per binary on a shared host do not demonstrate a
repeatable advantage.

| Direct ID encoder in trial order | Setup (s) | p50 (s) | p95 (s) | Last completion (s) |
| --- | ---: | ---: | ---: | ---: |
| Rattle | 2.661 | 3.343 | 7.826 | 8.340 |
| Lean | 3.280 | 4.825 | 8.250 | 8.661 |
| Lean | 3.887 | 4.346 | 7.789 | 8.211 |
| Rattle | 3.463 | 4.710 | 9.134 | 9.602 |

Mean per-run p50 remained higher in Lean (4.585 s vs 4.027 s). Mean
per-run p95 was lower (8.020 s vs 8.480 s). Each trial ran in a separate
capacity window on the same host with the same quota and disk.
The [raw log](evidence/direct-burst.txt) concatenates the four complete
windows in order, including their different CPU throttling times.
Each window checked the same reference receipt hash. Earlier attempts
interrupted by competing jobs or resource pressure were excluded in full.

Process startup, waiting for the lock, replay, object writes, journal
publication and syncs are inside the timed interval. Setup, recovery,
verifying main stayed put and reading each receipt's data are outside it.
Each completed run produced the same 100 ordered snapshot IDs and grew
from 1,278 to 1,578 objects. The logs include release-relative worker
times in microseconds, memory observations and process CPU samples.
Percentiles use the 50th and 95th sorted completion times.

[CPU measurements](REPLAY.md) identify repeated authentication and
snapshot decoding under the lock as the main original costs. With 100
prior edits, median `head` CPU dropped from 332.692 ms to 14.478 ms in
the build with grouped snapshot reads and link-time optimization.
Rattle used 21.146 ms in the latter run. These read-only probes ran on
tmpfs before the direct ID encoder. They exclude writes and disk syncs.

### Creating 1,000 virtual branches

With the [packed journal](evidence/journal-refs.txt), the mean time to
create all 1,000 branches was **34.378 s in Lean and 34.487 s in Rattle**
on the shared native host. The ratio of means was 0.997. Both recovered
every branch. Object count stayed at 1,278 with 160 KiB of directory
growth per run and the journal reached 164,371 bytes.

| Trial | Engine | Elapsed (s) | Whole job CPU (s) |
| ---: | --- | ---: | ---: |
| 1 | Rattle | 39.108 | 6.338 |
| 2 | Lean | 34.509 | 11.184 |
| 3 | Lean | 34.248 | 11.002 |
| 4 | Rattle | 29.866 | 6.238 |

The elapsed interval covers the serial branch commands. CPU accounting
covers the entire job, including setup and verification. Lean still used
more CPU, averaging 11.093 s against 6.288 s. Each engine finished first
in one pairing. The 0.109 s difference between means was much smaller
than the 9.242 s variation in the Rattle trials. Timing includes waiting
for disk syncs. The four windows ran separately as capacity allowed.
The mean met the target in this sample. A repeatable lead remains unproven.

With the [direct ID encoder](evidence/direct-refs.txt), the same
two binaries used in that 100-writer series took **29.317 s in Rattle
and 37.696 s in Lean** on average. Creating branches sequentially took
28.58% longer in Lean. Window times in order were 29.168 s (Rattle),
36.379 and 39.014 s (Lean), then 29.466 s (Rattle).

The [packed reader run](evidence/packed-refs.txt) took 29.101 and
29.518 seconds in Rattle, 42.295 and 41.829 seconds in Lean. The ratio
of means was 1.435. This comparison predates the release flags, grouped
snapshot reads, link-time optimization and direct ID encoder.

Both engines recovered every name. Object count stayed at 1,278. The
branches shared one 4 MiB snapshot, each directory grew by 163,840
bytes (160 KiB), and the journal reached 164,371 bytes. The measurements
include 1,000 sequential CLI calls. Recovery and checking all names ran
after timing.

The [original pair](evidence/lean-native-refs.txt) and
[reverse pair](evidence/lean-native-reverse.txt) took 29.51–33.00 s
for Rattle and 63.16–63.40 s for the original Lean binary. Those pairs
ran in separate windows. For the reverse pair use the [original driver](https://github.com/vtemian/tig/blob/ea44028a06f5008edb6323cca38c6c1dfcac4be4/lean-rust/compare-lean.sh)
and the [recorded refs8 command](evidence/lean-checks.txt#L147-L161).
The first log also shows the start of an
interrupted trial, excluded from the comparison.

### Journal publication diagnostics on ARM64

Run `./profile.sh refs` from this directory after `./native.sh`, with
`DRIVER_DIR` pointing to the reference checkout. The probe samples
five commands while creating 1,000 refs and checks all names through
`recover`. The [diagnostic logs](evidence/journal-profile.txt) show
2,006 packed address calls on branch 1,000 in the direct encoder and
1,005 after reuse of the authenticated prefix. The writer computes
one new seal. The reader still checks all earlier seals. Passing the
packed buffer to the host also eliminates the journal list conversion.
All three runs produced the same journal digest and kept 1,278 objects.
The ARM64 samples used different idle cores and include instrumentation.
Only the x86-64 disk trials compare elapsed time against Rattle.

### Environment and limits

These are short paired observations on a shared Ryzen 5 3600 running Linux.
All trials had affinity to CPUs 4 and 5, one CPU of quota, 5 GiB RAM,
no swap for the job, nice 19, idle I/O, CPU and I/O weights of 1 and
a 650-task limit. Other services continued to run. The records include
system load, pressure and cgroup throttling. Each result describes its
pinned pair of binaries and this workload. They are separate from older
emulated runs, native Git comparisons and the earlier Rust CLI below.

### Reproduce the pinned comparison

Use an available x86-64 Linux host with Bash 5, GNU Make, GNU time,
Git, Python 3, strace and util-linux. The driver requires a local disk
with at least 14 GiB free. Use the two Linux x86-64 artifacts whose
hashes are in the [verification record](evidence/journal-checks.txt).
The Lean binary was cross-linked from the verified C on ARM64. A local
rebuild with other tooling may produce a different hash, in which case
the pinned comparison refuses to run.

From the checkout root, provide absolute executable paths in `RATTLE`
and `LEAN_TIG`. Set the cgroup limits described above before each invocation.
The driver reports inherited affinity. The example pins CPUs 4 and 5
with `taskset`. Use the same available CPUs for both engines.
Use the driver from main for the reference fault tests. The default pair
uses `journal`. To reproduce an older row, set `TIG_PAIR` to
`original`, `packed`, `release`, `lto` or `direct` and supply the matching ELF pinned
in [compare-lean.sh](compare-lean.sh).

```sh
set -eu
work=$(mktemp -d)
mkdir "$work/bin" "$work/scratch"
git archive 30bfc7067be2d1b6d45ea345d2cfe26ef1548252 Makefile bench.mk | tar xf - -C "$work"
git archive 26e6fefa62b06d2d205e642cc255810d194aff51 lean-rust/compare-lean.sh \
  lean-rust/arguments.py lean-rust/digest.py lean-rust/parity.py | tar xf - -C "$work"
install -m 500 "${RATTLE:?}" "$work/bin/rattle"
install -m 500 "${LEAN_TIG:?}" "$work/bin/lean"
export TMPDIR="$work/scratch"
unset GNUMAKEFLAGS MAKEFLAGS MFLAGS MAKEFILES PYTHONOPTIMIZE
for phase in checks burst refs; do
    taskset -c 4,5 "$work/lean-rust/compare-lean.sh" "$phase"
done
```

On a shared host, `compare-lean.sh burst 1` runs the first trial only.
Run windows 1, 2, 3 and 4 in order under identical limits. The same
option works for `refs`. Each window uses the unchanged Make target
and independently verifies the fixture, receipt and object counts
against the digest of the complete reference run. Keep every window
and its exit status. Only a complete series supports the comparison.

## Earlier Rust CLI with generated Lean decisions

The Cargo entry point remains available for comparison. From this
directory run `cargo test --locked` and `cargo build --locked --release`.
It produces `target/release/tig`. All timings in the following sections
describe that earlier Rust executable. The native Lean executable has a
separate proof boundary and requires its own measurements.

[build.rs](build.rs) requires the version in [lean-toolchain](lean-toolchain),
checks [Core.lean](Core.lean) and runs the
[emitter](Kernel.lean) with warnings treated as errors.
Lean checks the definitions and proofs, evaluates every Boolean
input and prints four exhaustive Rust matches into Cargo's output directory.
[lib.rs](src/lib.rs) includes that file at compile time. There is no
checked-in fallback. The generated matches contain 148 rows in total.

| Lean definition | Rust call site | Checked property |
| --- | --- | --- |
| `reserve` | [Store::stage](src/store.rs) after comparing full bytes | Occupied objects cannot be overwritten. Only equality permits reuse. |
| `resolve` | [plan](src/merge.rs) on optional blob IDs | Independent changes survive and divergent changes conflict, including deletion. |
| `eligible` | [Journal::check](src/journal.rs) on replay and live append | Branch creation after genesis requires a published target. Updates require a changed ID and matching first and valid second parents. |
| `decideWrite` | [Store::expect](src/tree.rs) and `Journal::check` | A stale expectation or mismatched guard conflicts. Acceptance requires both checks and eligibility. |

The executable Lean model uses newest-first authenticated events. Rust
decodes chronological frames, authenticates the seal chain, checks the
footer and loads the distinct targets before replay. Its growing ref and
parent maps supply the observations corresponding to Lean's `head` and
`seen`. Empty parent and expected fields represent absence. An edit also
checks its required ID before entering the final publication path.

* `accepted` proves that appending an accepted live event preserves
  replay, which omits the original guard. `requiredID` identifies the
  accepted result. `parent` links an update to its exact former head.
* `restart` retains the old log before rename, permits either complete
  log between rename and final directory sync and keeps the new log
  after successful sync. `recoveredReceipt` proves that an acknowledged
  event remains present after any finite modeled sequence, and that the
  recovered ref tip descends from its ID by first-parent links.
* [History.lean](History.lean) imports those same definitions. Assuming
  an ID always has the same first parent, `earlier` orders parents by
  first publication. `superseded` proves a retry with the old expected
  ID always conflicts on that ref after an acknowledged update, even if
  the original content returns. Run [proof.sh](proof.sh) for this
  additional theorem. Both printed axiom lists contain only
  `propext`, `Classical.choice` and `Quot.sound`.

**Boundary.** Lean reasons over authenticated metadata and per-path values.
The Rust implementation, Boolean argument wiring, code emitter, compilers,
JSON and binary codecs, SHA-256, graph traversal, unique-base selection,
file contents and syscall traces remain outside the proof. In particular,
the history theorem assumes the allowed restart outcomes. It does not
establish disk durability or prove that Rust reconstructs the model.
Rust uses an exclusive directory lock, verifies addressed reads, reuses
equal objects, syncs and renames files from `pending`, and syncs the
directory before and after replacing `journal`. Recovery walks all
published roots, including superseded versions. A power cut, hostile
writer or rollback to an older complete store was not tested. CLI parity
was checked with inherited standard streams, including failing writes,
without testing already-closed file descriptors.

### Reproduce the Rust comparison

On native x86-64 Linux, use the reference executable matching the
[recorded Rattle digest](../evidence/current/verification.txt). Run from
the checkout root with Bash 5+, GNU make, GNU time and coreutils, Git,
util-linux, Python 3 and strace with child tracing permitted. Set
`RATTLE` to the reference executable. The example uses the measured
static target. Install the matching Rust standard library for that target.

```sh
set -eu
RATTLE=$(realpath "${RATTLE:?set RATTLE to the reference binary}")
test "$(sha256sum "$RATTLE" | cut -d' ' -f1)" = \
  "$(awk '$2=="kernel" {print $1}' evidence/current/verification.txt)"
# Verify the archived comparison against its own source tree.
archive=$(mktemp -d)
git archive 134ccee -- Makefile bench.mk lean-rust | tar xf - -C "$archive"
(cd "$archive" && sha256sum -c lean-rust/evidence/sources.sha256)
target=x86_64-unknown-linux-musl
(cd lean-rust && cargo build --locked --release --target "$target")
rust="$PWD/lean-rust/target/$target/release/tig"
for bin in "$RATTLE" "$rust"; do
  make TIG_KERNEL="$bin" TIG_RUNNER= ENGINES=tig test test-sync-errors
done
python3 lean-rust/parity.py "$RATTLE" "$rust"
nice -n 15 taskset -c 2,3 bash lean-rust/measure.sh "$RATTLE" "$rust"
```

[parity.py](parity.py) checks status, both streams and on-disk bytes in
36 cases. It alternates writers on one store in both directions, forces a
lost reply through `/dev/full`, verifies the successor after another edit,
and checks rejected stale and guarded writes leave the entire store intact.
A separate race starts 50 processes of each implementation on one ref.
Exactly one acknowledged write and 99 conflicts were observed. Both
readers recovered the winning ID and exact payload. The parent suite's
`test-visible` includes final-sync failure and SIGKILL for all six write
commands. `test-stale` covers content restoration and lost merge replies.

[negative.sh](negative.sh) first checks that Cargo rejects a mismatched
Lean version. It then builds a **deliberately incorrect test binary** in a
temporary source copy. It forces the CAS input to true in the Lean
emitter while leaving the proved functions intact. The same parity test
must fail specifically at the stale put. The [check excerpts](evidence/checks.txt)
show the mutant returning 0 with a receipt. Never use it on a real store.

```sh
work=$(mktemp -d)
bash lean-rust/negative.sh "$work/mutant" "$target"
if python3 lean-rust/parity.py "$RATTLE" "$work/mutant" 2>"$work/error"; then
  exit 1
fi
grep -F "AssertionError: ('expected conflict', ('put', 'main'" "$work/error"
```

### Earlier native Rust observations

[measure.sh](measure.sh) invokes the unchanged [bench.mk](../bench.mk)
on the same shared AMD Ryzen 5 3600 Linux host, pinned to logical CPUs
2 and 3 at nice 15. Each trial starts from 1,024 files of 4,096 bytes.
The fixed order for each workload was Rattle, Rust, Rust, Rattle.
Each cell lists the two observations in seconds. Only the edit interval
from the common release through the last completion is in the burst rows.

| Workload | Rattle | Rust + Lean |
| --- | ---: | ---: |
| 1 writer | 0.0587 / 0.0548 | 0.0574 / 0.0569 |
| 10 isolated writers | 0.618 / 0.597 | 0.636 / 0.627 |
| 100 isolated writers | 8.033 / 7.717 | 6.999 / 6.611 |
| Setup of the 100 refs | 2.921 / 2.668 | 2.682 / 2.662 |
| 1,000 virtual branches | 42.286 / 32.598 | 52.125 / 37.867 |

The Rust runs finished sooner at 100 writers and took longer to create
1,000 refs in each pairing. Two trials on a shared filesystem do not
establish a general speed ranking. All four 1,000-ref trials retained
1,278 objects, added 163,840 allocated bytes and ended with a 164,371-byte
journal. All four 100-writer trials ended with 1,578 objects. The driver
checks every isolated receipt and its bytes, the unchanged main ref, and
recovery. [Raw results](evidence/native.txt) include release-relative
worker latencies, nearest-rank p50 and p95, setup and burst in microseconds,
and refs elapsed time in nanoseconds. No emulated results enter this table.

### Earlier Rust provenance

The [input manifest](evidence/sources.sha256) binds sources and observations
at the versions in [96d7757](https://github.com/vtemian/tig/tree/96d775713d624c04931b1102ed04550627bdcfa8/lean-rust).
The runtime was built at `308a82a`, the parity checks at `87a7004`, the
benchmark at `5ff4cd3` and the additional history proof at `96d7757`.
The measured Rattle kernel comes from `5d5e7fc` with unchanged executable
inputs at the shared baseline `f176cb6`. The ARM64 build used one job,
Rust's bundled rust-lld and the musl target standard library on Spark.
Both x86-64 binaries ran directly on Bastion. A fresh `lean --run` output
matched Cargo's included file byte for byte. Hashes below are SHA-256.
Tool hashes identify the front-end executables, excluding shared libraries.

```text
Lean 4.24.0 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
rustc 1.96.0 ac68faa20c58cbccd01ee7208bf3b6e93a7d7f96
Cargo 1.96.0 30a34c682
e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b  lean
2425682b7dd432769e2600eb2b3ea5113a00d37f41a754598f2af2e56e4fa2fe  rustc
7db170801729d4775347548ed5970b459844fc2f6b20798efb96f444b5b94fc3  cargo
5db97a55255219eafaa9cd4afc63c81cbe4bf088eeb3df2cdf8fcba6f561f087  Kernel.lean
48908cbfc6300193e3222967154cd114d595464b0cbf8d5eb8dbf7c8deb61b47  History.lean
20bf2437af825c5fd68e61610bdc1d9427d9aea42f3bed0bd2a5b15db36052b5  generated kernel.rs
8795797a67df53f4a87db2407ef5d9eb111b737798388ad94e69e98f1052624b  Rust tig
ce91d8f9bd53620d9f596690c14382d9d55396e68beb51012750ea09be5bb8c4  Rattle tig
c53d359cb4930e8ce3ef86d939802a5d97ce25bdebff64e3ac4e8a5cb1a4ecff  test mutant
```
