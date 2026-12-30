# Tig 1 measurements

For the latest [native comparisons](NATIVE-WRITERS.md), including
1,000 concurrent clients, see the x86-64 results. The historical
comparisons below run Tig under emulation on ARM64.

## Verified CLI

The [driver at 21ce825](https://github.com/vtemian/tig/tree/21ce82589a709136406651ab412115a5169bfd65)
used the [checked build at 28d887a](https://github.com/vtemian/tig/blob/21ce82589a709136406651ab412115a5169bfd65/evidence/current/verification.txt).
It includes the directory-relative reader, checked storage protocol and
[CLI exit proof](PROOFS.md#cli-exit-codes). The data below are process
measurements. The proofs make no performance claims.

[Creating 1,000 refs](evidence/21ce825/branches.txt) without worktrees
took 35.71 s for Tig and 4.67 s for Git. Tig added 163,840 allocated
bytes and Git added 8,224,768. Tig retained 1,278 objects and Git
retained 1,026. All 1,000 refs in each store pointed to the initial
snapshot. The Tig journal reached the predicted
[164,371 bytes](#branch-costs).

Each batch ran one independent change per process against an existing
file. Setup created a ref per process in Tig and a ref and ordinary
worktree per process in Git. Setup and edit bytes are incremental
allocated space for those two phases. At 100 agents on the 64 MiB
fixture, Tig added 16 KiB for the refs and Git added 6.29 GiB for refs
and worktrees. Tig provides isolation by snapshot ID. Materializing
private files for execution would add cost. Native Git had higher edit
throughput at 100 agents on both sizes. All batches added three objects
per edit in both engines.

| MiB | Agents | Engine | Setup s | Median ms | p95 ms | Edits/s | Max RSS KiB | Setup bytes | Edit bytes |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | Tig | 0.03 | 58.01 | 58.01 | 16.69 | 7,388 | 0 | 32,768 |
| 4 | 1 | Git | 0.06 | 40.11 | 40.11 | 23.90 | 5,080 | 4,337,664 | 40,960 |
| 4 | 10 | Tig | 0.25 | 323.44 | 575.70 | 17.26 | 7,396 | 0 | 335,872 |
| 4 | 10 | Git | 0.43 | 119.95 | 129.83 | 74.39 | 5,104 | 43,339,776 | 409,600 |
| 4 | 100 | Tig | 2.73 | 4126.98 | 8951.94 | 10.01 | 7,556 | 16,384 | 3,330,048 |
| 4 | 100 | Git | 4.38 | 1297.26 | 1551.24 | 62.36 | 5,104 | 433,389,568 | 4,120,576 |
| 64 | 1 | Git | 0.20 | 174.09 | 174.09 | 5.68 | 5,808 | 67,551,232 | 102,400 |
| 64 | 1 | Tig | 0.04 | 92.98 | 92.98 | 10.56 | 7,388 | 0 | 32,768 |
| 64 | 10 | Git | 1.52 | 624.52 | 664.51 | 15.01 | 5,904 | 675,475,456 | 1,024,000 |
| 64 | 10 | Tig | 0.26 | 429.58 | 759.18 | 13.08 | 7,396 | 0 | 335,872 |
| 64 | 100 | Git | 20.05 | 6525.65 | 6738.99 | 14.73 | 5,968 | 6,754,648,064 | 10,240,000 |
| 64 | 100 | Tig | 2.86 | 5022.52 | 10938.73 | 8.30 | 7,556 | 16,384 | 3,309,568 |

The [4 MiB run](evidence/21ce825/edits.txt) used 1,024 files of 4 KiB
and ran Tig first. The [64 MiB run](evidence/21ce825/large.txt) used
4,096 files of 16 KiB and ran Git first. The [fault run](evidence/21ce825/probe.txt)
passed the [failure probes](#failure-probes). Its log keeps the fixture,
overlap, interruption, damage and restoration results. The exit code
also covers the prerequisite retry tests.

The harness checked each worker's content and tip, the original main
tip and full recovery or `git fsck`. All 444 worker IDs matched the
corresponding historical results for the same engine and fixture.
`make evidence` checks these IDs, the fault results and the run headers
against the recorded revisions. Each header includes the Git tree,
commit, executable, theorem, emulator and driver hashes.

Both sizes used CPUs 6 and 7 on the same shared ARM64 Linux host.
The job had a two-core quota, an 8 GiB limit, nice level 19 and idle
I/O priority. One-minute load averages at run boundaries ranged from
3.08 to 13.26. Tig ran under QEMU 8.2.2 and Git 2.43.0 ran natively.
Each row represents one batch with uncontrolled caches and background
load. RSS is the largest single measured command peak, including QEMU
for Tig. The [measurement definitions](#conditions-and-reproduction)
below apply. The earlier runs used different CPU settings, so these
numbers cannot isolate the cost of the new code.

To repeat, use the linked driver revision, follow the
[build instructions](PROOFS.md#reproduce) and set the runner for ARM64.
Use at least 10 GiB of scratch space. Under the same CPU and memory
limits, run the following commands in order.

```sh
export LC_ALL=C QEMU_CPU=max
export GIT_AUTHOR_DATE=2026-01-01T00:00:00Z GIT_COMMITTER_DATE=2026-01-01T00:00:00Z
taskset -c 6,7 nice -n 19 ionice -c 3 make refs
taskset -c 6,7 nice -n 19 ionice -c 3 make bench
taskset -c 6,7 nice -n 19 ionice -c 3 make faults
taskset -c 6,7 nice -n 19 ionice -c 3 make bench FILES=4096 BYTES=16384 ENGINES='git tig'
```

## Patch and tree build

The [driver at aca7d9a](https://github.com/vtemian/tig/tree/aca7d9a2dc56d16bf28c0a42e9c3fe37c2349ca1)
used the [verified executable from ca6fbc4](https://github.com/vtemian/tig/blob/aca7d9a2dc56d16bf28c0a42e9c3fe37c2349ca1/evidence/current/verification.txt).
This includes the checked patch and tree builders. It predates the
directory-relative reader. All results apply to the specified revision.

[Creating 1,000 branches](evidence/aca7d9a/branches.txt) took 36.43 s for
Tig under QEMU and 4.19 s for native Git without worktrees. Neither added
objects. Tig added 163,840 allocated bytes to the store and Git added
8,224,768. The journal reached 164,371 bytes, as predicted by the
[branch cost calculation](#branch-costs).

Each row below measures one batch of independent edits. The last two
columns show additional allocated bytes at setup and then during editing.
Each engine added three objects per edit. At 100 agents on the 64 MiB
fixture, the Git worktrees and refs took 6.29 GiB of extra space at setup.
Tig's 100 refs took 16 KiB and provided no materialized worktrees. This
comparison excludes any checkout needed for a build. On the 4 MiB fixture
Git committed edits much faster. The two 64 MiB throughput results at 100
agents are close enough that one batch cannot establish a speed advantage.

| MiB | Agents | Engine | Setup s | Median ms | p95 ms | Edits/s | Max RSS KiB | Setup bytes | Edit bytes |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | Tig | 0.03 | 53.07 | 53.07 | 18.18 | 7,380 | 0 | 32,768 |
| 4 | 1 | Git | 0.05 | 34.20 | 34.20 | 27.72 | 5,100 | 4,337,664 | 40,960 |
| 4 | 10 | Tig | 0.27 | 298.66 | 533.32 | 18.55 | 7,452 | 0 | 335,872 |
| 4 | 10 | Git | 0.42 | 124.80 | 133.56 | 72.90 | 5,292 | 43,360,256 | 409,600 |
| 4 | 100 | Tig | 2.82 | 3897.50 | 8712.28 | 10.27 | 7,772 | 16,384 | 3,330,048 |
| 4 | 100 | Git | 4.27 | 1002.52 | 1105.10 | 86.85 | 5,216 | 433,491,968 | 4,120,576 |
| 64 | 1 | Git | 0.16 | 154.32 | 154.32 | 6.39 | 5,948 | 67,551,232 | 102,400 |
| 64 | 1 | Tig | 0.03 | 91.01 | 91.01 | 10.77 | 7,452 | 0 | 32,768 |
| 64 | 10 | Git | 1.83 | 1460.20 | 1481.74 | 6.72 | 6,012 | 675,475,456 | 1,024,000 |
| 64 | 10 | Tig | 0.34 | 498.17 | 844.70 | 11.63 | 7,452 | 0 | 335,872 |
| 64 | 100 | Git | 20.00 | 13192.43 | 13922.21 | 7.11 | 6,044 | 6,754,713,600 | 10,240,000 |
| 64 | 100 | Tig | 2.94 | 5847.50 | 11992.88 | 7.42 | 7,772 | 16,384 | 3,309,568 |

The [4 MiB run](evidence/aca7d9a/edits.txt) and branch test used CPUs 6
and 7, Tig first. The [64 MiB run](evidence/aca7d9a/large.txt) used CPU 6,
Git first. All used a two-core quota and the [commands and measurement
definitions below](#conditions-and-reproduction) at aca7d9a. The raw headers
include the theorem digest after the executable digest. The one-minute
load average ranged from 10.75 to 40.49 at run boundaries. CPU affinity
did not reserve the cores. Native Git and emulated Tig ran sequentially
on the same ARM64 host. Caches and other activity were uncontrolled.

An integration suite shared CPU 6 for seven seconds of the [first large
run](evidence/aca7d9a/overlap.txt). At 100 agents that run gave 7.08
edits/s for Tig and 7.12 for Git. The table uses the repeat without that
suite. All fixture and result IDs in both sizes and the repeat matched
the historical runs below. `make evidence` checks this correspondence
and the revision, driver, executable and theorem hashes.

The [fault run](evidence/aca7d9a/probe.txt) passed the same
[probes](#failure-probes) with fixed dates. The log retains fixture,
conflict, interruption and integrity results. Its exit status includes
the prerequisite Tig retry test. These are process experiments.

## Initial build

These runs used [e3198a2](https://github.com/vtemian/tig/tree/e3198a2bf942a8205ec4eae235a15373bc0a153d),
before the SHA-256 streaming and text decoder changes. The executable
hash is in each raw result. Reproduce a run at the linked driver revision.

Tig shared all objects across 1,000 virtual branches. Creating them took
40.45 s under QEMU. Native Git created the same number of branches without
worktrees in 5.61 s. The edit comparison below separately charges Git for
preparing private worktrees. It excludes setup from edit latency.

## Branch costs

[Raw run](evidence/native/branches.txt) at
[93f37c5](https://github.com/vtemian/tig/tree/93f37c506b1e7611bd44d035868f9a3750594780).
Both stores began with the same 1,024 distinct 4 KiB files. Every
recovered branch from `r1` through `r1000` pointed at its original root.

| Engine | Objects before and after | Allocated bytes added |
| --- | ---: | ---: |
| Tig | 1,278 | 163,840 |
| Git branches | 1,026 | 8,224,768 |

A Tig branch appends four eight-byte lengths, its name, an empty
expectation and two 64-byte hex IDs. The unchanged footer costs 80
bytes. The names total 3,893 bytes, so 1,000 events add exactly 163,893
logical bytes. The journal grew from 478 to 164,371 bytes. Block
allocation rounds these figures. Each operation still reads the journal,
checks earlier rows and replaces the file. The temporary file can cost
another full journal. Readers and writers all take the same lock.

## Concurrent edits

Each row is a single batch. Each engine starts at the same logical
fixture, creates N refs, and launches N processes that write distinct
existing files. Each worker changes `f<i>` to `worker<i>` and commits.
Git uses one ordinary worktree per worker and a path-limited commit.
Tig uses `put` with the exact base. The runner checks each new value and
tip, the unchanged main tip, and full `recover` or `git fsck`.
Both added exactly three objects per edit in all measured batches.
There is no merge in this timed interval.

| MiB | Agents | Engine | Setup s | Median ms | p95 ms | Edits/s | Max RSS KiB |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | Tig | 0.03 | 60.59 | 60.59 | 16.01 | 7,404 |
| 4 | 1 | Git | 0.06 | 70.75 | 70.75 | 13.26 | 5,028 |
| 4 | 10 | Tig | 0.82 | 396.43 | 671.18 | 14.74 | 7,412 |
| 4 | 10 | Git | 0.55 | 121.08 | 139.64 | 68.24 | 5,148 |
| 4 | 100 | Tig | 5.06 | 5,915.94 | 12,410.00 | 7.51 | 7,572 |
| 4 | 100 | Git | 7.11 | 872.85 | 1,139.05 | 71.91 | 5,212 |
| 64 | 1 | Git | 0.17 | 243.46 | 243.46 | 4.07 | 5,944 |
| 64 | 1 | Tig | 0.03 | 87.85 | 87.85 | 10.95 | 7,416 |
| 64 | 10 | Git | 2.39 | 1,381.00 | 1,392.69 | 7.14 | 6,036 |
| 64 | 10 | Tig | 0.37 | 533.79 | 899.50 | 11.01 | 7,416 |
| 64 | 100 | Git | 23.73 | 14,170.99 | 14,619.07 | 6.76 | 6,040 |
| 64 | 100 | Tig | 3.31 | 5,832.83 | 12,827.33 | 6.87 | 7,576 |

At 100 agents the 4 MiB run favored Git on throughput. In the 64 MiB
run the rates were close. Setup added 16,384 allocated bytes for 100 Tig
branches in both cases. Git worktrees added 433,467,392 and 6,754,717,696
bytes respectively. Tig has no private execution directories. A future
ZipCI materialization step would add cost that this experiment omits.

## Conditions and reproduction

* The [4 MiB run](evidence/native/edits.txt) at
  [70e6b3b](https://github.com/vtemian/tig/tree/70e6b3b8e6207ef83af47e8f30efc754d8b738f6)
  and branch run used CPUs 6 and 7 with a two-core quota, Tig first.
  The [64 MiB run](evidence/native/large.txt) at
  [42b4671](https://github.com/vtemian/tig/tree/42b46715c3943bbfd249ed972c3c792747d4e37e)
  used CPU 6 alone, Git first. Each pair used the same host, CPUs,
  quota, nice level 16, idle I/O priority, 8 GiB limit and local disk.
* ARM64 Linux, 20 cores, native Git 2.43.0 with `core.fsync=committed`,
  auto GC off. Tig ran the [checked binary](evidence/native/verification.txt)
  via QEMU 8.2.2. The host was busy with one-minute load averages from
  40 to 82 at run boundaries. Caches were warm and uncontrolled.
  These observations cannot isolate repository size, emulation, order,
  CPU quota or background load. There are no confidence intervals.
* Wall time uses `date +%s%N`. Batch throughput includes shell dispatch
  through last wait. Worker latency starts inside each child and includes
  sending or writing bytes and the timed commit command. Median averages
  the two middle ranks for even N. p95 uses nearest rank. RSS is the
  largest single command peak from GNU time, including QEMU for Tig.
  Aggregate process memory was not measured. Disk uses `du -B1`.
* The input files are zero-padded decimal indexes, highly compressible.
  Raw files start with the source tree, revision and executable digest.
  Fixture rows give file count, bytes per file, Tig ID, Git ID and patch
  SHA-256. Edit rows give engine, N, worker, ns, peak KiB and result ID.
  Batch rows give engine, N, setup ns, edit ns, allocated bytes before
  setup, after setup and after edits, then initial and final object counts.
  The recorded logs omit private paths and normalize host metadata.

After the [build](PROOFS.md#reproduce), use a full checkout, at least
10 GiB of scratch space and GNU time. Set the runner as in the ARM64
instructions if needed. The recorded test uses the same fixed Git dates
for all timed batches.

```sh
export LC_ALL=C GIT_AUTHOR_DATE=2026-01-01T00:00:00Z GIT_COMMITTER_DATE=2026-01-01T00:00:00Z
taskset -c 6,7 nice -n 16 ionice -c 3 make refs
taskset -c 6,7 nice -n 16 ionice -c 3 make bench
taskset -c 6 nice -n 16 ionice -c 3 make bench FILES=4096 BYTES=16384 ENGINES='git tig'
make test faults
make evidence
```

## Failure probes

[Raw results](evidence/native/probe.txt) at
[70dad07](https://github.com/vtemian/tig/tree/70dad07d2382a62ea1d93d2565ab905ea9c223eb).
Both engines rejected divergent replacements of the same key, preserved
the original target and detected missing and corrupted blobs. Recovery
checks passed after restoring the bytes. A file-size limit killed Tig
during journal staging. A fresh process saw the old tip, refused a
detached snapshot and reused matching files on retry. A failed Tig
receipt write still left a discoverable commit. Git retained its old
tip after SIGKILL between prepare and commit of a ref transaction.
That test checks readback and integrity only. Git can leave stale locks.
These are different faults and neither simulates a power cut.
