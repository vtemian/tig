# Native writer measurements

**Git took less time for synchronized edits in all 12 comparisons.**
Two verified changes reduced Tig's mean CPU time for replay on fixed
histories. At 1,000 edits, the decrease was 23.5%. The CLI still
serializes independent writes and replays the full journal for
each one. The [concurrent runs](#synchronized-edits) do not establish
a wall-time improvement across builds.

The trade-off depends on the work. [Creating 1,000 branches](#branch-and-batch-runs)
took longer in Tig and added 160 KiB. Adding a full Git worktree to
each Git branch raised the allocated space for setup to about 4.04 GiB.
In one separate 100-client batch on a larger fixture, Tig finished the
edits in less time. All times below are native x86-64 measurements.

The [checked contracts](PROOFS.md) concern the Rattle executable.
The Linux process driver, timings, counts and comparisons are empirical.
The proof run used emulation on ARM64. Each native run checked the
executable hash against the corresponding proof manifest.

## Replay on fixed histories

A writer takes the repository lock before it replays the journal.
[Replay](src/store.rt) reads and hashes every distinct historical snapshot
before checking a new publication. Each process starts empty. In a burst
of N successful independent edits of the same starting snapshot, the
writers encounter 2, 3, …, N + 1 distinct roots. The two initial roots
are genesis and the fixture. The forks reuse the fixture. This gives
N(N + 3)/2 root checks in replay alone, or 5,150 at 100 and 501,500 at
1,000. It excludes branch setup and work after replay. The numeric
[audit](src/main.rt) also searches earlier rows repeatedly.

Two changes reduce the CPU cost per check. [Slot counting](src/codec.rt)
borrows framed slices and computes the exact number of keys without
building a temporary map. [Hashing](src/hash.rt) passes complete blocks
directly to compression. AnTT checks both changes against the prior
[specifications](PROOFS.md). Neither change removes authentication,
alters the wire format or changes the publication protocol.

These are **mean CPU milliseconds per process**, measured natively on
the same x86-64 machine. The replay column times `head main` including
startup, journal validation and access to snapshot files. The stream
column times `sha256` over one file containing the same volume of
snapshot bytes. A single stream differs in framing, padding, allocations
and file reads. Subtracting the columns would not isolate decoder cost.

| Checked runtime | 100 replay | 100 stream | 1,000 replay | 1,000 stream |
| --- | ---: | ---: | ---: | ---: |
| [Original](https://github.com/vtemian/tig/tree/28d887a944aa1f924cefd2107b10d42bb91dc999) | 44.07 | 31.37 | 429.13 | 292.63 |
| [Count slots](https://github.com/vtemian/tig/tree/5d5e7fc1556fad5e21e6ec4623bee03a339de24f) | 36.70 | 28.77 | 356.00 | 273.53 |
| [Also borrow blocks](https://github.com/vtemian/tig/tree/674f1bbb2ac09cfc598e86b26c9765afb62772ba) | 35.33 | 26.03 | 328.47 | 239.57 |

Mean replay CPU fell 19.8% and 23.5% between the first and last builds.
The first two use the same hashing code. Variation in their stream
times shows the limits of the comparison. The table uses the
[raw three-build trial](evidence/bursts/profiles.txt) only. The earlier
two-build run, four alternating rounds of five calls, is recorded separately.

### Reproduce the profiles

Use the pinned [build procedure](PROOFS.md#reproduce) for each manifest
listed in the raw file. `origin`, `optimized` and `blocks` name the rows
in order. All profiles ran on Linux, AMD Ryzen 5 3600, CPUs 4 and 5,
one CPU of quota, 5 GiB memory limit, nice 19 and idle I/O priority.
The machine was shared. Keep the files on one filesystem and use a
fresh directory for every store. No cache flushes.

1. For each N use the [fixture](bench.mk) of 1,024 paths `f1` through
   `f1024`, each containing its decimal index padded to 4,096 bytes
   with leading zeros. Create branches `r1` through `rN` from its ID.
   Use the original build to put the bytes `workerI` into `fI` on
   `rI` in numeric order, with no trailing newline. The prepare log
   gives SHA-256 hashes for the journal, newline-separated edit IDs
   and recovered JSON. All builds must recover the same refs.
2. Concatenate the genesis, fixture and edited snapshot files, in that
   order, with no separators. Check the recorded stream hash and length.
   For each of the six orders of the three binaries, run each binary
   five times on `head main`, then five times on `sha256 <stream`.
   Use Bash `time` around each group and redirect answers to a file.
   Check each answer against the fixture ID or `sha256sum`. In
   `job three`, each `paired` or `hashed` row records N, binary, round,
   calls, elapsed seconds, user seconds and system seconds. Sum user
   and system across the six groups and divide by 30.
3. For each `lock*` trace, hard-link a disposable copy of the
   1,000-edit store with `cp -al`. Release eight simultaneous puts
   of `probe` to `r1` through `r8` on their respective edited tips and
   paths. Trace each using `strace --seccomp-bpf -qq -f -ttt -T -e
   trace=flock,exit,exit_group,execve`. Check all eight receipts by
   reading the new file and running recovery. The source journal
   hash must stay fixed. Each `writer` row gives the index, execution
   start, lock request, time in flock and exit time, all in seconds.

On the final build the last of those eight writers waited **5.43 of
5.91 seconds** for the lock. The corresponding waits were 2.77 of
3.13 seconds and 5.12 of 6.56 seconds on the other builds. These were
separate diagnostic runs with different load. They show queueing even
when paths and branches are independent. They cannot establish a change
in lock performance.

The Git probe traces a single commit in a fresh worktree on the same
fixture, using worker 1's edit. It reproduced that commit ID and issued
four `fsync` calls. Git also used `mmap`, so bytes returned by `read`
exclude some accesses. Tig syncs each of the three new objects, the
directory, the staged journal and the directory again. The lock covers
all six syncs. Power-loss behavior depends on the
[storage assumptions](DESIGN.md). These traces measure system calls.

## Synchronized edits

Each client changes one existing path on its own branch of the same
4 MiB fixture. Tig publishes a single `put`. Git writes the same bytes
to a private worktree and runs `git commit -- fI`. Setup creates the
branches or worktrees sequentially. The editing phase excludes setup,
fixture creation and post-run checks. Each pair used the same host and
limits, one engine at a time.

The first two runs used the original Tig, the next two used slot
counting and the last two included direct block hashing. Tig went
first in `cold`, `newburst` and `finalone`. Git went first in the
other three. Each run used 100 clients and then 1,000. Run names
link to the raw data. The name `cold` indicates the first run only.
Filesystem caches were uncontrolled.

| Run | Engine | Clients | Setup s | p50 s | p95 s | Burst s | Edits/s | Max RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [cold](evidence/bursts/cold.txt) | Tig | 100 | 6.85 | 14.28 | 27.99 | 29.49 | 3.39 | 896 |
| [cold](evidence/bursts/cold.txt) | Git | 100 | 82.45 | 5.81 | 6.46 | 6.54 | 15.29 | 5472 |
| [cold](evidence/bursts/cold.txt) | Tig | 1000 | 68.39 | 93.57 | 231.22 | 255.08 | 3.92 | 2944 |
| [cold](evidence/bursts/cold.txt) | Git | 1000 | 234.22 | 22.53 | 45.90 | 46.52 | 21.50 | 5636 |
| [reverse](evidence/bursts/reverse.txt) | Tig | 100 | 4.06 | 3.70 | 7.47 | 7.97 | 12.55 | 896 |
| [reverse](evidence/bursts/reverse.txt) | Git | 100 | 10.48 | 2.81 | 3.20 | 3.22 | 31.08 | 5632 |
| [reverse](evidence/bursts/reverse.txt) | Tig | 1000 | 29.71 | 73.62 | 195.12 | 211.89 | 4.72 | 2944 |
| [reverse](evidence/bursts/reverse.txt) | Git | 1000 | 144.27 | 27.39 | 42.00 | 42.49 | 23.53 | 5636 |
| [newreverse](evidence/bursts/newreverse.txt) | Tig | 100 | 3.85 | 4.83 | 9.56 | 10.07 | 9.93 | 896 |
| [newreverse](evidence/bursts/newreverse.txt) | Git | 100 | 33.69 | 4.31 | 5.68 | 5.78 | 17.29 | 5504 |
| [newreverse](evidence/bursts/newreverse.txt) | Tig | 1000 | 34.60 | 74.76 | 194.92 | 211.80 | 4.72 | 2944 |
| [newreverse](evidence/bursts/newreverse.txt) | Git | 1000 | 188.23 | 22.96 | 44.26 | 44.94 | 22.25 | 5632 |
| [newburst](evidence/bursts/newburst.txt) | Tig | 100 | 2.54 | 3.75 | 7.38 | 7.83 | 12.77 | 896 |
| [newburst](evidence/bursts/newburst.txt) | Git | 100 | 10.41 | 2.08 | 3.17 | 3.19 | 31.37 | 5504 |
| [newburst](evidence/bursts/newburst.txt) | Tig | 1000 | 28.97 | 68.34 | 178.50 | 193.51 | 5.17 | 2944 |
| [newburst](evidence/bursts/newburst.txt) | Git | 1000 | 144.69 | 21.99 | 42.87 | 43.17 | 23.16 | 5632 |
| [finalone](evidence/bursts/finalone.txt) | Tig | 100 | 6.90 | 20.27 | 31.53 | 32.71 | 3.06 | 896 |
| [finalone](evidence/bursts/finalone.txt) | Git | 100 | 16.73 | 6.92 | 7.20 | 7.26 | 13.77 | 5504 |
| [finalone](evidence/bursts/finalone.txt) | Tig | 1000 | 80.00 | 277.42 | 773.20 | 917.39 | 1.09 | 2944 |
| [finalone](evidence/bursts/finalone.txt) | Git | 1000 | 756.84 | 21.17 | 43.47 | 44.19 | 22.63 | 5520 |
| [finaltwo](evidence/bursts/finaltwo.txt) | Tig | 100 | 2.96 | 3.69 | 7.66 | 8.18 | 12.22 | 896 |
| [finaltwo](evidence/bursts/finaltwo.txt) | Git | 100 | 13.33 | 2.38 | 4.15 | 4.27 | 23.40 | 5416 |
| [finaltwo](evidence/bursts/finaltwo.txt) | Tig | 1000 | 67.41 | 99.87 | 232.60 | 249.51 | 4.01 | 2944 |
| [finaltwo](evidence/bursts/finaltwo.txt) | Git | 1000 | 196.01 | 37.40 | 70.70 | 71.91 | 13.91 | 5512 |

On the shared host, the one-minute load average sampled at run
boundaries ranged from 2.36 to 71.09. Load also varied within each
pair. In the last two runs, the same Tig executable took 917.39 s
and 249.51 s for 1,000 edits. The corresponding Git worktree setups
took 756.84 s and 196.01 s. Both observations are included. Ordering,
contention and cache state limit comparisons between runs.

Including setup changes the scale of the gap. At 1,000 clients, setup
plus burst took 997.39 s for Tig and 801.03 s for Git in `finalone`,
then 316.92 s and 267.92 s in `finaltwo`. At 100 clients the ordering
depended on the run, with 39.61 s vs 23.99 s, then 11.14 s vs 17.61 s.
The sums exclude validation and use unrounded source times.

The [Bash driver](bench.mk) waits for every client to signal readiness
before releasing the group through a FIFO. It uses `EPOCHREALTIME`,
a wall clock. Worker start precedes process launch and finish follows
the timed command. The intervals include Git's file write. In 23 of
24 bursts the last worker started before any worker finished. In
`finalone` at 1,000 Tig clients, at most 996 intervals overlapped.
This describes outstanding requests. CPU execution shared one core
of quota.

* A `worker` row gives engine, count, client index, start and finish
  in µs since release, peak command RSS in KiB, user and system CPU
  seconds from GNU time and the returned or resolved ID. The table
  uses nearest ranks 50% and 95% of finish times including scheduling
  and lock waits. CPU readings have only centisecond precision.
* A `setup` row gives engine, count, elapsed µs, allocated bytes before
  and after setup and initial objects. A `burst` row gives engine,
  count, last finish, last start and first finish in µs, final allocated
  bytes and final objects. Rate divides count by last finish in seconds.
  Subtract the preceding allocated sizes for incremental disk costs.
* The largest single-command RSS excludes waiting shells. The whole
  job included both engines, setup, page cache and validation. Every
  paired job reached the 5 GiB cgroup memory limit at 1,000 clients
  with zero OOM kills. Peak task counts ranged from 2,955 to 3,000.
  The raw cgroup counters are cumulative within a job. Each set of
  `some` and `full` pressure rows follows CPU, memory, I/O order.

At 100 clients, Tig setup added 16,384 bytes and the edits added
3,321,856 bytes. Git setup added about 433 MB and edits added
4,120,576 bytes. At 1,000, Tig added 163,840 bytes then about 33.32 MB
and Git added about 4.33 GB then 41,000,960 bytes. These are allocated
blocks from `du -B1`. Tig offers isolation by snapshot ID. A checkout
for a build would add cost. The stores started with 1,278 Tig objects
and 1,026 Git objects. Setup added zero objects. Each edit added three
in either store, a blob, bucket and snapshot in Tig and a blob, tree
and commit in Git.

Every burst checked all client IDs and contents, unchanged main,
and full recovery or `git fsck`. All 13,200 results matched the
corresponding IDs for the same engine, fixture and client across
builds and orders. Tig and Git have different ID schemes.

### Work inside the lock

Each Tig burst also records five `head` calls before and after the
edits, five stream hashes and a separate traced write after validation.
The `cpu` rows give operation, N, repeats, elapsed, user and system
seconds. The `trace` rows give N, syscall name, count and summed seconds.
The additional write puts `probe` at `main:f1`. After 1,000 edits it
read 21,290,901 bytes in 7,631 reads, made 1,268 `openat` calls and
performed six syncs. The journal was 392,264 bytes and the distinct
snapshot files totaled 20,773,778 bytes. These are bytes returned
to userspace, which can come from the page cache.

A future way to reduce this repeated work is to serve several requests
under one lock. The current [cache proof](proofs/Lib.antt) requires
a checked read for every distinct target since loading the journal.
A retained prefix would need a new proof that each publication extends
the validated state, each request rechecks its expected tip, responses
follow durable publication and restart discards cached state. This
experiment keeps the existing one-process-per-operation protocol.

## Branch and batch runs

With **refs only**, the [final build](evidence/bursts/reference.txt)
created 1,000 Tig refs in 29.86 s and Git created them in 10.17 s.
Allocated bytes increased by 163,840 and 8,228,864 respectively.
The Tig journal reached the [predicted size](MEASUREMENTS.md#branch-costs)
of 164,371 bytes. Each store retained the original objects and every
new ref resolved to the fixture.

The same job ran the [earlier workloads](MEASUREMENTS.md#verified-cli)
natively with one batch per row. The 64 MiB fixture has 4,096 paths
of 16 KiB each. Both fixtures contain highly compressible zero-padded
decimal indexes. This driver launches processes without a release
barrier. It measures latency from each child's own start and throughput
from first launch through last wait using `date +%s%N`. The median
averages the middle ranks and p95 uses nearest rank. The
[field definitions](MEASUREMENTS.md#conditions-and-reproduction)
apply with native RSS and the resource settings below.

| MiB | Clients | Engine | Setup s | Median ms | p95 ms | Edits/s | Max RSS KiB | Setup bytes | Edit bytes |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | Tig | 0.03 | 58.60 | 58.60 | 16.34 | 512 | 0 | 32768 |
| 4 | 1 | Git | 0.10 | 70.86 | 70.86 | 13.71 | 5364 | 4337664 | 40960 |
| 4 | 10 | Tig | 0.37 | 638.09 | 930.31 | 10.66 | 640 | 0 | 335872 |
| 4 | 10 | Git | 1.39 | 361.20 | 374.96 | 26.42 | 5412 | 43339776 | 409600 |
| 4 | 100 | Tig | 2.63 | 3363.91 | 6978.87 | 12.96 | 896 | 16384 | 3321856 |
| 4 | 100 | Git | 13.53 | 3338.71 | 3580.21 | 26.73 | 5504 | 433360896 | 4120576 |
| 64 | 1 | Tig | 0.06 | 173.85 | 173.85 | 5.35 | 512 | 0 | 32768 |
| 64 | 1 | Git | 0.76 | 413.16 | 413.16 | 2.36 | 6180 | 67534848 | 102400 |
| 64 | 10 | Tig | 0.64 | 614.59 | 1065.72 | 9.27 | 640 | 0 | 335872 |
| 64 | 10 | Git | 11.27 | 1750.98 | 2990.59 | 3.33 | 6248 | 675311616 | 1024000 |
| 64 | 100 | Tig | 5.61 | 13491.36 | 24805.71 | 3.80 | 896 | 16384 | 3321856 |
| 64 | 100 | Git | 122.60 | 21559.81 | 30825.10 | 3.19 | 6332 | 6753214464 | 10240000 |

The 444 edit IDs match the earlier trials. `make faults` also
reproduced the [failure probes](MEASUREMENTS.md#failure-probes).
It checks overlap conflicts, stopping a Tig writer during staging,
killing a prepared Git ref transaction, rejection of missing or damaged
blobs and successful recovery after restoration. These controlled
failures cannot establish physical device durability.

## Reproduce the comparisons

Use the [driver at 172a2bc](https://github.com/vtemian/tig/tree/172a2bc560b0a2ef7e29e4ee6df78eb92bd4ee96)
for all three builds. For each run, set `TIG_KERNEL` to an absolute
path to the checked binary and `TMPDIR` to a fresh directory on local
disk. Check its SHA-256 against the recorded manifest. Use native
x86-64 Linux, Bash 5.2, Git 2.43.0, GNU Make, coreutils, GNU time,
util-linux and strace 6.8. The recorded jobs used a Ryzen 5 3600,
CPUs 4 and 5, a quota of 100 ms per 100 ms period, CPU and I/O
weights of 1, nice 19, idle I/O, 5 GiB memory and no swap for the job.
Allow 4,600 tasks for synchronized runs, 500 for the branch and
batch job, and at least 10 GiB of disposable space. Use fresh jobs
with these limits. The driver sets Git `core.fsync=committed`,
`gc.auto=0` and for synchronized runs `index.threads=1` and
`maintenance.auto=false`. The stores use different persistence
protocols.

```sh
set -euo pipefail
test -x "${TIG_KERNEL:?}"
test -d "${TMPDIR:?}"
export LC_ALL=C TIG_RUNNER= GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_TERMINAL_PROMPT=0 GIT_CONFIG_COUNT=1
export GIT_CONFIG_KEY_0=core.preloadIndex GIT_CONFIG_VALUE_0=false
export GIT_AUTHOR_DATE=2026-01-01T00:00:00Z GIT_COMMITTER_DATE=2026-01-01T00:00:00Z
export TIG_KERNEL TMPDIR
driver=$(mktemp -d)
git archive 172a2bc560b0a2ef7e29e4ee6df78eb92bd4ee96 Makefile bench.mk | tar -x -C "$driver"
cd "$driver"
# Use one order per job. Reverse ENGINES for the other order.
make burst ENGINES='tig git' PROFILE=1 WORKERS=100
make burst ENGINES='tig git' PROFILE=1 WORKERS=1000
# In a separate job using the final build and the same environment
make refs
make bench
make faults
make bench FILES=4096 BYTES=16384 ENGINES='git tig'
```

From a full clone of the reporting revision, run `make evidence`.
It checks hashes, manifests, driver revisions and receipt agreement.
Raw files omit host paths, process IDs and unrelated diagnostics.
The [profile data](evidence/bursts/profiles.txt) ties builds and
controlled inputs to the same IDs. The timings are observations,
and the checker does not attest the physical host or its clock.
