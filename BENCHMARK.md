# Tig v0 archive — Virtual branches and concurrent edits

> These results describe the retired SQLite prototype. Use the
> [historical checkout](https://github.com/vtemian/tig/tree/90000571468852e1ed3d8b3f05968ba6519c5ffc)
> to reproduce them or audit the original data with `make evidence`.
> See [current measurements](README.md) for the Rattle implementation.

## Optimized writer

At 100 agents, the optimized Tig CLI completed 9.20 and 11.90 edits/s.
The original writer completed 8.37 and 7.06 in the corresponding orders.
Both median and p95 latency improved in these 100-agent runs. At 10
agents, throughput improved in one round and fell in the other.

**Neither engine led consistently on edit throughput.** At both agent
counts, Git won one final round and Tig won one. Git finished the serial
merges sooner in every round. The [writer profiles](PROFILING.md)
separate process startup, QEMU, admission waits and transaction work.
None of those timing probes ran inside the CLI comparisons below.

### Final adapter

[392aed1](https://github.com/vtemian/tig/tree/392aed1b4832c73ea5f2089a68a21709131c10c9)
includes batching, early kernel startup, precomputed bucket slots and
the single-snapshot guard. See raw [round 1](evidence/profile/final-cases.jsonl),
[round 2](evidence/profile/final-reverse.jsonl) and
[fault probes](evidence/profile/final-faults.jsonl).

| Agents | Engine | Round | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | git | 1 | 1202.38 | 1308.99 | 7.60 | 0.74 | 345.7 |
| 10 | git | 2 | 1019.89 | 1057.16 | 9.43 | 0.84 | 220.5 |
| 10 | tig | 1 | 502.10 | 717.91 | 13.92 | 1.34 | 466.4 |
| 10 | tig | 2 | 911.20 | 1155.50 | 8.64 | 1.66 | 415.9 |
| 100 | git | 1 | 5137.48 | 9140.82 | 10.83 | 16.66 | 562.9 |
| 100 | git | 2 | 7708.92 | 9369.43 | 10.34 | 9.11 | 647.0 |
| 100 | tig | 1 | 4931.34 | 9826.54 | 9.20 | 24.84 | 2506.1 |
| 100 | tig | 2 | 5806.04 | 7933.94 | 11.90 | 17.04 | 2601.4 |

* The 1,000 agent refs cost 266,240 allocated bytes in Tig, with zero
  added objects and no populated worktrees. At 100 agents Git added
  8,261,632–8,265,728 bytes for refs and reflogs, then 6,774,378,496
  bytes for the linked worktrees. Tig provides key-based access here.
  The cost of materializing a build root is outside this comparison.
* After 100 edits and merges Tig occupied 76,423,168–76,427,264 bytes
  with 375 buckets and 202 snapshots. Git occupied
  6,906,851,328–6,906,855,424 bytes with 600 trees and 201 commits.
  Both went from 4,096 to 4,196 blobs. Merges reused the blobs.
* Tig's sampled process-tree RSS at 100 agents rose from 1,830–1,920
  MiB before optimization to 2,506–2,601 MiB. Prelaunch allows many
  more kernel processes to coexist. The [sampler](#measurements) counts
  shared pages repeatedly and can miss short peaks.
* Across the three revisions all 24 cases passed manifest, ancestry,
  isolation and integrity checks. Every snapshot ID matched prior runs
  of the same engine and agent count. Both new ten-probe matrices
  reproduced the [historical fault outcomes](#historical-faults).
  Kills around commit test process failure. Durability across power loss
  still depends on SQLite, the filesystem and the device honoring flushes.

### Baseline with the same kernel

[329d562](https://github.com/vtemian/tig/tree/329d5625cba463b8e331307893d24215acc09edb)
has the original writer. See raw [round 1](evidence/profile/pre-cases.jsonl)
and [round 2](evidence/profile/pre-reverse.jsonl).

| Agents | Engine | Round | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | git | 1 | 976.81 | 1054.13 | 9.48 | 0.62 | 325.3 |
| 10 | git | 2 | 552.58 | 723.86 | 13.76 | 0.53 | 220.7 |
| 10 | tig | 1 | 639.53 | 1154.47 | 8.66 | 1.25 | 281.0 |
| 10 | tig | 2 | 556.58 | 1005.24 | 9.92 | 1.24 | 352.7 |
| 100 | git | 1 | 6882.44 | 8192.20 | 11.35 | 7.49 | 613.2 |
| 100 | git | 2 | 5553.99 | 6612.93 | 14.97 | 7.88 | 772.2 |
| 100 | tig | 1 | 6238.10 | 11017.61 | 8.37 | 20.47 | 1920.0 |
| 100 | tig | 2 | 8153.09 | 13248.61 | 7.06 | 19.72 | 1830.4 |

### Intermediate adapter

[ddb5568](https://github.com/vtemian/tig/tree/ddb5568111034275aa6d52ac30553a2e85b6fb61)
is the last profiled step, before the extra staged-snapshot guard.
These [two rounds](evidence/profile/post-cases.jsonl) and
[fault probes](evidence/profile/post-faults.jsonl) are separate from
the final results.

| Agents | Engine | Round | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | git | 1 | 647.89 | 736.05 | 13.57 | 0.54 | 494.7 |
| 10 | git | 2 | 670.49 | 938.65 | 10.65 | 0.63 | 387.0 |
| 10 | tig | 1 | 630.30 | 1049.00 | 9.46 | 1.08 | 549.8 |
| 10 | tig | 2 | 508.64 | 831.65 | 11.97 | 1.71 | 424.2 |
| 100 | git | 1 | 6037.92 | 9243.92 | 10.24 | 6.42 | 612.8 |
| 100 | git | 2 | 5003.65 | 5913.76 | 16.54 | 9.13 | 627.5 |
| 100 | tig | 1 | 3965.90 | 6432.26 | 14.24 | 19.56 | 2447.6 |
| 100 | tig | 2 | 6774.50 | 10389.54 | 9.17 | 19.01 | 2451.4 |

### Reproduce the comparison

Use clean full clones at the three revisions above and the same checked
x86-64 kernel from [6473def](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/PROOFS.md#evidence) throughout. The
[paired record](evidence/profile/paired.json) binds the raw results,
test trees and executable digests to the [profile manifest](evidence/profile/manifest.json).
The unchanged [driver](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/bench/run.py) used 4,096 files of 16 KiB, 1,000
refs and [the same timing definitions](#measurements) for every case.
All runs used native Git 2.43.0 with `core.fsync=all`, Python 3.12.3,
SQLite 3.45.1 with DELETE and EXTRA, and QEMU 8.2.2 for the kernel.

The Spark jobs ran one benchmark at a time on CPUs 9–11 with 300% CPU,
8 GiB, nice 16, idle I/O and ext4 on NVMe. Other jobs shared the host.
Some tests ran on other cores. One-minute load at case starts ranged
from 32.7 to 91.3. We did not flush caches. Each round is one burst per
engine and count. These samples cannot establish a general speedup.

Set absolute kernel and emulator paths as in the
[proof setup](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/PROOFS.md#reproduce). Use at least 10 GiB and 500,000 free
inodes for scratch. Set `stage` to `pre`, `post` or `final` for the
corresponding checkout. The collection order was pre, post, final,
final reverse, pre reverse. The reverse command flips which engine
runs first at each count.
Both single-round invocations emit trial zero. The report displays the
reverse run as round two.

```sh
export QEMU_CPU=max
measure_tig() {
  systemd-run --user --scope -p MemoryMax=8G -p CPUQuota=300% -p IOWeight=10 \
    taskset -c 9-11 nice -n 16 ionice -c 3 python3 -m "$@"
}
# Main runs
rounds=1
if [ "$stage" = post ]; then rounds=2; fi
if [ "$stage" != pre ]; then
  measure_tig bench.faults > "../$stage-faults.jsonl"
fi
measure_tig bench.run --agents 10 100 --rounds "$rounds" > "../$stage-cases.jsonl"
```

Run the following with the same helper in the final and pre checkouts, in that order.

```sh
measure_tig bench.run --agents 100 10 --rounds 1 > "../$stage-reverse.jsonl"
```

## Earlier Rattle executable

Tig used 260 KiB for 1,000 additional refs and no agent checkouts.
At 100 agents Git published more edits per second and completed the
serial merges sooner. This is one paired round on a busy shared machine.
Tig's checked x86-64 kernel ran through QEMU. Git, Python and SQLite ran
natively on ARM64. These numbers characterize that setup only.

[Raw measurements](evidence/refined-cases.jsonl) and
[ten fault probes](evidence/refined-faults.jsonl) were collected at
[100643b](https://github.com/vtemian/tig/tree/100643b283f19cef1f180c198b4dccbf2bb87e0d).
[The manifest](evidence/refinement.json) pins the kernel used for this run
and the subsequent whole-state proofs. All six cases passed the oracle
and integrity checks. Every seed, edit and merge ID matched its historical
counterpart for the same engine and agent count.

| Agents | Engine | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | Git | 317.46 | 317.46 | 3.15 | 0.07 | 154.7 |
| 1 | Tig | 135.65 | 135.65 | 7.37 | 0.14 | 111.8 |
| 10 | Git | 610.39 | 705.24 | 14.16 | 0.62 | 1067.7 |
| 10 | Tig | 592.40 | 1177.21 | 8.45 | 1.64 | 334.4 |
| 100 | Git | 5142.42 | 6527.19 | 15.11 | 6.69 | 657.2 |
| 100 | Tig | 5525.57 | 10149.49 | 9.13 | 18.02 | 1883.8 |

The fixture has 4,096 deterministic 16 KiB files and 1,000 virtual
branches per case. The [timing definitions](#measurements) apply to
both generations. RSS includes the driver and transient subprocesses
and can count shared pages multiple times. Edit latency includes
kernel startup, emulation and SQLite writer contention. The experiment
cannot separate their individual costs.

* Branches add an event plus ref and tip index entries. Allocation grew
  266,240 bytes in all three Tig cases, about 266 bytes per branch with
  SQLite page effects. Creating the 1,000 refs took 35.58–49.37 seconds.
  Git used 8,265,728 bytes for loose refs and reflogs, then 6,774,378,496
  more bytes for 100 populated worktrees. Neither engine duplicated
  objects when creating branches. Tig does not materialize build roots.
* At 100 agents both engines reached 4,196 blobs from 4,096. Merges
  added no blobs. Tig finished with 375 buckets, 202 snapshots and
  76,439,552 allocated bytes. Git finished with 600 trees, 201 commits
  and 6,906,855,424 allocated bytes including all checkouts.
* An edit writes changed buckets and a root with at most 256 links.
  This writer decoded every linked bucket inside the transaction. Recovery
  loads the complete object set and journal into memory and checks every
  row. The history scans can take quadratic time. Large repositories
  need better read and replay costs.
* The same [fault scenarios](#historical-faults) produced the same
  outcomes, including the Git lock left by a kill at prepare. These
  are process-kill tests. No device lost power.

### Reproduce this round

Use a clean checkout of the measured revision, the matching
[proof build](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/PROOFS.md#reproduce) and absolute kernel and emulator
paths. On Spark the workload used CPUs 9–11, 300% CPU quota, 8 GiB
memory limit, idle I/O, nice 16 and ext4 on NVMe. Host one-minute load
at case starts ranged from 33.3 to 54.3. There was no cache flush.
Allow at least 10 GiB and 500,000 free inodes in the scratch directory.

```sh
export QEMU_CPU=max
systemd-run --user --scope -p MemoryMax=8G -p CPUQuota=300% -p IOWeight=10 \
  taskset -c 9-11 nice -n 16 ionice -c 3 python3 -m bench.faults > ../refined-faults.jsonl
systemd-run --user --scope -p MemoryMax=8G -p CPUQuota=300% -p IOWeight=10 \
  taskset -c 9-11 nice -n 16 ionice -c 3 python3 -m bench.run --rounds 1 > ../refined-cases.jsonl
```

## Historical decision-table prototype

All 12 historical cases passed the content, history and isolation checks.
In both 100-agent rounds, Tig had lower median edit latency and took longer
to merge the results sequentially. The second round's edit throughput was
nearly tied. Two observations on a shared machine cannot establish a general
speed advantage.

[Raw cases](evidence/cases.jsonl) at [b4e17ca](https://github.com/vtemian/tig/tree/b4e17ca12e0a546aa0452e53437c04eaf85451cd)
contain every seed, edit and merge ID, start offset, edit latency, merge
duration, disk sample, object count and environment. These runs precede the
optional validated-result guard. These results apply only to the earlier table-based runtime.

## Measurements

| Agents | Engine | Round | Median ms | p95 ms | Commits/s | Merge s | RSS MiB |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | git | 1 | 191.33 | 191.33 | 5.23 | 0.04 | 92.7 |
| 1 | git | 2 | 305.77 | 305.77 | 3.27 | 0.04 | 100.9 |
| 1 | tig | 1 | 40.64 | 40.64 | 24.60 | 0.04 | 104.5 |
| 1 | tig | 2 | 48.49 | 48.49 | 20.62 | 0.04 | 113.5 |
| 10 | git | 1 | 358.82 | 562.04 | 17.78 | 0.49 | 207.2 |
| 10 | git | 2 | 519.79 | 655.21 | 15.26 | 0.50 | 145.3 |
| 10 | tig | 1 | 191.18 | 332.25 | 29.94 | 0.62 | 226.6 |
| 10 | tig | 2 | 162.00 | 269.55 | 36.70 | 0.53 | 791.1 |
| 100 | git | 1 | 3635.74 | 4271.36 | 22.81 | 5.47 | 1364.9 |
| 100 | git | 2 | 3776.80 | 4056.90 | 24.36 | 4.99 | 1133.1 |
| 100 | tig | 1 | 1748.18 | 3062.26 | 29.46 | 7.58 | 1472.3 |
| 100 | tig | 2 | 1417.52 | 3028.52 | 24.57 | 8.33 | 1320.0 |

Each worker replaced a different 16 KiB file on its own branch and returned
the resulting ID. Latency includes data generation, CLI startup and response.
Tig ran one put process. Git wrote the file and ran add, commit and rev-parse.
Throughput is completed publications divided by time from barrier release
to the final response. The p95 is nearest rank within one burst. For one
agent both latency columns are the same single observation. Merge seconds
sum the subsequent single-threaded merges in agent order, including reading
the resulting IDs. Setup, verification and teardown are outside both timers.

RSS is the maximum sampled sum of live resident pages during the edit phase,
including the driver and excluding its sampler. The sampler waited 10 ms
between traversals of Linux process and thread lists. It can miss short
processes, count shared pages multiple times and include transient forked
copies of the driver, whose baseline was about 87–96 MiB. The 791 MiB sample
at ten agents illustrates the variability. These are neither memory bounds
nor unique physical bytes. No memory advantage is established.

## Historical storage

The fixture has 4,096 deterministic text files across 64 directories,
64 MiB total. Every case creates 1,000 agent refs from the same seed. The
numbers below are allocated byte deltas measured by GNU du. Apparent sizes
are in the raw rows.

| Stage | Tig | Git |
| --- | ---: | ---: |
| 1,000 refs above seed | 184,320 | 8,265,728 |
| 1 populated agent worktree above refs | 0 | 67,747,840 |
| 10 populated agent worktrees above refs | 0 | 677,441,536 |
| 100 populated agent worktrees above refs | 0 | 6,774,378,496 |
| Total after 100 edits and 100 merges, round 1 | 76,316,672 | 6,906,855,424 |
| Total after 100 edits and 100 merges, round 2 | 76,324,864 | 6,906,855,424 |

Tig has **no materialized checkout**. An agent reads immutable objects and
submits changes by key. Each branch adds one event and an index entry. The
singleton tail is overwritten. For B branches of bounded name length,
incremental metadata is O(B), independent of the number of paths. Dividing
the observed page growth by 1,000 gives about 184 allocated bytes per Tig
ref in this fixture, including page effects. Git branches also reuse objects.
Git's measurement uses loose refs and reflogs, and its totals include the
primary checkout, linked worktrees and indexes. This does not measure Git
plumbing without checkouts or the expense of materializing a Tig build root.

An edit writes one snapshot root of at most 256 bucket IDs, changed buckets
and any novel blobs. For F uniformly distributed keys, a one-key edit
rewrites about F/256 entries plus the root. Worst case, all F share one
bucket. Branch creation reads the bounded snapshot root. Ancestry search
can traverse the entire history, and one writer holds the database lock
through a merge. At 100 agents both stores went from 4,096 to 4,196 blobs.
Merges reused those blobs. Tig ended with 375 buckets and 202 snapshots,
Git with 600 trees and 201 commits. Tig includes an empty genesis.

## Historical controls and correctness

* Same shared DGX Spark, ARM64 Linux 6.17, ext4 on NVMe, CPUs 5–7, 300%
  CPU and 8 GiB memory limits, nice 15, idle I/O priority. GNU stat labels
  the filesystem family ext2/ext3. The mount type was checked with findmnt.
  Case starts had one-minute host loads of about 17–42. No cache flush.
* Fresh disposable state per case. Engine order alternates by agent count
  and reverses in round two. Fixed author, time and input generator. Git
  2.43.0 uses SHA-1, compression, core.fsync=all, no automatic GC, one
  checkout worker and index thread and no index preloading. Tig uses Python
  3.12.3, SHA-256 and SQLite 3.45.1 with DELETE journal and synchronous EXTRA.
  These policies do not imply identical durability.
* Seed and ref setup use an in-process Tig connection and separate Git
  commands. Avoid comparing those setup timers as equivalent API costs.
  Disk scans before edits may warm caches.
* Each case checks every ref, each agent manifest against the seed plus
  its one change, every intermediate merge manifest and ordered parents
  against an independent oracle, and object integrity via recover or Git
  fsck. Failure aborts the run. Both rounds produced identical IDs per
  engine and workload.

## Historical faults

[Ten separate one-file probes](evidence/faults.jsonl) ran at
[4bb5479](https://github.com/vtemian/tig/tree/4bb5479dde35730e39171f92aac78df7ebd1b177)
on the same Spark with CPU 12 and nice 18. Both tools reported competing
edits, preserved both ref values and detected removal and corruption of a
referenced blob. Git also left an unmerged index on conflict.

The harness sent SIGKILL just before SQLite COMMIT or after Git update-ref
prepare, and separately after each commit acknowledgement. Fresh processes
verified the old or new head as appropriate and read both historical and
current bytes. Tig accepted a subsequent write in both cases. Git accepted
it after acknowledgement. Killing Git at prepare left two lock files and
blocked a fresh update. The restart timer covers integrity and head checks
only. This tests process loss at selected boundaries, not sudden power loss.

## Reproduce the historical measurements

Use a full clone. Run the following in a clean checkout with at least
10 GiB of scratch space and 500,000 free inodes. Redirect results outside
the checkout. To match the recorded input revisions, run the performance
and fault commands in clones checked out at the respective linked commits.

```sh
make test
systemd-run --user --scope -p MemoryMax=8G -p CPUQuota=300% -p IOWeight=10 \
  taskset -c 5-7 nice -n 15 ionice -c 3 python3 -m bench.run --rounds 2 > ../cases.jsonl
taskset -c 12 nice -n 18 python3 -m bench.faults > ../faults.jsonl
```

On the current branch, `make evidence` checks the archived inputs and
prints all sets of results. A short exercise of the current code is
`python3 -m bench.run --files 128 --size 256 --refs 20 --agents 1 10`.
