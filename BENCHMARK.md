# Virtual branches and concurrent edits

## Rattle executable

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
  Checking a new root currently decodes every linked bucket. Recovery
  loads the complete object set and journal into memory and checks every
  row. The history scans can take quadratic time. Large repositories
  need better read and replay costs.
* The same [fault scenarios](#historical-faults) produced the same
  outcomes, including the Git lock left by a kill at prepare. These
  are process-kill tests. No device lost power.

### Reproduce this round

Use a clean checkout of the measured revision, the matching
[proof build](PROOFS.md#reproduce) and absolute kernel and emulator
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
prints both sets of results. A short exercise of the current code is
`python3 -m bench.run --files 128 --size 256 --refs 20 --agents 1 10`.
