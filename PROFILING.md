# Tig v0 archive — Where a Tig edit spends time

> These results describe the retired SQLite prototype. Use the
> [historical checkout](https://github.com/vtemian/tig/tree/90000571468852e1ed3d8b3f05968ba6519c5ffc)
> to reproduce them or audit the original data with `make evidence`.
> See [current measurements](README.md) for the Rattle implementation.

The original writer started the checked executable three times inside
one SQLite transaction. One process can check the same three groups of
requests in order. At 100 agents, batching reduced median child CPU from
22.63 to 7.90 ms per put. Starting that process earlier and preparing
bucket slots outside the transaction cut the median writer interval
further. CLI startup and writer admission still took seconds under load
on this three-core allocation.

These are **instrumented Tig diagnostics**. Use the separate
[paired CLI runs](BENCHMARK.md) for comparisons with Git.

## What does a process cost?

We saved one [synthetic put](evidence/profile/put.json) from agent 0
with request lengths 56, 6,648 and 144 bytes. The kernel checked the ref
and tail, three candidate objects and the event. [Replay](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/bench/launch.py)
requires the five answer bytes `01 02 02 02 01` every time. It uses no
database, lock or working tree. Split starts three processes. Batch sends
the concatenation to one fresh process. The 32-copy case sends 32 such
batches to one process. It measures incremental dispatch and pipe costs,
without applying those writes.

Each cell gives **median wall / child CPU in ms** from
[30 trials per host](evidence/profile/launch.jsonl). Each command had
one warm-up. Trials alternated forward and reverse order. Child CPU
includes user and system time. Wall also includes the parent, pipes,
process creation, scheduling and teardown.

| Command | ARM64 Spark | x86-64 control |
| --- | ---: | ---: |
| /bin/true | 1.618 / 0.422 | 0.720 / 0.525 |
| Python pass | 14.045 / 10.221 | 60.210 / 17.216 |
| QEMU version | 2.035 / 0.766 | 2.511 / 1.120 |
| QEMU split | 24.216 / 19.148 | 76.174 / 23.712 |
| QEMU batch | 8.705 / 6.763 | 10.390 / 8.226 |
| QEMU 32 copies | 11.713 / 8.444 | 14.299 / 11.390 |
| Native split | unavailable | 4.740 / 0.874 |
| Native batch | unavailable | 1.531 / 0.291 |
| Native 32 copies | unavailable | 1.191 / 0.750 |

* On Spark the median **within-trial** split minus batch difference was
  15.689 ms wall and 12.262 ms child CPU. An additional 31 copies took
  1.859 ms extra child CPU, about 60 µs each. The two avoided launches
  account for substantially more CPU than processing 31 extra copies.
* On x86-64 we ran the exact same executable directly and through
  qemu-x86_64-static on the same core. The paired batch premium was
  8.487 ms wall and 7.910 ms child CPU. This includes emulator startup,
  guest loading and translation. Neither the version command nor a
  subtraction across machines measures translation alone. We have no
  native ARM64 verdict measurement.
* Both hosts were shared. Spark allowed CPUs 9–11, 300% CPU, 8 GiB,
  nice 16 and idle I/O. The x86 control used CPU 9, 40% CPU, 384 MiB
  and nice 19. Throttling especially affects the x86 wall samples.
  Both used QEMU 8.2.2 with `QEMU_CPU=max`.

## Concurrent writers

Each stage used the same 64 MiB seed and 1,000 refs. Two rounds ran
10 then 100 agents, then 100 then 10, restoring a closed database between
bursts. Every put used a separate CLI process and connection. Recovery
and full manifest checks followed each burst. [Raw traces](evidence/profile/trace.jsonl)
include all 880 edits, snapshot IDs, start offsets, CPU times and loads.

| Stage | Change |
| --- | --- |
| [pre](https://github.com/vtemian/tig/tree/c3e8d5a490d23a09e647770d31d4bc48764dde1c) | Three kernel invocations inside the writer interval |
| [fused](https://github.com/vtemian/tig/tree/0fe9e456e400d9578d2536007e325157fcfa82fc) | One ordered request, check every reply before applying writes |
| [warm](https://github.com/vtemian/tig/tree/ec85df38e9a29162d961b6c9fdfefe05f8bac884) | Start the child before requesting the writer lock |
| [post](https://github.com/vtemian/tig/tree/ddb5568111034275aa6d52ac30553a2e85b6fb61) | Fetch bucket rows together and precompute slots by exact bytes |

Times are pooled per-edit medians in ms. The last column shows each
burst's instrumented edits/s in trial order. Medians do not add.

| Stage | Agents | Launch + setup | Wait | Hold | Verdict | Links | SQL | Commit | Child CPU | Edits/s |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| pre | 10 | 259.31 | 333.50 | 70.61 | 35.97 | 13.62 | 3.03 | 16.04 | 24.68 | 9.10, 7.65 |
| fused | 10 | 223.54 | 158.81 | 53.80 | 12.21 | 17.22 | 3.57 | 15.60 | 9.31 | 9.96, 10.72 |
| warm | 10 | 306.34 | 210.83 | 38.76 | 3.65 | 13.56 | 3.03 | 16.20 | 7.82 | 10.24, 8.99 |
| post | 10 | 323.93 | 37.31 | 30.44 | 6.23 | 0.66 | 2.36 | 14.40 | 10.02 | 12.03, 17.45 |
| pre | 100 | 1580.10 | 4154.63 | 74.86 | 34.38 | 13.92 | 3.17 | 17.37 | 22.63 | 7.95, 10.28 |
| fused | 100 | 1588.19 | 3667.92 | 56.77 | 11.34 | 20.71 | 3.40 | 13.85 | 7.90 | 11.56, 9.77 |
| warm | 100 | 1304.26 | 2550.84 | 41.65 | 3.72 | 14.13 | 3.14 | 14.64 | 9.01 | 13.18, 15.35 |
| post | 100 | 2091.99 | 2136.02 | 29.48 | 5.64 | 0.68 | 2.30 | 14.66 | 9.09 | 11.10, 13.06 |

**A shorter median hold alone did not predict throughput.** At 100
agents the last step reduced the median count of in-transaction
`Connection.execute` calls from 284 to 30. Slot projection took a median
296.71 ms before admission under load. Mean hold was 53.13 ms
at warm and 53.48 ms at post. Both post bursts were slower than warm at
100 and faster at 10. Extra pre-lock reads, more simultaneously live
children, host load and scheduling matter. The final adapter also rejects
an unpublished staged snapshot. Its paired CLI results are reported
separately from these four stages.

### Reading the clock

* [Launch and setup](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/bench/trace.py) run from the driver's subprocess call
  through Python startup, imports, tracing and CLI parsing to the SQLite
  connection attempt. Open includes connection, pragmas, pre-lock reads
  and child creation where applicable. Post separates prefetch projection
  time from open. Startup work can overlap other writers.
* Wait measures the call to BEGIN IMMEDIATE including busy retries and
  scheduling. Hold starts on return and ends when the transaction context
  exits. It includes synchronous verdict waits, link decoding, timed SQL
  execution and fetches, residual Python work and commit. Commit includes
  SQLite journal and sync work. These are elapsed intervals around APIs.
  They cannot isolate device latency or exact internal lock transitions.
* The verdict column covers `Batch.execute` while holding the transaction.
  With prelaunch it excludes any startup already overlapped. Child CPU
  spans the whole child lifetime. Neither measure alone gives QEMU cost.
* Finish includes capture output and process teardown. [The driver](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/bench/profile.py)
  also times input generation and trace parsing in edit latency. Throughput
  includes the delay from barrier release to worker dispatch, up to 1.35 s
  here. Tracing itself adds overhead. No caches were flushed.

## Reproduce

Use the [proof setup](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/PROOFS.md#reproduce) and absolute `TIG_KERNEL` and
`TIG_RUNNER` paths. Keep one kernel across runs. Exact source and binary
identities are in the [manifest](evidence/profile/manifest.json). For
each stage use a clean checkout at the linked revision, set `stage` to
its table name and keep output outside the checkout.

```sh
export QEMU_CPU=max
spark_run() {
  systemd-run --user --scope -p MemoryMax=8G -p CPUQuota=300% -p IOWeight=10 \
    taskset -c 9-11 nice -n 16 ionice -c 3 "$@"
}
spark_run python3 -m bench.profile --agents 10 100 --rounds 2 \
  --capture "../$stage-put.json" > "../$stage-trace.jsonl"
```

Use [the control revision](https://github.com/vtemian/tig/tree/329d5625cba463b8e331307893d24215acc09edb)
or the current replay script with the same pre capture on both hosts.
On the x86 host set the runner path to its own QEMU binary.

```sh
# ARM64
spark_run python3 bench/launch.py ../pre-put.json > ../arm.json
# x86-64
export QEMU_CPU=max
systemd-run --user --scope -p CPUQuota=40% -p MemoryMax=384M -p MemorySwapMax=0 \
  -p IOWeight=1 taskset -c 9 nice -n 19 \
  python3 bench/launch.py ../pre-put.json --native > ../x86.json
```

In the current full clone, `make evidence` checks the recorded digests,
revision inputs, coverage, snapshot identities and timing arithmetic and
prints the tables. It does not rerun proofs or measurements.
