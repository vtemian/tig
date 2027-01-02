# CPU cost of reopening the journal

## After optimizing the Lean reader

[Native x86-64 probes](evidence/lto-replay.txt) used the
[verified binaries at 6609aad](https://github.com/vtemian/tig/blob/6609aad/lean-rust/evidence/lto-checks.txt) on the same host class and
limits described below. Each row is the median CPU time in milliseconds
of four independent processes per command, alternating the two binaries
on the same immutable image. The fixture was on a private tmpfs. The
`sha256` command reads one concatenated stream with no snapshot cache.

| Prior edits | Rattle head | Lean head | Rattle sha256 | Lean sha256 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0.8800 | 3.5425 | 0.3965 | 2.6035 |
| 25 | 6.2825 | 7.2395 | 4.2600 | 5.2075 |
| 50 | 11.1345 | 9.4795 | 7.7925 | 6.9280 |
| 75 | 15.9020 | 11.6845 | 11.4725 | 9.1120 |
| 100 | 21.1455 | 14.4780 | 15.0015 | 11.2710 |

Lean starts more slowly on the small history. With 100 prior edits,
the median CPU for `head` fell from 332.692 ms in the original executable
to 14.478 ms in this build. Rattle took 21.1455 ms in the latter run.
This measurement omits object staging, competing writers, disk syncs
and all edits. [The disk trials](README.md#native-x86-64-comparison-with-executable-lean)
measure completion at 100 agents.

The [reader](Ledger.lean) keeps one template per open. Each reused
[span](Template.lean) must match its canonical bytes and incoming key.
A changed group is revalidated. A shape mismatch can fall back to the
ordinary decoder. A [cached hash state](Stream.lean) can skip only
complete, equal blocks starting at byte zero. Every target still needs
authentication. The hash and window comparisons run on packed bytes.
[The proof map](COVERAGE.md#packed-representation-and-replay) describes
how the substitutions are checked.

## Original 3.56× slowdown

The [native x86-64 burst](evidence/lean-native-burst.txt) took 28.24 s
on average for Lean and 7.93 s for Rattle. **Each writer authenticates
and decodes the history under the exclusive lock.** The second writer
has one more distinct root to process than the first, the third has two
more, and so on. The 100 branch names initially share the same target.
After the release each writer leaves a distinct new snapshot.

In this fixture the number of distinct targets read by the planners is
`2 + 3 + … + 101 = 5,150`. Of these, 5,050 are nonempty. A nonempty root
has 252 slot entries. That is 1,272,600 slot entries during replay alone.
These are visits across short-lived processes. Only 300 new objects were
stored, and each binary returned exactly the same 100 IDs.

### What was measured on x86-64 before optimization

The original worker rows contain GNU time's user CPU seconds, rounded
to hundredths per process. Their sums are 1.63 and 1.74 s for Rattle
and 21.33 and 21.66 s for Lean. **The difference in reported user CPU
is about 19.81 s**. The elapsed difference is 20.31 s. The two measures
overlap and the per-process precision precludes a precise attribution
of the remaining fraction. Summing worker latencies would count time
waiting for earlier writers many times.

[Additional native probes](evidence/replay-x86.txt) used the same two
ELFs on the same shared Ryzen 5 3600, with affinity 4,5 and a one-CPU
quota. Job `tig-lean-a81f-1021/p2` used a private 64 MiB tmpfs for the
fixture. The earlier attempt to rerun the disk workload was stopped on
I/O pressure during setup. These probes measure CPU on immutable images,
outside the burst. They make no disk latency or durability comparison.
Rattle created each image in deterministic order. Both binaries read
the same files and the journal stayed unchanged. The checksum command
read the concatenated snapshot bytes over stdin, with its output checked
against Python's hashlib. Four child CPU samples per cell, alternating
order. Values are medians in milliseconds, including process startup.

| Prior edits | Snapshot bytes | Rattle head | Lean head | Rattle sha256 | Lean sha256 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 20,778 | 0.899 | 9.957 | 0.421 | 5.365 |
| 25 | 539,603 | 5.911 | 89.126 | 4.324 | 48.214 |
| 50 | 1,058,428 | 11.031 | 168.581 | 8.172 | 93.749 |
| 75 | 1,577,253 | 15.882 | 249.146 | 11.778 | 138.058 |
| 100 | 2,096,078 | 20.950 | 332.692 | 16.563 | 185.923 |

The increase per additional snapshot averages 3.23 ms in Lean and
0.20 ms in Rattle for `head main`. This read-only command takes the
lock and reopens the store without any publication or directory sync.
Linear interpolation between successive rows for histories 0 through
99 gives **15.71 s of additional CPU** (16.793 vs 1.084) for the read-only
proxy alone. This is an estimate, since the burst used a different order
and the actual writers also validate buckets, stage data and write the log.
Do not add the checksum times to the head times. The head operation already
hashes each object. One large stdin buffer and many small file reads also
have different allocation and padding costs.

### Which Lean functions used the CPU before optimization

A [separate ARM64 diagnostic](evidence/replay-arm.txt) relinked the
original Spark objects with [timing wrappers](profile.c) for selected
calls between compilation units. The diagnostic ran the same 100 edits in
order. It verified all IDs, recovery and payloads against the unmodified
CLI. Job `tig-lean-a81f-1021/profile` used one idle-priority CPU. Paths in
the hash list are shortened. The diagnostic ELF has its own hash.

| Exclusive CPU per put on Spark | All 100 | First 25 | Last 25 |
| --- | ---: | ---: | ---: |
| Total (ms) | 269.551 | 109.296 | 432.841 |
| address | 105.324 | 40.951 | 169.848 |
| readSnapshot | 89.295 | 23.846 | 157.105 |
| readBucket | 9.057 | 9.578 | 8.504 |
| readLog + encodeLog + replay | 3.485 | 2.418 | 4.396 |
| Rust host calls | 9.960 | 6.684 | 12.932 |
| Other | 52.432 | 25.819 | 80.056 |

Addressing and snapshot decoding together accounted for **72.2%** of
measured process CPU on Spark. Addressing includes seals and staged
objects. Host CPU excludes time blocked in the kernel. Other includes
startup, buffer conversions outside the host calls, allocation, planner
work and measurement overhead. These are ARM64 fractions. The x86-64
table above uses the original uninstrumented executables.

The original reader materialized the complete tree of each distinct
target. Its hashing and wire code processed lists of bytes. The reference
[store](https://github.com/vtemian/tig/blob/30bfc70/src/store.rt#L410)
calls [summary](https://github.com/vtemian/tig/blob/30bfc70/src/codec.rt#L365),
which validates slots and retains parents and count. The current Lean
reader keeps the tree semantics and shares validated groups within an open.

## Reproduce

Use the [pinned x86-64 binaries](compare-lean.sh) for the first command.
The probe above used `TIG_PAIR=lto`, before the direct ID encoder.
Use revision `586f8756` for the historical probe and matching wrappers.
For the ARM run use the Makefile and bench.mk from `30bfc70`, build with
`native.sh`, then run the remaining commands from `lean-rust/`. The profile
requires a Linux linker with GNU wrap support and the pinned Lean ABI.

```sh
TMPDIR=/path/to/private/tmpfs python3 replay.py /path/to/rattle /path/to/lean
DRIVER_DIR=/path/to/reference bash profile.sh > /tmp/tig-profile.log
python3 profile.py /tmp/tig-profile.log
python3 profile.py evidence/replay-arm.txt
```
