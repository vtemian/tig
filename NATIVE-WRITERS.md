# Native writer measurements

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
