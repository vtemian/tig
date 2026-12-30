# Tig

Tig is a local version store for concurrent coding agents. A branch is a
name pointing into shared immutable history. An agent reads an exact
snapshot, proposes edits against that ID, and gets a new ID or an explicit
conflict. A merge can require an exact prevalidated result.

**Research prototype.** The CLI, hashing, storage, merges and recovery
run in one Rattle binary. AnTT proves the core transitions, including
retention of acknowledged history and recovery under the storage model.
The executable has a checked trace from Linux arguments and stdin
through command dispatch to output and exit on normal returns.
A successful repository command writes the full reply after attempting
to close the repository descriptor. For a patch
or a single-file edit, a successful storage receipt binds the input
bytes and parent ID to the staged snapshot. It requires authorization,
installation of all pending objects and a journal rename between
directory syncs. Under the [storage assumptions](PROOFS.md#trusted-boundary),
a later `cat` of the receipt ID computes the original bytes or
reports a missing path. This holds after later updates and either
modeled restart choice once the reader locks the store and reads the
intact files. For merges the theorem covers every path across the
base, both inputs and the result. If a writer dies after the journal
rename, the new journal already identifies the exact edits at every
path. A power loss before the final sync can still restore the prior
journal.
A successful merge uses the unique maximal common ancestor of the
published heads and matches any supplied required ID. Successful
recovery checks every published snapshot and its reachable buckets and
blobs, including objects used only by superseded snapshots.
Under the same assumptions, all six successful CLI writes establish
the reference model's transaction conditions. The stored history
proof models finite crashes and restarts. After acquiring the lock,
a fresh `recover` process reading either allowed journal and its intact
objects computes the exact ref map, even if it assigns different numbers
to the IDs. The same conditions determine the manifest from `ls`,
the latest ID from `head` and the full ref history from `log`.
These reads reject unpublished snapshots and unknown refs with
status 1. Output can still fail.

After an acknowledged edit, retrying its superseded ID on the same
ref conflicts even if later edits restore the original files. This
holds once the retry finishes startup, locks the store and reads
the intact journal and objects. After a successful plan, a mismatch
between the required and computed merge IDs stops publication and
returns status 3, even if stderr fails. The [exit proof](PROOFS.md#cli-exit-codes)
also works backwards. Every status 3 identifies a conflict with no
publication attempt. Object, journal and tree errors return status 1.
Actual device durability remains an assumption.
Use disposable repositories. Tig 1 uses a directory and refuses to
overwrite an existing database. It cannot open or migrate a v0 SQLite file.

[Model](DESIGN.md) · [Proofs](PROOFS.md) · [Measurements](#measurements) ·
[Factory API](API.md)

## Try it

On x86-64 Linux, follow the [pinned Rattle setup](PROOFS.md#reproduce)
and run `make proof`. The `tig` symlink points at the resulting executable.
On ARM64 use the emulator command in the proof setup before the executable.
This example creates a temporary repository and two independent edits.

```sh
set -eu
db="$(mktemp -d)/demo.db"
store() { ./tig -d "$db" "$@"; }
root=$(store init)
base=$(printf '%s' '{"README":"first"}' | store snapshot main "$root")
store branch worker "$base"
left=$(printf '%s' "second" | store put main "$base" README)
right=$(printf '%s' "new file" | store put worker "$base" src/agent)
store branch candidate "$left"
approved=$(store merge candidate "$left" "$right")
store ls "$approved"
result=$(store merge main "$left" "$right" --require "$approved")
test "$approved" = "$result"
test "$(store cat "$result" README)" = second
test "$(store cat "$result" src/agent)" = "new file"
store log main
store recover
```

Run `./tig --help` for all commands. The database defaults to `tig.db`.
Use `head REF` to obtain the expected ID. Mutation commands print the
resulting ID after commit. Exit 3 means conflict, 1 means an operational
or data error and 2 means invalid CLI syntax or argument encoding.
A failed output write can return 1 after the change was committed.
Check `log REF` before retrying. Keep output files outside the repository.

* `snapshot REF EXPECTED` reads a JSON **patch** on standard input.
  Strings write UTF-8 bytes, null deletes an existing path and omitted
  keys stay unchanged. `put REF EXPECTED PATH` reads arbitrary bytes.
  `rm REF EXPECTED PATH` deletes one path.
* `branch NAME ID` creates an isolated ref. `merge REF EXPECTED INCOMING`
  accepts snapshot IDs. It conservatively rejects divergent changes to
  one path or multiple maximal common ancestors. It always creates a
  two-parent snapshot on success. Use `--require ID` to bind a validation.
* `ls ID` lists the entire manifest. `cat ID PATH` writes exact bytes.
  `recover` checks the journal, seal, parents and every reachable object
  across the full history and returns reconstructed refs. Ordinary
  operations perform local checks. Stop writes on suspected damage.

## Format and limits

A frame is an unsigned 64-bit little-endian byte count followed by that
many bytes. Object filenames are the 64 lowercase hex digits of
`SHA256(ASCII(kind) || 0x00 || payload)`. Blob payloads are raw. A bucket
contains framed path and blob ID pairs in strictly increasing UTF-8 key
order. A snapshot contains two framed parent IDs (empty for absent)
then ordered framed slot and bucket ID pairs. Slots are the first SHA-256
byte of the path in lowercase hex. Identical parents and contents yield
identical IDs across branches.

The journal starts with `Tig 1\n`. Each event has four frames for ref,
expected, next and seal. The seal is the hex SHA-256 of `event\0` followed
by framed previous seal, ref, expected and next. Genesis has no previous
seal. The footer has an empty frame and the last seal. Each update
replaces this file under a directory lock. Replaying all events can take
quadratic time. Old objects and unpublished files are retained. There is
no replication, pruning, access control, working tree or Git import yet.

## Verify

`make test` exercises the executable with Bash 5+, GNU coreutils, GNU time,
Git and util-linux. `make evidence` audits the recorded sources and revisions
in a full Git clone. See [proof setup](PROOFS.md) for reproduction,
compiler flags and the negative control. On Linux with `strace` and
permission to trace child processes, run `make test-sync-errors` to
check publication order and inject sync, close and rename failures.

## Measurements

[Native writer measurements](NATIVE-WRITERS.md) compare Tig and Git
on the same x86-64 host. Git took less time in every synchronized
burst of 100 or 1,000 edits. Tig's writers hold a repository lock
while replaying history. Two checked optimizations reduced mean replay
CPU time by 23.5% on a fixed 1,000-edit history. Wall times varied
with host load. Creating 1,000 Tig refs added 160 KiB and no objects.

Use the Linux [driver](bench.mk) with Bash 5+, Git and GNU time.
`make burst WORKERS=100` releases ready clients together. Add
`PROFILE=1` for replay timings and a separate traced write with
`strace`. At 1,000 clients allow room for at least 3,000 processes
and 1,000 Git worktrees. `make refs` creates 1,000 branches without
worktrees. `make bench` drives 1, 10 and 100 independent writers.
The [earlier measurements](MEASUREMENTS.md) used emulation for Tig.
The [v0 benchmarks](BENCHMARK.md) and [writer profiles](PROFILING.md)
refer to a retired storage format.
