# Tig

Tig is a local version store for concurrent coding agents. A branch is a
name pointing into shared immutable history. An agent reads an exact
snapshot, proposes edits against that ID, and gets a new ID or an explicit
conflict. A merge can require an exact prevalidated result.

**Research prototype.** The CLI runs a checked Rattle executable for object
insertion, merge decisions, ref transactions and full journal recovery.
AnTT proves refinement over decoded rows under an atomic commit model.
Python handles encoding, hashing, tree construction, SQL and transport.
These and real filesystem durability are trusted. Use disposable repositories.

[Model](DESIGN.md) · [Proof scope and reproduction](PROOFS.md) ·
[Paired benchmarks](BENCHMARK.md) · [Writer profiles](PROFILING.md) ·
[Factory API](API.md)

## Try it

Use Python 3.11+, SQLite 3.37+ and a local Linux filesystem. First
[build the pinned kernel](PROOFS.md#reproduce) with `make proof` on x86-64.
The CLI looks in `bazel-bin/kernel` or uses the absolute path in
`TIG_KERNEL`. On Linux ARM64 set `TIG_RUNNER` to an x86-64 QEMU user
emulator and export `QEMU_CPU=max`. The kernel is required for writes
and recovery. This example creates a temporary repository and two
independent edits.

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
or data error and 2 means invalid CLI syntax. A lost response is ambiguous.
Check `log REF` before retrying.

* `snapshot REF EXPECTED` reads a JSON **patch** on standard input.
  Strings write UTF-8 bytes, null deletes an existing path and omitted
  keys stay unchanged. `put REF EXPECTED PATH` reads arbitrary bytes.
  `rm REF EXPECTED PATH` deletes one path.
* `branch NAME ID` creates an isolated ref. `merge REF EXPECTED INCOMING`
  accepts snapshot IDs. It conservatively rejects divergent changes to
  one path or multiple maximal common ancestors. It always creates a
  two-parent snapshot on success. Use `--require ID` to bind a validation.
* `ls ID` lists the entire manifest. `cat ID PATH` writes exact bytes.
  `recover` opens the database, verifies the event chain, tail marker,
  parent links and every stored object, then returns the reconstructed
  refs. Every stored snapshot must have a publication event. A failed check calls for investigation or restoration from backup.
  Ordinary operations assume a healthy store and perform local checks.
  Run recovery before resuming writes after suspected damage.

## Format and limits

The database stores typed objects under
`SHA256(ASCII(kind) || 0x00 || payload)`. Blob payloads are raw. A bucket
maps keys to blob IDs. Its slot is the first byte of SHA-256 of the UTF-8
key, written as two lowercase hex digits. A snapshot is an array containing
ordered parent IDs and a map from occupied slots to bucket IDs. Structured payloads
use sorted, compact, ASCII-escaped Python JSON. Same parents and contents
give the same ID across branches. No timestamp or worker identity enters it.

SQLite serializes writers with BEGIN IMMEDIATE and commits objects, one
sealed event and the new log tail together. A writer may wait up to the
configured 120-second SQLite busy timeout. There is no replication, pruning,
continuous integrity monitor, access control, working tree or Git import
yet. Large histories can make merges and full checks expensive. This format
is experimental and has no migration guarantee.

## Verify

`make test` exercises the executable, CLI and Git comparisons on Linux
with Git, GNU coreutils and procfs. `make evidence` audits the recorded
revisions in a full Git clone. See [proof setup](PROOFS.md) for the trust
boundary, negative control and checked source hashes.

Next work includes verifying the byte codec and SQL adapter, testing power
loss, reducing merge and replay costs and measuring execution roots. The
forge remains a separate future layer.
