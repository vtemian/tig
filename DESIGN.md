# Tig 1

Give many agents a shared immutable repository, cheap isolated branches and
one explicit publication decision. The first target is a trusted local Linux
host with multiple processes. Git interchange, remote replication, a forge,
permissions, GC and automatic line-level resolution are out of scope.

## Reference model

* An object is a typed byte string addressed by SHA-256 over its kind and
  payload with unambiguous framing. Insertion extends a partial function.
  Equal names must denote identical objects. A snapshot names a finite map
  of path keys to blob IDs and an ordered list of zero, one or two parent
  snapshot IDs. Every reference must resolve with the right kind and hash.
* The durable log is a sequence of (ref, expected, next) events. A ref is
  absent or points to the last next for that name. Creation expects absence
  and installs an existing snapshot or the initial empty root. An update
  requires the exact current ID as both expected value and first parent.
  No reset or deletion. A branch adds one event and shares the entire snapshot.
* A transaction atomically extends objects and appends one event, or changes
  nothing. A stale expectation conflicts. For a merge use a unique maximal
  common ancestor. For each path, including absence, take the incoming
  value if ours equals base, keep ours if theirs equals base or both agree,
  otherwise conflict. Reject ambiguous ancestry and any conflicting path
  before publication. Thus independent edits survive together.
* The journal rename linearizes a live write. Acknowledge only after the
  subsequent directory sync.
  An acknowledged event remains in every future log and its snapshot stays
  on the ref's first-parent chain, even after supersession. A crash may leave
  an unacknowledged commit. Recover by replaying the durable sequence and
  validating its links and object closure. Reject damage, never silently
  rewind. Reconcile an uncertain response by reading history before retrying.

## Assumptions and evidence

The logical map contains objects reachable from **all** published tips.
Each command takes an exclusive lock on the stable repository directory
before reading its journal. The writer stages files in the same directory,
syncs their contents before each rename and syncs the directory before
publishing the new journal. A second directory sync follows journal
replacement. New repository creation also syncs the parent directory.

Assume collision-free names on this workload, a private directory containing
ordinary files, cooperating writers, stable paths and a local filesystem
honoring advisory locks, atomic rename, syncs and barriers. After a crash
the journal must expose either its prior complete version or its complete
replacement. A successful sync must survive every subsequent crash. This
allows unreachable files and a partial staging file. A crash during initial
creation may leave an unusable directory with no acknowledged state.
After an I/O failure stop writes and inspect the repository. Media damage,
external rollback and malicious writers are outside the model. A complete
older copy can pass recovery.

1. Check the Rattle transition kernel against AnTT contracts. Prove history
   preservation under append and recovery in the abstract model. Treat the
   research compiler, logic, libraries and machine model as trusted per the
   [upstream threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
2. Exercise those decisions through the Rattle store and CLI.
   Test concurrent writers, exact content, history, fault boundaries and
   detection of damaged objects. Encoding, I/O and filesystem refinement
   require separate evidence.
3. Measure 1,000 refs and 1/10/100 agents against Git on the same host.
   Separate branch metadata from checkout costs, correctness from speed
   and raw observations from conclusions. Pin evidence to revisions.
4. Specify immutable reads, validation and conditional publication for
   ZipCI, Seedbed and Factory. Leave orchestration to those systems.
