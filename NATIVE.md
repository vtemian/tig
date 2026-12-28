# Tig on Linux

The application should be a single checked Rattle executable. Reading,
planning, merging, validation, publication and recovery belong in that
executable. The first prototype used Python to supply decoded rows to a
Rattle process and SQLite to serialize writers. Its experiments remain
reproducible at [9000057](https://github.com/vtemian/tig/tree/90000571468852e1ed3d8b3f05968ba6519c5ffc).

## Plan and acceptance checks

1. Make one total decision over child-first candidates, a journal, an
   event, the durable marker and an optional result guard. Derive a
   valid proposal from accepted checks and faithful observations. Keep
   the existing theorems about closure, receipt retention and recovery.
2. Move byte handling and content addressing into Rattle. Test empty,
   binary and multi-block values, truncation, duplicate keys and
   corruption. Never shorten an address for an equality comparison.
3. Keep immutable object files and one sealed journal in a private local
   directory. Lock a stable inode across read, compare and publication.
   Sync new objects and their directory entries before replacing the
   journal. Sync the directory again before reporting success. On
   recovery accept only the complete journal and its reachable graph.
   Unpublished files from interrupted attempts are outside the map.
4. Run the CLI with no interpreter, database server or foreign function.
   Test branching, independent and conflicting edits, guarded merge,
   competing writers, crash boundaries and recovery from fresh processes.
   Keep the old format identifiable and refuse to overwrite it.

The format can change. Transparent in-place conversion of SQLite databases
and reusing old performance numbers for a new backend are out of scope.

## Proof obligations

Every shipped module must participate in the whole-program theorem and
no-fallback verdict. List functional contracts separately from memory
safety. A verdict alone cannot show that a decoder implements the intended
format or that bytes reached a device. Connect the executable's decisions
to the model with explicit AnTT statements and check counterexamples.

Assume a private directory on a local filesystem, ordinary files, cooperative
writers, collision-free addresses for the workload, working advisory locks
and atomic same-directory rename with durable file and directory syncs.
An interrupted operation may commit without returning a receipt. A media
rollback to a complete earlier repository is outside this model.
