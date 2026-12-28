# Snapshot boundary for a future factory

This is a local protocol proposal. Tig v0 supplies the CLI primitives. It
does not authenticate callers, run jobs, store attestations or expose an RPC
service. Treat a repository as a single trust domain.

## Identity and reads

* `Head(repo, ref) -> snapshot` resolves a mutable name once. Thereafter use
  the full lowercase 64-digit snapshot ID. Never ask a worker to run "main".
* `Manifest(repo, snapshot) -> {path: blob}` and
  `Read(repo, snapshot, path) -> bytes` correspond to `ls` and `cat`.
  Verify typed hashes and fail on missing objects. A path is an exact UTF-8
  key with nonempty slash-separated components excluding dot, dot-dot and
  NUL. No mode, ownership or symlink semantics exist in this format.
* ZipCI should materialize into a fresh isolated root or read lazily by
  ID. Refuse keys that alias on the target filesystem, including file and
  directory prefix collisions, and never follow existing links. Report
  the repository, snapshot ID, runner image digest, command, environment
  digest, exit status, log digest and output digests with every result.

## Changes and validation

1. Factory reads the target head T, then creates a private branch with
   `Branch(repo, name, T)`. Each `Commit(repo, name, expected, edits)`
   atomically applies one set of replacements and deletions. The receipt
   is the new snapshot ID. The CLI accepts UTF-8 text batches and individual
   binary writes. It cannot atomically edit multiple refs.
2. Seedbed compares the exact manifests for T and proposal P. Its evidence
   names both IDs, the ruleset and toolchain digests, the checks and their
   verdicts. Reuse an execution result only with the same input IDs and
   execution parameters. A successful check of P alone cannot approve a
   different merged tree.
3. For a merge, fork a disposable candidate ref at T and run
   `Merge(repo, candidate, T, P) -> M`. Validate **M** with Seedbed and
   ZipCI. Bind acceptance to (repository, target, T, P, M, evidence IDs).
   The forge will own authorization, evidence retention and review.
4. Factory can repeat the deterministic merge on the real target with
   exactly T and P under the same format, kernel and adapter revision.
   Only publish after validating the candidate. A moved target conflicts.
   Require the returned receipt to equal M. A mismatch is an incident
   after publication. A future guarded publish should compare M inside
   the transaction before committing to eliminate that remaining trust.
   Candidate refs persist in v0.

## Failures

A conflict is a rejected operation. Read the new tip and revalidate any new
candidate. An I/O error, timeout or lost receipt may mean the commit won.
Reconcile by looking for the expected snapshot ID in that ref's event log
before retrying. There are no exactly-once request IDs. On suspected damage
run `recover` and stop writes until the repository validates or a trusted
backup is restored. Local durability alone provides no disaster recovery.
