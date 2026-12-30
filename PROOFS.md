# What Tig proves

The eleven [Rattle modules](src) form one Linux executable. The entry
point uses plain Rattle. Its ten modules use [Rattle's Rust dialect](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md)
with explicit contracts. The same compiler and AnTT checker cover both
dialects. The whole-program theorem and no-fallback verdict passed. **The CLI has a checked I/O
trace from Linux arguments to normal exit.** The trace uses storage
contracts with the [remaining gaps](#trusted-boundary) described below.
Under Rattle's assumptions, the executable is free of undefined behavior
and panics. The crate requires `#![never_panics]`. All 139 functions marked
`#[total]` have explicit functional postconditions. The entry point
has no termination claim. Resource exhaustion can still abort a run.

[AnTT specs](specs/Lib.antt) define the checked functions. The main
storage proof connects successful writes and recovery to the
[reference model](DESIGN.md). The byte contracts tie the observations
used by the model to the actual arguments, reads and writes.

## Representation

* The immutable object index maps a complete address to a typed payload.
  A codec supplies the digest of each payload, its kind, its bucket slot,
  the ordered parent pair and a list of tagged child addresses. Zero
  denotes absence. For buckets each tag is the path hash slot. For
  snapshots it is the slot naming the bucket. A blob has no children.
* The global journal is ordered newest first for proof and recovery.
  Each entry contains a command `(ref, expected, next)`, an observation
  of the object at next `(kind, first, second, bucket count)` and a frame
  `(sequence, previous seal, seal, calculated seal)`. The loader supplies
  previous from the immediately older row. The calculated seal is the
  typed digest of the canonical encoding of previous and the command.
  The marker uses the decoded row count and the seal in the journal footer.
* The model projects the journal onto any ref as pairs of expected and
  next IDs. Its replay starts from absence, checks expectations in
  chronological order and returns a tip or failure. A successful update
  requires the previous head as first parent. A new ref requires an
  earlier publication of its origin, except for the empty main genesis.
  Ref deletion, reset and object collection are absent.

## Machine-checked laws

| Source | Result |
| --- | --- |
| [Storage](proofs/Storage.antt) | A successful object check binds the key to the calculated digest and checks shape and typed links. An occupied key can only reuse the original bytes. |
| [Graph](proofs/Graph.antt) | Resolve each decoded child address in the object map. `scan` and `rescan` relate all row checks to hash and link closure. `batch` preserves that invariant and every occupied map entry across staged writes. |
| [Authorization](proofs/Authorize.antt) | Given faithful child-first observations, checking candidates, event and guard together implies a valid proposal. `gather` includes the case where a file has identical bytes from an interrupted attempt but no logical entry. |
| [Journal](proofs/Journal.antt) | Check sequence and seals, CAS, required result ID, genesis and parentage. `valid` instantiates the reference event predicate with concrete target lookups. `append` preserves audit and leaves other heads unchanged. |
| [Disk](proofs/Disk.antt) | `commit` joins batch and journal preservation. `parents` locates an introduction with every nonzero parent already published. `sound` and `restart` give both directions between successful scans and a consistent nonempty store under faithful decoding and enumeration. |
| [Crash](proofs/Crash.antt) | `survived` proves that every finite continuation after a receipt retains its event, preserves the object map at acknowledgement, passes recovery and has a first-parent chain from the receipt to the latest tip. |
| [Model bridge](proofs/Lib.antt) | `refinement` and `post-crash` equate recovered heads with reference replay for every ref, including absent names. `retry` rejects a competing proposal against the superseded value. Path laws cover one-sided edits, equal edits and conflicting changes. |

The initial empty map and log satisfy `Consistent`. The first accepted
proposal must create genesis. The writer computes head and earlier publication by scanning the prior log under lock. An accepted guard can be erased when replaying a
durable entry. A waiting stale writer gets a conflict. No fairness or
progress guarantee follows from these safety laws.

The crash model exposes either the old state or the entire new map,
event and tail. A rejection or crash before commit can leave the old
state. An applied transaction can lose its response. Only an applied
transaction can return a receipt. The induction derives receipt retention
from these step rules. Replacing an entire database with a valid older
copy falls outside those rules and can pass recovery.

### Additional executable contracts

* [The executable guarantee](proofs/Guarantee.antt) equates Rattle's
  generated claim for [main](src/main.rt) to `tig`. It includes the
  `Executing` invariant on calls and `Exited` on normal returns.
  The generated claim uses `apart_from_reports`, so runtime reports
  fall outside these CLI observations.
  The equality also requires `may_panic = false` in the generated
  entry claim. This includes CLI helpers, storage and the codec
  self-test. A syscall can block indefinitely.
* [The dispatch proof](proofs/Dispatch.antt) connects startup to the
  selected directory, creation only for init, locking, loading, method
  arguments, response and status. An attach error bypasses loading.
  After acquisition, the program attempts close on the same descriptor
  before reporting any result, including a load error or conflict.
  A failed close can still be followed by a success response.
* `repository-success` extracts a successful command result and complete
  stdout write from status 0 for a repository invocation. It rules out
  early usage and input failures. When the store opens, dispatch starts
  with its rows, prefix and seal and empty pending and candidate lists.
  Mutating commands return their method's ID plus LF. Cat preserves the
  raw payload. Listing serializes the checked manifest. Recovery serializes
  the latest tips of all refs in byte order.
* [CLI selection](src/cli.rt) reads the process argument vector. The
  total function `invocation` rejects any invalid UTF-8 word, including
  the executable name. Otherwise it drops that name, recognizes help,
  checksum and codec checks, and selects the exact repository directory
  and typed request. The [model](specs/Lib.antt) specifies command names,
  arities, operand order, `-d`, `--database`, `--require` and invalid syntax.
  The `start` contract follows this choice through help, checksum,
  usage errors and the handoff to storage. Only a valid repository
  request can return `Ready`. Its directory and operands equal the
  parsed ones. For `put` and `snapshot`, success supplies exactly the
  bytes read from stdin through EOF. A read error returns a diagnostic
  instead. Other valid commands reach the handoff with empty input and
  no I/O. Only `check-codec` selects the internal self-test.
* [The self-test](proofs/Diagnostic.antt) is total and succeeds.
  `cli-codec` derives status 0 and an unchanged I/O trace on return.
  The proof connects the generated IDs and slot to the bucket and
  snapshot checks. It covers the actual path and identifier cases,
  invalid UTF-8 with an unchanged cursor, malformed frames, binary
  payload and exact re-encoding. `make test-codec` also runs the
  executable with a directory on stdin and checks both output streams.
* The [input proof](proofs/InputIo.antt) connects the bytes returned by
  `consume` to successive reads on one descriptor. The loop retries
  interruptions, continues after positive short reads and finishes at a
  zero count from a positive-sized request. On another error it reports
  the failure and the proof accounts for the bytes read so far.
* [Directory access](src/directory.rt) takes the selected path and a
  creation flag. `attach` rejects embedded zeroes and names over 4095
  bytes before I/O. It appends one zero, requires successful `mkdirat`
  with mode 0700 for creation and requests a read-only directory from
  `openat`. Success requires an exclusive `flock` on the descriptor it
  returns. Creation also requires opening `..` relative to that descriptor,
  syncing the parent and closing it successfully. If parent sync fails
  the code still attempts parent close. Lock or parent failure makes
  one close attempt on the repository descriptor. After success the
  caller owns that descriptor. The caller uses it for the store.
* [File reads](src/input.rt) extend the same proof to `openat`, reads
  and `close`. For a given directory descriptor and Linux path, failure
  to open ends the operation. Otherwise each returning read sequence
  makes one close attempt on the descriptor returned by the open.
  A read error takes precedence over a close error. Returning bytes
  requires both EOF and successful close. Only ENOENT on the initial
  open returns absence. The open requests `O_NOFOLLOW`.
* For [object reads](src/store.rt), `fetch` rejects malformed names
  without I/O. It returns a staged value when present. Only a miss can
  open the exact 64 lowercase hex digits plus the terminating zero.
  `read` checks the resulting bytes from either source. Success implies
  address equality. The contract specifies the errors for invalid IDs,
  inaccessible files and mismatches.
* [Snapshot lookup](proofs/Access.antt) connects the supplied snapshot
  ID and path to the exact payload returned by `Store::cat`. On success
  `cat-success` gives three byte sequences. The snapshot hashes to the
  supplied ID. Its entry at the path's slot is the hash of a bucket
  validated for that slot. That bucket maps the path to the hash of a
  blob decoding to the returned bytes. These equalities need no collision
  assumption. The CLI proof below also connects the requested ID to
  the journal. On success or failure `cat-walk` accounts for
  all I/O as object probes on the same directory descriptor. The same
  read-only trace property holds for listing and graph recovery. Their
  loops preserve the journal, pending objects and candidate list. On
  successful listing, `Manifest` starts with the requested snapshot ID,
  consumes every decoded slot in order, validates the referenced bucket
  there and checks every blob before inserting all its path and ID pairs.
* [Recovery coverage](proofs/Recovery.antt) starts with the journal
  loaded during this invocation. `roots-sorted` and `roots-complete`
  give a strictly ordered map of exactly the distinct published IDs,
  including superseded targets. `RootScan`, `SlotScan` and `BlobScan`
  consume all entries in the root map, each decoded tree and each
  newly checked bucket. The bucket cache records the validated slot
  with the ID. A different slot requires another check. Each cache
  starts empty. A hit is justified by reads up to that point.
  `published-objects` gives a `Snapshot` witness for any published ID
  on a successful `recover`. For the root and every reachable bucket
  and blob it gives a successful descriptor-relative load inside this
  scan, address equality and the decoding result. `lookup-covered`
  specializes the evidence to any successful slot or path lookup.
  This proof allows shared objects and needs no collision assumption.
  It concerns the bytes observed during the scan. It makes no claim
  about unreachable files or changes to the store after a read.
* [Stored parents](proofs/Parents.antt) connects the replay cache to
  the same object directory as the recovery scan. With stable reads
  from the end of the journal load through the scan, successful
  `cli-recover` establishes both `Closed` and `Complete`. Every published
  snapshot has a finite `Family` of stored, decoded snapshots. Every
  nonempty first or second parent is itself published. Each recursive
  step uses a shorter prefix of the audited journal, including when a
  branch reused a snapshot. The proof uses the token spelling in this
  replay, the actual cache read and the stored bytes.
* The [object directory model](proofs/Files.antt) maps a filename to
  optional bytes. The journal and scratch file are separate. `Stable`
  assumes successful reads within a locked phase agree with one map.
  Only ENOENT on opening the object observes absence. `Honors` assumes
  each successful staged replacement updates just its destination.
  `reserve` proves that staging preserves existing objects and places
  only absent names in the pending map. `installed` proves the ordered
  renames realize that overlay at every key. `partial` proves that
  any prefix of these renames also preserves every pre-existing file.
* [Installation](proofs/Immutability.antt) threads this result through
  the blob, bucket and snapshot staging loops. Given those filesystem
  premises, every successful CLI publication preserves every existing
  file in the object map and stores the exact snapshot inspected at
  authorization under the receipt ID. For init, edits and merge,
  `Submitted` also proves that the inspected bytes equal the ones
  constructed for this request. A reused object must match byte for
  byte. These results concern the file image after object installation,
  before journal replacement and its durability barrier.
* [Reachability](proofs/Reachable.antt) defines `Closed` on the byte
  names and stored contents. Every published snapshot, each bucket it
  names and every blob in those buckets must exist, decode and hash to
  the referenced ID. Each bucket must also validate for the slot that
  names it. Under stable reads, successful
  CLI recovery establishes this property. Under the read and replacement
  premises, init establishes it and branch preserves it. Any extension
  of the object map preserves it for all prior events.
* [Tree assembly](proofs/TreeOrigin.antt) proves that a property of
  slot and ID pairs holds throughout the result if it holds for the
  original root and every emitted bucket. Deleting the last entry in
  a bucket removes the slot. [Staging](proofs/Links.antt) connects the
  two passes over the graph. Every new bucket's blobs are checked before
  it is staged. The final pass checks every bucket in its slot.
  Unchanged buckets inherit their blob checks from the prior graph.
* [Publication](proofs/Closure.antt) proves `PreservesGraph` on successful
  CLI snapshot, put, rm and merge. The prior graph must be closed for
  the journal read by this invocation. Object reads must be stable from
  staging through authorization (after planning for merge), replacements
  must honor their destinations and each resulting object file must
  be shorter than 2⁶⁴ bytes. Then the files installed before journal
  replacement form a closed graph for the exact extended event list.
  The proof matches stored bytes directly, including reused objects.
  It does not need hash injectivity or assume any unchanged blob was
  read again during the edit.
* [Store opening](proofs/Access.antt) starts with a directory descriptor.
  Creation initializes an empty store with the format header and no I/O.
  An existing store must read the journal through the same file reader.
  A successful open retains the exact prefix from decoding those bytes,
  the final event seal and as many rows as the decoder returned events.
  Both modes return the original descriptor with empty pending and
  candidate lists and a two-way name table with token 0 for absence
  and 1 for main. During replay, the trace consists solely of object
  probes in that directory. `RowFields` records every ref, expected ID,
  next ID, sequence, previous seal, supplied seal and calculated seal
  against that final table, even when a target is reused. `Replayed`
  reverses the rows and ties the footer token used in recovery to the
  decoded footer.
* [Journal seals](proofs/Seals.antt) derive `Disk.Digests` from the
  journal bytes. `LogCodec.recognized` checks the chain from the empty
  seed through the footer. For each row, `rows-sealed` looks up the
  previous seal, ref, expected ID and next ID in the replay dictionary.
  Hashing those framed fields gives the exact calculated digest token.
  `cli-recover` supplies this result for the reader. `published` derives
  it for the writer's entire extended journal. Neither proof needs
  collision resistance. In a separate trial at [e78f674](https://github.com/vtemian/tig/tree/e78f6742b2e5955d627c560f8b34e1b9f85d66ef),
  swapping expected and next in `seal-of` failed at `rows-sealed`.
* [Snapshot widths](proofs/RoundTrip.antt) allow replay to read the
  two parents and count slots without constructing a tree for each
  historical root. `counted` proves that every successful count on
  arbitrary bytes yields the length of the canonical decoder's map.
  Strict ordering rules out duplicate keys. The borrowed parser checks
  both frames, hex alphabets and lengths. If it declines an input,
  `width` runs the full decoder for the original diagnostic. The
  `summary` contract covers both outcomes. It makes no claim about
  how often the fast path succeeds or how long it takes.
* [Replay](proofs/Lib.antt) constructs a target cache and an ID vector
  together. `Reconstructed` ties both to the same chronological rows,
  replay trace, final name table and recovery check. `cache-source`
  locates a checked snapshot read in that trace for every cached
  observation. The ID and both decoded parents resolve to the recorded
  tokens. The target also has snapshot kind and the decoded slot count.
  `cached-ids` and `unique-ids` give exactly the journal's next IDs,
  once each. Their order follows first use. `cache-bound` binds every
  row to the final cache and `replay-checked` applies the reference
  replay theorem for every numeric ref. The syscall test revisits
  two targets in nonadjacent events and checks the exact open sequence.
* [Snapshot projection](proofs/Projection.antt) decodes files by the full
  ID spelled by each token. Under stable reads during replay, `cli-recover`
  gives `Journal.Bound` and `Disk.Exact` for the index of published
  snapshots. A row's kind, ordered parents and bucket count match the
  file. An ID is in the loader's enumeration exactly when its logical
  entry is a snapshot. The index takes membership from journal rows,
  excluding orphan snapshots. `projected-roots` also applies to a
  larger index with the same snapshot membership, preserved tokens and
  preserved files. A separate trial at [5572014](https://github.com/vtemian/tig/tree/55720146095a655afc4606905c9b57110e2e3cb8)
  reversing the decoded parents failed at `Projection.observed`.
* [Namespace](proofs/Namespace.antt) extends the replay dictionary in
  the proof with the reachable children. It preserves existing tokens
  and gives each added ID a spelling that maps back to that full ID.
  [Layers](proofs/Layers.antt) builds a logical index in child-first
  order. It may include validated blobs and buckets outside the journal
  graph. A snapshot enters the index only through a publication.
  [Realize](proofs/Realize.antt) proves that each reachable file enters
  the right layer with its correct kind, address, slot and child links.
  A separate trial at [285522a](https://github.com/vtemian/tig/tree/285522a274dac38217e7837f9fc0c0be748883ed)
  replacing child IDs with zero failed in `Realize.files`.
* `reconstructed-index` combines these results with the replay cache,
  digest chain and cursor. For status 0, `cli-recover` derives
  `Disk.Exact`, `Disk.Passes` and `Disk.Ready` when the object reads
  from replay through the last probe see one stable image. Every
  occupied logical key is backed by a file at its computed address.
  This construction requires neither a directory scan nor an
  assumption that the hash function is injective.
* On normal exits after locking an existing repository, `cli-preflight`
  exposes a load failure as `Unloaded`. A journal read or decode
  failure stops before replay. Otherwise a failed replay stops at the
  next uncached snapshot with the failed inspection or decode, or
  completes the cache and rejects the journal. In the latter case
  `first-bad` identifies a row that fails the decision rule immediately
  after a valid chronological prefix. The proof uses the decoded
  footer and cache coverage to rule out those other rejection causes.
* If `recover` returns an error from dispatch after replay, `failed-audit`
  locates a published snapshot in the decoded journal. It gives the
  successful scan prefix and the failed inspection or decode of that
  snapshot, a bucket in its tree, or a blob in that bucket. A failed
  child requires a cache miss. An entry already accepted by replay
  cannot cause an unpublished snapshot rejection. These witnesses
  include read errors, so they do not establish persistent damage.
  A failed `ls` similarly retains its manifest failure.
* [Readability](proofs/Readability.antt) gives the converse after
  replay. `Reads` requires each attempted load of an existing object
  in this interval to return its bytes. `Stable` alone permits
  I/O errors and constrains observations of absence too. For a closed
  graph under `Reads`, every edge remaining in a partial scan leads
  to a file whose digest and decoder check must succeed. In
  [the CLI proof](proofs/Lib.antt), `intact` rules out each audit failure
  and `answered-audit` gives the exact JSON ref map with LF before
  delivery. Output can still fail. The same file condition also rules
  out a failed snapshot load during replay. It leaves journal loading,
  decoding and transaction validity as separate checks.
* [Object reservation](src/store.rt) checks the pending map, then the
  same descriptor-relative file as a read. [The insertion proof](proofs/InputIo.antt)
  derives a valid ID, a pending map miss, ENOENT on the exact open
  and insertion of the supplied bytes from the result `Ok(false)`.
  Reuse requires both address verification and full byte equality.
  Reuse and rejection leave the map unchanged. This assumes a stable
  directory under lock until publication. `stage` uses the address
  of the supplied bytes. On success `stage_prepared` appends one graph
  candidate with the supplied kind, slot and edges. Its prior token is
  the key for reuse and zero on insertion. `Tagged` proves that
  looking up the prepared ID returns that key in every later dictionary
  preserving the current tokens.
* [Staging](proofs/Preparation.antt) carries this equality through both
  loops. `Named` accounts for the consumed prefix and the exact list of
  IDs still to stage. `combine` joins successive batches. For successful
  [CLI writes](proofs/Lib.antt), the candidate keys equal the lookups in
  the dictionary used by authorization, in order and with duplicates.
  `PatchReceipt` covers the compiled blobs, rebuilt buckets and receipt.
  `cli-merge` covers the rebuilt buckets and receipt. `cli-init` checks
  the single genesis key. Branch creation passes an empty batch.
  As a negative control at [0c43678](https://github.com/vtemian/tig/tree/0c4367820797b2e8f24e5ee16df45b7cc675ed6b),
  replacing `self.token(&id)` in `stage_prepared` with `self.token("main")`
  failed both proofs of the lookup in `InputIo.antt`.
* [Reservation](proofs/Reservation.antt) connects each successful
  reservation to one model write when the key, type, slot and child
  observations match. A fresh insertion requires absence in the prior
  index. A repeated file may already be indexed or may be an orphan.
  `staged` preserves backing files for the index and membership of
  valid named blobs. In a separate trial at [910afdf](https://github.com/vtemian/tig/tree/910afdfad3da0477d00b8c657ce3369478ac6005),
  forcing the prior token to zero for reuse in `Proposed` broke the
  equality between the candidate and the model row.
* [Batch keys](proofs/BatchKeys.antt) works backwards through the
  actual staging loops to pair every candidate with its token.
  [Batch](proofs/Batch.antt) follows the compiled blobs forward,
  maintaining the pending file map and a model index after each step.
  [Retention](proofs/Retention.antt) proves that each bucket emitted
  during assembly still occupies its slot in the finished snapshot.
  Routing orders the groups so later edits cannot overwrite that slot.
* [Bucket staging](proofs/BucketBatch.antt) uses the final tree to
  recover the exact decoded map for each output. Its blob observations
  must agree with the index immediately before that bucket is staged.
  In a separate trial at [fec1a0d](https://github.com/vtemian/tig/tree/fec1a0d19fd71748b219c4b181e50f47f8179bd5),
  replacing each path slot with zero in `bucket-edges` failed at
  `file-edges`. [Snapshot staging](proofs/TreeBatch.antt) checks
  the final row against that extended index. Unchanged slots come
  from the original root. Every rebuilt slot comes from the ordered
  batch. Their combined edges match the executable's observations.
* [File replacement](src/staging.rt) removes the old staging name.
  Only success or ENOENT permits exclusive creation of `pending`.
  Each returning operation after open attempts close once. A rename
  requires the full byte stream on that descriptor, followed by
  successful file sync and close. The destination comes from the caller.
  [The trace proof](proofs/OutputIo.antt) derives these conditions for
  every successful replacement.
* [Initialization](proofs/OutputIo.antt) connects the empty snapshot
  to publication. `genesis-order` proves that `Store::init` can only
  succeed with the address of the exact snapshot with no parents and
  no slots. It stages that snapshot, checks authorization, installs all
  pending objects and publishes on `main` with an empty expected ID.
  `genesis-decoded` checks the round trip of that snapshot. Separately,
  `genesis-read` proves that the bytes inspected during authorization
  decode to empty parents and an empty tree. This follows from genesis
  eligibility and the reserved absence token.
* [Batch publication](src/store.rt) starts at `Store::publish` with
  the existing store and supplied operands. [The proof](proofs/OutputIo.antt)
  `publish-order` derives a valid ref, target inspection and authorization
  before installation. The target must pass address verification and
  snapshot decoding. Its kind and bucket count are checked. The decision
  uses the store's rows, next sequence number and candidate list. The
  `Authorized` contract binds the ref, expected ID, next ID, guard,
  both decoded parents, prior seal and both copies of the computed
  event digest in a single extension of the table at publication.
  Every old mapping survives. A faithful table stays faithful.
  A conflict or invalid proposal returns before installation. The exact
  prefix, prior seal, name, expected ID and next ID determine the framed
  journal and computed seal. `receipt-order` proves that success returns
  exactly the new ID. `Installed` tracks the unprocessed suffix.
  Every pending object has a valid filename and is replaced with its
  supplied bytes in map order before the first directory sync. The
  journal replacement uses the exact framed update and requires that
  sync to succeed. A second successful directory sync is required
  after journal rename. Failure of that last sync reports an uncertain
  commit. Earlier failures can leave unpublished objects. This claim
  ends at the storage return, before any CLI output.
* [Visibility](proofs/Visibility.antt) classifies both `Persisting`
  exchanges and returned persistence results at the journal rename.
  A stop before publication carries the installed object prefix and
  the remaining scratch, sync or failed rename calls. A successful
  journal rename requires installation of every object and a successful
  first directory sync. The final directory sync may still be pending.
  The proof uses the result recorded in the actual rename exchange.
* [Transactions](proofs/Transactions.antt) and [`cli-write`](proofs/Lib.antt)
  cover all normal exits of init, branch, put, rm, snapshot and merge.
  They retain early failures during input, attach and load. A dispatched
  operation either fails during a read-only walk, stops with an object
  prefix installed before any successful journal rename, or exposes
  the exact extended journal with its `Installs` witness. The same file assumptions apply,
  with stable reads from dispatch through authorization. The old-journal
  case assumes the remaining scratch operations and failed calls do not
  remove or overwrite installed files.
* [InFlight](proofs/InFlight.antt) and [`cli-writing`](proofs/Lib.antt)
  cover the same six writers at every exchange in `Executing`.
  They distinguish startup, attach, loading, dispatch, repository
  close and response output. During dispatch, the opening dictionary
  grows through preflight and staging to the actual authorization
  table. The `Effect` proof needs no return value. A journal rename
  that succeeded during this call already exposes a complete extension,
  even if sync and output have yet to run. The proof ends the locked
  interval before close and allows another process to publish while
  this caller writes its response.
* Both writer proofs now attach [`OnPublish`](proofs/Transactions.antt)
  to the very same `Effect` that determines the crash transition. It
  imposes no postcondition on contents before a successful journal
  rename. At rename, under the file, size and prior closure assumptions,
  [`Consequence`](proofs/Lib.antt) identifies the genesis ID for init
  and the supplied ID for branch. `VisiblePatch` relates the exact
  stdin patch or single edit to the payload or absence at every path,
  including untouched paths. `VisibleMerge` proves that any required
  ID matches, the selected base is the unique maximal common ancestor
  and each payload follows the three-way rule. None requires a receipt.
  [`ParentPair`](proofs/Closure.antt) also binds the new ID to the
  exact stored bytes and their decoded parents. Genesis has no parents.
  Patches have the expected ID as sole parent. A merge has the expected
  ID first and the incoming ID second. The pair survives extensions of
  the installed image. Branch creation reuses an existing snapshot.
* `visible-restart` identifies the live version from `Barriers.advance`
  with this updated journal and installed files. With stable replay
  reads, selecting this version on restart establishes `Retained`
  for subsequent modeled histories. Together with `Readback` this
  supplies the premises of `cli-cat-after`. Before the final sync the
  other restart choice may still discard this publication.
* After a successful rename, `after-rename` distinguishes failed sync
  from failed receipt delivery. Failed sync gives status 1 and attempts
  to write `uncertain commit, inspect history` to stderr. After successful
  sync, complete receipt output gives status 0. Failed output gives
  status 1 and accounts for the bytes written and the remainder. These
  cases hold for either result of the repository close attempt. Exit
  status alone cannot identify the visible journal.
* The `sha256` handler has a combined contract from stdin to exit.
  A read error yields status 1 without writing. After EOF it writes the
  lowercase hex digest of the input to stdout, followed by a newline.
  Success yields status 0. A failed write can leave a prefix and yields
  status 1. The `start` proof includes this trace and the resulting
  status for the checksum invocation.
* [Name lookup](src/store.rt) uses a map from byte strings to tokens
  and a vector from tokens back to byte strings. The empty pair satisfies
  `Faithful`, which states both directions for every key and index.
  `token` returns the existing index or appends the new key exactly once.
  It preserves every old mapping and preserves `Faithful`. From that
  invariant [the proofs](proofs/Lib.antt) derive `token-roundtrip` and
  `unique-token`. Reverse lookup rejects an invalid index before narrowing
  to the platform word size. The replay invariant threads these laws
  through every command and seal. `Preserves` carries old assignments
  and faithfulness through preflight, parent reads, staging loops and
  merge planning, all the way to the table used for publication.
* [Preflight](src/tree.rt) checks the expected ID before staging.
  After successful replay, `expected-from-journal` proves that malformed
  IDs yield `invalid expected ID`. A valid ID passes exactly when it
  matches the last publication on that ref. Otherwise the result is
  `conflict`, including for an absent ref. `stale-write` applies to the
  shared dispatch contract of snapshot, put, rm and merge. On a stale
  well-formed ID it proves that dispatch adds no I/O before returning
  the conflict. Reading stdin, locking and loading can precede this
  decision. `cli-preflight` classifies normal returns from `Exited`.
  It separates early input, attach and open failures. Once loaded,
  malformed expectations yield status 1 and stale expectations yield
  status 3. Dispatch adds no calls in either case. The directory close
  attempt precedes the diagnostic on stderr. A failed write can truncate
  that diagnostic while preserving the original status. A current ID
  only passes preflight. Later checks can still reject the operation.
  `conflict-after` composes a successful update and a competing writer
  using the same ref and well-formed expectation. If the second loads
  the journal installed by the first, it must report a conflict.
* [`cli-stale-after`](proofs/Lib.antt) extends this to any finite
  continuation from a retained update and either restart choice.
  Once startup and attachment succeed, a later put, rm, snapshot or
  merge against the superseded ID on the same ref must return status
  3 and attempt the conflict diagnostic. The replay reads must see
  the selected journal and its intact files. Dispatch adds no I/O.
  No equality of process dictionaries or adjacency of updates is needed.
  [`no-return`](proofs/Continuity.antt) excludes the ABA case.
  Returning to the prior ID would close a first-parent cycle through
  the retained publication. Each step around such a cycle gives a
  strictly smaller parent derivation from the same directory image.
  This contradicts the finite family recovered from the later replay.
  The argument also covers edits restoring the old file contents.
* [Branch creation](proofs/Lib.antt) has a separate check because
  the expected tip is always absent. `cli-branch-decision` retains
  attachment and replay failures on any normal exit. After replay,
  `BranchStage` gives status 1 for an invalid ref before any target
  read. A valid ref first requires a target read. This can fail
  even if the name is taken. For a decoded target, `branch-check`
  determines the exact authorization code from the chronological
  events, including the seal, sequence and token checks. An occupied
  name yields `conflict` with status 3. A free name with an unpublished
  target yields `invalid publication` with status 1. Only a free
  name and published target can reach journal recording.
  `branch-after` composes the winner's extension with a second
  process that replayed those journal bytes. For a valid name and
  an already published target in the intact, readable graph, the
  second attempt on that name performs only reads before closing
  and reports a conflict even if stderr fails. The processes need
  not use the same target or assign the same tokens.
* Given the loaded name table and newest-first rows, `current` looks up
  the ref without inserting it and returns its token and latest tip.
  An absent token or zero tip gives `unknown ref`. The [history function](src/cli.rt)
  filters the reversed rows by that token and serializes the matching
  tips in order. It propagates lookup errors. Map serialization follows
  entry order. Both encoders escape quotes and backslashes, encode bytes
  below 32 as lowercase six-byte Unicode escapes and preserve all other
  bytes. `line` appends one LF.
* [Read commands](proofs/Lib.antt) specialize `Exited` at status 0.
  `existing-success` carries the descriptor, decoded journal, replayed
  rows and name table through dispatch to close and output.
  `cli-head` gives the last matching ID in the chronological events.
  `cli-log` filters those same events by the requested ref's bytes
  and serializes all matching next IDs in order. Both include LF.
  `cli-cat` gives the three digest equalities, lookups, decodes and
  exact unframed blob reply. Under stable reads, [Contents](proofs/Contents.antt)
  ties all three file observations to lookup by the supplied snapshot
  ID. No other bucket needs to be present for that result. For a closed
  snapshot, every path has a definite answer, either absence or bytes.
  The answer persists through any extension of the object map.
  `Readback` retains that answer in every extension and connects a
  successful `cat` to the stored bytes. The stronger `cli-cat-after`
  result below also covers absence and unsuccessful exits.
  `cli-list` gives the manifest and ordered
  JSON bytes with LF. Under stable reads, [the listing proof](proofs/Flatten.antt)
  establishes closure of the requested snapshot. It proves that the
  listed map has strictly ordered paths and canonical blob IDs, and
  agrees with lookup by snapshot ID for every query. This includes
  paths absent from the listing. It uses the two lowercase hex digits
  in each root key to show that a path cannot occur in another slot.
  For both commands, `recorded-in` proves that
  the requested ID occurs as a publication in the very journal read
  by this invocation. An object left by a failed write cannot by itself
  satisfy that condition.
  `cli-recover` gives the exact JSON object with LF
  built from the chronological events. `refs-sorted` proves that its
  keys strictly ascend. `refs-latest` shows that looking up any key
  with any default value gives the same answer as folding all events
  in time order from that default, including absent keys. `map-replay`
  relates those lookups to reference replay through the final table.
  An unknown name maps to the absence token. The executable
  scans newest first and keeps only the first tip per ref. The race
  test compares the entire reply for main and twelve concurrent branches.
  These results concern the output written after the close attempt.
* [Write commands](proofs/Lib.antt) specialize `Exited` at status 0.
  Each result gives the exact journal replacement between syncs, the
  close attempt and the receipt ID plus LF written to stdout.
  `cli-init` starts with directory creation and publishes the empty
  snapshot on main. `cli-branch` uses the replayed table directly.
  It proves the name was absent from the recovered map and the target
  occurred as the next ID of an earlier event. `cli-snapshot` and
  `cli-edit` prove `PatchReceipt` from the exact patch or single-entry
  plan through blob staging, tree construction, authorization and
  installation. Snapshot and put consume stdin through EOF. Remove
  supplies an empty input without reading. `cli-merge` binds the
  three-manifest plan, both supplied parents and any result guard to
  the receipt. Successful edits
  and merges require the expected ID to be exactly the latest published
  ID. All write commands preserve the original token assignments
  through authorization.
* `Applied` gives `Authorize.Prepared` for the actual candidate list,
  `Disk.Proposal` for the command, guard and seal, and `Disk.Ready` for
  the resulting state. The proof uses stable object reads and the
  installation assumptions. `cli-init` starts with an empty logical
  index and derives the single row from the genesis bytes. Every
  resulting key has an installed file. Given a closed prior graph,
  `cli-branch` reconstructs the old index in the writer's dictionary,
  locates the published target and applies the empty batch. Only the
  journal and marker change.
* `AppliedEdit` completes the same transaction proof for `put`, `rm`,
  `snapshot` and `merge`. It requires stable object reads from replay
  through authorization, modeled installation, bounded file sizes and
  a closed prior graph. `Namespace.both` supplies one spelling table
  for both graphs. `applied-edit` reconstructs the original index,
  derives `Authorize.Prepared` for the actual batch and applies the
  model transaction. Every occupied entry in the resulting index is
  backed by an installed file. A merge has no initial blob writes.
* [CLI replies](src/cli.rt) have a conditional [I/O proof](proofs/OutputIo.antt).
  Given a command result and any prior exchanges, `report` writes success
  bytes to stdout with status 0 or a newline-terminated error to stderr
  with status 3 for conflict, 2 for usage and 1 otherwise. On a write
  failure only a prefix may have been sent. Status 0 changes to 1 and
  other statuses survive. The proof covers returning calls under the
  Linux write model. Blocking calls have no termination guarantee.
  The entry-point proof supplies the actual result of `run`.
* [Merging](src/merge.rt) implements the specified reverse journal folds
  for parent reachability and selection of a common tip. The planner
  compares full file IDs. It scans the base and incoming maps, with
  absence encoded by the empty ID. For every path, `Resolved` specifies
  the resulting edit. Equal changes and local-only changes require no
  edit. An incoming-only change takes the incoming value or deletion.
  Repeated visits have the same result. [The proofs](proofs/Lib.antt)
  `plan-conflict` and `conflicting-files` locate a divergent path when
  planning fails. A successful plan excludes any such conflict.
* [Ancestry](proofs/Ancestry.antt) defines a path as zero or more
  nonzero parent edges. A common ancestor is maximal if no common
  ancestor reaches it by a path of positive length. For any audited
  journal with consistent targets and two published operands, `exact`
  proves that `base` returns a given nonzero ID if and only if that ID
  is the unique maximal common ancestor. The proof covers repeated
  branch tips. It derives reachability in both directions and shows
  why examining the immediate parents of every common ancestor suffices
  to remove all non-maximal candidates.
* `merge-order` starts at `Store::merge`. A successful receipt requires
  a nonzero numeric base and a manifest for each of the three inputs.
  `plan-inputs` proves that the supplied heads map to the two operands
  of `base` and the ancestor ID maps to its result in the original
  replay table. All three are published IDs in the decoded journal.
  The CLI proof derives the audit and target premises of `exact`
  from replay and its target cache. Thus a successful merge requires
  a unique maximal base in that graph.
  Publication uses the edit map resolved from these manifests and both
  supplied parent IDs. A supplied guard must equal the receipt.
  [ThreeWay](proofs/ThreeWay.antt) connects the three manifests to
  lookups by their stored IDs and the result to the receipt ID. All
  four lookups use the same installed image under the file, size and
  prior closure premises. For each path, a one-sided change wins.
  If both sides changed it, they must agree and that value wins.
  Deletion counts as a change to absence. Empty blobs have nonempty IDs.
  `MergeReadback` also proves the same rule for payloads and binds
  all four versions to the stdout bytes of subsequent successful reads.
* `cli-preflight` now carries a [merge decision](proofs/Lib.antt)
  for every normal exit after loading and matching the expected head.
  `MergeStage` distinguishes malformed guards (status 1), no selectable
  base (status 3), failed manifest reads, conflicting files (status 3)
  and a complete plan passed to the editor. Neither of the first two
  cases reads more objects. The two conflict statuses survive a failed
  stderr write. No rejected plan can install a file or publish a journal.
  A completed plan can still fail in the editor or during publication.
  This proof does not identify every cause of a nonzero merge exit.
* A zero base means the incoming ID is unpublished or the two
  published IDs have no unique maximal common ancestor. A nonzero
  base proves all three IDs published before any manifest read.
  On a manifest failure the proof retains the completed manifests
  and the failed root, bucket or blob check. Each failure uses the
  actual token for the requested ID, even after dictionary growth.
  `unreadable-input` excludes this case when the published graph is
  closed and its objects readable. On a failed decode, the proof
  retains the bytes read and the exact message the decoder chose.
  On a file conflict `FileConflict` gives a path with pairwise distinct
  base, local and incoming file IDs or absence. Under stable reads
  their payloads or absence are also pairwise distinct. This follows
  from `Contents.identified`, since equal verified payloads reconstruct
  identical tagged bytes and thus identical IDs. Successful later
  reads in a stable extension must print the corresponding bytes.
* [Tree construction](src/tree.rt) starts at a decoded root, parent IDs,
  a path-to-ID edit map and an untrusted ID-to-bytes map. `assemble`
  validates and groups all edits. For each changed slot it looks up the
  old ID in the root. Only absence in the root starts an empty bucket.
  A referenced bucket must be supplied, match the ID and pass decoding
  and slot validation. Success gives the exact new root, ordered bucket
  outputs and snapshot bytes and address. The model also specifies when
  to reject, including deletion of a missing path and missing inputs.
  The implementation prefetches raw buckets, hashes changed paths twice
  and retains raw inputs during construction. The [verified CLI measurements](MEASUREMENTS.md#verified-cli)
  include these costs.
* [Bucket validation](proofs/Slots.antt) connects the object checker to
  the decoded path list. Given a two-digit slot and bucket bytes,
  `validate_bucket` succeeds exactly for a valid nonempty bucket where
  every path hashes to that numeric slot. [Slot decoding](proofs/Hash.antt)
  recovers the first digest byte from the hex key generated for any path.
  Snapshot decoding separately enforces lowercase spelling.
* [Address verification](src/store.rt) checks the entire supplied ID
  against the calculated digest. `verify` returns success exactly on
  equality. A mismatch returns the specified diagnostic. Both staged and
  disk reads use this check. The object reader links the bytes checked to
  the probe result. Every insertion into the prefetch map for an edit
  uses the bytes returned by a probe for that exact key. The
  [prefetch loop](proofs/Access.antt) consumes changes in order.
  Each step fetches the original bucket by ID, skips an absent slot
  or reuses an existing cache entry. A failed fetch identifies the
  path, original slot binding and cache miss after the completed prefix.
* The [lookup proofs](proofs/Lib.antt) cover every query. `untouched`
  preserves an unedited path even in a changed bucket. `root-lookup`
  preserves all other slots, removes an emptied slot and installs the
  hash of a nonempty bucket. `address-size` separates every 64-byte
  address from the empty deletion marker.
* [Encoding](src/codec.rt) checks the length and byte alphabet of IDs,
  slots and ref names. Path validation tracks empty, dot, dot-dot and
  ordinary components. `frame` emits a little-endian length and payload.
  `field` agrees with the model on the bytes, remainder and truncation.
  `Reader::text` accepts exactly a framed UTF-8 field, consumes the field
  on success and preserves its cursor on truncation or invalid encoding.
* Blob, bucket and snapshot encoders produce the specified tagged bytes.
  The decoders agree with the model on the complete returned value or
  rejection, including key order, slot and parent ID syntax.
  [Round trips](proofs/RoundTrip.antt) prove that decoding the emitted
  bytes returns the original value. Blobs allow any binary payload.
  A field length must fit in eight bytes. Text fields must be UTF-8.
  The map theorem requires strictly increasing keys, valid paths or
  two-digit slot keys, and 64-digit lowercase hex values. Buckets must
  be nonempty. For bucket validation, every path must also hash to the
  supplied slot. Snapshots require a valid parent pair and can have an
  empty tree. Conversely, if a bucket or snapshot encoding is shorter
  than 2⁶⁴ bytes and decoding succeeds, `bucket-exact` and `snapshot-exact`
  recover precisely the input map and, for snapshots, both parents.
  This direction does not assume the map was already valid.
* [Rejection](proofs/Rejection.antt) proves that no proper prefix of a
  valid single-entry bucket can decode as a bucket. The first pair
  must consume the entire body. This statement is specific to one pair.
  A larger bucket cut at a pair boundary can be a valid smaller one.
  For UTF-8 fields with representable lengths the proof also rejects
  two-entry buckets with duplicate or decreasing keys, an empty tree
  with only a second parent, and a one-slot snapshot followed by a
  single zero byte.
* The [journal](src/store.rt) contracts specify the exact hash of the
  supplied event fields and the command, seal and footer bytes appended
  to an existing prefix. `decode_journal` returns the exact chronological
  event list, terminal seal and byte prefix for the next append, or
  rejects the input according to `decode-journal`. This checks the
  header, UTF-8 frames, ref and ID syntax, each chained seal, nonempty
  history, footer equality and absence of trailing data. The decoder
  holds all events in memory before interning and checking parentage.
  The [latest run](MEASUREMENTS.md#verified-cli) includes this reader.
* [Journal extension](proofs/LogCodec.antt) proves that a successful
  decode supplies a reusable prefix. Appending a valid command and
  replacing the footer decodes to exactly the old events followed by
  one new event, its seal and the new prefix. The proof covers arbitrary
  accepted inputs, including journals produced by other encoders.
  `address-id` proves that every generated address passes ID validation.
* [Replay after publication](proofs/Extension.antt) applies to successful
  `init`, `branch`, `put`, `rm`, `snapshot` and `merge` invocations.
  `open-prefix` ties the last stored seal to the footer through the
  checked cursor and the unique spelling of its token. `Extended`
  connects the bytes in the journal replacement to the actual authorized
  row. The new tip equals the receipt and every other ref keeps its
  previous tip. The model accepts the extended rows, checking coverage
  with every row's target, including repeats. This witness uses the
  writer's final dictionary. A later process can assign different
  tokens and its cache can inspect each distinct target only once.
  A future successful load still depends on the files it reads.
* [Renaming](proofs/Renaming.antt) relates two tokens by a common
  byte string found in both dictionaries. Faithful lookups preserve
  and reflect equality, including absence and the reserved main ref.
  Every replay decision, cursor and query for a corresponding name
  or publication agrees under this relation. In a separate trial at
  [d861b5e](https://github.com/vtemian/tig/tree/d861b5eb4afe221f11068a731b7047b1eeb0a284),
  adding a rule in `eligible` to reject next token 42 failed at
  `decision`. That token can denote different IDs in the two runs.
* [Correspondence](proofs/Correspondence.antt) pairs rows with their
  wire events. Sequence, command and seal inputs follow from the
  decoder. The target kind, both parents and width follow from the
  snapshot at the same address in the same file image. `cache-all`
  supplies that observation even when several rows share one read.
  An accepted audit then implies acceptance in any fresh dictionary
  with those observations, including after extra files appear.
* [Restart](proofs/Restart.antt) connects distinct processes by the
  bytes they install and load. `Transition` derives a change from the
  previous byte-level tip to a different nonempty ID. An existing ref's
  old ID must equal the first parent decoded from the authorized target.
  `survived` quantifies over finite sequences of complete journal
  replacements with `Extended` witnesses. Each step reads the previous
  bytes. A crash leaving the old bytes contributes no change. A visible
  update can be included even if its caller missed the reply. The result
  decodes to the entire acknowledged event prefix plus a suffix, has
  a replay witness and retains a first-parent chain from the receipt
  to the latest tip. `reloaded` gives the same history and chain to any
  reader loading those final bytes. This assumes atomic persistence
  and excludes external rollback. It does not derive survival of the
  referenced files from the journal alone.
* [Continuity](proofs/Continuity.antt) tracks both the journal and
  object files. `Installs` on every successful CLI writer binds the
  exact bytes in its `Extended` witness to the installed file under
  the receipt ID. `continue-history` uses that writer's journal load
  and replay to add its update to a trace. If a crash leaves the old
  journal visible, the trace allows additional objects but requires
  old files to remain intact. A visible journal replacement requires
  its corresponding installation, including when the reply is lost.
  From a closed prior graph, `survived` proves that every file from
  acknowledgement remains intact, the final graph is closed and the
  receipt and each first-parent link to the current tip exist in the
  final directory. `reloaded` gives this path and the acknowledged
  prefix to a reader of those journal bytes. These are conditions on
  finite histories. The exchange classification determines the live
  publication point.
* [Durability](proofs/Durability.antt) tracks the last synced journal
  and the live journal. Each carries the set of object files required
  to survive. Before the first directory sync, extra installed files
  may be lost. That sync makes the previous live journal and installed
  files durable. Only then can another rename make a new journal
  visible. Until the final sync succeeds, a crash can expose either
  version. Afterwards the two choices agree.
* [Barriers](proofs/Barriers.antt) computes the transition from
  `Effect`, including sync results already recorded on in-flight
  exchanges. `pending-step` and `returned-step` extend the run using
  the journal read at each dispatch. This assumes the next locked
  read sees the prior live journal, or the version selected on restart.
  The file map may contain extra objects. It must retain the required
  ones and satisfy `Compatible` for the actual reads and installations.
* [`cli-durable`](proofs/Lib.antt) starts with any successful exit of
  a writer. It connects the exact ID and LF on stdout to installation,
  journal replacement and successful final sync. Given the file
  assumptions and prior graph closure, every finite continuation
  in this model retains the complete acknowledged event prefix, the
  receipt's snapshot and all first-parent links to the current tip.
  Initialization starts this history at its first successful publication.
  The result allows later calls to run between unlock and output.
* [Reopen](proofs/Reopen.antt) extends this result to a new process.
  Given stable reads also during the writer's initial replay,
  `cli-durable` supplies `Valid` for both restart choices after every
  finite continuation. Each new publication uses the actual parents
  and width from authorization and the installed bytes. Earlier
  decisions follow by induction, even when each writer uses different
  tokens. A failed final sync can leave both journals possible.
* [`cli-reopen`](proofs/Lib.antt) starts with any normal `recover`
  exit. It separates attachment failure. After lock acquisition,
  `Reading` requires the chosen journal bytes, stable object observations
  and successful loads of existing objects. The directory can contain
  additional files. Under those conditions, `cannot-refuse` excludes
  journal failure, an unreadable target and a rejected row. The
  remaining scan produces the exact JSON ref map with LF. `Delivered`
  gives complete stdout with status 0 or the written prefix and
  remaining suffix on output failure with status 1.
* [Reading a receipt](proofs/Lib.antt) covers any normal exit of
  `cat`. The root check binds the token it tested to the supplied ID
  even on failure. After replay, `unpublished-cat` proves that an ID
  outside the journal yields `unpublished snapshot` and status 1
  without further object I/O. For published IDs [`answered`](proofs/Contents.antt)
  follows the selected slot, bucket entry and blob. Under the same
  lock, journal and object assumptions as `cli-reopen`, `cli-cat-reopen`
  rules out a spurious rejection. An absent path yields `unknown key`
  and status 1 even if stderr fails. A present path produces its
  unframed bytes, including an empty reply for an empty blob. Stdout
  delivery can still fail.
  Successful `put`, `rm`, `snapshot` and `merge` receipts now give
  `Retained` and `Readback` for the same installed image and ID.
  `cli-cat-after` composes them with a fresh process. For either
  restart choice after any finite modeled continuation, a locked
  reader of that version gets the writer's per-path answer, even
  after the ref moves. No successful exit or prior recovery is
  required of this reader.
* [Other read commands](proofs/Lib.antt) share `query-reopen`.
  It separates attachment failure, rules out replay rejection under
  the same conditions as `cli-reopen` and retains the actual output
  outcome on any normal exit. For `cli-list-reopen` an unpublished
  ID yields `unpublished snapshot` and status 1. For a published ID,
  [`broken`](proofs/Flatten.antt) rules out a failed snapshot, bucket
  or blob read by following the first remaining edge of each partial
  scan. The result is a sorted JSON manifest with LF agreeing with
  lookup by snapshot ID for every path. `cli-head-reopen` and
  `cli-log-reopen` derive the latest ID and chronological history
  from the chosen journal. Both give `unknown ref` and status 1
  for an absent ref. These diagnostics keep their status even on
  failed stderr delivery. A failed stdout write can still prevent
  the caller from receiving a complete answer.
* [SHA-256](src/hash.rt) is checked against the [streaming model](specs/Lib.antt).
  The [proof](proofs/Hash.antt) and [invariants](proofs/Invariants.antt)
  cover the 16 seeded words, schedule expansion, 64 rounds, feed-forward,
  full message blocks, both padding cases, bit length, output byte order
  and lowercase hex. `absorb-block` proves that compressing a borrowed
  64-byte block followed by any suffix gives the same state as consuming
  the bytes one at a time. The executable passes whole blocks to
  `compress` and uses the byte loop for the remaining input. The model
  stays byte-oriented. `make test-digest` also compares nonuniform
  inputs spanning block and read boundaries against `sha256sum`.
  Object addresses and the first-byte slot function
  use that model. Correspondence between this specification and
  [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf)
  was reviewed by inspection. SHA-256 takes fewer than 2⁶¹ whole bytes.
  The implementation and model wrap the encoded bit count modulo 2⁶⁴.
* The [patch parser](src/patch.rt) accepts or rejects the complete byte
  sequence according to `patch` in the [model](specs/Lib.antt). The
  language is a flat JSON object with string keys and string or null
  values. The proof covers UTF-8, escapes, surrogate pairs, whitespace,
  duplicate decoded keys, delimiters and trailing bytes. Success returns
  the exact ordered map. Deletion and an empty string are distinct.
  On failure, `duplicate` follows the complete members to the first
  error. A repeated decoded key returns `duplicate patch key` before
  checking its colon or value. Other syntax failures return
  `invalid JSON patch`. Path validation runs separately. In a separate
  trial at [d221809](https://github.com/vtemian/tig/tree/d221809a566f3dc428df0d3b7ebf7bd116624a1b),
  changing the duplicate diagnostic to `conflict` failed the
  `contains_key` branch of `Parser::member`.
* [Patch preparation](src/patch.rt) connects the raw JSON bytes to the
  path-to-ID map and ordered list of prepared objects. Every string emits
  the blob tag followed by exactly its UTF-8 bytes and the corresponding
  address. Null records a deletion and emits no object. The `single`
  contract for `put` and `rm` uses that same rule on one entry and allows
  arbitrary binary content. The whole list is prepared before staging,
  even when multiple entries contain identical bytes.
* [Edit staging](proofs/Preparation.antt) consumes all prepared blobs
  in order and threads the pending map and candidate list through
  every reservation. The expected ID selects the snapshot to decode.
  Assembly uses the prefetched inputs and the supplied changes.
  For each emitted bucket, every blob must pass an address and decoding
  check before reservation of that bucket. The final tree walk visits
  every slot, validates the referenced bucket there and produces the
  ordered edges used to stage the snapshot. It does not recursively
  check every blob inside unchanged buckets.
* [Path effects](proofs/PathEffects.antt) follow each query through the
  edits in order, including repeated keys. Selecting the query's hash
  bucket preserves that effect. [Assembly](proofs/Assembly.antt)
  proves that looking up any path in the result agrees with applying
  those edits to its original value. This covers new and deleted slots,
  untouched paths in changed buckets and unchanged buckets.
* [Snapshot lookup](proofs/Query.antt) starts at a stored ID and checks
  addresses and decoding at both levels. Verification failure differs
  from successful lookup of an absent path. A closed snapshot retains
  its answers across object extensions. Under the installation, file
  size and prior closure assumptions, [InstalledEdit](proofs/Closure.antt)
  gives this equality for every path between the expected ID before
  installation and the receipt ID afterward. The successful CLI proofs
  for `put`, `rm` and `snapshot` use the compiled changes. For `merge`
  the equality uses the changes returned by the planner.
* [Payloads](proofs/Payloads.antt) specifies the effect on any path by
  folding the decoded edits over its old contents. Matching paths take
  the new bytes or become absent on deletion. Other paths retain their
  previous contents. Every prepared blob is present byte for byte
  after installation, including reuse of existing or repeated objects.
  `PatchReceipt` connects this fold to `Readback` of the returned ID
  for `snapshot`, `put` and `rm`. The inputs are the decoded JSON patch
  or a single edit with arbitrary stdin bytes or a deletion. This
  argument uses equality of the stored bytes at each address and
  requires no assumption that the hash function is injective.
* [Edit receipts](proofs/Lib.antt) follow the same state through
  publication. `edit-order` binds a successful receipt to the exact
  snapshot bytes with the requested parents, authorization of the
  resulting batch, installation of all pending objects and the journal
  update between directory syncs. A nonempty guard supplied to `edit`
  must equal that receipt byte for byte. `patch-order` extends the
  result to `Store::patch` and `Store::change` using the exact compiled
  input and the expected ID as sole parent.
* [`PatchStage`](proofs/Lib.antt) classifies normal returns for
  `snapshot`, `put` and `rm` after replay and a matching preflight.
  `invalid-plan` proves that an invalid patch returns an error with
  no additional repository I/O. The CLI reports the exact parser
  diagnostic with status 1 even if stderr fails. For valid plans,
  [`FailedBlob`](specs/Lib.antt) identifies the successful staging
  prefix and the exact reservation that failed. The pending map and
  candidate list are unchanged by that failure. Only probes can
  have occurred and the CLI returns status 1. Otherwise all objects
  have been staged and the editor receives the compiled changes.
* [`EditStage`](proofs/Lib.antt) covers the editor on normal exits of
  all four update commands. A second expectation check cannot reject
  the current head after a matching preflight. The expected ID is
  known from replay, so rejecting its root requires a failed read,
  address check or decode. Later preparation failures identify a
  failed prefetch, rejected assembly, failed bucket staging, failed
  final tree check or failed snapshot reservation. The proof retains
  each completed phase. A failed bucket names the first rejected
  output and identifies a child, slot or reservation failure.
* If preparation completes, the guard compares against the address
  of the exact snapshot with the requested parents and result tree.
  A mismatch requires a nonempty guard, returns `conflict` with
  status 3 even on stderr failure and allows only probes in the
  editor. Publication requires an empty guard or equality to that ID.
  A matching guard alone cannot guarantee publication.
* [Decoder failures](specs/Lib.antt) bind a rejection to the precise
  message for the failing bytes. `Problem` pairs each message with
  the proof that its diagnostic uses stderr, LF and status 1.
  The pair and journal scans maintain the same rejection message
  as they consume valid frames. A truncated field takes precedence
  over UTF-8 validation. An event with invalid fields fails before
  seal comparison. `JournalRead` and `Explained` carry these results
  through journal, snapshot, bucket and blob reads.
* [Assembly](src/tree.rt) checks the patch keys, then the existing
  buckets in slot order, then applies the edits. `assembly-problem`
  follows this order on rejection. For example, an unreadable bucket
  during prefetch or a bad digest during assembly can stop the edit
  before a deletion of a missing key would be noticed.
* [Repository setup](proofs/Attach.antt) fails with status 1 for
  rejected paths, mkdir, open, lock and parent directory errors.
  `attach-failure` includes the diagnostic write attempt. On every
  normal return of init, `cli-init-stage` separates this case from
  a failed genesis reservation and an attempt to publish genesis.
* [Authorization](proofs/Lib.antt) cannot introduce another stale
  expectation or guard mismatch after those checks pass. The proof
  follows the same names as the token table grows. Init starts with
  both old ID and guard absent. The authorizer can still reject the
  publication as invalid with status 1. A failure reading the target
  belongs to a separate case before the authorizer decides.
* [Recording](proofs/Record.antt) covers object installation and
  journal replacement for all six writers. `Recording` gives either
  an attempted receipt for the exact next ID or the failing operation
  and a status 1 diagnostic. Failed stderr delivery preserves that
  status. A failed final directory sync leaves the outcome uncertain.

## CLI exit codes

[Guarantee.checked](proofs/Guarantee.antt) connects the generated entry
claim to `Exited` for the actual Linux arguments. For every such normal
return, [argv-outcome](proofs/Lib.antt) proves one of four cases.

| Status | Observation |
| ---: | --- |
| 0 | The entire stdout reply was written, or the codec self-test finished without I/O. |
| 1 | The checksum command failed to read stdin, a status 1 diagnostic was attempted, or a stdout write failed. The write proof identifies the emitted prefix and remaining bytes. |
| 2 | An argument failed UTF-8 decoding before I/O, or the parsed request was invalid and the CLI attempted to print `usage` on stderr. |
| 3 | The CLI acquired the repository, replayed the journal, found a conflict, attempted close and tried to write `conflict` with LF on stderr. |

`Conflict` retains the exact request, journal bytes, reconstructed rows
and object probes through dispatch. The operation has no installation or
journal publication step. The probe traces allow missing or damaged files.
[Read and preparation failures](proofs/Failures.antt) carry status 1
diagnostics and cannot explain a conflict. The classification also holds
if stderr fails. A status 1 output failure can follow a successful
publication.

`Cause` depends on the replayed events and the requested operation.

* A branch name was valid and already occupied when authorization ran.
  A failure reading the target can precede this check.
* The expected ID was well formed and differed from the current head.
  This includes an absent ref. The comparison precedes patch parsing
  and validation of a required merge ID.
* With a matching head and valid merge guard, the incoming ID was
  unpublished, the heads had no unique maximal common ancestor, a
  specific path conflicted, or the computed result differed from a
  nonempty required ID. `MergeCause` retains the corresponding ancestry,
  input manifests or constructed snapshot as applicable.

## Trusted boundary

1. **Bytes to observations.** Recovery covers the reachable graph
   observed on this run. Interpreting repeated reads as one immutable
   object map requires stable files and a single body per address.
   Tokens compare complete identities, with 0 for absence and 1 for main.
   The digest condition follows from replay. Under stable reads,
   successful recovery gives `Graph.Well` and exact snapshot enumeration
   for the logical index. Unreachable files may be damaged or absent.
   Workloads that use an ID as a globally unique name still assume
   collision resistance.
2. **Storage refinement.** The planner proof covers the complete edit map.
   The byte-level graph proof covers snapshot, bucket and blob
   reachability and per-path contents at installation, including the
   three merge inputs. Readback across restarts requires the later
   process to acquire the lock and read the selected journal and its
   intact objects. The stored history proof
   covers receipts across subsequent dispatches and modeled crashes
   under the lock, file and persistence assumptions above. The numeric
   transaction proof now covers successful exits of all six writers.
   A later recovery can use different token numbers. It relies on
   the chosen journal and required files being stable and readable.
   The proof identifies the phase that rejected an edit. For example,
   assembly rejection requires the reference computation to return
   `none` and the matching error message. The proof does not establish
   that every valid edit succeeds.
   Ordinary operations assume a valid initial store. Run recovery before
   resuming writes after suspected damage.
3. **Machine and storage.** Trust the pinned research compiler, AnTT,
   standard library contracts, bootstrap inputs, Linux and x86 models,
   execution platform and any emulator. Read the upstream
   [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).
   Assume fresh descriptors on successful opens, Linux descriptor
   lifetimes and release of the lock on final close. The caller ignores
   the repository close result. The syscall proofs do not establish
   ownership or path resolution. Assume standard streams are separate
   from the repository. Redirecting stderr into an object, for example,
   could corrupt it even on a conflict. The repository path can follow symlinks.
   Object files and the journal are opened with `O_NOFOLLOW`.
   Resource exhaustion can abort a checked program. System call semantics
   cannot establish actual device persistence. Locks, error reporting,
   rename atomicity and flushes are [explicit assumptions](DESIGN.md).

## Reproduce

Use x86-64 Linux with AVX2, GCC, rustup and Bazelisk available as bazel.
The [upstream build](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md)
is expensive. From the Tig checkout use a fresh sibling directory.

```sh
git clone https://github.com/anthropics/rattle.git ../rattle
git -C ../rattle checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(cd ../rattle/antt && rustup target add x86_64-unknown-linux-musl)
(cd ../rattle/rattle && ./bootstrap.sh)
make proof
make test
make evidence
```

For ARM64 tests, transfer the trusted Linux verdict executable from the
x86-64 build. Set `TIG_KERNEL` and `TIG_RUNNER` to absolute paths.

```sh
export TIG_KERNEL="$PWD/../kernel"
export TIG_RUNNER="$(command -v qemu-x86_64-static)"
export QEMU_CPU=max
make test
```

## Evidence

[Runtime 674f1bb](https://github.com/vtemian/tig/tree/674f1bbb2ac09cfc598e86b26c9765afb62772ba)
has [source hashes](evidence/current/sources.sha256), [commands](evidence/current/commands.txt)
and [compiler, logic, executable and theorem hashes](evidence/current/verification.txt).
The recorded run used Linux ARM64 with the x86-64 compiler and
executable under QEMU. Prefix each recorded command with
`QEMU_CPU=max qemu-x86_64-static` to run it in this setup. The compiler
and library inputs were cached. There was no clean bootstrap. In the
commands `rt` denotes the pinned Rattle directory, `calls` generated
call tables, `inputs` the build inputs and `out/blocksfull` the extraction.
The theorem used three threads and `--untracked` in a fresh directory.
Verdict used one thread and `--no-fallback`.
No foreign functions, additional axioms, holes or unproved modules were
used. Changing `used >= 56` to `used > 56` in a separate extraction
failed at the `hash-finish` contract. A second negative control removed
the `ensures io` block in `src/main.rt` at the recorded control revision.
A focused theorem diagnostic rejected the return proof and the
`main-guarantee` equality. A third control changed both `select`
in the implementation and its fold in the spec to return the first
candidate on ambiguity. A focused check rejected `selection` in
`Ancestry.antt` because a nonzero result no longer ruled out a conflict.
A fourth control weakened the prior graph premise in `PreservesGraph`
to require closure only for an empty history. AnTT rejected the use of
the expected tip as a published snapshot. A fifth control made
`Barriers` ignore the final sync in both the state computation and
the transition proof. AnTT rejected the receipt theorem because the
old journal remained a possible restart state after acknowledgement.
A sixth control changed the three-way result to keep a local value
even on an incoming-only edit. AnTT rejected the incoming case of
`decided` in `ThreeWay.antt`. A seventh control required status 1 on a
file conflict. AnTT rejected the CLI proof at the diagnostic response,
which computes status 3. An eighth control made the codec self-test
slice one byte past the end of its buffer. Rattle rejected the
subslice bounds obligation. A ninth control changed the result-ID
mismatch diagnostic from `conflict` to `invalid key`. AnTT rejected
the guard return proof in `Preparation.antt`. A tenth control required
status 1 for a losing branch creator. AnTT rejected `branch-taken`
because the checked conflict status is 3. An eleventh control
required every path to retain its old payload after a visible patch.
AnTT rejected `visible-patch` where the proof reads the edited result.
A twelfth control required an empty second parent for a visible merge.
AnTT rejected the mismatch with the incoming ID in `visible-merge`.
A thirteenth control changed the truncated field diagnostic to
`conflict`. The checker rejected the error return in `Reader::text`.
A fourteenth control changed the modeled exit on invalid argument
encoding to 3. AnTT rejected `cli-outcome` where the syntax case
requires status 2. This was a change to the specification only.
Auxiliary proofs can share the same theorem
and binary hashes across revisions. Use the source hashes and commands
to identify the exact proof statements checked.
The [latest measurements](MEASUREMENTS.md#verified-cli) use this
executable and theorem. The [initial build](evidence/native/verification.txt)
has a separate negative control that reverses a proposed snapshot check.

`make evidence` checks hashes and revisions in a full Git clone. It
does not rerun AnTT. Use `make proof` to rebuild and test. The tests
exercise real processes including twelve competing writers, independent
refs, ambiguous ancestry, invalid arguments, multi-buffer reads, a read
error, short and failed writes, interrupted journal staging, retries with
detached objects, missing blobs and altered seals. `make test-slots`
compares a two-bucket root against independently assembled bytes, then
recomputes the root ID and journal seal with one bucket under both slots.
The correct use remains readable. The wrong use and recovery fail.
Edits encountering misplaced, mismatched and missing buckets fail without
changing the journal. A separate test flips one bit in a valid blob.
Equivalent single-file and JSON edits on two branches check snapshot
ID equality for embedded zero bytes, empty contents and deletion.
Process tests reject missing, symlinked and directory-valued journals
and a symlink to a valid blob, then check access after restoration.
Reservation rejects a dangling symlink, a directory and an existing
object with altered bytes. Reusing an identical blob retains its inode.
Removing a retained blob from a changed bucket prevents publication
and leaves the journal unchanged. A rejected merge guard yields an empty
stdout, a conflict diagnostic and the old journal. Empty and malformed
guards return an input error. A two-parent merge test checks equal
changes, equal deletions, local and incoming changes in one bucket
and both directions of delete versus modify. It compares the full listing
with independently hashed values. Another test constructs the genesis
bytes independently and compares both the ID and the stored file.
A branch named after its origin snapshot is updated independently of
main. Both an unknown name and a known ID with no ref give an error
from head and log. A byte comparison checks the listing of a path with
a quote, backslash, control bytes, newline and a multibyte character.
A file-size limit tests both a terminated writer and a failed short
write. After a full output device prevents delivery of a receipt, the
test compares the preceding journal prefix byte for byte, checks the
stored first parent and verifies that two stale retries leave the new
journal unchanged.

`make test-sync-errors` uses Linux `strace` on disposable child processes.
Its `test-lock` cases include matched expectations with malformed JSON,
a duplicate decoded key and an injected failure on stderr. A damaged
second blob in a three-blob patch stops staging before the third probe.
The test checks that no file is installed and the journal stays intact.
`test-prefetch` deletes three paths in two buckets. It removes the
first bucket and then the second in separate runs. Two edits share
the first bucket, which is opened only once. A third run retains
the missing second slot and fails during the final tree check.
Each trace checks the repository opens, error, unchanged journal
and absence of syncs, unlinks and renames. Restoring the files lets
the patch produce an empty tree.
`test-lock` checks that a failed lock closes the descriptor without opening
the journal, and that close precedes output on success, a load error
and a conflict after loading. On a genesis repository it checks stale
and malformed expectations on all four update commands, plus a missing
ref. The test observes only the journal and genesis file opens in that
directory, checks the diagnostic and status, and rules out unlink,
rename and sync calls. It injects failures at parent open, sync and
close and checks that creation leaves an empty directory without returning a receipt.
On a six-event journal with two distinct snapshots, the test observes
one journal open followed by one open per snapshot during `head`.
A bad header stops before object access and a missing first snapshot
stops before the second. A successful `cat` then opens the selected
snapshot, bucket and blob with names computed independently. A missing
slot stops at the snapshot. The test also installs a correctly hashed
snapshot outside the journal. Both `cat` and `ls` reject it without
opening it. Branch creation reads it and rejects a free name with
`invalid publication` and an occupied name with `conflict`. Removing
that file changes the occupied-name response to `missing object`.
The fixture checks the exact JSON listing of the tip,
then removes a blob and checks for a missing object error and
empty stdout. A separate recovery fixture has four
distinct snapshots and a duplicate branch tip. It checks all 16
repository file opens, one for the journal, two per snapshot, one
per distinct bucket (four) and one per distinct blob (three).
Removing a bucket or blob used only by an intermediate snapshot stops
recovery at its first open of the missing file. The journal and latest
snapshot remain readable. The test compares the exact JSON ref map
before damage and after restoring the file.
These counts are observations on the fixtures.
It injects ENOENT while reading and closing an existing blob and
checks that the journal stays unchanged and no receipt is returned.
It compares the rename destinations to independently hashed files for
a shared blob, two buckets and one snapshot. A new ref replaces only
the journal. Branch attempts with an occupied ref, invalid name or
missing target produce no rename or receipt and leave the journal
unchanged. A failed stderr write on the occupied name preserves
status 3. In a separate race, twelve processes try to create one
branch from twelve published snapshots. The test checks a single
receipt, eleven conflicts, a one-entry log matching the winning
snapshot and successful recovery.
A separate single-file edit checks call order and injects
EIO at six syncs, four renames and the first staging close, one failure
per invocation. Each failure produces no receipt. Recovery sees the
new tip after the last directory sync fails. The other cases preserve
the old journal and allow retry. The fixture repeats all 11 failures
with stderr on `/dev/full`, checks the failed diagnostic write and
status 1, and compares the journal bytes. The directory fixture also
repeats four setup failures with stderr on `/dev/full`.

`make test-conflict-io` traces nine conflicts, each with normal stderr
and with stderr on `/dev/full`. It checks status 3, empty stdout, the
diagnostic when writable and the names and hashes of the store files.
It checks for a journal open and rejects write opens, renames, unlinks
and file syncs in the traced calls. This includes a guarded merge that
builds the candidate before refusing it.

`make test-diagnostics` checks six malformed branch targets stored
under their correct hashes, two invalid edits and five malformed
journals. All 13 cases check the exact diagnostic, status 1, empty
stdout and unchanged journal. Each runs again with stderr on
`/dev/full` to check the status and journal despite output failure.

`make test-stale` loses a put receipt, restores the old contents,
merges a side branch and loses the merge receipt. It compares all
three identical manifests, checks the encoded parent fields and
tries four commands against each of three superseded IDs. All 12
retries must return status 3, write only the conflict diagnostic
and preserve the exact journal and recovered refs.

`make test-visible` runs five cases for each of the six writer commands.
It fails the final directory sync, repeats that failure with stderr on
`/dev/full`, loses the receipt on stdout, injects a repository close
error and kills the writer at the final sync. Each of the 30 runs
checks termination and output, then compares the visible journal byte
for byte, the recovered ref map and the written ref against a successful
control. Fresh processes also check path contents, including binary
data, deletions, independent edits and both sides of a merge.
The repository close error is currently ignored. Under QEMU these are host syscall
injections. They do not model torn sectors, real power loss or every
possible error. Skipping a close via injection can also leave its file
descriptor open until exit.

The [historical record](https://github.com/vtemian/tig/blob/90000571468852e1ed3d8b3f05968ba6519c5ffc/PROOFS.md)
documents the retired SQLite prototype and its separate tests.
