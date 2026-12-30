# An independent Tig 1 implementation

The comparison starts at [f176cb6](https://github.com/vtemian/tig/tree/f176cb66e9ac72f79776e51057f32794269981c7).
Leave the Rattle sources, proof receipts and default executable intact.
Build the alternative entirely under `lean-rust/` on an isolated branch.

1. Prove a finite decision kernel in Lean. Have the Rust build evaluate
   the checked definitions and consume those exact results. Cover CAS,
   guard mismatch, eligibility, immutable reuse and per-path merge.
   Give successful publication and restart a precise model of the
   directory barriers. Check that receipts survive every allowed restart.
2. Implement the Tig 1 wire format and journal in Rust. Keep canonical
   frame lengths, ordered keys, parent order, event seals and snapshot IDs.
   Replay must enforce the same acceptance rule as a live publication.
3. Add directory-relative storage and the CLI. Require an exclusive
   directory lock, collision checks and child-before-journal persistence.
   Return a receipt only after the final directory sync. Reject damaged
   published history on recovery, including superseded objects.
4. Compare exit codes, byte streams and files against the pinned Rattle
   binary. Swap writers and recover across implementations. Exercise
   guarded merges, CAS races, interruption and damage. Benchmark both
   natively against identical fixtures. Keep setup and edits separate.

## Limits

Trust the compilers, the bridge from observations to decision inputs,
Rust parsing, hashing, graph traversal and syscall interpretation unless
a specific proof covers them. Differential cases can expose a mismatch.
They cannot establish universal correspondence. Keep the existing
[hash, crash and filesystem assumptions](../DESIGN.md). No format change,
forge, network layer, release or change to the default implementation.
