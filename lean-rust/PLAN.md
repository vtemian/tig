# An independent Tig 1 implementation

The comparison started at [f176cb6](https://github.com/vtemian/tig/tree/f176cb66e9ac72f79776e51057f32794269981c7).
The current [proof index](COVERAGE.md) and benchmark use the contracts at
[30bfc70](https://github.com/vtemian/tig/tree/30bfc7067be2d1b6d45ea345d2cfe26ef1548252).
Both implementations here leave the Rattle product and default executable intact.

## Executable Lean CLI

1. Build [Main.lean](Main.lean) with [native.sh](native.sh). Lean owns the
   CLI, codecs, hashing, graph, journal replay, merge and publication order.
   The [Rust host](host/src/lib.rs) supplies Linux operations through the C ABI.
2. Check the Lean definitions used by the executable. Cover content addresses,
   canonical framing, CAS, guard mismatch, eligibility, immutable reuse and
   per-path merge. Relate optimized readers and writers to their specifications.
3. Require exclusive locking and child-before-journal persistence. Return a
   receipt only after the final directory sync. Check that acknowledged history
   survives every modeled restart. Reject damaged published history on recovery,
   including superseded objects.
4. [Compare](README.md#native-x86-64-comparison-with-executable-lean) exit codes,
   byte streams and files against the pinned Rattle executable. Swap writers,
   lose replies and recover across implementations. Exercise guarded merges,
   CAS races, interruption and damage. Benchmark both natively on identical
   fixtures with separate setup and edit intervals.

## Earlier Cargo CLI

[build.rs](build.rs) checks the selected Lean version, evaluates the proved
[decision kernel](Core.lean) and includes the emitted tables in the Rust build.
This separate CLI implements parsing, storage, replay and graph traversal in Rust.
Its proofs concern the decisions given the supplied observations. Its performance
and verification records apply only to that implementation.

## Limits

Trust the compilers, runtime, host, ABI and the [storage assumptions](../DESIGN.md).
The [coverage guide](COVERAGE.md) details the boundary of each proof. Differential
tests check selected inputs. Universal equivalence between Lean and Rattle
would require a separate refinement proof.
