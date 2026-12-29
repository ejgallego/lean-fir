---
id: FIR-BUG-contract-array-alloc-nat-arg-admission
status: fixed
classification: fir-semantics
lean-toolchain: leanprover/lean4:v4.37.1
lean-revision: 875c507887bc14bd1601996a53e1f98a60a54d46
phase: wasm
pass: none
discovered-by: proof
first-seen: 2026-12-29
reproduction: bugs/repro/ArrayAllocArgument.lean
regression: bugs/repro/ArrayAllocArgument.lean
---

# Summary

The original universal `ArrayAllocNatArg` statement omitted the request's
privacy condition. That statement was false: `Request.typed` accepts a
`publicIO` request before consulting argument admission, so a public request
could have a live string at the capacity parameter while `.nat.admits` was
false. The allocator argument contract now states `q.publicIO = false`
explicitly. `ArrayAllocTyped` is unchanged.

# Exact public counterexample to the old statement

The regression builds actual extern declarations for both `Array.mkEmpty` and
`Array.emptyWithCapacity`, with parameters `(α : .erased, c : .tobject)`, where
`c` is borrowed. For each declaration, the request has `publicIO = true`,
arguments `#[.erased, .object (.heap 0)]`, and a one-cell heap whose cell 0 is
`.string "not-a-nat"`. It is well-formed and typed, the capacity points to a
live heap cell, and `Spec.ArgType.nat.admits` is false. Since a public request
bypasses that check, this is a counterexample to the old theorem domain.

# Post-fix regression

For both names, the regression proves:

- A private request with a live string capacity is well-formed but not typed.
- A private request with a live natural capacity is well-formed and typed, and
  `.nat.admits` holds.
- The public string-capacity request above remains well-formed and typed, but
  is outside `ArrayAllocNatArg`'s explicit private domain.

The new `arrayAllocNatArg` theorem proves the erased parameter is non-heap and
the capacity has `.nat` admission for every typed, well-formed private request
with the exact allocator declarations. The production `arrayAlloc_total`
consumer can discharge privacy from `ProgramFacts.priv`, the `PrivatePrimitives`
fact for its non-panic extern declaration, and `q.wellFormed`'s metadata
equality. That consumer integration is handled separately from this extracted
argument-contract module.

# Exact commands

```sh
mkdir -p .deps/tmp
export LAKE_CACHE_DIR="$(bash "$(git rev-parse --show-toplevel)/scripts/fir-lake-cache-path.sh")" \
  LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true \
  TMPDIR="$PWD/.deps/tmp" LEAN_NUM_THREADS=1
nice -n 10 lake -d .deps/talos-434/project build -Kjobs=1 FirTalos.Binary.ArrayAllocArguments
nice -n 10 lake -d .deps/talos-434/project env lean bugs/repro/ArrayAllocArgument.lean
```

# Proof evidence

The focused build succeeds. The reproduction checks both allocator names and
prints axioms for the general theorem and private positive regressions; those
proofs depend on `propext`, `Classical.choice`, and (for the general theorem)
`Quot.sound`; none depends on `sorryAx`.

# Resolution

Fixed at the parser-level argument-contract boundary by adding the explicit
private-request premise and a positive regression for private rejection and
acceptance. Keep the public bypass witness as the regression explaining why
that premise is required.
