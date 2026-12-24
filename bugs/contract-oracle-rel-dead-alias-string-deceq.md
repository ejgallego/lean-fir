# `OracleRel` has no String equality implementation on dead aliases

## Status

Reproduced as a general Lean theorem. This records a contract-domain conflict;
it does not establish that an accepted program can produce the dead request.

## Affected guarantee

`Fir.Compiler.Contract.OracleRel` quantifies over every well-formed request,
heap relation, and `TraceRel` argument pair. `Request.wellFormed` checks the
declaration and parameter binding, but not that referenced heap cells are
live. `HeapRel.domainBound` requires every mapped location to be in bounds;
`HeapRel.live` requires every live cell to have a mapping and object relation.
The base relation does not require every mapped location to be live, so a dead
in-bounds cell may alias a live cell's address.

## Counterexample

`Fir.Compiler.Primitives.liveStringHeap_exists` constructs a real witness by
allocating the string `"x"` with `allocateString` and relating the result with
`HeapRel.literal_string`. `HeapRel.pushDeadAlias` then appends a dead cell and
maps its location to the address already used by the live string.

For a two-borrowed-String `String.decEq` request, use the live location twice
for one request and the fresh dead location twice for the other. Both request
argument arrays relate to the same concrete arguments `[addr, addr]`. The fixed
source meaning returns `1` for the live request and refuses the dead request.
Since the target sees the same name, concrete arguments, memory, and world,
the two `OracleRel` clauses cannot both hold for any deterministic target
oracle.

The checked contradiction is `Fir.Compiler.Primitives.noStringOracleRel_deadAlias`.
It takes well-formedness of both requests as explicit premises so the module's
declaration shape remains outside the counterexample. Its type is not a claim
that a Tier 1 accepted caller can generate the dead request: the supported
caller must establish liveness before invoking the primitive, and that fact is
not currently present in `OracleRel`.

## Evidence

- `Fir/Compiler/PrimitiveString.lean`: allocator witness, `pushDeadAlias`,
  the impossibility theorem, and the positive `stringDecEqLiveAgreement`
  theorem for arbitrary related heaps and live strings.
- Lean Beam reports no errors for `PrimitiveString.lean`. The target bridge's
  `#print axioms` result is `[propext, Classical.choice, Quot.sound]`.

## Current proof direction

Keep shared `OracleRel`, `TargetModel`, and `HeapRel` unchanged. Prove the
String equality clause for a concrete host relation strengthened with
`∀ l a, addrMap l = some a → Spec.LiveAt h l`. This prevents the dead alias
counterexample while preserving the shared contract and every valid `bits32`
input. The unrestricted base `HeapRel` still admits the counterexample above.
