# FIR research rationale and compiler snapshots

This document retains architectural rationale and earlier compiler experiments.
The [compiler correctness Blueprint](../blueprint/README.md) maintains current
proof knowledge for the final impure LCNF-to-Wasm boundary; executable
production definitions and checked Lean proofs determine the formal results.
The [verification roadmap](pass-correctness-plan.md) retains the earlier pass
campaign and connecting obligations, rather than a second current status map.

## Compiler target

The pipeline account recorded here concerns `Lean.Compiler.LCNF` in Lean
4.33.0. In that snapshot, the normal compiler starts with base LCNF, lowers it
to monomorphic LCNF, lowers that to impure LCNF, and emits C directly from the
final saved impure declarations. This is a versioned compiler account, not the
current repository pin; the accepted toolchain is in
[lean-toolchain](../lean-toolchain).

The older `Lean.IR` remains in Lean. Final impure LCNF is also translated
through `Lean.IR.toIR` for interpreter metadata and LLVM-related consumers,
but that is a parallel branch rather than an intermediate representation on
the direct C-emission path. `docs/lcnf-to-c.md` records the exact 4.33 pass
sequence.

Lean exposes three phase-level LCNF representations:

| Phase | Syntax index | Distinguishing property |
|---|---|---|
| base | `.pure` | source type information and polymorphism remain |
| mono | `.pure` | polymorphism has been eliminated |
| impure | `.impure` | runtime layout, mutation, effects, and ownership are explicit |

Because base and mono share the `.pure` syntax index, FIR wraps declarations
in `Program phase`. This prevents statements about the two compiler snapshots
from being mixed accidentally and gives each phase a place for its own
well-formedness invariant.

## Semantic foundation

`Fir.LeanIR.Impure` supplies the executable model at the final impure LCNF
boundary consumed by the Wasm proof. Its runtime model includes:

- tagged and heap object references, machine scalars, `usize`, erased values,
  and reset/reuse tokens;
- constructor fields split into object, `usize`, and scalar storage;
- closures, boxes, strings, natural values, opaque objects, reference counts,
  persistent objects, and liveness;
- allocation, projections, mutation, tagging, boxing, reference-count
  operations, deletion, reset, and reuse;
- typed external requests and responses, an abstract world, and an observable
  external-event trace.

The implemented relational `Step` in `Fir/LeanIR/Interpreter.lean` is induced
by the executable `coreStep`. The runner's three correspondence results
connect completed runs to executable evaluation and successful prefixes to
`Step` under the external implementation law. They do not independently
validate the dispatcher or cover failed externals as relational successors.
The [source execution chapter](../blueprint/FirBlueprint/Chapters/SourceExecution.lean)
states these exact boundaries; the [semantic research chapter](../blueprint/FirBlueprint/Chapters/SemanticResearch.lean)
retains the proposed independent relation and adequacy obligations. Outcomes
distinguish returned values and runtime faults; running out of fuel belongs to
the runner, not to source-program behavior. The final impure instruction
forms are handled exhaustively, so this semantics has no catch-all
"unmodeled instruction" result.

Observational equivalence for pass proofs is deliberately stronger than
return-value equality and weaker than heap equality. It compares returned
values or faults, the external world and trace, and the heap reachable from
observable roots, modulo a partial address renaming. Unreachable garbage is
not observable.

The original evaluator remains under `Fir.LeanIR.Legacy` as a small,
non-exported differential baseline. `lake lean Inspect` compiles four real
Lean declarations through `LCNF.main`, reads their saved impure LCNF, and
reports both the legacy result and the new machine result. In Lean 4.33 the
new machine executes all four:

| Declaration | Relevant emitted form | New machine |
|---|---|---|
| `litNat` | literal and return | executes |
| `idNat` | borrowed parameter, `inc`, return | executes |
| `branchNat` | constructor `cases` | executes |
| `pairFirst` | object projection and `inc` | executes |

## Pass-proof harness

`Fir.LeanIR.Pipeline` records pass keys, occurrence numbers and phase
transitions and checks them against `LCNF.builtinPassManager` at elaboration
time. These are guards for the selected compiler version, not assumptions
that another compiler must preserve its pass sequence.

The earlier pass campaign constructs its proof worklist mechanically in reverse:
`saveImpure` back through the impure passes, then late mono, SCC splitting,
early mono, base, and finally `toLCNF`. Administrative passes can be discharged
separately from behavior-changing passes. The theorem interfaces are present;
proofs for the individual upstream transformations are the continuing
campaign.

`Fir.LeanIR.Checkpoint` also provides an opt-in wrapper around the upstream
`simpCase` pass. The recorded Lean 4.33 experiment uses `Inspect` to install it
dynamically, record declaration groups immediately before and after the pass,
and report per-sample size deltas. The wrapper calls the upstream pass body and is not registered
globally, so importing FIR does not change downstream compilation.

## WebAssembly direction

`Fir.Wasm` defines a small semantic ABI over core Wasm value types. Object
references and most Lean values use `i32`; `UInt64` and `USize` use `i64`.
Every impure LCNF value or instruction form lowers either to core symbolic
Wasm control/data instructions or to a typed `fir.*` runtime operation.
Runtime imports are generated and deduplicated from actual use.

The optional package in `integration/talos` resolves symbolic locals, branch
labels, calls, imports, functions, and exports into Talos's `Wasm.Module`.
The original Lean 4.33 bridge ran a scalar identity smoke test and left
heap-bearing runtime implementations and cross-language simulation as future
targets. That is historical scope: the current tree contains concrete runtime
refinement and conditional compiler results. Their exact premises and remaining
admission, resident-linking and released-byte obligations are explained in the
[Blueprint](../blueprint/README.md).

## Semantic discrepancies

Proof failures and differential mismatches are expected engineering output.
The `bugs/` directory defines a versioned textual card with compiler phase,
pass occurrence, exact reproduction commands, expected and actual semantics,
proof evidence, classification, workaround, upstream tracking, and permanent
regression links. `make bug-cards` enforces that structure.

## External references

Upstream Lean supplies extensive structural and type-shape checkers for LCNF
and lower IR, but FIR does not assume a pre-existing complete operational
semantics or pass-correctness development. The closest background for the
lower reference-counting design is *Counting Immutable Beans*.

For WebAssembly, the official core specification remains the normative
semantic reference. Talos (`cajal-technologies/talos`) supplies the executable
Lean semantics used by FIR's optional bridge. Wean (`pmatos/wean`) and
`aionescu/lean-wasm` are useful design references but are not dependencies.
