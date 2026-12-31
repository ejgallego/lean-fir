# FIR

> [!CAUTION]
> **Internal, non-official research workspace — not for external use.**
>
> FIR is an unfinished implementation and proof experiment. It is not an
> official Lean project, specification, product, or supported toolchain
> component. It carries no promise of API or ABI stability, correctness,
> security review, release cadence, production readiness, or user support.
>
> Do not depend on its code or artifacts, cite it as a reference
> implementation, or treat this repository as public documentation. Unless
> you are an invited collaborator, please stop here.

FIR is a research workspace for executable semantics and compiler-correctness
proofs for Lean's `Lean.Compiler.LCNF` pipeline. It contains a phase-indexed
program model, a [small-step semantics of Final Impure LCNF](docs/lcnf-semantics.md)
for 32-bit and 64-bit targets, the interfaces
needed to state same-phase and lowering theorems, and two executable
LCNF-to-WebAssembly paths: FIR's symbolic backend and Lean's direct C emitter
followed by an optimized LLVM WebAssembly backend.

The current proof argument starts at captured final impure LCNF and follows
FIR's Wasm backend to contracted target execution. Earlier compiler passes
and the connection from original Lean programs to that capture remain separate
proof obligations. See the [proof strategy](docs/proof-strategy.md) and the
[verification boundaries](docs/pass-correctness-plan.md).

`FirBlueprint` uses the [pinned Verso Blueprint](blueprint/lakefile.lean) realizations workflow
as the **single source of truth** for theorem status, open proof obligations,
and the five proof-strategy counts, linking the compiler correctness argument
directly to Lean declarations. Run `make blueprint` to prepare the local Talos
overlay, build the site, and verify its persisted data and local links, then
query live progress via `python3 scripts/proof_swarm.py counts` or
`lake exe vbp query`. See the [Blueprint build notes](blueprint/README.md). Run
`make blueprint-targets` to audit every target module except the explicit
admission draft. Use the
[proof brief and retirement queue](blueprint/README.md#proof-swarms-and-retirement)
to plan general proof work and review specialized proofs.

The [Blueprint introduction](blueprint/FirBlueprint/Chapters/Introduction.lean)
summarizes the multi-target FIR v2 architecture (Pure Wasm32 `bits32` now,
reusable `WordSize`-parametric core for future `arm64` / `x86_64`), grounded in
the [verified-compiler literature](docs/compiler-verification-literature.md).
The top-level CompCert/CakeML behavioral refinement contract lives in
[Fir/Compiler/Target.lean](Fir/Compiler/Target.lean) and is guarded by
[Fir/Compiler/TargetProbes.lean](Fir/Compiler/TargetProbes.lean).

For dependency evidence, `autoDeps := true` verification, and parallel frontier
checks, see the [evaluation cases](blueprint/FirBlueprint/Chapters/Evaluation.lean).

## Requirements

- Lean `v4.37.1`, pinned in [lean-toolchain](lean-toolchain)
- Lake from the pinned Lean toolchain
- `rg` for the placeholder scan
- Python 3 for the validation orchestrator
- Optional: `lean-beam` for fast Lean diagnostics

## Common Commands

```sh
make check
```

`make check` runs the build, examples, native/LCNF/V8 validation, bug-card
checks, and source trust/placeholder scans including the Talos proof tree and
their negative tests. The source scan needs no Talos dependency build.
Use `make examples`, `make validate`,
`make inspect`, or `make bug-cards` for an individual layer. `make beam` checks
the consolidated Lean entrypoints and fixtures through Lean Beam. `make inspect`
remains a pass-checkpoint diagnostic; it is not the semantic oracle.

See [live status](coordination/STATUS.md) for current owners and open proof
decisions. Send actionable handoffs directly to the owner.

The optional Talos bridge is outside the default dependency graph.
`make talos-setup` prepares the pinned upstream Talos sources with a
worktree-local Lean and Mathlib `v4.37.1` overlay. `make talos-check` builds
the adapter and proofs and forces direct elaboration of the compiled axiom
audit. `make proof-trust` prepares the same project and runs the audit
independently.

The same gate checks independent client contracts for the rooted return,
source-run return, fault-simulation, and finite-prefix export endpoints.
Regressions protect the selected result ABI/value, structured faults, actual
target execution, and ordered external observations. Deliberately weakened
theorems must be rejected even when their axiom inventories are unchanged.
These checks preserve the endpoints' current explicit premises; they do not
discharge compiler admission or the fault-simulation certificate.

CI also runs `make retained-initializer-check` against immutable lean-zip and
zip-common source commits. This reconstructs the checked compiler input,
checks readback in a fresh process, and directly elaborates the retained proof
consumers and their exact axiom inventories. Locally, pass
`LEAN_ZIP_REPO=/path/to/lean-zip ZIP_COMMON_REPO=/path/to/zip-common` to that
target; both repositories must contain the commits pinned in the
[retained-input recipe](Fir/Compiler/LCNF/README.md#retained-lean-zip-rc2-nomination).

The Talos proof audit checks exact transitive axiom sets across `FirTalos`:
every non-draft endpoint depends exclusively on the three standard Lean kernel
axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`,
`admit`, or `native_decide` outside intentional negative trust-audit tests.
See the [current inventory](integration/talos/FirTalos/TrustInventory.lean) and
the [Blueprint trust scope](blueprint/FirBlueprint/Chapters/ProofScope.lean).

The rooted-return theorem now derives executable successful return at the
export's exact result ABI from source termination. It still assumes general
current-step admission, address-space safety, and the entry runtime relation.
Closing compiler admission, general fault correspondence, and resident linking
remain separate obligations; finite event-prefix agreement alone does not
constrain the terminal result.

The repository has two native Wasm artifact generators. The FIR-native path
under `integration/talos/artifact` exposes the symbolic lowering and
incrementally linked resident runtime used for semantic and refinement work.
The compiler-native path under `integration/lcnf-c-wasm` sends the same final
impure LCNF through Lean's C emitter and Emscripten/LLVM, linking the pinned
Lean runtime, `Init`, and `Std`. They are complementary backends, not two
loaders for one artifact ABI. See `docs/wasm-artifact-generation.md` for the
selection guide and exact contract boundary.

Parallel proof and Wasm work uses dedicated branches and worktrees with an
integration-only `main`. See the [project rules](AGENTS.md), including
[correctness by construction](AGENTS.md#correctness-by-construction),
and the [maintainer workflow](docs/parallel-development.md).

## Layout

The internal import surface is deliberately small: code in this workspace
imports `Fir`, or the individual umbrellas `Fir.LeanIR` and `Fir.Wasm`. Names
marked public refer only to Lean module visibility within this experiment, not
to a supported external API. Test programs and the legacy baseline are not
re-exported.

- `Fir/LeanIR/Phase.lean`: phase-indexed base, mono, and impure programs plus
  checked-program wrappers.
- `Fir/LeanIR/Spec.lean` and `Fir/LeanIR/Spec/`: **the semantics of Final
  Impure LCNF**, on which the compiler theorems are based. Start with the
  reading order in `Spec.lean`, or with [the guide](docs/lcnf-semantics.md).
- `Fir/LeanIR/Arch.lean`: word size, scalar types and the finite `ImpureType`.
- `Fir/LeanIR/Runtime.lean` and `Fir/LeanIR/Interpreter.lean`: the earlier
  machine (64-bit only, runs with fuel). `make validate` and older proofs still
  use it.
- `Fir/LeanIR/Pipeline.lean`: versioned pass-order guards and the reverse
  proof campaign.
- `Fir/LeanIR/Checkpoint.lean`: opt-in capture of actual declaration groups
  immediately before and after the upstream `simpCase` pass.
- `Fir/LeanIR/PassCorrectness.lean`: same-phase and cross-phase correctness
  contracts, including heap observations modulo address renaming and garbage.
- `Fir/LeanIR.lean`: the public semantics and proof-infrastructure umbrella.
- `Fir/Wasm.lean`: the public semantic-Wasm umbrella.
- `Fir/LeanIR/InterpreterExamples.lean`: executable coverage for calls,
  closures, joins, cases, constructors, mutation, ownership, reuse, and
  externals.
- `Fir/Validation/`: the versioned observation protocol, compiler-generated
  source corpus, final-impure capture, structured codecs, and LCNF candidate.
- `FirValidationNative.lean` and `FirValidationLCNF.lean`: native oracle and
  compiler-backed candidate entrypoints used by `make validate`.
- `Fir/Wasm/`: the semantic ABI and exhaustive symbolic lowering of impure
  LCNF.
- `integration/talos/`: optional Talos adapter, concrete runtime refinement,
  conditional compiler proofs and executable checks.
- `integration/talos/artifact/`: FIR-native symbolic Wasm artifact and
  resident-runtime generation, with Node/browser acceptance clients.
- `integration/lcnf-c-wasm/`: compiler-native LCNF-to-C-to-Wasm generation;
  Emscripten is primary, the freestanding profile is deliberately narrow, and
  the WASI profile is frozen.
- `Fir/LeanIR/Legacy.lean` and `LegacyExamples.lean`: the original small
  evaluator, isolated as a differential fixture.
- `Inspect`: legacy coverage and real `simpCase` checkpoint diagnostics.
- `docs/validation.md`: corpus, artifacts, comparison contract, the active
  shared-provider V8 path, and the planned Talos backend handoff.
- `docs/research.md`: research rationale and earlier compiler snapshots.
- `docs/lcnf-to-c.md`: historical Lean 4.33 account from expressions through
  LCNF to direct C emission.
- `docs/wasm-artifact-generation.md`: comparison and selection guide for the
  FIR-native and compiler-native Wasm artifact paths.
- [Package/build/client map](docs/package-build-client-map.md): configuration
  ownership and existing producer/client infrastructure across FIR and VIR.
- `docs/pass-correctness-plan.md`: pass correctness, observation relations and
  the obligations for composing the compiler proofs.
- `docs/parallel-development.md`: worktree ownership, synchronization, and
  integration workflow for concurrent agents.
- `bugs/`: textual semantic-discrepancy cards, their required format, and
  links to permanent regression tests.

## License

FIR is licensed under the Apache License 2.0, matching Lean and Verso. See
[LICENSE](./LICENSE) for the full terms. This license does not make FIR an
official or supported Lean project. The carried Talos patch in
`tooling/talos-435/` is under the GNU Affero General Public License v3; see
[its notice](tooling/talos-435/talos-modules.NOTICE).
