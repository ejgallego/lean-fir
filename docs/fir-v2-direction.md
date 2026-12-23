# FIR v2 Direction: Scope, Semantics, Proof Architecture, and Blueprint Reset

Status: **Phase 0 active (cleanup & salvage)** — prepared for review by Astra, Claude, and maintainer.
Pre-cleanup snapshot archived at Git tag `archive/pre-phase0-main` (`dcd05d809`).

## 1. Strategic Scope

- **Upstream (`Lean → Final Impure LCNF`)**: Owned by FRO colleagues. FIR's old shadow-pass proofs (`Fir/LeanIR/Passes/`, ~115k LOC, including the repo's only custom axiom `lean433UpstreamBridge`) are archived in `archive/pre-phase0-main` and removed from `main`. FIR now enforces **zero textual axioms** under `Fir/`.
- **FIR Verification Target (`Final Impure LCNF → Talos Wasm → Emitted/Linked Wasm`)**: One clean, non-vacuous compiler correctness theorem over a sound static typing/ownership judgment, paired with a lean (~85–95 node) Verso Blueprint using `autoDeps := true` systematically to evaluate VBP cleanly.

## 2. Target Theorem Shape

The original W6 conditional theorem (`ConcreteSupportedExport.terminatesWith_of_rootedExecEvaluates`) depended on two uniform premises that are now formally refuted:
- `admission_of_validation` / `P_success` are refuted by `UnboxRefutation` (Wasm lane compatibility alone does not enforce semantic value kinds at reached reads).
- `ConcreteStructuredCurrentStepAddressSpaceSafety` is refuted by `NatFragmentVacuity` (quantifying over all related states is mutually exclusive with having any conforming Nat provider installed).

Instead, FIR v2 converges on **one unified theorem architecture** combining the lessons of `UnifiedFragment` and `ScalarRouting`:

1. **Sound Static Source Judgment (`TypedImpureProgram`)**: Checks declaration uniqueness, hygiene, directional ABI refinement, layout/capacity bounds for `reuse`, and (in Tier 2) whole-program closure-flow typing.
2. **Compiler Acceptance**: Every `TypedImpureProgram` lowers, validates symbolically, adapts to Talos, and resolves hosts into **one fixed Wasm artifact** before invocation arguments are chosen.
3. **Invocation-Budgeted Observation Agreement**: For every typed invocation with related initial heap/store and an explicit **invocation-scoped** allocation budget:
   - **Terminating returns**: exact declared result ABI, world, ordered external trace, and reachable heap agreement (both forward and backward).
   - **Divergence**: ranked simulation guaranteeing infinite source execution ↔ target exhaustion at every gas budget.
   - **Semantic faults / traps**: explicit correspondence once external failure semantics are standardized.

### Incremental Language Tiers (Extending One Theorem, Not Spawning Fragments)

- **Tier 1**: `UnifiedFragment` + `ScalarRouting` (mixed scalars, objects/ctors/`oproj`, `cases`, `jp`/`jmp`, recursion & divergence, checked `inc`/`dec`, `Nat`/`Array` externals) + `reset`/`reuse` (with source-level capacity check).
- **Tier 2**: Closures / PAP / indirect calls via whole-program closure-flow typing.
- **Tier 3**: Emitted bytes (reusing the already-proved `WasmBinaryDecoder` / `BinaryRoundTrip` library) + production resident linking.

## 3. Final Impure LCNF Semantics Audit (7 Defects to Resolve with FRO)

Before proving Tier 1, we must audit and lock down `Fir/LeanIR/{Phase,Runtime/*,Interpreter}.lean` so it is both faithful to Lean `v4.37.0-rc2` (for FRO's `Lean → Final Impure LCNF` proof) and clean for Wasm lowering:

1. **Heap `unbox` ignores types** (`Runtime/Execution.lean`): Unpacking `.boxed _ value` ignores both the stored and requested type. Must check type compatibility or make ill-typed unboxing a fault.
2. **64-bit platform representation leaks into source semantics** (`Runtime/Execution.lean`, `Runtime/Model.lean`): `maxTaggedPayload := 2^63 - 1` and `Value.usize : UInt64` hardcode 64-bit Lean, while Wasm32 has 31-bit tagged immediates and 32-bit `USize`. Because `box` branches on `maxTaggedPayload` and `isShared` distinguishes `.tagged` (`1`) from `.heap` (`0`), word size leaks into observable ownership behavior. Parameterize by target word size (or abstract tagged/boxed representation cleanly).
3. **`reuse` omits layout capacity checks** (`Runtime/Execution.lean`): `reuse` silently overwrites any constructor cell with any larger `CtorInfo`, forcing ad-hoc `ReuseCapacityFacts` downstream. Check old-vs-new `(size, usize, ssize)` capacity at the source operation.
4. **Packed scalar fields use an abstract `(width, offset)` alist** (`Runtime/Model.lean`, `Runtime/Execution.lean`): `allocCtor` leaves `scalarFields := []` and `getScalarField` requires exact `(width, offset)` hits, failing to model `ssize` byte storage, zero-init, or overlap.
5. **Join points (`jmp`) leak inner lexical scopes** (`Interpreter.lean`): `jp` does not capture its defining `(env, joins)` snapshot; `jmp` runs `bindParamsOver state.env`, leaving inner bindings and inner join points live.
6. **Nullary calls unconditionally cache and `markPersistent`** (`Interpreter.lean`): Any `args.isEmpty` call hits `globals` before checking declaration existence/purity, conflicting with effectful/IO nullary declarations. Align an explicit closed-constant vs. general-call rule with FRO.
7. **Unconstrained `ExternalResponse` & alist `Heap`** (`Runtime/Model.lean`, `Runtime/External.lean`):
   - `ExternalResponse` allows arbitrary total replacement of `heap`/`nextLocation`/`world`, lacks a failure channel in `ExternalSpec`, and leaks raw `Location`s into `ExternalEvent`.
   - `Heap := List (Location × HeapCell)` permits duplicate keys, creating heavy proof boilerplate and manual `heap.length + 1` fuel threading.

## 4. Blueprint Salvage & Reset Plan (1,887 Nodes → ~85–95 Nodes)

The pre-Phase-0 Blueprint had 1,240 Lean files (235k LOC, 1,887 nodes, 98% `autoDeps := false`). Salvage audit findings:

- **Promote out of `blueprint/FirBlueprint/Targets/` into real libraries:**
  - `SourceFuel`, `SourceSafety`, `SourceMeter`, `ExternalReplay` (4 files, 484 LOC, 0 Blueprint deps) → `Fir/LeanIR/`.
  - `WasmBinaryDecoder`, `WasmDecoderEquations`, `BinaryRoundTrip`, `ClosedBinary`, `Common` (5 files, 3,388 LOC, 0 Blueprint deps) → `integration/talos/FirTalos/`.
  - `ScalarRouting/*` + `FirstRequest`/`FirstReturn`/`Relay` (31 files, 6,994 LOC) → detach from `UnifiedFragmentModuleAcceptance` / legacy `NatFragment*` (cutting transitive deps from 65k LOC to ~8k LOC) and promote to `FirTalos/`.
- **Refactor to standalone & keep in Blueprint:**
  - `Contracts/SuccessfulExport.lean`, `Targets/Admission.lean` (2 draft holes for VBP eval).
  - `UnboxRefutation` + `UnboxRoot` + `NatFragmentVacuity` (detach from `Unified`/`NatFragment` bloat so they compile standalone in ~500 LOC total).
- **Keep & trim 8 Blueprint chapters (~85–95 nodes total, migrating to `autoDeps := true`):**
  - `Introduction` (trimmed), `SourceMachine`, `SourceExecution`, `Refinement`, `ScalarRouting`, `ProofScope` (trimmed), `Experiment` (`BP-FIR-01..11`), `Frontier` (trimmed).
- **Archive (~1,100+ files, ~175k LOC, 15 mega-chapters):** All `Pap*`, `Pair*`, `Nat*`, `Object*`, `Resident*`, `Captured*`, superseded micro-fragments, and catalog chapters (fully preserved in `archive/pre-phase0-main`).

## 5. Worker Briefs (Phase 1)

### Brief A — Astra & Claude (Reviewers, LCNF Semantics & VBP Blueprint Lead)
- **Review Phase 0**: Review `phase0/cleanup-and-salvage` (worktree consolidation, `named21-runtime` + `validation-neon` salvage, `Fir/LeanIR/Passes/` archival and zero-axiom trust audit).
- **LCNF Semantics Spec (Primary Deliverable)**: Audit the 7 semantic defects in Section 3 against pinned Lean `v4.37.0-rc2` (`Lean/Compiler/LCNF` and `src/runtime/object.cpp`). Produce a crisp 2–3 page **Final Impure LCNF Semantics Specification** suitable for review with FRO colleagues, explicitly settling word-size/tagging, `unbox`, `reuse` capacity, `ssize` scalar bytes, `jp` scoping, nullary caching, and `ExternalSpec` framing/faults.
- **Blueprint & VBP Design**: Review the ~85–95 node Blueprint cut and define the `autoDeps := true` acceptance checklist for VBP evaluation.

### Brief B — Codex (Proof Library Salvage & Tier 1 Architecture)
- **Salvage Step 1 (Zero-refactor promotions)**: Move `Source{Fuel,Safety,Meter}` + `ExternalReplay` to `Fir/LeanIR/`, and `WasmBinaryDecoder`, `WasmDecoderEquations`, `BinaryRoundTrip`, `ClosedBinary` to `integration/talos/FirTalos/`.
- **Salvage Step 2 (Decouple & promote)**: Detach `ScalarRouting/*` + `FirstRequest`/`FirstReturn`/`Relay` + `Tests/{ScalarRouting,Relay,FirstRequest}.lean` from `UnifiedFragmentModuleAcceptance`/legacy `Nat*` imports and promote to `FirTalos/`. Make `UnboxRefutation`, `UnboxRoot`, and `NatFragmentVacuity` standalone (~500 LOC total).
- **Blueprint Prune**: Once Step 1–2 land, remove the ~1,100 archived sprawl files and 15 mega-chapters from `blueprint/` and verify `make blueprint` + `make blueprint-targets` build fast and green.
- **Tier 1 Design**: After Claude/Astra + maintainer approve the revised LCNF semantics, design the single Tier 1 `TypedImpureProgram` + invocation-budgeted simulation (unifying `UnifiedFragment` + `ScalarRouting` + `reuse`).

### Brief C — Agy (Benchmarks, Examples & Differential Validation)
- **Own Validation & Reproducers**: Build on the salvaged `validation-neon` tooling fixes (pinned Binaryen resolver, worktree-local `TMPDIR`, V8 profiler fix) and own `validation/`, `integration/`, and `bugs/repro/`.
- **Fix Confirmed Ownership Mismatches**: Run and fix the two salvaged `named21-runtime` reproducers (`bugs/repro/Ownership.lean`, `bugs/repro/CapturedPair.lean`) — `FIR-BUG-wasm-none-concrete-closure-take` and `FIR-BUG-wasm-none-usize-host-ownership`.
- **Promote Standalone Regressions**: Detach and promote `blueprint/Tests/{Capacity,ErasureProbe,LiveMatcherProbe,NamedInput}.lean` into the main FIR/Talos test suite.
- **Assess `archive/wasm-panic`**: Inspect `archive/wasm-panic` (`860247964`, 15 commits on `panicCore` & bounds-checked `Array.get!`/`Array.set!`) and recommend whether to rebase/land it on `main`.
