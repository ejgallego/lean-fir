# FIR v2 Direction: Scope, Semantics, Proof Architecture, and Blueprint Reset

Status: **Phase 0 complete & verified; Phase 1 specs ready for review** by Astra, Claude, and maintainer.
Pre-cleanup snapshots archived at Git tags `archive/pre-phase0-main` (`dcd05d809`), `archive/*`, and `archive/ext-*`.

## Companion Phase 1 Specifications

- **[Final Impure LCNF Semantics Specification](lcnf-semantics-spec.md)** — FRO-ready operational semantics & structural typing spec addressing all **14 semantic defects** found against Lean `v4.37.0-rc2`'s `EmitC.lean` and 41 audited bug cards, plus 5 explicit FRO sign-off questions.
- **[ADR: Wasm32 vs Wasm64 (`memory64`) vs `wasm32-lean64`](wasm-model-32-vs-64-adr.md)** — **accepted direction**: complete the **Pure Wasm32 (`bits32`)** proof (declining `memory64` after full Talos/Concrete/Emit cost analysis), while designing the `Fir/LeanIR/` semantics, `TypedImpureProgram`, and top-level compiler theorem infrastructure **parametrically in `WordSize` (`bits32` | `bits64`)** so it can be reused later for **`arm64`** and **`x86_64`** 64-bit targets.
- **[FIR v2 Theorem Architecture, Salvage Manifest & Blueprint Reset Plan](fir-v2-tier1-theorem-and-blueprint-plan.md)** — single unified theorem architecture (Tiers 1 → 2 → 3), complete P0/P1/P2 salvage manifest with machine-verified import cut-edges & Blueprint link audit, ~35 `partial def` kernel-opacity blockers, and the ~90-node `autoDeps := true` Blueprint chapter map.
- **[FRO ↔ FIR Handshake: Six Recommendations for Sync with Henrik](fro-handshake-questions.md)** — consensus sync memo (Neon + Astra + Fable, verified against Lean `v4.37.0-rc2` and 23,396 final decls) covering shared LCNF semantics ownership, panics/`dbgTrace` trace split, exclusivity-policy parameterization, `WordSize`/`System.Platform.numBits`, dropping raw `reset`/`reuse`, and exact `EmitC.lean` boundary invariants.
- **[Verified Compiler Literature & Design Rationale](compiler-verification-literature.md)** — structured synthesis of CompCert, CompCertO, CakeML, CertiCoq-Wasm, WasmCert/Talos, Counting Immutable Beans / Perceus, Vellvm / ITrees, and Sail / LNSym, grounding every FIR v2 architectural choice (designed for direct inclusion in the Phase 1C Verso Blueprint).
- **[Triage Report: `archive/wasm-panic`](wasm-panic-triage.md)** — recommends rebasing and landing `archive/wasm-panic` (`860247964`, 15 commits, 0 conflicts, 0 axioms) right after `phase0/cleanup-and-salvage` merges.

## 1. Strategic Scope

- **Upstream (`Lean → Final Impure LCNF`)**: Owned by FRO colleagues. FIR's old shadow-pass proofs (`Fir/LeanIR/Passes/`, ~115k LOC, including the repo's only custom axiom `lean433UpstreamBridge`) are archived in `archive/pre-phase0-main` and removed on `phase0/cleanup-and-salvage`. FIR now enforces **zero textual axioms** under `Fir/`.
- **FIR Verification Target (`Final Impure LCNF → Talos Wasm → Emitted/Linked Wasm`)**: One clean, non-vacuous compiler correctness theorem over a sound static typing/ownership judgment (`TypedImpureProgram`), paired with a lean (~90-node) Verso Blueprint using `autoDeps := true` systematically to evaluate VBP cleanly.
- **Single-Worktree Hygiene**: All 71 secondary worktrees (63 local + 8 external) have been tagged (`archive/*`, `archive/ext-*`) and removed; `/home/egallego/lean/fir` is the sole worktree.

## 2. Worker Briefs (Phase 1)

### Brief A — Astra & Claude (Reviewers, LCNF Semantics & VBP Blueprint Lead)
1. **Review Phase 0**: Review `phase0/cleanup-and-salvage` (`4e368ff48` + Phase 1 spec docs) for fast-forward landing to `main`.
2. **Review & Finalize LCNF Semantics Spec**: Review [lcnf-semantics-spec.md](lcnf-semantics-spec.md) against Lean `v4.37.0-rc2` (`Basic.lean`, `EmitC.lean`, `src/runtime/object.cpp`) and resolve Open Questions Q1–Q5 for handshake with FRO colleagues:
   - Q1: constructor tag bound (`< 244` vs `< 2^32` / `maxTaggedPayload`)
   - Q2: `reuse` setting `usize`/`scalarBytes` to `none` vs preserving old bytes
   - Q3: explicit nullary declaration class tag (`simpleGround` | `closedLazy` | `moduleInit` | `regular`)
   - Q4: canonical small `Int` representation across externals
   - Q5: `arch = .bits32` primary vs `bits64` compatibility
3. **Review Blueprint & VBP Cut**: Review the ~90-node chapter map and `autoDeps := true` evaluation policy in [fir-v2-tier1-theorem-and-blueprint-plan.md](fir-v2-tier1-theorem-and-blueprint-plan.md#4-lean-verso-blueprint-design-8595-nodes-autodeps--true).

### Brief B — Codex (Proof Library Salvage → Blueprint Prune → Tier 1 Theorem)
Follow the exact manifest in [fir-v2-tier1-theorem-and-blueprint-plan.md](fir-v2-tier1-theorem-and-blueprint-plan.md):
1. **Step 1 (Zero-refactor promotions)**:
   - `Source{Fuel,Safety,Meter}` + `ExternalReplay` (484L) → `Fir/LeanIR/`.
   - `SymbolicValidatorEquations` + `noDuplicate`/`foldLocalIndex`/`foldRuntimeIndex`/`importKeysNodup`/`importNamesNodup` (from `NatFragmentAcceptance.lean` L37–370) → `Fir/Wasm/ValidateLaws.lean`.
   - `WasmBinaryDecoder`, `WasmDecoderEquations`, `BinaryRoundTrip`, `ClosedBinary`, `Common` (3,388L) → `integration/talos/FirTalos/Binary/`.
   - `ResidentArithZeroImportHost`, `ResidentLinkerRefinementExecution`, `ResidentBignumNatAddWasmBytesTransport`, `ResidentLinkFacts` (808L) → `integration/talos/FirTalos/Resident/`.
2. **Step 2 (Decoupled promotions & P0 counterexample suite)**:
   - Detach `ScalarRouting/*` + `FirstRequest`/`FirstReturn`/`Relay` + `Tests/{ScalarRouting,Relay,FirstRequest}.lean` from `UnifiedFragmentModuleAcceptance`/legacy `Nat*` and promote to `FirTalos/ScalarRouting/`.
   - Promote general `Pipeline*`/`Named*`/`Input*` helpers to `FirTalos/Entry/`, general Tier 2 `Closure*` (28f) + `Dispatch*` (13f) + `Call*` (21f) + `UnifiedUnderapplication*` (5f) + `Rc*` (12f) to `FirTalos/Closures/`, and factor the 4 borrowed lemmas out of `UnifiedFragment*`.
   - Consolidate all **9 P0 counterexamples** into `FirTalos/Counterexamples/` (making `UnboxRefutation` and `NatFragmentVacuity` standalone in ~500L total).
3. **Step 3 (Blueprint prune & kernel-opacity cleanup)**:
   - Prune the ~900+ archived sprawl files and 15 mega-chapters from `blueprint/`, distilling the 9–10 lean chapters (~90 nodes, `autoDeps := true`), and verify `make check`, `make talos-check`, `make blueprint`, and `make blueprint-targets`.
   - Convert the 3 `partial def`s in `Fir/Wasm/Lower.lean` (`fvarUsesOnlyInFalseGuard`, `fvarUsesOnlyInFalseGuardAlt`, `collectRuntimeOpsInstruction`) to structural recursion.
4. **Step 4 (Tier 1 Theorem)**: Once the revised LCNF semantics in `lcnf-semantics-spec.md` are approved and implemented in `Fir/LeanIR/`, build the single Tier 1 `TypedImpureProgram` + `compile_acceptance` + `compile_observation_agreement` unifying `UnifiedFragment` + `ScalarRouting` + `reset`/`reuse`.

### Brief C — Agy (Benchmarks, Examples & Differential Validation)
1. **Ownership Mismatches Closed (`phase0/cleanup-and-salvage`):**
   - `FIR-BUG-wasm-none-usize-host-ownership`: fixed in `integration/talos/artifact/concrete-host.mjs` and `scripts/wasm_semantic_host.mjs`, verified end-to-end with `bugs/repro/Ownership.lean` + `bugs/repro/ownership.mjs` and unit regressions (`test-concrete-initial-runtime.mjs`, `test-semantic-host.mjs`).
   - `FIR-BUG-wasm-none-concrete-closure-take`: fixed in `integration/talos/artifact/concrete-host.mjs` (`pendingClosureApplications`), verified end-to-end with `bugs/repro/Ownership.lean` + `bugs/repro/ownership.mjs`, `bugs/repro/CapturedPair.lean` + `bugs/repro/captured-pair.mjs`, and `test-concrete-closure-dispatch.mjs`.
2. **Rebase & Land `archive/wasm-panic`** (`860247964`): follow [wasm-panic-triage.md](wasm-panic-triage.md) (drop 3 stale `coordination/lanes/wasm-gen.md` commits, wire `wasm-opt` to `scripts/fir-binaryen-dir.sh`, run `make check`, `make talos-check`, and `integration/talos/artifact/check.sh`).
3. **Promote Standalone Regressions**: Detach and promote `blueprint/Tests/{Capacity,ErasureProbe,LiveMatcherProbe,NamedInput}.lean` into the main FIR/Talos test suite.
4. **Differential Oracle Coverage**: Keep native Lean ↔ revised FIR LCNF interpreter ↔ Talos ↔ emitted Wasm differential tests green as Phase 1 LCNF semantic fixes land (and prepare the `bits32` vs `bits64` validation corpus split per [wasm-model-32-vs-64-adr.md](wasm-model-32-vs-64-adr.md)).
