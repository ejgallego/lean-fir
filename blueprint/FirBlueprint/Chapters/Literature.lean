import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Metadata

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "Verified compiler literature and architectural rationale" =>
%%%
tag := "literature"
%%%

Compiler verification has a deep, battle-tested body of engineering lessons.
Every major architectural decision in FIR v2—our 5+1 behavioral outcomes,
heterogeneous transitive refinement, deterministic oracle lifting, local
boxed-ABI closure invariants, ghost open-slot reference counting, sticky RC
freezing, and multi-target separation—maps directly to prior verified compilers
and Lean runtime research.

# Comparative map: prior verified compilers to FIR v2

:::table +header
*
  * System / lineage
  * Primary citations
  * Adopted or adapted in FIR v2
*
  * *CompCert*
  * Leroy (CACM / JAR 2009); `Behaviors.v`, `Smallstep.v`, `Events.v`, `Linking.v`
  * Five-outcome behaviors (`terminates`, `definedFail`, `silentDiverges`, `reacts` stream, `goesWrong` with visible prefix), target totality, heterogeneous transitive `Refines`, and memory-injection style framing/equivariance for externals. Binary round-trip closes CompCert's assembler TCB gap.
*
  * *CompCertO*
  * Koenig & Shao (PLDI 2021)
  * Defines our scope boundary: Tiers 1–3 restrict externals to *non-reentrant leaf externals* (`Thunk.get`, `IO.asTask`, and C-to-Lean callbacks remain out of scope), while Tier 3 resident linking for re-entrant helpers (`lean_apply_n`, recursive `lean_dec`) requires a Kripke/shared-heap invariant rather than pure store-equality transport.
*
  * *CakeML*
  * Kumar et al. (POPL 2014); Tan, Myreen, Kumar, Fox, Owens, Norrish (JFP 2019)
  * *Deterministic FFI oracle* quantified outside the theorem (`artifactRefines_of_forward_oracle`), *uniform boxed-ABI closure invariants* (`closLang`-style, avoiding fragile whole-program `ClosureOrigin` flow sets), *verified byte-level binary encoding* (`FirTalos/Binary/RoundTrip.lean`), and *target-parametric native mid-end* reserved for future `arm64`/`x86_64` sharing. Strengthened over CakeML's `Resource_limit_hit` by pairing evidenced exhaustion with `NoExhaustionWithinHeadroom`.
*
  * *CertiCoq & CertiCoq-Wasm*
  * Anand et al. (CoqPL 2017); Meier, Jensen, Pichon-Pharabod, Spitters (CPP 2025)
  * Closest peer for functional-language-to-Wasm verification (Gallina ANF to WasmCert-Coq). Unlike CertiCoq's tracing-GC uniform heap, Lean's Final Impure LCNF exposes observable reference counts (`isShared`), destructive in-place `reset`/`reuse`/`del`, unboxed scalar byte layouts (`sproj`/`sset`), and borrowed parameters.
*
  * *WasmCert / Talos*
  * Watt (CPP 2018); WasmCert-Coq; Talos (`Interpreter.Wasm`)
  * FIR targets Talos in Lean 4 (`Wasm.wp` and `TerminatesWith`). Auditing Talos confirmed `memory64` is still capped at 4 GiB with `UInt32` internals, guiding FIR to verify *Pure Wasm32 (`bits32`)* cleanly while keeping source semantics and top-level theorems parametric for future 64-bit native ISAs.
*
  * *Counting Immutable Beans & Perceus*
  * Ullrich & de Moura (IFL 2019); Reinking, Xie, de Moura, Leijen (PLDI 2021)
  * Governs Lean's borrowed references, precise RC insertion, and in-place `reset`/`reuse`. Auditing Lean `v4.37.1` (originally audited on `v4.37.0-rc2`: `ExpandResetReuse.lean`, `EmitC.lean`, `lean.h`) showed three requirements beyond textbook Perceus: (1) existential *ghost open-slot sets* in `HeapWF` (handling both `mkFastPath` early drops and omitted self-`oset`), (2) preserving initialized `usize`/`scalar` bytes on successful `reuse`, and (3) *sticky RC freezing* at `INT_MAX = 2^31 - 1` rather than trapping.
*
  * *Vellvm & Interaction Trees*
  * Xia et al. (POPL 2020); Zakowski et al. (ICFP 2021)
  * Motivates clean separation between visible external interaction events and silent internal steps, with immutable before/after event snapshots, while keeping FIR's small-step `ExecSteps` + `Behavior` + `SourceMeter` kernel-reducible in Lean 4 without coinductive boilerplate.
*
  * *Sail & AWS LNSym*
  * Armstrong et al. (POPL 2019); `sail_lean_backend`; AWS `LNSym`
  * Because 32-bit Wasm linear memory is insufficient for full Lean, FIR's target-independent layer (`Fir/LeanIR/Arch.lean`, `Fir/Compiler/Target.lean`) is designed to instantiate `TargetBackend .bits64` against Lean 4 native ISA models (AArch64 / `x86_64`) without rewriting source semantics or top-level theorems.
:::

# Six classic verified-compiler traps prevented by FIR v2

1. *Stuck-target and vacuous-start traps (CompCert `Behaviors.v`):* Quantifying only over existing target behaviors or a single existentially chosen start admits broken targets (`TargetBehaves = False`) or hidden bad starts. {bpref "artifact-refines"}[] enforces explicit `startExists`, `targetTotal`, and universal `allRelatedRefine`, guarded by {bpref "probe-no-stuck-target"}[] and {bpref "probe-no-hidden-bad-start"}[].
2. *One-way divergence inclusion and lost events (CompCert `Behaviors.v`):* Representing divergence as a predicate over finite trace prefixes with one-way inclusion allows a silent loop to refine a reactive server and breaks transitivity. Splitting {bpref "compiler-behavior"}[] into exact `silentDiverges` and pointwise `reacts` streams restores progress and full 6×6×6 heterogeneous transitivity ({bpref "behavior-refines-trans"}[]).
3. *Unconstrained resource exhaustion (CakeML JFP 2019):* Allowing arbitrary `resourceExhausted` lets a trivial compiler claim OOM on every input. FIR v2 separates `Behavior.exhausted` with run-indexed `ValidCut targetInit`, pairs it with {bpref "no-exhaustion-within-headroom"}[], and guards it with {bpref "probe-no-unwitnessed-oom"}[].
4. *Late source UB excusing early miscompilation (CompCert `Goes_wrong t`):* Dropping the visible prefix on `goesWrong` allows wrong early side effects before a late fault. Retaining `goesWrong trace` without an `isSafe` shortcut in {bpref "artifact-refines"}[] enforces exact prefix agreement ({bpref "probe-no-dropped-before-wrong"}[]).
5. *Relational hosts vs. backward-from-forward lifting (CompCert vs. CakeML):* Literal target behavior uniqueness fails under relational external specs. FIR v2 follows CakeML's deterministic oracle pattern ({bpref "forward-oracle-to-backward"}[]) and separates public I/O from private runtime primitives.
6. *Whole-program closure-flow fragility vs. boxed-ABI invariants (CakeML `closLang`):* Whole-program `ClosureOrigin` sets do not scale to higher-order containers. Because Lean's `Boxing` pass boxes all `.pap` targets, Tier 2 enforces closure soundness via a local boxed-ABI `HeapWF` invariant, keeping dispatch tables purely inside Wasm32 lowering.

# Bibliography

* Xavier Leroy, *Formal Verification of a Realistic Compiler*, CACM 52(7), 2009; *A Formally Verified Compiler Back-end*, JAR 43(4), 2009.
* Jérémie Koenig and Zhong Shao, *CompCertO: Compiling Certified Open C Components*, PLDI 2021.
* Ramana Kumar, Magnus O. Myreen, Michael Norrish, and Scott Owens, *CakeML: A Verified Implementation of ML*, POPL 2014; Yong Kiam Tan et al., *The Verified CakeML Compiler Backend*, JFP 29, 2019.
* Conrad Watt, *Mechanising and Verifying the WebAssembly Specification*, CPP 2018.
* Wolfgang Meier, Martin Jensen, Jean Pichon-Pharabod, and Bas Spitters, *CertiCoq-Wasm: A Verified WebAssembly Backend for CertiCoq*, CPP 2025.
* Sebastian Ullrich and Leonardo de Moura, *Counting Immutable Beans: Reference Counting Optimized for Purely Functional Programming*, IFL 2019.
* Alex Reinking, Ningning Xie, Leonardo de Moura, and Daan Leijen, *Perceus: Garbage Free Reference Counting with Reuse*, PLDI 2021.
* Li-yao Xia et al., *Interaction Trees*, POPL 2020; Yannick Zakowski et al., *Modular, Compositional, and Executable Formal Semantics for LLVM IR*, ICFP 2021.
* Alasdair Armstrong et al., *ISA Semantics for ARMv8-A, RISC-V, and CHERI-MIPS*, POPL 2019 (Sail); AWS `LNSym` Armv8-A symbolic simulator in Lean 4.

For additional program-logic and verified space-bounds citations (`WasmLogic`,
`Iris-Wasm`, `Rupicola`/`Bedrock2`, and CakeML *Space for Dessert*), see
`docs/compiler-verification-literature.md`.
