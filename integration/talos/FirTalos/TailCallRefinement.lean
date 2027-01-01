module

public import FirTalos.TailCallRefinementSim
public import FirTalos.HostedExecution
public import FirTalos.HostedReturnInterface
import all Fir.Wasm.Emit.TailCall
import all Fir.Wasm.Validate

/-!
# Pure Wasm-to-Wasm Refinement for `Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls`

This module proves pure Wasm-to-Wasm behavioral equivalence and refinement for
direct self-tail-call elimination (`Fir.Wasm.Emit.TailCall.eliminateDirectSelfCalls`),
with zero reference to Lean source semantics:

1. **Static adaptation alignment** (re-exported from `TailCallRefinementStatic`):
   `adapt_eliminateDirectSelfCalls`, `resolveHosts_eliminateDirectSelfCalls`.
2. **Core simulation relation & lock-step diagram** (re-exported from `TailCallRefinementSim`):
   `SimState`, `enter_function_sim`, `SimState.step`.
3. **Top-level Wasm-to-Wasm behavioral theorems**:
   - `tailCall_traceRuns_match` (arbitrary `classifyTrap`, matching finite, trap,
     silent-divergent, and reactive runs with exact store/trace/world agreement)
   - `tailCall_traceRuns_iff` (exact `TraceRuns post ↔ TraceRuns pre` whenever
     `classifyTrap` is step-index-independent)
4. **`HostedSteps.rawAt` corollaries**:
   - `resolvedHosts_aritySound` (every concrete resolved host satisfies `HostAritySound`)
   - `hostedRestartAtomic` (all local initializations for all ABI kinds)
   - `rawAt_tailCall_behaviorMatch` (exact equality on all non-trap outcomes and
     identical `trapStore` on traps)
   - `rawAt_tailCall_iff_of_noExhaust` (exact `rawAt post ↔ rawAt pre` for non-exhausting
     behaviors under step-independent fallback traps)
5. **Non-vacuity witness**:
   - `tailCall_nonVacuity_exampleModule` (instantiated on `Fir.Wasm.Emit.TailCall.exampleModule`
     where `res.rewrittenCalls = 1 ≥ 1`).
-/

@[expose] public section

open private functionBodyFallsThrough_of_checked from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (argument resultLocal scratchLocal)
open Fir.Wasm.Emit.TailCall (exampleName exampleFunction)
open Fir.Wasm.Emit.TailCall (exampleModule)
open Fir.Wasm.Emit.TailCall (zeroValue isFunctionLocal)
open Fir.Wasm.Emit.TailCall (parameterAssignments localInitializations localsNeedingInitialization
  functionLocalNames containsFVar insertFVar analyzeInstructions analyzeInstruction)
open Fir.Wasm.Emit.TailCall (sameFVar)
open Fir.Wasm.Emit.TailCall (rewriteInstructions rewriteInstruction containsDirectSelfTailCall
  instructionContainsDirectSelfTailCall freshLoopLabel functionBodyFallsThrough)

private theorem tcZeroValue_uint32 : tcZeroValue .uint32 = [.i32Const .uint32 0] := rfl

private abbrev tcSameFVar := sameFVar
private theorem tcSameFVar_def (a b : Lean.FVarId) : tcSameFVar a b = (a.name == b.name) := rfl

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (validateModuleShapeWithIndex validateLazyCacheInitializers checkBinaryPhysical
  firstDuplicateIndexed? hashSetOfArray)

namespace FirTalos.TailCallRefinement

open Lean
open Fir.Wasm
open Fir.Wasm.Emit.TailCall
open Fir.Wasm.Concrete
open Fir.Compiler
open Fir.Compiler.Contract
open FirTalos.Concrete
open FirTalos.Correctness
open FirTalos.GenericTargetMachine
open FirTalos.HostedTrace
open FirTalos.HostedSteps

/-! ### Section 1: Simulation-to-`TraceRuns` Equivalence Driver -/

/-- Behavioral matching between a post-pass run and a pre-pass run: either the
behaviors are literally equal, or both trapped at the exact same `trapStore`
(possibly at different step indices due to loop-entry / tail-restart steps). -/
def BehaviorMatch {σ E R : Type}
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (bPost bPre : Behavior E R ExhaustionWitness) : Prop :=
  bPost = bPre ∨
  ∃ nPost nPre trapStore,
    bPost = classifyTrap nPost trapStore ∧
    bPre = classifyTrap nPre trapStore

theorem BehaviorMatch.refl {σ E R : Type}
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (b : Behavior E R ExhaustionWitness) :
    BehaviorMatch classifyTrap b b :=
  Or.inl rfl

theorem BehaviorMatch.symm {σ E R : Type}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {bPost bPre : Behavior E R ExhaustionWitness}
    (h : BehaviorMatch classifyTrap bPost bPre) :
    BehaviorMatch classifyTrap bPre bPost := by
  rcases h with rfl | ⟨n1, n2, s, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n2, n1, s, h2, h1⟩

theorem BehaviorMatch.eq_of_stepIndependent {σ E R : Type}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    (hIndep : ∀ n₁ n₂ s, classifyTrap n₁ s = classifyTrap n₂ s)
    {bPost bPre : Behavior E R ExhaustionWitness}
    (h : BehaviorMatch classifyTrap bPost bPre) :
    bPost = bPre := by
  rcases h with rfl | ⟨n1, n2, s, h1, h2⟩
  · rfl
  · rw [h1, h2, hIndep n1 n2 s]

/-- Shifted execution along `SilentSteps`: starting from `atTime step st t₀ = .inr s₁`,
all intermediate states in `[t₀, t₀ + k]` are live and share `s₁.store`. -/
private theorem SilentSteps.atTime_add {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st s₁ s₂ : StructuredWasmState σ} {t₀ k : Nat}
    (hAt : atTime step st t₀ = .inr s₁)
    (hSil : SilentSteps step k s₁ s₂) :
    atTime step st (t₀ + k) = .inr s₂ ∧
    ∀ d, d ≤ k → ∃ s, atTime step st (t₀ + d) = .inr s ∧ s.store = s₁.store := by
  induction hSil generalizing t₀ with
  | zero s =>
    refine ⟨by simpa using hAt, fun d hd => ?_⟩
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    exact ⟨s, by simpa using hAt, rfl⟩
  | @succ k s a b hStep hStore hRest ih =>
    have hNext : atTime step st (t₀ + 1) = .inr a := by
      rw [atTime_succ, hAt]; exact hStep t₀
    obtain ⟨hEnd, hMid⟩ := ih hNext
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hEnd, fun d hd => ?_⟩
    cases d with
    | zero => exact ⟨s, by simpa using hAt, rfl⟩
    | succ d' =>
      obtain ⟨u, hAtU, hStoreU⟩ := hMid d' (by omega)
      refine ⟨u, ?_, hStoreU.trans hStore⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 d'] using hAtU

/-- Shifted execution along `SimAdvance`: advances by `k ≥ 1` steps, with every
intermediate state's `store` equal to either `s₁.store` or `s₂.store`. -/
private theorem SimAdvance.atTime_add {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st s₁ s₂ : StructuredWasmState σ} {t₀ : Nat}
    (hAt : atTime step st t₀ = .inr s₁)
    (hAdv : SimAdvance step s₁ s₂) :
    ∃ k, 1 ≤ k ∧
      atTime step st (t₀ + k) = .inr s₂ ∧
      ∀ d, d ≤ k → ∃ s, atTime step st (t₀ + d) = .inr s ∧
        (s.store = s₁.store ∨ s.store = s₂.store) := by
  obtain ⟨k, hkPos, hExec⟩ := hAdv
  obtain ⟨hEnd, hMid⟩ := hExec st t₀ hAt
  refine ⟨k, hkPos, hEnd, fun d hd => ?_⟩
  by_cases hLt : d < k
  · exact hMid d hLt
  · have hEq : d = k := by omega
    subst hEq
    exact ⟨s₂, hEnd, Or.inr rfl⟩

/-- Strict monotonicity yields a bracket `t j ≤ n ≤ t (j + 1)` for any `n ≥ t k`. -/
private theorem exists_bracket_ge {t : Nat → Nat}
    (hInc : ∀ i, t i < t (i + 1)) :
    ∀ k n, t k ≤ n → ∃ j, k ≤ j ∧ t j ≤ n ∧ n ≤ t (j + 1) := by
  intro k n hLe
  induction hDiff : n - t k generalizing n with
  | zero =>
    have hEq : n = t k := by omega
    subst hEq
    exact ⟨k, Nat.le_refl k, Nat.le_refl _, Nat.le_of_lt (hInc k)⟩
  | succ d ih =>
    have hPrevLe : t k ≤ n - 1 := by omega
    obtain ⟨j, hkj, htj, htj1⟩ := ih (n - 1) hPrevLe (by omega)
    by_cases hAtTop : n ≤ t (j + 1)
    · exact ⟨j, hkj, by omega, hAtTop⟩
    · have hEqTop : n - 1 = t (j + 1) := by omega
      exact ⟨j + 1, by omega, by omega, by have := hInc (j + 1); omega⟩

private theorem strictMono_ge_add {t : Nat → Nat}
    (hInc : ∀ i, t i < t (i + 1)) : ∀ i, t 0 + i ≤ t i := by
  intro i
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => have := hInc i; omega

/-- Synchronized finite-or-infinite trace simulation from an initial `SimState`
reached after `kPost` silent setup steps on `post`. -/
theorem simState_traceRuns_match {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {traceObs : Wasm.Store σ → Array E}
    {worldObs : Wasm.Store σ → Nat}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    (hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl)
    (hHostArity : HostAritySound pre.wasmModule env)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    {startPre startPost midPost : StructuredWasmState σ} {kPost : Nat}
    (hEnterPost : SilentSteps
      (targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env)
      kPost startPost midPost)
    (hInitSim : SimState m res startPre midPost) :
    let stepPre := targetStepWithTerminal isAtomic traceObs terminal classifyTrap pre.wasmModule env
    let stepPost := targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env
    (∀ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      ∃ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      ∃ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPost bPre,
      TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      BehaviorMatch classifyTrap bPost bPre) := by
  intro stepPre stepPost
  let Terminated : Prop :=
    ∃ nPre nPost bPre bPost,
      atTime stepPre startPre nPre = .inl bPre ∧
      atTime stepPost startPost nPost = .inl bPost ∧
      BehaviorMatch classifyTrap bPost bPre
  by_cases hTerm : Terminated
  · -- Finite termination or trap on both sides
    obtain ⟨nPre, nPost, bPre, bPost, hAtPre, hAtPost, hMatch⟩ := hTerm
    refine ⟨?_, ?_, ?_⟩
    · intro b hRunPost
      have hEq : b = bPost := finite_trace_unique hAtPost hRunPost
      subst hEq
      exact ⟨bPre, TraceRuns.finite hAtPre, hMatch⟩
    · intro b hRunPre
      have hEq : b = bPre := finite_trace_unique hAtPre hRunPre
      subst hEq
      exact ⟨bPost, TraceRuns.finite hAtPost, hMatch⟩
    · intro b1 b2 hRunPost hRunPre
      have h1 : b1 = bPost := finite_trace_unique hAtPost hRunPost
      have h2 : b2 = bPre := finite_trace_unique hAtPre hRunPre
      subst h1 h2
      exact hMatch
  · -- Non-terminating case: every checkpoint advances on both sides!
    -- Build the infinite synchronized checkpoint sequence `(tPre i, tPost i, sPre i, sPost i)`.
    let Checkpoint (t1 t2 : Nat) (s1 s2 : StructuredWasmState σ) : Prop :=
      atTime stepPre startPre t1 = .inr s1 ∧
      atTime stepPost startPost t2 = .inr s2 ∧
      SimState m res s1 s2
    have hNextCheckpoint : ∀ t1 t2 s1 s2, Checkpoint t1 t2 s1 s2 →
        ∃ d1 d2 s1' s2', 1 ≤ d1 ∧ 1 ≤ d2 ∧
          Checkpoint (t1 + d1) (t2 + d2) s1' s2' ∧
          (∀ d, d ≤ d1 → ∃ u, atTime stepPre startPre (t1 + d) = .inr u ∧
            (u.store = s1.store ∨ u.store = s1'.store)) ∧
          (∀ d, d ≤ d2 → ∃ u, atTime stepPost startPost (t2 + d) = .inr u ∧
            (u.store = s2.store ∨ u.store = s2'.store)) := by
      intro t1 t2 s1 s2 ⟨hAt1, hAt2, hSim⟩
      rcases hSim.step align hPreImports hHostArity hRestartAtomic with
        ⟨b, hSPre, hSPost⟩ | ⟨trapStore, hSPre, hSPost⟩ | ⟨hAdvPre, hAdvPost, hSim'⟩
      · exfalso
        exact hTerm ⟨t1 + 1, t2 + 1, b, b,
          by rw [atTime_succ, hAt1]; exact hSPre t1,
          by rw [atTime_succ, hAt2]; exact hSPost t2,
          Or.inl rfl⟩
      · exfalso
        exact hTerm ⟨t1 + 1, t2 + 1, classifyTrap t1 trapStore, classifyTrap t2 trapStore,
          by rw [atTime_succ, hAt1]; exact hSPre t1,
          by rw [atTime_succ, hAt2]; exact hSPost t2,
          Or.inr ⟨t2, t1, trapStore, rfl, rfl⟩⟩
      · obtain ⟨d1, hd1, hAt1', hMid1⟩ := hAdvPre.atTime_add hAt1
        obtain ⟨d2, hd2, hAt2', hMid2⟩ := hAdvPost.atTime_add hAt2
        exact ⟨d1, d2, _, _, hd1, hd2, ⟨hAt1', hAt2', hSim'⟩, hMid1, hMid2⟩
    -- Initial checkpoint at `(0, kPost, startPre, midPost)`
    obtain ⟨hAtInitPost, hMidInitPost⟩ := hEnterPost.atTime_add (atTime_zero stepPost startPost)
    simp only [Nat.zero_add] at hAtInitPost hMidInitPost
    let initNode : { p : (Nat × Nat) × (StructuredWasmState σ × StructuredWasmState σ) //
        Checkpoint p.1.1 p.1.2 p.2.1 p.2.2 } :=
      ⟨((0, kPost), (startPre, midPost)), ⟨rfl, hAtInitPost, hInitSim⟩⟩
    let stepNode :
        { p : (Nat × Nat) × (StructuredWasmState σ × StructuredWasmState σ) //
          Checkpoint p.1.1 p.1.2 p.2.1 p.2.2 } →
        { p : (Nat × Nat) × (StructuredWasmState σ × StructuredWasmState σ) //
          Checkpoint p.1.1 p.1.2 p.2.1 p.2.2 } := fun node =>
      let hEx := hNextCheckpoint node.1.1.1 node.1.1.2 node.1.2.1 node.1.2.2 node.2
      let d1 := Classical.choose hEx
      let hEx2 := Classical.choose_spec hEx
      let d2 := Classical.choose hEx2
      let hEx3 := Classical.choose_spec hEx2
      let s1' := Classical.choose hEx3
      let hEx4 := Classical.choose_spec hEx3
      let s2' := Classical.choose hEx4
      let hSpec := Classical.choose_spec hEx4
      ⟨((node.1.1.1 + d1, node.1.1.2 + d2), (s1', s2')), hSpec.2.2.1⟩
    let seq : Nat → { p : (Nat × Nat) × (StructuredWasmState σ × StructuredWasmState σ) //
        Checkpoint p.1.1 p.1.2 p.2.1 p.2.2 } :=
      fun i => Nat.rec initNode (fun _ cur => stepNode cur) i
    let tPre : Nat → Nat := fun i => (seq i).1.1.1
    let tPost : Nat → Nat := fun i => (seq i).1.1.2
    let sPre : Nat → StructuredWasmState σ := fun i => (seq i).1.2.1
    let sPost : Nat → StructuredWasmState σ := fun i => (seq i).1.2.2
    have hNodeStep : ∀ cur : { p : (Nat × Nat) × (StructuredWasmState σ × StructuredWasmState σ) //
        Checkpoint p.1.1 p.1.2 p.2.1 p.2.2 },
        cur.1.1.1 < (stepNode cur).1.1.1 ∧ cur.1.1.2 < (stepNode cur).1.1.2 ∧
        (∀ t, cur.1.1.1 ≤ t → t ≤ (stepNode cur).1.1.1 →
          ∃ u, atTime stepPre startPre t = .inr u ∧
            (u.store = cur.1.2.1.store ∨ u.store = (stepNode cur).1.2.1.store)) ∧
        (∀ t, cur.1.1.2 ≤ t → t ≤ (stepNode cur).1.1.2 →
          ∃ u, atTime stepPost startPost t = .inr u ∧
            (u.store = cur.1.2.2.store ∨ u.store = (stepNode cur).1.2.2.store)) := by
      intro cur
      dsimp only [stepNode]
      generalize hEx : hNextCheckpoint cur.1.1.1 cur.1.1.2 cur.1.2.1 cur.1.2.2 cur.2 = ex
      have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
      obtain ⟨hd1, hd2, _, hMid1, hMid2⟩ := hSpec
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro t hlo hhi
        obtain ⟨u, hAtU, hStoreU⟩ := hMid1 (t - cur.1.1.1) (by omega)
        have hEq : cur.1.1.1 + (t - cur.1.1.1) = t := by omega
        rw [hEq] at hAtU
        exact ⟨u, hAtU, hStoreU⟩
      · intro t hlo hhi
        obtain ⟨u, hAtU, hStoreU⟩ := hMid2 (t - cur.1.1.2) (by omega)
        have hEq : cur.1.1.2 + (t - cur.1.1.2) = t := by omega
        rw [hEq] at hAtU
        exact ⟨u, hAtU, hStoreU⟩
    have hSeqStep : ∀ i,
        tPre i < tPre (i + 1) ∧ tPost i < tPost (i + 1) ∧
        (∀ t, tPre i ≤ t → t ≤ tPre (i + 1) →
          ∃ u, atTime stepPre startPre t = .inr u ∧
            (u.store = (sPre i).store ∨ u.store = (sPre (i + 1)).store)) ∧
        (∀ t, tPost i ≤ t → t ≤ tPost (i + 1) →
          ∃ u, atTime stepPost startPost t = .inr u ∧
            (u.store = (sPost i).store ∨ u.store = (sPost (i + 1)).store)) :=
      fun i => hNodeStep (seq i)
    have hIncPre : ∀ i, tPre i < tPre (i + 1) := fun i => (hSeqStep i).1
    have hIncPost : ∀ i, tPost i < tPost (i + 1) := fun i => (hSeqStep i).2.1
    -- Every `n : Nat` is live on BOTH `pre` and `post`!
    have hLivePre : ∀ n, ∃ u, atTime stepPre startPre n = .inr u := by
      intro n
      have hGe0 : tPre 0 ≤ n := by change 0 ≤ n; omega
      obtain ⟨j, _, hlo, hhi⟩ := exists_bracket_ge hIncPre 0 n hGe0
      obtain ⟨u, hAtU, _⟩ := (hSeqStep j).2.2.1 n hlo hhi
      exact ⟨u, hAtU⟩
    have hLivePost : ∀ n, ∃ u, atTime stepPost startPost n = .inr u := by
      intro n
      by_cases hSmall : n ≤ kPost
      · obtain ⟨u, hAtU, _⟩ := hMidInitPost n hSmall
        exact ⟨u, hAtU⟩
      · have hGe0 : tPost 0 ≤ n := by change kPost ≤ n; omega
        obtain ⟨j, _, hlo, hhi⟩ := exists_bracket_ge hIncPost 0 n hGe0
        obtain ⟨u, hAtU, _⟩ := (hSeqStep j).2.2.2 n hlo hhi
        exact ⟨u, hAtU⟩
    let statesPre : Nat → StructuredWasmState σ := fun n => Classical.choose (hLivePre n)
    let statesPost : Nat → StructuredWasmState σ := fun n => Classical.choose (hLivePost n)
    have hStatesPreAt : ∀ n, atTime stepPre startPre n = .inr (statesPre n) :=
      fun n => Classical.choose_spec (hLivePre n)
    have hStatesPostAt : ∀ n, atTime stepPost startPost n = .inr (statesPost n) :=
      fun n => Classical.choose_spec (hLivePost n)
    have hPathPre : Path stepPre startPre statesPre := by
      refine ⟨(Sum.inr.inj (hStatesPreAt 0)).symm, fun n => ?_⟩
      have h1 := hStatesPreAt n
      have h2 := hStatesPreAt (n + 1)
      rw [atTime_succ, h1] at h2
      exact h2
    have hPathPost : Path stepPost startPost statesPost := by
      refine ⟨(Sum.inr.inj (hStatesPostAt 0)).symm, fun n => ?_⟩
      have h1 := hStatesPostAt n
      have h2 := hStatesPostAt (n + 1)
      rw [atTime_succ, h1] at h2
      exact h2
    -- Store correspondence between `statesPre` and `statesPost`
    have hCkStoreEq : ∀ i, (statesPre (tPre i)).store = (statesPost (tPost i)).store := by
      intro i
      have h1 : statesPre (tPre i) = sPre i :=
        Sum.inr.inj ((hStatesPreAt (tPre i)).symm.trans (seq i).2.1)
      have h2 : statesPost (tPost i) = sPost i :=
        Sum.inr.inj ((hStatesPostAt (tPost i)).symm.trans (seq i).2.2.1)
      rw [h1, h2]
      exact (seq i).2.2.2.store_eq
    have hPreStoreAt : ∀ k n, tPre k ≤ n →
        ∃ j, k ≤ j ∧ (statesPre n).store = (statesPost (tPost j)).store := by
      intro k n hLe
      obtain ⟨j, hkj, hlo, hhi⟩ := exists_bracket_ge hIncPre k n hLe
      obtain ⟨u, hAtU, hStoreU⟩ := (hSeqStep j).2.2.1 n hlo hhi
      have huEq : statesPre n = u := Sum.inr.inj ((hStatesPreAt n).symm.trans hAtU)
      rw [huEq]
      rcases hStoreU with hL | hR
      · refine ⟨j, hkj, hL.trans ?_⟩
        have hs : sPre j = statesPre (tPre j) :=
          Sum.inr.inj ((seq j).2.1.symm.trans (hStatesPreAt (tPre j)))
        rw [hs]; exact hCkStoreEq j
      · refine ⟨j + 1, by omega, hR.trans ?_⟩
        have hs : sPre (j + 1) = statesPre (tPre (j + 1)) :=
          Sum.inr.inj ((seq (j + 1)).2.1.symm.trans (hStatesPreAt (tPre (j + 1))))
        rw [hs]; exact hCkStoreEq (j + 1)
    have hPostStoreAt : ∀ k n, tPost k ≤ n →
        ∃ j, k ≤ j ∧ (statesPost n).store = (statesPre (tPre j)).store := by
      intro k n hLe
      obtain ⟨j, hkj, hlo, hhi⟩ := exists_bracket_ge hIncPost k n hLe
      obtain ⟨u, hAtU, hStoreU⟩ := (hSeqStep j).2.2.2 n hlo hhi
      have huEq : statesPost n = u := Sum.inr.inj ((hStatesPostAt n).symm.trans hAtU)
      rw [huEq]
      rcases hStoreU with hL | hR
      · refine ⟨j, hkj, hL.trans ?_⟩
        have hs : sPost j = statesPost (tPost j) :=
          Sum.inr.inj ((seq j).2.2.1.symm.trans (hStatesPostAt (tPost j)))
        rw [hs]; exact (hCkStoreEq j).symm
      · refine ⟨j + 1, by omega, hR.trans ?_⟩
        have hs : sPost (j + 1) = statesPost (tPost (j + 1)) :=
          Sum.inr.inj ((seq (j + 1)).2.2.1.symm.trans (hStatesPostAt (tPost (j + 1))))
        rw [hs]; exact (hCkStoreEq (j + 1)).symm
    have hPostStoreAny : ∀ n, ∃ m, (statesPost n).store = (statesPre m).store := by
      intro n
      by_cases hSmall : n ≤ kPost
      · obtain ⟨u, hAtU, hStoreU⟩ := hMidInitPost n hSmall
        have huEq : statesPost n = u := Sum.inr.inj ((hStatesPostAt n).symm.trans hAtU)
        refine ⟨0, ?_⟩
        rw [huEq, hStoreU, hPathPre.start, ← hEnterPost.store_eq, ← hInitSim.store_eq]
      · obtain ⟨j, _, hEq⟩ := hPostStoreAt 0 n (by change kPost ≤ n; omega)
        exact ⟨tPre j, hEq⟩
    have hPreStoreAny : ∀ n, ∃ m, (statesPre n).store = (statesPost m).store := by
      intro n
      obtain ⟨j, _, hEq⟩ := hPreStoreAt 0 n (by change 0 ≤ n; omega)
      exact ⟨tPost j, hEq⟩
    -- Exact `PathSettles` and `PathEmits` equivalence!
    have hSettlesIff : ∀ tr w,
        PathSettles (fun s => traceObs s.store) (fun s => worldObs s.store) statesPost tr w ↔
        PathSettles (fun s => traceObs s.store) (fun s => worldObs s.store) statesPre tr w := by
      intro tr w
      constructor
      · rintro ⟨cutPost, hSet⟩
        refine ⟨tPre cutPost, fun n hn => ?_⟩
        obtain ⟨j, hjGe, hStoreEq⟩ := hPreStoreAt cutPost n hn
        have hGe : cutPost ≤ tPost j := by
          have := strictMono_ge_add hIncPost j; omega
        have hS := hSet (tPost j) hGe
        simpa [hStoreEq] using hS
      · rintro ⟨cutPre, hSet⟩
        refine ⟨tPost cutPre, fun n hn => ?_⟩
        obtain ⟨j, hjGe, hStoreEq⟩ := hPostStoreAt cutPre n hn
        have hGe : cutPre ≤ tPre j := by
          have := strictMono_ge_add hIncPre j; omega
        have hS := hSet (tPre j) hGe
        simpa [hStoreEq] using hS
    have hEmitsIff : ∀ events,
        PathEmits (fun s => traceObs s.store) statesPost events ↔
        PathEmits (fun s => traceObs s.store) statesPre events := by
      intro events
      constructor
      · rintro ⟨hCons, hGrow⟩
        refine ⟨fun n i hi => ?_, fun i => ?_⟩
        · obtain ⟨m, hStoreEq⟩ := hPreStoreAny n
          dsimp only at hi ⊢
          rw [hStoreEq] at hi ⊢
          exact hCons m i hi
        · obtain ⟨m, hm⟩ := hGrow i
          obtain ⟨n, hStoreEq⟩ := hPostStoreAny m
          dsimp only at hm ⊢
          rw [hStoreEq] at hm
          exact ⟨n, hm⟩
      · rintro ⟨hCons, hGrow⟩
        refine ⟨fun n i hi => ?_, fun i => ?_⟩
        · obtain ⟨m, hStoreEq⟩ := hPostStoreAny n
          dsimp only at hi ⊢
          rw [hStoreEq] at hi ⊢
          exact hCons m i hi
        · obtain ⟨m, hm⟩ := hGrow i
          obtain ⟨n, hStoreEq⟩ := hPreStoreAny m
          dsimp only at hm ⊢
          rw [hStoreEq] at hm
          exact ⟨n, hm⟩
    have hOutcomeIff : ∀ b : Behavior E R ExhaustionWitness,
        TraceOutcome (fun s => traceObs s.store) (fun s => worldObs s.store) statesPost b ↔
        TraceOutcome (fun s => traceObs s.store) (fun s => worldObs s.store) statesPre b := by
      intro b
      cases b with
      | silentDiverges tr w => exact hSettlesIff tr w
      | reacts events => exact hEmitsIff events
      | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => exact Iff.rfl
    have hRunsIff : ∀ b : Behavior E R ExhaustionWitness,
        TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost b ↔
        TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre b := by
      intro b
      constructor
      · intro hRunPost
        cases hRunPost with
        | @finite n _ hFin =>
          rw [hPathPost.atTime_eq n] at hFin; cases hFin
        | infinite p hOut =>
          have hStatesEq : _ = statesPost := funext fun n =>
            Sum.inr.inj ((p.atTime_eq n).symm.trans (hPathPost.atTime_eq n))
          subst hStatesEq
          exact .infinite hPathPre ((hOutcomeIff b).mp hOut)
      · intro hRunPre
        cases hRunPre with
        | @finite n _ hFin =>
          rw [hPathPre.atTime_eq n] at hFin; cases hFin
        | infinite p hOut =>
          have hStatesEq : _ = statesPre := funext fun n =>
            Sum.inr.inj ((p.atTime_eq n).symm.trans (hPathPre.atTime_eq n))
          subst hStatesEq
          exact .infinite hPathPost ((hOutcomeIff b).mpr hOut)
    -- Also show determinism when both `bPost` and `bPre` are given (no `TraceStepLaw` needed?
    -- Wait: on an infinite path, `TraceOutcome` on `statesPost` can hold for both `bPost` and `bPre`
    -- ONLY if `bPost = bPre` when `bPost`/`bPre` are silent/reactive — let's check!)
    -- Notice: for `bPost` and `bPre` both holding on `statesPre`, wait:
    -- `PathSettles` is unique (`tr = tr' ∧ w = w'`); `PathEmits` is unique (`events = events'`);
    -- Can `PathSettles` and `PathEmits` BOTH hold on the SAME `statesPre` without `TraceStepLaw`?
    -- Wait: if `traceObs` weren't monotone, `PathSettles` says `∀ n ≥ cut, trace = tr`, while `PathEmits`
    -- says `∀ i, ∃ n, i < size`; if `n < cut`, `size` can still only reach `max_{k < cut} size`, bounded!
    -- OH!! Let's prove `max` bound for `n < cut` — ZERO `TraceStepLaw` needed even for uniqueness!
    have hOutcomeUnique : ∀ {b₁ b₂ : Behavior E R ExhaustionWitness},
        TraceOutcome (fun s => traceObs s.store) (fun s => worldObs s.store) statesPre b₁ →
        TraceOutcome (fun s => traceObs s.store) (fun s => worldObs s.store) statesPre b₂ →
        b₁ = b₂ := by
      have hBounded : ∀ (f : Nat → Nat) (N : Nat), ∃ M, ∀ n < N, f n ≤ M := by
        intro f N
        induction N with
        | zero => exact ⟨0, fun _ h => by omega⟩
        | succ N ih =>
          obtain ⟨M, hM⟩ := ih
          refine ⟨max M (f N), fun n hn => ?_⟩
          by_cases hEq : n = N
          · subst hEq; exact Nat.le_max_right _ _
          · exact Nat.le_trans (hM n (by omega)) (Nat.le_max_left _ _)
      have hDisjoint : ∀ tr w events,
          PathSettles (fun s => traceObs s.store) (fun s => worldObs s.store) statesPre tr w →
          PathEmits (fun s => traceObs s.store) statesPre events → False := by
        intro tr w events ⟨cut, hSet⟩ ⟨_, hGrow⟩
        obtain ⟨M, hM⟩ := hBounded (fun n => (traceObs (statesPre n).store).size) cut
        obtain ⟨n, hn⟩ := hGrow (max M tr.size)
        dsimp only at hn
        by_cases hLt : n < cut
        · have := hM n hLt; omega
        · have hEqTr := (hSet n (by omega)).1
          dsimp only at hEqTr
          rw [hEqTr] at hn; omega
      intro b₁ b₂ h₁ h₂
      cases b₁ with
      | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => cases h₁
      | silentDiverges tr₁ w₁ =>
        cases b₂ with
        | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => cases h₂
        | reacts events => exact False.elim (hDisjoint tr₁ w₁ events h₁ h₂)
        | silentDiverges tr₂ w₂ =>
          obtain ⟨c1, h1⟩ := h₁; obtain ⟨c2, h2⟩ := h₂
          have e1 := h1 (max c1 c2) (Nat.le_max_left _ _)
          have e2 := h2 (max c1 c2) (Nat.le_max_right _ _)
          rw [← e1.1, e2.1, ← e1.2, e2.2]
      | reacts events₁ =>
        cases b₂ with
        | terminates _ _ _ | definedFail _ _ _ | goesWrong _ | exhausted _ _ _ => cases h₂
        | silentDiverges tr₂ w₂ => exact False.elim (hDisjoint tr₂ w₂ events₁ h₂ h₁)
        | reacts events₂ =>
          obtain ⟨e1, g1⟩ := h₁; obtain ⟨e2, _⟩ := h₂
          congr 1; funext i
          obtain ⟨n, hn⟩ := g1 i
          exact Option.some.inj ((e1 n i hn).symm.trans (e2 n i hn))
    refine ⟨fun bPost hPost => ⟨bPost, (hRunsIff bPost).mp hPost, Or.inl rfl⟩,
      fun bPre hPre => ⟨bPre, (hRunsIff bPre).mpr hPre, Or.inl rfl⟩,
      fun bPost bPre hPost hPre => Or.inl ?_⟩
    have hPre1 := (hRunsIff bPost).mp hPost
    cases hPre1 with
    | @finite n _ hFin => rw [hPathPre.atTime_eq n] at hFin; cases hFin
    | infinite p1 hOut1 =>
      cases hPre with
      | @finite n _ hFin => rw [hPathPre.atTime_eq n] at hFin; cases hFin
      | infinite p2 hOut2 =>
        have hEq1 : _ = statesPre := funext fun n =>
          Sum.inr.inj ((p1.atTime_eq n).symm.trans (hPathPre.atTime_eq n))
        have hEq2 : _ = statesPre := funext fun n =>
          Sum.inr.inj ((p2.atTime_eq n).symm.trans (hPathPre.atTime_eq n))
        subst hEq1 hEq2
        exact hOutcomeUnique hOut1 hOut2

/-! ### Section 2: Top-Level Pure Wasm-to-Wasm Refinement & Equivalence Theorems -/

/-- The dynamic proof uses translation layouts and symbolic validation only. -/
theorem tailCall_traceRuns_match_of_layout {σ E R : Type}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : AdaptedLayout m spell pre)
    (hPost : AdaptedLayout res.module spell post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (env : Wasm.HostEnv σ)
    (hHostArity : HostAritySound pre.wasmModule env)
    (isAtomic : Wasm.Instruction → Bool)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    (traceObs : Wasm.Store σ → Array E)
    (worldObs : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (store : Wasm.Store σ) (args : List Wasm.Value)
    (hArgsLen : args.length = f.params.size) :
    let stepPre := targetStepWithTerminal isAtomic traceObs terminal classifyTrap pre.wasmModule env
    let stepPost := targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env
    let startPre : StructuredWasmState σ := ⟨store, .running (fPre.toLocals args) fPre.body, []⟩
    let startPost : StructuredWasmState σ := ⟨store, .running (fPost.toLocals args) fPost.body, []⟩
    (∀ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      ∃ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      ∃ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPost bPre,
      TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      BehaviorMatch classifyTrap bPost bPre) := by
  have align := adapt_eliminateDirectSelfCalls_of_layout hElim hPre hPost
  have hPreImports : pre.wasmModule.imports = m.imports.toList.map importDecl := by
    obtain ⟨_, _, hMod, _⟩ := hPre
    rw [hMod]
    rfl
  obtain ⟨kPost, midPost, hEnterPost, hInitSim⟩ :=
    enter_function_sim (isAtomic := isAtomic) (trace := traceObs) (terminal := terminal)
      (classifyTrap := classifyTrap) (env := env) align hFnAt hPreAt hPostAt store args hArgsLen
      CallStackRel.nil
  exact simState_traceRuns_match align hPreImports hHostArity hRestartAtomic hEnterPost hInitSim

/-- **Top-level pure Wasm-to-Wasm behavioral equivalence (general `classifyTrap`)**:
For ANY valid symbolic module `m : Fir.Wasm.Module` with
`eliminateDirectSelfCalls m true = .ok res`, adapted before and after into
`pre` and `post`, ANY function `fnIdx`, ANY initial `store` and `args` matching
the function's parameter arity, ANY `HostEnv` satisfying `HostAritySound`, ANY
`isAtomic` covering the restart instructions, and ANY observers
`traceObs`/`worldObs`/`terminal`/`classifyTrap`:
executing `post.wasmModule` and `pre.wasmModule` satisfy `BehaviorMatch classifyTrap`
(exact equality on all terminating, silent-divergent, reactive, and goesWrong runs,
and identical `trapStore` on traps). -/
theorem tailCall_traceRuns_match {σ E R : Type}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : FirTalos.adapt m spell = .ok pre)
    (hPost : FirTalos.adapt res.module spell = .ok post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (env : Wasm.HostEnv σ)
    (hHostArity : HostAritySound pre.wasmModule env)
    (isAtomic : Wasm.Instruction → Bool)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    (traceObs : Wasm.Store σ → Array E)
    (worldObs : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (store : Wasm.Store σ) (args : List Wasm.Value)
    (hArgsLen : args.length = f.params.size) :
    let stepPre := targetStepWithTerminal isAtomic traceObs terminal classifyTrap pre.wasmModule env
    let stepPost := targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env
    let startPre : StructuredWasmState σ := ⟨store, .running (fPre.toLocals args) fPre.body, []⟩
    let startPost : StructuredWasmState σ := ⟨store, .running (fPost.toLocals args) fPost.body, []⟩
    (∀ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      ∃ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPre, TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      ∃ bPost, TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost ∧
        BehaviorMatch classifyTrap bPost bPre) ∧
    (∀ bPost bPre,
      TraceRuns stepPost (fun s => traceObs s.store) (fun s => worldObs s.store) startPost bPost →
      TraceRuns stepPre (fun s => traceObs s.store) (fun s => worldObs s.store) startPre bPre →
      BehaviorMatch classifyTrap bPost bPre) :=
  tailCall_traceRuns_match_of_layout hElim (layout_of_adapt hPre) (layout_of_adapt hPost)
    hFnAt hPreAt hPostAt env hHostArity isAtomic hRestartAtomic
    traceObs worldObs terminal classifyTrap store args hArgsLen

/-- **Exact Wasm-to-Wasm behavioral equivalence (`TraceRuns post ↔ TraceRuns pre`)**:
Whenever `classifyTrap` does not depend on the step counter, `post.wasmModule`
and `pre.wasmModule` have the **exact same** `TraceRuns` behaviors! -/
theorem tailCall_traceRuns_iff {σ E R : Type}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {spell : Name → String} {pre post : AdaptedModule}
    (hElim : eliminateDirectSelfCalls m true = .ok res)
    (hPre : FirTalos.adapt m spell = .ok pre)
    (hPost : FirTalos.adapt res.module spell = .ok post)
    {fnIdx : Nat} {f : Fir.Wasm.Function} {fPre fPost : Wasm.Function}
    (hFnAt : m.functions[fnIdx]? = some f)
    (hPreAt : pre.wasmModule.funcs[fnIdx]? = some fPre)
    (hPostAt : post.wasmModule.funcs[fnIdx]? = some fPost)
    (env : Wasm.HostEnv σ)
    (hHostArity : HostAritySound pre.wasmModule env)
    (isAtomic : Wasm.Instruction → Bool)
    (hRestartAtomic : RestartInstructionsAtomic isAtomic m)
    (traceObs : Wasm.Store σ → Array E)
    (worldObs : Wasm.Store σ → Nat)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (hTrapIndep : ∀ n₁ n₂ s, classifyTrap n₁ s = classifyTrap n₂ s)
    (store : Wasm.Store σ) (args : List Wasm.Value)
    (hArgsLen : args.length = f.params.size)
    (b : Behavior E R ExhaustionWitness) :
    TraceRuns (targetStepWithTerminal isAtomic traceObs terminal classifyTrap post.wasmModule env)
      (fun s => traceObs s.store) (fun s => worldObs s.store)
      ⟨store, .running (fPost.toLocals args) fPost.body, []⟩ b ↔
    TraceRuns (targetStepWithTerminal isAtomic traceObs terminal classifyTrap pre.wasmModule env)
      (fun s => traceObs s.store) (fun s => worldObs s.store)
      ⟨store, .running (fPre.toLocals args) fPre.body, []⟩ b := by
  obtain ⟨hFwd, hBwd, _⟩ := tailCall_traceRuns_match hElim hPre hPost hFnAt hPreAt hPostAt
    env hHostArity isAtomic hRestartAtomic traceObs worldObs terminal classifyTrap store args hArgsLen
  constructor
  · intro hPostRun
    obtain ⟨bPre, hPreRun, hMatch⟩ := hFwd b hPostRun
    rwa [hMatch.eq_of_stepIndependent hTrapIndep]
  · intro hPreRun
    obtain ⟨bPost, hPostRun, hMatch⟩ := hBwd b hPreRun
    rwa [← hMatch.eq_of_stepIndependent hTrapIndep]

/-! ### Section 3: Concrete Host Arity Soundness & `HostedSteps.rawAt` Corollaries -/

private theorem concreteHostFn_arity {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (hFn : hostFn? op = some hf)
    {store after : Wasm.Store Host} {args vs : List Wasm.Value}
    (hRet : hf.invoke store args = .Return vs after) :
    op.signature.results.size ≤ vs.length := by
  cases op with
  | literal val res =>
    cases val with
    | nat n =>
      simp only [hostFn?, Option.some.injEq] at hFn; subst hf
      unfold naturalLiteralFn naturalLiteralStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [RuntimeOp.signature]
    | str s =>
      simp only [hostFn?, Option.some.injEq] at hFn; subst hf
      unfold stringLiteralFn stringLiteralStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [RuntimeOp.signature]
    | _ => simp [hostFn?] at hFn
  | allocCtor info fields res =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold allocCtorFn allocCtorStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | objectProj idx res =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold objectProjFn objectProjStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | usizeProj idx =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold usizeProjFn usizeProjStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | scalarProj w off k =>
    simp only [hostFn?] at hFn
    split at hFn
    · simp only [Option.some.injEq] at hFn; subst hf
      unfold scalarProjFn scalarProjStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      all_goals simp [RuntimeOp.signature]
    · cases hFn
  | cacheSet decl k =>
    simp only [hostFn?] at hFn
    split at hFn
    · simp only [Option.some.injEq] at hFn; subst hf
      unfold cacheSetFn cacheSetStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [RuntimeOp.signature]
    · cases hFn
  | partialApply fn arity fixed fields res =>
    simp only [hostFn?] at hFn
    split at hFn
    · simp only [Option.some.injEq] at hFn; subst hf
      unfold partialApplyFn partialApplyStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [RuntimeOp.signature]
    · cases hFn
  | closureApply _ _ => simp [hostFn?] at hFn
  | closureMatches fn arity fixed =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold closureMatchesFn closureMatchesStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    all_goals simp [RuntimeOp.signature]
  | closureProj fn arity fixed idx res =>
    simp only [hostFn?] at hFn
    split at hFn
    · simp only [Option.some.injEq] at hFn; subst hf
      unfold closureProjFn closureProjStep at hRet
      dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      simp [RuntimeOp.signature]
    · cases hFn
  | reset count =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold resetFn resetStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | reuse info upd fields res =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold reuseFn reuseStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | box scalar res =>
    simp only [hostFn?, Option.map_eq_some_iff] at hFn
    obtain ⟨kind, _, rfl⟩ := hFn
    unfold boxFn boxStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | unbox scalar =>
    simp only [hostFn?, Option.map_eq_some_iff] at hFn
    obtain ⟨kind, _, rfl⟩ := hFn
    unfold unboxFn unboxStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | isShared =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold isSharedFn isSharedStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]
  | objectSet _ _ | usizeSet _ | scalarSet _ _ _ | setTag _ | inc _ _ | dec _ _ _ | delete =>
    simp [RuntimeOp.signature]
  | getTag =>
    simp only [hostFn?, Option.some.injEq] at hFn; subst hf
    unfold getTagFn getTagStep at hRet
    dsimp only at hRet
    repeat' split at hRet
    all_goals cases hRet
    simp [RuntimeOp.signature]

private theorem allocStep_return_arity
    {op : Fir.Wasm.Concrete.MemoryState → Except Fir.Wasm.Concrete.ConcreteError
      (Fir.Wasm.Concrete.MemoryState × Word32)}
    {store after : Wasm.Store Host} {vs : List Wasm.Value}
    (ret : allocStep op store = .Return vs after) : 1 ≤ vs.length := by
  unfold allocStep at ret
  cases allocated : allocateIn op store.host.runtime.heap.released store.host.runtime.heap with
  | error failure => simp [allocated, FirTalos.Concrete.trap] at ret
  | ok result =>
      rcases result with ⟨heap, released, word⟩
      simp only [allocated, setHeap] at ret
      injection ret with valuesEq storeEq
      rw [← valuesEq]
      simp

theorem reuseStep_arity {op : RuntimeOp} {invoke : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (hStep : reuseStep? op = some invoke) {store after : Wasm.Store Host} {args vs : List Wasm.Value}
    (ret : invoke store args = .Return vs after) : op.signature.results.size ≤ vs.length := by
  cases op with
  | literal literal result =>
      cases literal with
      | nat value =>
          have invokeEq : naturalLiteralReuse value = invoke := by
            simpa [reuseStep?] using hStep
          subst invoke
          cases args with
          | nil =>
              have one := allocStep_return_arity (by simpa [naturalLiteralReuse] using ret)
              simpa [RuntimeOp.signature] using one
          | cons arg args => simp [naturalLiteralReuse, FirTalos.Concrete.trap] at ret
      | str value =>
          have invokeEq : stringLiteralReuse value = invoke := by
            simpa [reuseStep?] using hStep
          subst invoke
          cases args with
          | nil =>
              have one := allocStep_return_arity (by simpa [stringLiteralReuse] using ret)
              simpa [RuntimeOp.signature] using one
          | cons arg args => simp [stringLiteralReuse, FirTalos.Concrete.trap] at ret
      | uint8 value => simp [reuseStep?] at hStep
      | uint16 value => simp [reuseStep?] at hStep
      | uint32 value => simp [reuseStep?] at hStep
      | uint64 value => simp [reuseStep?] at hStep
      | usize value => simp [reuseStep?] at hStep
  | allocCtor info fields result =>
      have invokeEq : allocCtorReuse info fields = invoke := by
        simpa [reuseStep?] using hStep
      subst invoke
      by_cases hLen : args.length = fields.size
      · cases decoded : decodeConstructorWords 0 args with
        | error failure => simp [allocCtorReuse, hLen, decoded, FirTalos.Concrete.trap] at ret
        | ok decodedFields =>
            have one : 1 ≤ vs.length := by
              apply allocStep_return_arity
              simpa [allocCtorReuse, hLen, decoded] using ret
            simpa [RuntimeOp.signature] using one
      · simp [allocCtorReuse, hLen, FirTalos.Concrete.trap] at ret
  | partialApply function arity fixed fields result =>
      have invokeEq : partialApplyReuse function arity fixed fields = invoke := by
        simpa [reuseStep?] using hStep
      subst invoke
      by_cases hLen : args.length = fixed
      · cases decoded : decodePhysicalLanes 0 fields.toList args with
        | error failure => simp [partialApplyReuse, hLen, decoded, FirTalos.Concrete.trap] at ret
        | ok captures =>
            have one : 1 ≤ vs.length := by
              apply allocStep_return_arity
              simpa [partialApplyReuse, hLen, decoded] using ret
            simpa [RuntimeOp.signature] using one
      · simp [partialApplyReuse, hLen, FirTalos.Concrete.trap] at ret
  | box scalar result =>
      change (Option.map boxReuse _) = some invoke at hStep
      obtain ⟨boxed, _, invokeEq⟩ := Option.map_eq_some_iff.mp hStep
      subst invoke
      cases args with
      | nil => simp [boxReuse, FirTalos.Concrete.trap] at ret
      | cons physical rest =>
          cases rest with
          | cons next more => simp [boxReuse, FirTalos.Concrete.trap] at ret
          | nil =>
              cases decoded : decodeBoxedScalar boxed physical with
              | error failure => simp [boxReuse, decoded, FirTalos.Concrete.trap] at ret
              | ok scalarValue =>
                  have one : 1 ≤ vs.length := by
                    apply allocStep_return_arity
                    simpa [boxReuse, decoded] using ret
                  simpa [RuntimeOp.signature] using one
  | dec amount check objectFields? =>
      have invokeEq : decrementReuse amount check = invoke := by
        simpa [reuseStep?] using hStep
      subst invoke
      simp [RuntimeOp.signature]
  | delete =>
      have invokeEq : deleteReuse = invoke := by
        simpa [reuseStep?] using hStep
      subst invoke
      simp [RuntimeOp.signature]
  | objectProj index result => simp [reuseStep?] at hStep
  | usizeProj index => simp [reuseStep?] at hStep
  | scalarProj width offset result => simp [reuseStep?] at hStep
  | cacheSet declaration value => simp [reuseStep?] at hStep
  | closureApply args result => simp [reuseStep?] at hStep
  | closureMatches function arity fixed =>
      cases hStep
      simp [RuntimeOp.signature, (closureMatchesReuse_return ret).arity]
  | closureProj function arity fixed index result =>
      cases hStep
      simp [RuntimeOp.signature, (closureProjReuse_return ret).arity]
  | reset objectFields => simp [reuseStep?] at hStep
  | reuse info updateHeader fields result => simp [reuseStep?] at hStep
  | unbox scalar => simp [reuseStep?] at hStep
  | isShared => simp [reuseStep?] at hStep
  | objectSet index field => simp [reuseStep?] at hStep
  | usizeSet index => simp [reuseStep?] at hStep
  | scalarSet width offset field => simp [reuseStep?] at hStep
  | setTag tag => simp [reuseStep?] at hStep
  | inc amount check => simp [reuseStep?] at hStep
  | getTag => simp [reuseStep?] at hStep

/-! Host arity soundness for a resolver table that may use the reusable
allocation variants. The import row determines the runtime operation, and
the selected executable is either its ordinary host or the corresponding
reuse step. -/
theorem resolvedHosts_aritySound_of_imports
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module}
    {target : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (imports : target.imports = source.imports.toList.map importDecl)
    (hResolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    HostAritySound target hosts.env := by
  intro id imp hf store args vs after hImp hHf hRet
  rw [imports] at hImp
  rw [List.getElem?_map, Option.map_eq_some_iff] at hImp
  obtain ⟨srcImp, hSrcAt, rfl⟩ := hImp
  have hSrcArr : source.imports[id]? = some srcImp := by simpa using hSrcAt
  unfold FirTalos.Concrete.ResolvedHosts.env at hHf
  dsimp only at hHf
  rw [List.getElem?_map, Option.map_eq_some_iff] at hHf
  obtain ⟨host, hHostAt, rfl⟩ := hHf
  cases hKey : srcImp.key with
  | runtime op =>
      obtain ⟨host', hHostAt', hOpFn, hSigEq⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at (reuse := reuse)
          hResolved hSrcArr hKey
      rw [hHostAt] at hHostAt'
      cases hHostAt'
      cases reuse with
      | frontier =>
          have hAr := concreteHostFn_arity (by simpa using hOpFn) hRet
          simpa [importDecl, hSigEq] using hAr
      | lists guard =>
          obtain ⟨raw, hOpFn, hWrap⟩ := Option.map_eq_some_iff.mp hOpFn
          have hRet : raw.invoke store args = .Return vs after := by
            rw [← hWrap] at hRet
            exact (Hosting.wrap_returns hRet).2
          cases hStep : reuseStep? op with
          | none =>
              have hBase : hostFn? op = some raw := by
                simpa [reusingFn?, hStep] using hOpFn
              have hAr := concreteHostFn_arity hBase hRet
              simpa [importDecl, hSigEq] using hAr
          | some invoke =>
              have hSelected :
                  (hostFn? op).map (fun f => { f with invoke := invoke }) =
                    some raw := by
                simpa [reusingFn?, hStep] using hOpFn
              obtain ⟨base, _, hEq⟩ := Option.map_eq_some_iff.mp hSelected
              have hInvoke : raw.invoke = invoke := by
                exact (congrArg (fun f : Wasm.HostFn Host => f.invoke) hEq).symm
              have hRet' : invoke store args = .Return vs after := by
                simpa [hInvoke] using hRet
              have hAr := reuseStep_arity hStep hRet'
              simpa [importDecl, hSigEq] using hAr
  | external decl =>
      obtain ⟨types, resultKind?, host', _, hResArr, _, hHostAt', hHostFn⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at (reuse := reuse)
          hResolved hSrcArr hKey
      rw [hHostAt] at hHostAt'
      cases hHostAt'
      cases resultKind? with
      | none =>
          simp only [hHostFn] at hRet
          unfold externalVoidFn externalVoidStep at hRet
          dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [importDecl, hResArr]
      | some rk =>
          simp only [hHostFn] at hRet
          unfold externalFn externalStep at hRet
          dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          simp [importDecl, hResArr]

/-- Every concrete host environment produced by `FirTalos.Concrete.resolveHosts`
satisfies `HostAritySound` with respect to the adapted module's imports. -/
theorem resolvedHosts_aritySound
    {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (hAdapt : FirTalos.adapt source spell = .ok target)
    (hResolved : FirTalos.Concrete.resolveHosts source = .ok hosts) :
    HostAritySound target.wasmModule hosts.env := by
  refine resolvedHosts_aritySound_of_imports (reuse := .frontier) (target := target.wasmModule) ?_ hResolved
  obtain ⟨_, _, hMod⟩ := adapt_preserves_module_layout hAdapt
  rw [hMod]

/-- The hosted interpreter accepts every instruction inserted to restart
a self call, including both encodings of floating-point zero. -/
theorem hostedRestartAtomic (m : Fir.Wasm.Module) :
    RestartInstructionsAtomic hostedAtomic m := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun f _ _ inst h => ?_⟩
  unfold wasmLocalInits at h
  obtain ⟨j, hj, slot⟩ := List.mem_flatMap.mp h
  rw [Array.getElem?_eq_getElem (List.mem_range.mp hj)] at slot
  rcases pair : f.locals[j]'(List.mem_range.mp hj) with ⟨fv, k⟩
  rw [pair] at slot
  dsimp only at slot
  split at slot
  · cases k <;> simp [wasmZeroValue] at slot
    all_goals repeat' first | rfl | rcases slot with rfl | slot
  · cases slot

/-- **`HostedSteps.rawAt` behavioral matching**:
For ANY two `HostedArtifact`s related by `eliminateDirectSelfCalls` and any
export `symbol` whose argument count matches the function's parameter count,
- On every terminating, silent-divergent, reactive, or goesWrong run, `postArt`
  and `preArt` produce the **exact same** `RawTargetBehavior`.
- On traps, `postArt` and `preArt` trap at the **exact same** `trapStore`
  (hence identical external trace, world, failure, requested bytes, and room). -/
theorem rawAt_tailCall_behaviorMatch
    {services : HostServices} {oracle : TargetOracle}
    {preArt postArt : HostedArtifact}
    {res : Fir.Wasm.Emit.TailCall.Result}
    (hElim : eliminateDirectSelfCalls preArt.symbolic true = .ok res)
    (hPostSym : postArt.symbolic = res.module)
    {symbol : HostedExport} {init : TargetInit}
    {store : Wasm.Store Host} {read : CacheProjection}
    (hArgsLen : ∀ f, preArt.symbolic.functions[symbol.sourceIndex]? = some f →
      init.args.size = f.params.size)
    {rawPost rawPre : RawTargetBehavior}
    (hPostRun : rawAt services oracle postArt symbol init store read rawPost)
    (hPreRun : rawAt services oracle preArt symbol init store read rawPre) :
    rawPost = rawPre ∨
    ∃ nPost nPre trapStore,
      rawPost = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) nPost trapStore) ∧
      rawPre = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) nPre trapStore) := by
  have hPostAdapt : FirTalos.adapt res.module Fir.Wasm.Symbol.spelling = .ok postArt.adapted := by
    rw [← hPostSym]; exact postArt.adaptedFromSource
  have align := adapt_eliminateDirectSelfCalls hElim preArt.adaptedFromSource hPostAdapt
  unfold rawAt rawAtIn at hPostRun hPreRun
  have sameHosts : FirTalos.Concrete.resolveHostsIn .frontier res.module =
      FirTalos.Concrete.resolveHostsIn .frontier preArt.symbolic := align.resolveHostsEq
  rw [hPostSym, sameHosts] at hPostRun
  cases hRes : FirTalos.Concrete.resolveHostsIn .frontier preArt.symbolic with
  | error e =>
    rw [hRes] at hPostRun hPreRun
    exact Or.inl (hPostRun.trans hPreRun.symm)
  | ok hosts =>
    rw [hRes] at hPostRun hPreRun
    cases hFn : preArt.symbolic.functions[symbol.sourceIndex]? with
    | none =>
      have hGe : preArt.symbolic.functions.size ≤ symbol.sourceIndex := by
        cases hLt : decide (symbol.sourceIndex < preArt.symbolic.functions.size) with
        | false => simp at hLt; exact hLt
        | true =>
          have h := of_decide_eq_true hLt
          rw [Array.getElem?_eq_getElem h] at hFn; cases hFn
      have hNonePre : preArt.adapted.wasmModule.funcs[symbol.sourceIndex]? = none :=
        List.getElem?_eq_none (by rw [align.funcsLengthSrc]; exact hGe)
      have hNonePost : postArt.adapted.wasmModule.funcs[symbol.sourceIndex]? = none :=
        List.getElem?_eq_none (by rw [← align.funcsLengthEq, align.funcsLengthSrc]; exact hGe)
      rw [hNonePre] at hPreRun
      rw [hNonePost] at hPostRun
      exact Or.inl (hPostRun.trans hPreRun.symm)
    | some f =>
      obtain ⟨fPre, fPost, hPreAt, hPostAt, _⟩ := align.funcAligned symbol.sourceIndex f hFn
      rw [hPreAt] at hPreRun
      rw [hPostAt] at hPostRun
      obtain ⟨outPost, hTracePost, rfl⟩ := hPostRun
      obtain ⟨outPre, hTracePre, rfl⟩ := hPreRun
      have hArity : HostAritySound preArt.adapted.wasmModule hosts.env :=
        resolvedHosts_aritySound preArt.adaptedFromSource hRes
      have hArgEq : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length = f.params.size := by
        simp [hArgsLen f hFn]
      obtain ⟨_, _, hBoth⟩ := tailCall_traceRuns_match hElim preArt.adaptedFromSource hPostAdapt
        hFn hPreAt hPostAt hosts.env hArity hostedAtomic (hostedRestartAtomic _)
        (fun s => s.host.runtime.trace) (fun s => s.host.runtime.world)
        (readReturn read) (classifyHeapTrap (viewEvents id) (services.trap oracle))
        store (init.args.toList.map fun c => physicalOfLane c.toLaneValue) hArgEq
      rcases hBoth outPost outPre hTracePost hTracePre with rfl | ⟨nPost, nPre, trapStore, h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨nPost, nPre, trapStore, by rw [h1], by rw [h2]⟩

/-- **`HostedSteps.rawAt` exact equivalence for non-exhausting behaviors**:
When the fallback trap policy is step-index-independent and the observed behavior
is not `.exhausted`, `rawAt` on `postArt` and `preArt` are **logically equivalent**. -/
theorem rawAt_tailCall_iff_of_noExhaust
    {services : HostServices} {oracle : TargetOracle}
    {preArt postArt : HostedArtifact}
    {res : Fir.Wasm.Emit.TailCall.Result}
    (hElim : eliminateDirectSelfCalls preArt.symbolic true = .ok res)
    (hPostSym : postArt.symbolic = res.module)
    {symbol : HostedExport} {init : TargetInit}
    {store : Wasm.Store Host} {read : CacheProjection}
    (hArgsLen : ∀ f, preArt.symbolic.functions[symbol.sourceIndex]? = some f →
      init.args.size = f.params.size)
    (hTrapIndep : ∀ n₁ n₂ s, services.trap oracle n₁ s = services.trap oracle n₂ s)
    {raw : RawTargetBehavior}
    (hNotExhaust : ∀ tr w e, raw ≠ .exhausted tr w e) :
    rawAt services oracle postArt symbol init store read raw ↔
    rawAt services oracle preArt symbol init store read raw := by
  have hSame : ∀ {r1 r2 : RawTargetBehavior},
      (r1 = r2 ∨ ∃ n1 n2 trapStore,
        r1 = filterMapEvents (services.observe oracle) init.world
          (classifyHeapTrap (viewEvents id) (services.trap oracle) n1 trapStore) ∧
        r2 = filterMapEvents (services.observe oracle) init.world
          (classifyHeapTrap (viewEvents id) (services.trap oracle) n2 trapStore)) →
      (∀ tr w e, r1 ≠ .exhausted tr w e) ∨ (∀ tr w e, r2 ≠ .exhausted tr w e) →
      r1 = r2 := by
    intro r1 r2 hOr hNoEx
    rcases hOr with rfl | ⟨n1, n2, trapStore, h1, h2⟩
    · rfl
    · rcases classifyHeapTrap_cases (viewEvents id) (services.trap oracle) trapStore with
        other | ⟨w,limit⟩
      · rw [h1, h2, other, other, hTrapIndep n1 n2 trapStore]
      · rw [limit] at h1 h2
        rcases hNoEx with hN1 | hN2
        · exact False.elim (hN1 _ _ _ (by simpa [filterMapEvents] using h1))
        · exact False.elim (hN2 _ _ _ (by simpa [filterMapEvents] using h2))
  constructor
  · intro hPost
    obtain ⟨rawPre, hPre⟩ := rawAt_total services oracle preArt symbol init store read
    have hEq := hSame (rawAt_tailCall_behaviorMatch hElim hPostSym hArgsLen hPost hPre)
      (Or.inl hNotExhaust)
    rwa [hEq]
  · intro hPre
    obtain ⟨rawPost, hPost⟩ := rawAt_total services oracle postArt symbol init store read
    have hEq := hSame (rawAt_tailCall_behaviorMatch hElim hPostSym hArgsLen hPost hPre)
      (Or.inr hNotExhaust)
    rwa [← hEq]

/-! ### Section 4: Non-Vacuity Witness on a Real Tail-Recursive Module -/

private theorem firstDuplicateIndexed?_empty {α : Type} [BEq α] [Hashable α] :
    firstDuplicateIndexed? (#[] : Array α) = none := by
  simp [firstDuplicateIndexed?]

private theorem firstDuplicateIndexed?_singleton {α : Type} [BEq α] [Hashable α]
    [EquivBEq α] [LawfulHashable α] (a : α) :
    firstDuplicateIndexed? (#[a] : Array α) = none := by
  simp [firstDuplicateIndexed?]

private theorem valueType_beq_i32 : (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true := rfl

private theorem exampleFunction_checked :
    checkInstructions
      (validationContext exampleModule.checkIndex exampleModule exampleFunction)
      (some []) exampleFunction.body = .ok { fallthrough := none } := by
  have hNodupName : ((exampleFunction.params ++ exampleFunction.locals).toList.map (·.1.name)).Nodup := by
    simp [exampleFunction, argument, resultLocal, scratchLocal]
  let ctx := validationContext exampleModule.checkIndex exampleModule exampleFunction
  have hArg : ctx.localKind? argument = some .uint32 :=
    validationContext_localKind_of_nodup _ _ _ [] hNodupName (argument, .uint32)
      (by simp [exampleFunction])
  have hRes : ctx.localKind? resultLocal = some .uint32 :=
    validationContext_localKind_of_nodup _ _ _ [] hNodupName (resultLocal, .uint32)
      (by simp [exampleFunction])
  have hScr : ctx.localKind? scratchLocal = some .uint32 :=
    validationContext_localKind_of_nodup _ _ _ [] hNodupName (scratchLocal, .uint32)
      (by simp [exampleFunction])
  have hCall : ctx.callSignature? (.declaration exampleName) = some exampleFunction.signature := by
    change exampleModule.checkIndex.callSignature? (.declaration exampleName) =
      some exampleFunction.signature
    rw [checkIndex_callSignature?_eq]
    simp [Module.callSignature?, exampleModule, exampleFunction]
  have hCtxRet : ctx.function.results = #[.uint32] := rfl
  change checkInstructions ctx (some []) exampleFunction.body = .ok { fallthrough := none }
  have hThen : checkInstructions ctx (some []) [.localGet scratchLocal, .ret] =
      .ok { fallthrough := none } := by
    simp [checkInstructions_cons, checkInstructions_nil, checkInstruction, hScr,
      hCtxRet, stackMatches, AbiKind.leanCompatible, AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse : checkInstructions ctx (some [])
      [.i32Const .uint32 1, .localSet scratchLocal, .localGet argument,
        .i32Const .uint32 1, .i32Sub, .call (.declaration exampleName),
        .localSet resultLocal, .localGet resultLocal, .ret] =
      .ok { fallthrough := none } := by
    simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hScr, hArg, hRes, hCall, hCtxRet, exampleFunction, Function.signature,
      popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, AbiKind.valueType,
      valueType_beq_i32,
      checkBinaryPhysical, Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : exampleFunction.body =
      [.localGet argument, .i32Const .uint32 0, .i32Eq,
        .ifElse [.localGet scratchLocal, .ret]
          [.i32Const .uint32 1, .localSet scratchLocal, .localGet argument,
            .i32Const .uint32 1, .i32Sub, .call (.declaration exampleName),
            .localSet resultLocal, .localGet resultLocal, .ret]] := rfl
  rw [hBodyEq]
  simp [checkInstructions_cons, checkInstructions_nil, checkInstruction, hArg, hThen, hElse,
    popKinds, stackMatches, AbiKind.valueType, AbiKind.refines,
    valueType_beq_i32, mergeFallthrough,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem exampleModule_valid : validateModule exampleModule = .ok () := by
  have hShape : validateModuleShapeWithIndex exampleModule.checkIndex exampleModule = .ok () := by
    unfold validateModuleShapeWithIndex
    have hFnName : exampleFunction.name = exampleName := rfl
    have hD1 : firstDuplicateIndexed? #[exampleName] = none :=
      firstDuplicateIndexed?_singleton exampleName
    have hD2 : firstDuplicateIndexed? (#[] : Array Name) = none :=
      firstDuplicateIndexed?_empty
    have hD3 : firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none :=
      firstDuplicateIndexed?_empty
    have hD4 : firstDuplicateIndexed? (#[] : Array ImportKey) = none :=
      firstDuplicateIndexed?_empty
    have hD5 : firstDuplicateIndexed? (#[] : Array (String × String)) = none :=
      firstDuplicateIndexed?_empty
    have hCol : collectRuntimeOps #[exampleFunction] = #[] := by
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
        exampleFunction]
    have hExpMem : exampleName ∈ hashSetOfArray #[exampleName] := by
      rw [Std.HashSet.mem_iff_contains]
      simp [hashSetOfArray, Std.HashSet.contains_insert]
    simp [exampleModule, hFnName, hD1, hD2, hD3, hD4, hD5, hCol, hExpMem, runtimeOperationsValid, runtimeOperationsCover,
      validateOperations, validateImportPrefix, validateImportPrefix.go,
      Bind.bind, Except.bind, pure, Except.pure]
  have hLazy : validateLazyCacheInitializers exampleModule = .ok () := by
    simp [validateLazyCacheInitializers, Module.lazyCacheInitializersValid, listAllUnique,
      exampleModule, pure, Except.pure]
  have hNodup : ((exampleFunction.params ++ exampleFunction.locals).map (·.1)).toList.Nodup := by
    simp [exampleFunction, argument, resultLocal, scratchLocal]
  have hFnOk : validateFunction exampleModule exampleFunction = .ok () :=
    validateFunction_ok_of_nodup exampleModule exampleFunction hNodup
      (by simp [exampleFunction, collectLabels_eq_flatMap, collectLabelsInstruction])
      { fallthrough := none } exampleFunction_checked rfl (fun _ h => by cases h)
  unfold validateModule
  simp only [hShape, hLazy, Bind.bind, Except.bind]
  have hForM : exampleModule.functions.forM
      (validateFunctionWithIndex exampleModule.checkIndex exampleModule) = .ok () := by
    rw [Array.forM, ← Array.foldlM_toList]
    have hFnsList : exampleModule.functions.toList = [exampleFunction] := rfl
    rw [hFnsList]
    have hEq : validateFunctionWithIndex exampleModule.checkIndex exampleModule exampleFunction = .ok () := hFnOk
    simp only [List.foldlM_cons, List.foldlM_nil, hEq, Bind.bind, Except.bind, pure, Except.pure]
  exact hForM

private theorem exampleFunction_rewrite_count (lbl : FVarId) (restart : List Fir.Wasm.Instruction) :
    (rewriteInstructions exampleFunction lbl restart exampleFunction.body).2 = 1 := by
  simp [exampleFunction, exampleName, argument, resultLocal, scratchLocal,
    rewriteInstructions, rewriteInstruction, tcSameFVar_def]

private theorem exampleFunction_containsSelfTailCall :
    containsDirectSelfTailCall exampleFunction exampleFunction.body = true := by
  simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall,
    exampleFunction, exampleName, argument, resultLocal, scratchLocal, tcSameFVar_def]

private theorem exampleModule_rewrittenCalls_eq_one :
    ∀ res, eliminateDirectSelfCalls exampleModule true = .ok res → res.rewrittenCalls = 1 := by
  intro res hElim
  unfold eliminateDirectSelfCalls at hElim
  simp only [ite_true, exampleModule_valid, Bind.bind, Except.bind] at hElim
  generalize hFold :
    exampleModule.functions.foldl (init := (#[], 0))
      (fun (functions, count) function =>
        let (function, rewritten) := rewriteFunction function
        (functions.push function, count + rewritten)) = folded at hElim
  cases hVal : validateModule { exampleModule with functions := folded.1 } with
  | error err => simp [hVal] at hElim
  | ok _ =>
    simp only [hVal, pure, Except.pure, Except.ok.injEq] at hElim
    subst res
    dsimp only
    rw [← hFold]
    have hFnsList : exampleModule.functions.toList = [exampleFunction] := rfl
    rw [← Array.foldl_toList, hFnsList, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [Nat.zero_add, rewriteFunction]
    simp only [exampleFunction_containsSelfTailCall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact exampleFunction_rewrite_count _ _

private theorem forIn_ok_of_all {α : Type} (xs : List α)
    (step : α → PUnit → Except String (ForInStep PUnit))
    (all : ∀ x ∈ xs, step x () = .ok (.yield ())) :
    forIn xs () step = .ok () := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.forIn_cons, all _ (by simp)]
    exact ih fun x member => all x (List.mem_cons_of_mem _ member)

private theorem validate_single_func_module
    (f : Wasm.Function) (nm : String)
    (hInstrs : ∀ i ∈ f.body.allInstrs,
      i.gcTypeRefs = [] ∧ i.valueTypeRefs = [] ∧
      i.checkBulkMemoryRefs ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkTableSegmentRefs ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkGlobalRefs ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkLocalRefs (f.params.length + f.locals.length) = .ok () ∧
      i.checkFunctionRefs ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkIndirectCallTable ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkElementTypes ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module) = .ok () ∧
      i.checkSimdImmediates = .ok () ∧
      i.checkSelectAnnotation = .ok () ∧
      (∀ gc, i ≠ .gc gc))
    (hPlain : HostedSteps.PlainTypes f)
    (hDepth : Wasm.Program.checkBranchDepth 0 f.body = .ok ())
    (hStraight : ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module).checkFuncStraight f = .ok ()) :
    ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module).validate = .ok () := by
  have hIface : ({ funcs := [f], exports := [{ name := nm, funcIdx := 0 }] } : Wasm.Module).checkInterface = .ok () := by
    simp [Wasm.Module.checkInterface, Wasm.Module.funcSig?, Wasm.Module.checkStart,
      Bind.bind, Except.bind, pure, Except.pure]
  unfold Wasm.Module.validate
  simp only [hIface, HostedSteps.checkPlainTypes [f] _ (by simpa using hPlain),
    Option.toList_none, List.append_nil, List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
    List.forIn_cons, List.length_nil, Bind.bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_all f.body.allInstrs]
  · simp only [hDepth, hStraight]
  · intro i hi
    obtain ⟨hGc, hRefs, hBulk, hTab, hGlob, hLoc, hFn, hCall, hElem, hSimd, hSel, hNotGc⟩ := hInstrs i hi
    simp only [hGc, hRefs, Wasm.Module.checkValueTypeRefs, List.forIn_nil, hBulk, hTab, hGlob,
      hLoc, hFn, hCall, hElem, hSimd, hSel, Bind.bind, Except.bind, pure, Except.pure]
    cases i with
    | gc g => exact False.elim (hNotGc g rfl)
    | _ => rfl

private theorem allInstrs_nil : Wasm.Program.allInstrs [] = [] := by
  rw [Wasm.Program.allInstrs.eq_def]; rfl

private theorem mem_allInstrs_cons {i : Wasm.Instruction} {rest : Wasm.Program}
    {x : Wasm.Instruction} :
    x ∈ Wasm.Program.allInstrs (i :: rest) →
      x = i ∨
      (match i with
        | .block _ _ body _ _ | .loop _ _ body _ _ => x ∈ Wasm.Program.allInstrs body
        | .iff _ _ thn els _ _ => x ∈ Wasm.Program.allInstrs thn ∨ x ∈ Wasm.Program.allInstrs els
        | .tryTable _ _ _ body _ _ => x ∈ Wasm.Program.allInstrs body
        | _ => False) ∨
      x ∈ Wasm.Program.allInstrs rest := by
  intro hx
  rw [Wasm.Program.allInstrs.eq_def] at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨⟨j, hj⟩, _, hMem⟩ := hx
  simp only [List.mem_cons] at hj hMem
  rcases hj with rfl | hRest
  · rcases hMem with rfl | hSub
    · exact Or.inl rfl
    · right; left
      cases j with
      | block _ _ body _ _ | loop _ _ body _ _ | tryTable _ _ _ body _ _ => exact hSub
      | iff _ _ thn els _ _ => exact List.mem_append.mp hSub
      | _ => cases hSub
  · right; right
    rw [Wasm.Program.allInstrs.eq_def, List.mem_flatMap]
    refine ⟨⟨j, hRest⟩, List.mem_attach _ _, ?_⟩
    simp only [List.mem_cons]
    cases j <;> exact hMem

private theorem checkBranchDepth_example :
    (Wasm.Program.checkBranchDepth 0
      [.localGet 0, .const 0, .eq,
        .iff 0 0 [.localGet 2, .ret]
          [.const 1, .localSet 2, .localGet 0, .const 1, .sub, .call 0,
            .localSet 1, .localGet 1, .ret], .unreachable] = .ok ()) ∧
    (Wasm.Program.checkBranchDepth 0
      [.loop 0 0 [.localGet 0, .const 0, .eq,
        .iff 0 0 [.localGet 2, .ret]
          [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
            .localSet 0, .const 0, .localSet 2, .br 1]], .unreachable] = .ok ()) := by
  constructor <;>
    (repeat' (rw [Wasm.Program.checkBranchDepth.eq_def]; simp [Bind.bind, Except.bind, pure, Except.pure]))

private theorem checkTypes_step_i32 (m : Wasm.Module) (f : Wasm.Function)
    (hSig0 : m.funcSig? 0 = some { params := [.i32], results := [.i32] })
    (hLocs : f.params = [.i32] ∧ f.locals = [.i32, .i32] ∧ f.results = [.i32])
    (hBody : f.body = [.localGet 0, .const 0, .eq,
        .iff 0 0 [.localGet 2, .ret]
          [.const 1, .localSet 2, .localGet 0, .const 1, .sub, .call 0,
            .localSet 1, .localGet 1, .ret], .unreachable] ∨
      f.body = [.loop 0 0 [.localGet 0, .const 0, .eq,
        .iff 0 0 [.localGet 2, .ret]
          [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
            .localSet 0, .const 0, .localSet 2, .br 1]], .unreachable]) :
    m.checkFuncStraight f = .ok () := by
  have hCompat : m.vtCompat .i32 .i32 = true := rfl
  have hCheckNil : ∀ labels st,
      Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32] labels [] st = .ok (some st) := by
    intro labels st
    rw [Wasm.Program.checkTypes.eq_def]; rfl
  have hCheckThen : ∀ labels st,
      st = Wasm.CheckState.mk [] false [] [0] →
      Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32] labels
        [.localGet 2, .ret] st =
        .ok (some (Wasm.CheckState.mk [] true [0] [0])) := by
    intro labels st rfl
    rw [Wasm.Program.checkTypes.eq_def]
    simp [Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [Wasm.Program.checkTypes.eq_def]
    simp [Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat, hCompat,
      hCheckNil, Bind.bind, Except.bind, pure, Except.pure]
  have hCheckElsePre : ∀ labels st,
      st = Wasm.CheckState.mk [] false [] [0] →
      Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32] labels
        [.const 1, .localSet 2, .localGet 0, .const 1, .sub, .call 0,
          .localSet 1, .localGet 1, .ret] st =
        .ok (some (Wasm.CheckState.mk [] true [0] [1, 2, 0])) := by
    intro labels st rfl
    repeat' (rw [Wasm.Program.checkTypes.eq_def]; simp [hSig0, Wasm.Instruction.straightSig,
      Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig, Wasm.CheckState.initialize,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, hCompat,
      Bind.bind, Except.bind, pure, Except.pure])
  have hCheckElsePost : ∀ st,
      st = Wasm.CheckState.mk [] false [] [0] →
      Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32]
        [(0, some []), (0, some []), (1, some [.i32])]
        [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
          .localSet 0, .const 0, .localSet 2, .br 1] st =
        .ok (some (Wasm.CheckState.mk [] true [1] [2, 0])) := by
    intro st rfl
    repeat' (rw [Wasm.Program.checkTypes.eq_def]; simp [Wasm.Instruction.straightSig,
      Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig, Wasm.CheckState.initialize,
      Wasm.CheckState.branchTo, Wasm.CheckState.popExpected, Wasm.checkedCompat, hCompat,
      Bind.bind, Except.bind, pure, Except.pure])
  rcases hLocs with ⟨hP, hL, hR⟩
  have hInit : ∀ i ∈ f.body.allInstrs, i.checkDefaultInit m = .ok () := by
    intro i hi
    rcases hBody with hB | hB <;> rw [hB] at hi <;>
      repeat' first
        | (rcases mem_allInstrs_cons hi with rfl | hi | hi; · rfl)
        | (rcases hi with hi | hi)
        | (rw [allInstrs_nil] at hi; cases hi)
  unfold Wasm.Module.checkFuncStraight
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_all _ _ (fun i hi => by rw [hInit i hi])]
  simp only [hP, hL, hR, List.cons_append, List.nil_append, List.length_singleton, List.range_succ,
    List.range_zero]
  rcases hBody with hPre | hPost
  · have hBodyPre : Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32]
        [(1, some [.i32])]
        [.localGet 0, .const 0, .eq,
          .iff 0 0 [.localGet 2, .ret]
            [.const 1, .localSet 2, .localGet 0, .const 1, .sub, .call 0,
              .localSet 1, .localGet 1, .ret], .unreachable]
        (Wasm.CheckState.mk [] false [] [0]) =
        .ok (some (Wasm.CheckState.mk [] true [] [0])) := by
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.Instruction.straightSig, Wasm.CheckState.applySig,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.Instruction.straightSig, Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
        Wasm.checkedCompat, hCompat, Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock, Wasm.declaredTypes?,
        Wasm.lowerTransfers, Wasm.CheckState.applySig,
        Wasm.CheckState.popExpected, Wasm.CheckState.requireTypes, Wasm.CheckState.requireArity,
        Wasm.checkedCompat, hCompat, hCheckThen _ _ rfl, hCheckElsePre _ _ rfl,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [hCheckNil, Bind.bind, Except.bind, pure, Except.pure]
    rw [hPre, hBodyPre]
    simp [Wasm.CheckState.requireArity, Wasm.checkedCompat,
      Bind.bind, Except.bind, pure, Except.pure]
  · have hLoopBody : Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32]
        [(0, some []), (1, some [.i32])]
        [.localGet 0, .const 0, .eq,
          .iff 0 0 [.localGet 2, .ret]
            [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
              .localSet 0, .const 0, .localSet 2, .br 1]]
        (Wasm.CheckState.mk [] false [] [0]) =
        .ok (some (Wasm.CheckState.mk [] false [0] [0])) := by
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.Instruction.straightSig, Wasm.CheckState.applySig,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.Instruction.straightSig, Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
        Wasm.checkedCompat, hCompat, Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock, Wasm.declaredTypes?,
        Wasm.lowerTransfers, Wasm.CheckState.applySig,
        Wasm.CheckState.popExpected, Wasm.CheckState.requireTypes, Wasm.CheckState.requireArity,
        Wasm.checkedCompat, hCompat, hCheckThen _ _ rfl, hCheckElsePost _ rfl, hCheckNil,
        Bind.bind, Except.bind, pure, Except.pure]
    have hBodyPost : Wasm.Program.checkTypes m [.i32, .i32, .i32] [.i32]
        [(1, some [.i32])]
        [.loop 0 0 [.localGet 0, .const 0, .eq,
          .iff 0 0 [.localGet 2, .ret]
            [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
              .localSet 0, .const 0, .localSet 2, .br 1]], .unreachable]
        (Wasm.CheckState.mk [] false [] [0]) =
        .ok (some (Wasm.CheckState.mk [] true [] [0])) := by
      rw [Wasm.Program.checkTypes.eq_def]
      simp [Wasm.CheckState.enterBlock, Wasm.CheckState.exitBlock, Wasm.declaredTypes?,
        Wasm.lowerTransfers, Wasm.CheckState.applySig,
        Wasm.CheckState.requireTypes, Wasm.CheckState.requireArity, hLoopBody,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [Wasm.Program.checkTypes.eq_def]
      simp [hCheckNil, Bind.bind, Except.bind, pure, Except.pure]
    rw [hPost, hBodyPost]
    simp [Wasm.CheckState.requireArity, Wasm.checkedCompat,
      Bind.bind, Except.bind, pure, Except.pure]

private theorem exampleModule_adapt_pre :
    ∃ pre, FirTalos.adapt exampleModule Fir.Wasm.Symbol.spelling = .ok pre := by
  let fPre : Wasm.Function := {
    params := [.i32]
    locals := [.i32, .i32]
    results := [.i32]
    body := [.localGet 0, .const 0, .eq,
      .iff 0 0 [.localGet 2, .ret]
        [.const 1, .localSet 2, .localGet 0, .const 1, .sub, .call 0,
          .localSet 1, .localGet 1, .ret], .unreachable] }
  have hTermPre : functionTerminal exampleModule exampleFunction = [.unreachable] := by
    unfold functionTerminal
    simp [exampleModule, exampleFunction, Function.signature, argument, resultLocal, scratchLocal,
      checkInstructions_cons, checkInstructions_nil, checkInstruction, checkBinaryPhysical,
      CheckContext.localKind?, findLocalKind?, CheckContext.callSignature?, Module.callSignature?,
      popKinds, stackMatches, AbiKind.leanCompatible, AbiKind.refines, AbiKind.valueType,
      valueType_beq_i32, mergeFallthrough, Bind.bind, Except.bind, pure, Except.pure]
  have hFPre : FirTalos.function exampleModule exampleFunction = .ok fPre := by
    unfold FirTalos.function
    rw [hTermPre]
    simp [fPre, FirTalos.instructions, FirTalos.instruction, exampleModule, exampleFunction,
      argument, resultLocal, scratchLocal, findFVar?, callIndex?, findImportTarget?,
      findFunctionTarget?, abiKind, FirTalos.valueType, AbiKind.valueType,
      Bind.bind, Except.bind, pure, Except.pure]
  have hGlobEmpty : globalDecls exampleModule = [] := by
    simp [globalDecls, Module.cacheGlobalKinds, exampleModule]
  have hValidWasm : ({
      imports := []
      funcs := [fPre]
      globals := []
      memory := none
      exports := [{ name := Fir.Wasm.Symbol.spelling exampleName, funcIdx := 0 }]
      memoryExports := [] } : Wasm.Module).validate = .ok () := by
    apply validate_single_func_module fPre (Fir.Wasm.Symbol.spelling exampleName)
    · intro i hi
      dsimp only [fPre] at hi
      repeat' first
        | (rcases mem_allInstrs_cons hi with rfl | hi | hi;
           · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by cases h⟩)
        | (rcases hi with hi | hi)
        | (rw [allInstrs_nil] at hi; cases hi)
    · intro type member
      fin_cases member <;> rfl
    · exact checkBranchDepth_example.1
    · exact checkTypes_step_i32 _ fPre rfl ⟨rfl, rfl, rfl⟩ (Or.inl rfl)
  have hMapPre : exampleModule.functions.toList.mapM (FirTalos.function exampleModule) = .ok [fPre] := by
    have hFnsList : exampleModule.functions.toList = [exampleFunction] := rfl
    rw [hFnsList]
    simp [List.mapM_cons, List.mapM_nil, hFPre, Bind.bind, Except.bind, pure, Except.pure]
  unfold FirTalos.adapt
  rw [exampleModule_valid]
  simp only [Bind.bind, Except.bind, hMapPre, pure, Except.pure]
  have hExpIdx : List.filterMap
      (fun name => Option.map (fun index => ({ name := Fir.Wasm.Symbol.spelling name, funcIdx := 0 + index } : Wasm.Export))
        (Array.findIdx? (fun x => x.name == name) #[exampleFunction]))
      [exampleName] = [{ name := Fir.Wasm.Symbol.spelling exampleName, funcIdx := 0 }] := by
    simp [Array.findIdx?, Array.findIdx?.loop, exampleFunction]
  rw [hGlobEmpty]
  simp only [exampleModule, Array.size_empty, List.map_nil, Option.map_none, Option.toList_none,
    List.filterMap_nil, hExpIdx]
  rw [hValidWasm]
  exact ⟨_, rfl⟩

/-- Non-vacuity witness on `Fir.Wasm.Emit.TailCall.exampleModule` (countdown loop
with a round-trip local self-tail-call and live uninitialized scratch local):
- `eliminateDirectSelfCalls exampleModule true` succeeds with `res.rewrittenCalls = 1 ≥ 1`;
- both `exampleModule` and `res.module` adapt cleanly via `FirTalos.adapt`;
- `RestartInstructionsAtomic hostedAtomic exampleModule` holds;
- `tailCall_traceRuns_iff` applies directly to give exact behavioral equivalence
  between the adapted post-tail-call module and the adapted pre-tail-call module
  for every store, every argument, and every observer! -/
theorem tailCall_nonVacuity_exampleModule :
    ∃ (res : Fir.Wasm.Emit.TailCall.Result) (pre post : AdaptedModule)
      (fPre fPost : Wasm.Function),
      eliminateDirectSelfCalls exampleModule true = .ok res ∧
      1 ≤ res.rewrittenCalls ∧
      FirTalos.adapt exampleModule Fir.Wasm.Symbol.spelling = .ok pre ∧
      FirTalos.adapt res.module Fir.Wasm.Symbol.spelling = .ok post ∧
      pre.wasmModule.funcs[0]? = some fPre ∧
      post.wasmModule.funcs[0]? = some fPost ∧
      RestartInstructionsAtomic hostedAtomic exampleModule ∧
      ∀ {σ E R : Type}
        (store : Wasm.Store σ) (arg : Wasm.Value)
        (traceObs : Wasm.Store σ → Array E)
        (worldObs : Wasm.Store σ → Nat)
        (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
        (classifyTrap : Wasm.Store σ → Behavior E R ExhaustionWitness)
        (b : Behavior E R ExhaustionWitness),
        TraceRuns
          (targetStepWithTerminal hostedAtomic traceObs terminal (fun _ => classifyTrap)
            post.wasmModule { funcs := [] })
          (fun s => traceObs s.store) (fun s => worldObs s.store)
          ⟨store, .running (fPost.toLocals [arg]) fPost.body, []⟩ b ↔
        TraceRuns
          (targetStepWithTerminal hostedAtomic traceObs terminal (fun _ => classifyTrap)
            pre.wasmModule { funcs := [] })
          (fun s => traceObs s.store) (fun s => worldObs s.store)
          ⟨store, .running (fPre.toLocals [arg]) fPre.body, []⟩ b := by
  obtain ⟨res, hElimOk, _, hValidPost⟩ := eliminateDirectSelfCalls_total exampleModule exampleModule_valid
  have hRewEq : res.rewrittenCalls = 1 := exampleModule_rewrittenCalls_eq_one res hElimOk
  obtain ⟨pre, hPreOk⟩ := exampleModule_adapt_pre
  obtain ⟨_, _, hResMod⟩ := eliminateDirectSelfCalls_module_eq hElimOk
  -- Prove `FirTalos.adapt res.module Fir.Wasm.Symbol.spelling = .ok post`
  have hPostEx : ∃ post, FirTalos.adapt res.module Fir.Wasm.Symbol.spelling = .ok post := by
    have hNeeds :
        containsFVar (localsNeedingInitialization exampleFunction) resultLocal = false ∧
        containsFVar (localsNeedingInitialization exampleFunction) scratchLocal = true := by
      simp [localsNeedingInitialization, functionLocalNames, exampleFunction,
        analyzeInstructions, analyzeInstruction, isFunctionLocal, containsFVar, insertFVar,
        argument, resultLocal, scratchLocal, Std.HashSet.contains_insert,
        Std.HashSet.contains_emptyWithCapacity]
    have hRestartEq :
        restartInstructions exampleFunction (freshLoopLabel exampleFunction) =
        [.localSet argument, .i32Const .uint32 0, .localSet scratchLocal,
          .br (freshLoopLabel exampleFunction)] := by
      unfold restartInstructions parameterAssignments localInitializations
      generalize hNeed : localsNeedingInitialization exampleFunction = needed
      rw [hNeed] at hNeeds
      simp [exampleFunction, hNeeds.1, hNeeds.2, tcZeroValue_uint32]
    let lbl := freshLoopLabel exampleFunction
    let concreteRewFn : Fir.Wasm.Function := {
      exampleFunction with
      body := [.loop lbl
        [.localGet argument, .i32Const .uint32 0, .i32Eq,
          .ifElse [.localGet scratchLocal, .ret]
            [.i32Const .uint32 1, .localSet scratchLocal, .localGet argument,
              .i32Const .uint32 1, .i32Sub,
              .localSet argument, .i32Const .uint32 0, .localSet scratchLocal,
              .br lbl]]] }
    have hRewEq1 : (rewriteFunction exampleFunction).1 = concreteRewFn := by
      unfold rewriteFunction
      have hNoFall : functionBodyFallsThrough exampleFunction = false :=
        functionBodyFallsThrough_of_checked exampleFunction_checked
      simp only [exampleFunction_containsSelfTailCall, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, hNoFall]
      rw [hRestartEq]
      simp [concreteRewFn, lbl, exampleFunction, exampleName, argument, resultLocal,
        scratchLocal, rewriteInstructions, rewriteInstruction, tcSameFVar_def]
    have hResModConcrete : res.module = { exampleModule with functions := #[concreteRewFn] } := by
      rw [hResMod]
      simp [exampleModule, hRewEq1]
    let fPostConcrete : Wasm.Function := {
      params := [.i32]
      locals := [.i32, .i32]
      results := [.i32]
      body := [.loop 0 0 [.localGet 0, .const 0, .eq,
        .iff 0 0 [.localGet 2, .ret]
          [.const 1, .localSet 2, .localGet 0, .const 1, .sub,
            .localSet 0, .const 0, .localSet 2, .br 1]], .unreachable] }
    have hFnPost : FirTalos.function { exampleModule with functions := #[concreteRewFn] } concreteRewFn =
        .ok fPostConcrete := by
      unfold FirTalos.function
      have hTermPost : functionTerminal { exampleModule with functions := #[concreteRewFn] } concreteRewFn =
          [.unreachable] := by
        unfold functionTerminal
        simp [concreteRewFn, exampleModule, exampleFunction,
          argument, resultLocal, scratchLocal,
          checkInstructions_cons, checkInstructions_nil, checkInstruction, checkBinaryPhysical,
          CheckContext.localKind?, findLocalKind?, CheckContext.findLabel?, popKinds, stackMatches,
          stackEquivalent, AbiKind.leanCompatible, AbiKind.refines, AbiKind.valueType,
          valueType_beq_i32, mergeFallthrough,
          Bind.bind, Except.bind, pure, Except.pure]
      rw [hTermPost]
      simp [fPostConcrete, concreteRewFn, exampleModule, exampleFunction,
        argument, resultLocal, scratchLocal, FirTalos.instructions, FirTalos.instruction,
        findFVar?, findLabel?, abiKind, FirTalos.valueType, AbiKind.valueType,
        Bind.bind, Except.bind, pure, Except.pure]
    have hGlobEmptyPost : globalDecls {
        imports := #[], functions := #[concreteRewFn], exports := #[exampleName],
        initializers := #[], runtimeOperations := #[] } = [] := by
      simp [globalDecls, Module.cacheGlobalKinds]
    have hValidWasmPost : ({
        imports := []
        funcs := [fPostConcrete]
        globals := []
        memory := none
        exports := [{ name := Fir.Wasm.Symbol.spelling exampleName, funcIdx := 0 }]
        memoryExports := [] } : Wasm.Module).validate = .ok () := by
      apply validate_single_func_module fPostConcrete (Fir.Wasm.Symbol.spelling exampleName)
      · intro i hi
        dsimp only [fPostConcrete] at hi
        repeat' first
          | (rcases mem_allInstrs_cons hi with rfl | hi | hi;
             · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by cases h⟩)
          | (rcases hi with hi | hi)
          | (rw [allInstrs_nil] at hi; cases hi)
      · intro type member
        fin_cases member <;> rfl
      · exact checkBranchDepth_example.2
      · exact checkTypes_step_i32 _ fPostConcrete rfl ⟨rfl, rfl, rfl⟩ (Or.inr rfl)
    have hMapPost : res.module.functions.toList.mapM (FirTalos.function res.module) = .ok [fPostConcrete] := by
      rw [hResModConcrete]
      have hFnsList : ({ exampleModule with functions := #[concreteRewFn] } : Fir.Wasm.Module).functions.toList = [concreteRewFn] := rfl
      rw [hFnsList]
      simp [List.mapM_cons, List.mapM_nil, hFnPost, Bind.bind, Except.bind, pure, Except.pure]
    unfold FirTalos.adapt
    rw [hValidPost]
    simp only [Bind.bind, Except.bind, hMapPost, pure, Except.pure]
    rw [hResModConcrete]
    have hExpName : concreteRewFn.name = exampleName := rfl
    have hExpIdxPost : List.filterMap
        (fun name => Option.map (fun index => ({ name := Fir.Wasm.Symbol.spelling name, funcIdx := 0 + index } : Wasm.Export))
          (Array.findIdx? (fun x => x.name == name) #[concreteRewFn]))
        [exampleName] = [{ name := Fir.Wasm.Symbol.spelling exampleName, funcIdx := 0 }] := by
      simp [Array.findIdx?, Array.findIdx?.loop, hExpName]
    simp only [exampleModule, Array.size_empty, List.map_nil, Option.map_none, Option.toList_none,
      List.filterMap_nil, hExpIdxPost]
    rw [hGlobEmptyPost, hValidWasmPost]
    exact ⟨_, rfl⟩
  obtain ⟨post, hPostOk⟩ := hPostEx
  have align := adapt_eliminateDirectSelfCalls hElimOk hPreOk hPostOk
  have hFnAt : exampleModule.functions[0]? = some exampleFunction := rfl
  obtain ⟨fPre, fPost, hPreAt, hPostAt, _⟩ := align.funcAligned 0 exampleFunction hFnAt
  have hHostArity : ∀ {σ : Type}, HostAritySound pre.wasmModule ({ funcs := [] } : Wasm.HostEnv σ) := by
    intro σ id imp hf store args vs after _ hHf _
    simp at hHf
  refine ⟨res, pre, post, fPre, fPost, hElimOk, by omega, hPreOk, hPostOk, hPreAt, hPostAt,
    (hostedRestartAtomic exampleModule), ?_⟩
  intro σ E R store arg traceObs worldObs terminal classifyTrap b
  exact tailCall_traceRuns_iff hElimOk hPreOk hPostOk hFnAt hPreAt hPostAt
    { funcs := [] } hHostArity hostedAtomic (hostedRestartAtomic exampleModule) traceObs worldObs terminal
    (fun _ => classifyTrap) (fun _ _ _ => rfl) store [arg] rfl b

end FirTalos.TailCallRefinement
