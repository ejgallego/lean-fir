module

public import FirTalos.TailCallRefinement
import all FirTalos.TailCallRefinementSim
import all FirTalos.TailCallRefinement

/-!
Direct self-call elimination preserves reaching an explicit trap. Matching
terminal traces alone would lose the distinction between an unreachable
instruction and a failure in an imported operation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.TailCallRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Compiler Fir.Compiler.Contract
open FirTalos.Correctness FirTalos.GenericTargetMachine

open private instructions_cons_split postOps_cons_nonTail from FirTalos.TailCallRefinementSim
open private SilentSteps.atTime_add SimAdvance.atTime_add from FirTalos.TailCallRefinement
open Fir.Wasm.Emit.TailCall (rewriteInstruction freshLoopLabel)
open Fir.Wasm.Emit.TailCall (restartInstructions)

/-- An execution prefix ending immediately before the unreachable instruction. -/
def ReachesTrapInstruction {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (start : StructuredWasmState σ) : Prop :=
  ∃ k s locals rest, atTime step start k = .inr s ∧
    s.control = .running locals (.unreachable :: rest)

set_option maxHeartbeats 1500000 in
private theorem source_unreachable {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {labels : LabelContext} {op : Fir.Wasm.Instruction}
    (lowered : FirTalos.instruction m f labels op = .ok .unreachable) :
    op = .unreachable := by
  cases op <;> try rfl
  all_goals
    simp only [FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] at lowered
    repeat' split at lowered
    all_goals cases lowered

/-- The transformation only changes tail calls. Even a rewritten function
keeps the first unreachable instruction at the matched program point. -/
theorem SimState.unreachable {σ : Type} {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {s t : StructuredWasmState σ} (match_ : SimState m res s t)
    {locals : Wasm.Locals} {rest : Wasm.Program}
    (fault : s.control = .running locals (.unreachable :: rest)) :
    ∃ ls p, t.control = .running ls (.unreachable :: p) := by
  cases match_ with
  | halted | returning => cases fault
  | @running fnIdx f rewritten preOuter postOuter postBody
      checkLabels adaptLabels curOuterPre curOuterPost
      store preLoc postLoc ops preProg postProg
      curStack curAssigned curNeeds curFlow exitFlow exitAnalyze
      innerPre innerPost tailFrames outerPre outerPost
      hFnAt hRewDef hPostBody hAgree hStackLen hOpsFresh
      hAdaptPre hAdaptPost hCheck hFlowSub hAnalyzeSub
      hInner hTail hTailUnrew hOuter =>
    cases ops with
    | nil =>
      simp only [FirTalos.instructions, pure, Except.pure, Except.ok.injEq] at hAdaptPre
      subst preProg
      rw [checkInstructions_nil] at hCheck
      cases hCheck
      have falls : exitFlow.fallthrough = some curStack := hFlowSub.1.symm
      cases hInner with
      | nil _ _ outer _ =>
        have empty := (outer (by simp [falls])).1
        subst preOuter
        cases fault
      | block | loop | ifElse => cases fault
    | cons op ops =>
      obtain ⟨i, tail, emitted, _, rfl⟩ := instructions_cons_split hAdaptPre
      simp only [List.cons_append, StructuredWasmControl.running.injEq, List.cons.injEq] at fault
      obtain ⟨_, rfl, _⟩ := fault
      cases source_unreachable emitted
      rw [postOps_cons_nonTail (by simp) (by simp)] at hAdaptPost
      obtain ⟨j, _, made, _, rfl⟩ := instructions_cons_split hAdaptPost
      have eq : j = .unreachable := by
        cases rewritten <;> simpa [rewriteInstruction, FirTalos.instruction, pure, Except.pure] using made.symm
      subst j
      exact ⟨_, _, rfl⟩

/-- Each paired transition makes positive progress in the original run.
No transition can step past the first unreachable instruction. -/
theorem reachesTrapInstruction_of_sim {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {m : Fir.Wasm.Module} {res : Fir.Wasm.Emit.TailCall.Result}
    {pre post : AdaptedModule} {env : Wasm.HostEnv σ}
    (align : AdaptedTailCallAlignment m res pre post)
    (imports : pre.wasmModule.imports = m.imports.toList.map importDecl)
    (arity : HostAritySound pre.wasmModule env)
    (restart : RestartInstructionsAtomic isAtomic m)
    {startPre startPost midPost : StructuredWasmState σ} {kPost : Nat}
    (enter : SilentSteps
      (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env)
      kPost startPost midPost)
    (sim : SimState m res startPre midPost)
    (bad : ReachesTrapInstruction
      (targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env) startPre) :
    ReachesTrapInstruction
      (targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env) startPost := by
  let src := targetStepWithTerminal isAtomic trace terminal classifyTrap pre.wasmModule env
  let tgt := targetStepWithTerminal isAtomic trace terminal classifyTrap post.wasmModule env
  obtain ⟨k, u, ls, rest, atFault, fault⟩ := bad
  have stop : ∃ b, atTime src startPre (k + 1) = .inl b := by
    rw [atTime_succ, show atTime src startPre k = .inr u from atFault]
    cases atomic : isAtomic .unreachable <;>
      simp [src, targetStepWithTerminal, fault, atomic, Wasm.execOne.eq_def]
  obtain ⟨_, stop⟩ := stop
  have before {i s} (at_ : atTime src startPre i = .inr s) : i ≤ k := by
    by_contra excess
    rw [stopped stop (by omega : k + 1 ≤ i)] at at_
    cases at_
  suffices advance : ∀ {i j s t}, atTime src startPre i = .inr s →
      atTime tgt startPost j = .inr t → SimState m res s t → ReachesTrapInstruction tgt startPost by
    exact advance (atTime_zero src startPre) ((SilentSteps.atTime_add (atTime_zero tgt startPost) enter).1) sim
  intro i j s t old new rel
  induction remaining : k - i using Nat.strongRecOn generalizing i j s t with
  | ind _ ih =>
    have le := before old
    by_cases eq : i = k
    · subst i
      cases Sum.inr.inj (old.symm.trans atFault)
      obtain ⟨locals, p, reached⟩ := rel.unreachable fault
      exact ⟨_, _, locals, p, new, reached⟩
    have live : ∀ b, src i s ≠ .inl b := by
      intro b ended
      have dead : atTime src startPre (i + 1) = .inl b := by
        rw [atTime_succ, old]
        exact ended
      have := (stopped dead (show i + 1 ≤ k by omega)).symm.trans atFault
      cases this
    rcases rel.step (trace := trace) (terminal := terminal) (classifyTrap := classifyTrap)
        align imports arity restart with
      ⟨_, last, _⟩ | ⟨_, last, _⟩ | ⟨left, right, rel'⟩
    · exact (live _ (last i)).elim
    · exact (live _ (last i)).elim
    · obtain ⟨a, ha, next, _⟩ := SimAdvance.atTime_add old left
      obtain ⟨b, _, next', _⟩ := SimAdvance.atTime_add new right
      exact ih (k - (i + a)) (by omega) next next' rel' rfl

end FirTalos.TailCallRefinement
