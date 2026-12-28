import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralClosureApply

/-!
# The steps of a program with closures

`general_step_closures` is the step at every let that makes or applies a
closure. The source goes wrong unless the applied value is a closure. The site
has a row for the closure or calls the apply function. A row passes too few
arguments or all of them, and never too many.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ClosureShapes (Serves)
open private bind_success from FirTalos.HostedEntry
open private NoFail noFail_pure noFail_bind noFail_need noFail_scopeArg noFail_arrayMapM from FirTalos.HostedBalancedRC
open private next_or_fault noFail_applyClosure from FirTalos.HostedGeneralClosureCall

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- The source applies closures only. -/
theorem applied_closure {start : Spec.State .bits32} {n : Nat} {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure}
    {tail : Spec.Code} {fr : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32} {x : FVarId} {raw : Array Spec.Arg}
    (at_ : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start n = .inr ⟨.code sc (.let d tail), fr, rt⟩)
    (rhs : d.value = .fvar x raw) :
    (∃ N, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle start N = .inl (.goesWrong rt.trace)) ∨
    ∃ loc c f arity fixed, sc.get x = .ok (.object (.heap loc)) ∧ Spec.live rt.heap loc = .ok c ∧
      c.object = .closure f arity fixed := by
  rcases next_or_fault at_ rfl (by
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [rhs]
    exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) raw) fun _ => noFail_pure _) with ⟨s1, run, at1⟩ | fault
  case inr => exact .inl ⟨_, fault⟩
  simp only [Spec.runCode] at run
  unfold Spec.evalLet at run
  obtain ⟨ty, _, run⟩ := bind_success run
  dsimp only at run
  rw [rhs] at run
  dsimp only at run
  obtain ⟨v, get, run⟩ := bind_success run
  obtain ⟨args, _, run⟩ := bind_success run
  cases run
  rcases next_or_fault at1 rfl (noFail_applyClosure _ _ _) with ⟨s2, run, _⟩ | fault
  case inr => exact .inl ⟨_, fault⟩
  unfold Spec.applyClosure at run
  obtain ⟨loc, ptr, run⟩ := bind_success run
  obtain ⟨c, live, run⟩ := bind_success run
  obtain rfl : v = .object (.heap loc) := by
    have ptr := Spec.need_ok ptr
    cases v with
    | object r => cases r <;> cases ptr; rfl
    | _ => cases ptr
  cases shape : c.object with
  | closure f arity fixed => exact .inr ⟨loc, c, f, arity, fixed, get, live, shape⟩
  | _ => rw [shape] at run; cases run

/-- **Making and applying closures.** -/
theorem general_step_closures {targets : Array Spec.Decl}
    (known : ApplyModule mod entry art tables hosts caches closureCands CustomFrame reuse targets)
    (sameTargets : targets = closureCands.getD mod.program.decls)
    {base : List Spec.Location} {g : Nat → Spec.Cut .bits32} {lax : Bool}
    (preserved : Spec.Preserved mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) base g true lax) :
    ClosureSteps mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse := by
  intro st d tail hBody closure
  cases hVal : d.value with
  | pap f raw => exact general_step_pap (CustomFrame := CustomFrame) known.resolved known.tablesEq known.known known.mono st hBody hVal
  | fvar x raw =>
    rcases applied_closure (hBody ▸ st.sourceAt) hVal with ⟨N, fault⟩ | ⟨loc, c, f, arity, fixed, read, live, shape⟩
    · exact ⟨.sourceFault N st.rt.trace fault rfl⟩
    by_cases row : ∃ r ∈ siteRows st.ctx d x raw, r.1 = rowTest x f arity fixed.size
    · have few : fixed.size + raw.size ≤ arity := by
        obtain ⟨r, mem, test⟩ := row
        unfold siteRows at mem
        split at mem
        · rename_i rk ac aks _ made
          rw [← (compileArgs_shape made).2]
          exact row_size mem test
        · cases mem
      have tablesEq := known.tablesEq
      subst tablesEq
      have inside : ∀ ds, closureCands = some ds → ∀ t ∈ ds, t ∈ mod.program.decls := by
        rintro ds rfl t mem
        exact known.inProgram t (sameTargets ▸ mem)
      rcases Nat.lt_or_eq_of_le few with less | same
      · exact general_step_under (CustomFrame := CustomFrame) known.checked known.noInit known.unrefined known.resolved rfl known.known
          known.fits known.accepts inside known.mono preserved st hBody hVal read live shape less row
      · refine general_step_exact (CustomFrame := CustomFrame) known.checked known.noInit known.unrefined known.resolved known.fits known.accepts
          inside (fun frame => known.framed (.result (.site frame))) preserved st hBody hVal read live shape same ?_ row
        intro decl body found boxed isCode
        have name : decl.name = f := by simpa using Array.find?_some found
        exact known.callee decl body (name ▸ found) boxed isCode
    · exact general_step_fallback known sameTargets preserved st hBody hVal read live shape
        fun r mem test => row ⟨r, mem, test⟩
  | _ => rw [hVal] at closure; cases closure

/-! ## Premises of the whole runs -/

/-- What a run needs for its closures: the ownership check allows none, or the allocator finds the functions of all
partial applications and no declaration has the name of an apply function. -/
def ClosuresReady (mod : Spec.Module) (entry : Name) : Prop :=
  Spec.checkTier1Ownership .bits32 mod entry = .ok () ∨
    (∀ d ∈ mod.program.decls, applyArity? d.name = none) ∧
      ∀ m, lower mod.program = .ok m → ClosuresResolve m

/-- A program that passes the check without closures never makes or applies one. -/
theorem closureSteps_of_tier1 (checked : Spec.checkTier1Ownership .bits32 mod entry = .ok ())
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle) :
    ClosureSteps mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse := by
  intro st d tail hBody closure
  obtain ⟨_, _, _, preserved, _⟩ :=
    Spec.tier1_preservation checked entryArgs owned admissible (Spec.stickyRcPolicy .bits32)
  have at_ := st.sourceAt
  rw [hBody] at at_
  have producer : Spec.RC.KeptProducer mod st.sc d := preserved.represented st.n _ at_
  cases hVal : d.value with
  | pap | fvar => simp [Spec.RC.KeptProducer, Spec.RC.NonCall, hVal] at producer
  | _ => rw [hVal] at closure; cases closure

section
variable (accepted : WideAccepted mod entry)
  (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
  (tablesEq : tables = .ofModule art.symbolic)
  (framed : ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls) →
    ∀ {sf wf a k}, ApplyFrame mod art caches closureCands
      (GeneralFrameStackRel mod art caches closureCands CustomFrame) sf wf a k → CustomFrame sf wf a k)
  (mono : ∀ {sf wf a a' k}, CustomFrame sf wf a k → a.Extends a' → CustomFrame sf wf a' k)
  (entryArgs : Spec.EntryArgs mod entry input.args input.base)
  (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
  (admissible : Spec.ExternalOracle.Admissible mod oracle)
include accepted resolved tablesEq framed mono

theorem ApplyFacts.module [Serves mod.program reuse] (facts : ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls)) :
    ApplyModule mod entry art tables hosts caches closureCands CustomFrame reuse
      (closureCands.getD mod.program.decls) :=
  { facts with
    checked := accepted.start.1, noInit := accepted.start.2, unrefined := accepted.2
    resolved, tablesEq, framed := framed facts, mono
    accepts := Serves.accepts (program := mod.program) (tablesEq ▸ facts.fits) }

include entryArgs owned admissible

/-- **The closure steps of a run.** -/
theorem closureSteps_of_ready [Serves mod.program reuse] (ready : ClosuresReady mod entry)
    (facts : (∀ d ∈ mod.program.decls, applyArity? d.name = none) →
      (∀ m, lower mod.program = .ok m → ClosuresResolve m) →
      ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls)) :
    ClosureSteps mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse := by
  rcases ready with checked | ⟨noApply, known⟩
  · exact closureSteps_of_tier1 checked entryArgs owned admissible
  · obtain ⟨_, _, _, preserved, _⟩ :=
      Spec.wide_preservation accepted.1 entryArgs owned admissible (Spec.stickyRcPolicy .bits32)
    exact general_step_closures ((facts noApply known).module accepted resolved tablesEq framed mono) rfl preserved

/-- **Returning into the frames of a closure call.** -/
theorem apply_frame_return [Serves mod.program reuse]
    (facts : ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls))
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse) {x : FVarId} (hBody : st.body = .return x)
    (frame : ApplyFrame mod art caches closureCands (GeneralFrameStackRel mod art caches closureCands CustomFrame)
      st.sFrames st.restWasm st.am st.retKind) : Nonempty (GeneralStepOutcome st) := by
  obtain ⟨_, _, _, preserved, _⟩ :=
    Spec.wide_preservation accepted.1 entryArgs owned admissible (Spec.stickyRcPolicy .bits32)
  exact general_step_apply_return (facts.module accepted resolved tablesEq framed mono) preserved st hBody frame

end

end FirTalos.HostedSteps
