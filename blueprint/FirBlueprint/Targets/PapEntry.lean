import FirBlueprint.Targets.PapInitialState
import FirTalos.ConcreteClosureDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


private theorem noInitialHeapArgs
    {w : RefinementWitness} {heap : MemoryState} (empty : LiveHeapRel heap w {})
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {args : List (LCNF.Arg .impure)} {values : List Value}
    (envRelated : EnvLocalsRelated w
      (functionBindings sf) env locals)
    (evaluated : args.mapM (evalArg env) = .ok values)
    (loc : Location) :
    Value.object (.heap loc) ∉ values := by
  induction args generalizing values with
  | nil =>
    cases evaluated
    simp
  | cons a rest ih =>
    rw [List.mapM_cons] at evaluated
    cases head : evalArg env a with
    | error err => simp [head, Bind.bind, Except.bind] at evaluated
    | ok value =>
      cases tail : rest.mapM (evalArg env) with
      | error err => simp [head, tail, Bind.bind, Except.bind] at evaluated
      | ok vs =>
        simp only [head, tail, Bind.bind, Except.bind,
          pure, Except.pure, Except.ok.injEq] at evaluated
        subst values
        intro mem
        rcases List.mem_cons.mp mem with eq | later
        · subst value
          cases a with
          | erased => simp [evalArg] at head
          | type _ h => nomatch h
          | fvar id =>
            cases found : lookup env id with
            | none => simp [evalArg, found] at head
            | some v =>
              simp only [evalArg, found, Except.ok.injEq] at head
              subst v
              obtain ⟨_, _, _, _, _, _, related⟩ := envRelated found
              obtain ⟨_, _, mapped⟩ := related.heapAddress
              obtain ⟨_, hit, _⟩ := empty.concreteToSemantic _ _ mapped
              cases hit
        · exact ih tail later

/-- Concrete storage for promoted tags is compatible with an empty source
heap. The reverse heap relation still excludes all source heap captures. -/
theorem noHeapCaptures_of_empty
    {w : RefinementWitness} {heap : MemoryState}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {args : Array (LCNF.Arg .impure)} {captures : Array Value}
    (empty : LiveHeapRel heap w {})
    (envRelated : EnvLocalsRelated w (functionBindings sf) env locals)
    (evaluated : evalArgs env args = .ok captures) :
    ∀ l, Value.object (.heap l) ∉ captures.toList := by
  unfold evalArgs at evaluated
  rw [Array.mapM_eq_mapM_toList] at evaluated
  cases mapped : args.toList.mapM (evalArg env) with
  | error err => simp [mapped] at evaluated
  | ok values =>
    rw [mapped] at evaluated
    have eq : values.toArray = captures := Except.ok.inj evaluated
    rw [← eq, List.toList_toArray]
    exact noInitialHeapArgs empty envRelated mapped

/-- At module entry, evaluated arguments from related locals cannot
refer to heap cells. The initial witness has no mapped locations even
when both generated closure tables are nonempty. -/
theorem papEntry_ready
    {sm : Fir.Wasm.Module} {wasm : Wasm.Module}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {program : Fir.LeanIR.ImpureProgram} {provider : ConcreteExternalImpl}
    {args : Array (LCNF.Arg .impure)} {captures : Array Value} {reserve : Nat}
    (fits : heapBase + reserve ≤ wordModulus)
    (envRelated : EnvLocalsRelated (initialWitness sm.closureDispatch sm.closureDescriptors)
      (functionBindings sf) env locals)
    (evaluated : evalArgs env args = .ok captures) :
    ExecutionState provider {} (initialStore sm wasm provider)
      (initialWitness sm.closureDispatch sm.closureDescriptors) reserve ∧
    ClosureAllocationsAbiAligned program (initialWitness sm.closureDispatch sm.closureDescriptors) ∧
    ∀ l, Value.object (.heap l) ∉ captures.toList := by
  obtain ⟨state, aligned⟩ := papInitial_state sm wasm program provider reserve fits
  exact ⟨state, aligned, noHeapCaptures_of_empty state.related.heap envRelated evaluated⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
