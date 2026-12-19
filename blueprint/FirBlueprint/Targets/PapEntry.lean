import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.PapInitialState
import FirTalos.ConcreteClosureDispatch

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Heap-valued arguments read from represented locals refer to cells
allocated before the current frontier, including dead cells. -/
theorem heapArgumentsBeforeNext {rt : RuntimeState}
    {w : RefinementWitness} {heap : MemoryState}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {args : Array (LCNF.Arg .impure)} {captures : Array Value}
    (invariant : LiveHeapRel heap w rt)
    (envRelated : EnvLocalsRelated w (functionBindings sf) env locals)
    (evaluated : evalArgs env args = .ok captures) :
    ∀ l, Value.object (.heap l) ∈ captures.toList → l < rt.nextLocation := by
  have row := evaluatedArguments evaluated
  generalize args.toList = xs, captures.toList = vs at row ⊢
  intro loc
  induction row with
  | nil => simp
  | @cons a v _ _ head _ ih =>
    intro mem
    rcases List.mem_cons.mp mem with eq | later
    · subst v
      cases a with
      | erased => cases head
      | type _ h => nomatch h
      | fvar id =>
        cases found : lookup env id with
        | none => simp [evalArg, found] at head
        | some v =>
          simp only [evalArg, found, Except.ok.injEq] at head
          subst v
          obtain ⟨_, _, _, _, _, _, related⟩ := envRelated found
          obtain ⟨_, _, mapped⟩ := related.heapAddress
          obtain ⟨_, hit, _⟩ := invariant.concreteToSemantic _ _ mapped
          exact invariant.locationsBeforeNext _ _ hit
    · exact ih later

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
  intro l mem
  exact Nat.not_lt_zero l (heapArgumentsBeforeNext empty envRelated evaluated l mem)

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
