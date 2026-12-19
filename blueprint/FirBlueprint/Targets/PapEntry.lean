import FirBlueprint.Targets.ClosureExactCount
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

/-- Count occurrences in the supplied source arguments using the same
name comparison as the interpreter's environment lookup. -/
def binderUses (id : FVarId) (args : Array (LCNF.Arg .impure)) : Nat :=
  args.toList.countP fun
    | .fvar x => id.name == x.name
    | _ => false

/-- After binding a fresh allocation, only occurrences of its binder can
contribute to its retain count. The prior heap and environment may be
nonempty. No freshness condition on the binder name is needed. -/
theorem freshArgumentCount
    {rt : RuntimeState} {w : RefinementWitness} {heap : MemoryState}
    {sf : Fir.Wasm.Function} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (invariant : LiveHeapRel heap w rt)
    (envRelated : EnvLocalsRelated w (functionBindings sf) env locals)
    (evaluated : evalArgs (bind env id (.object (.heap rt.nextLocation))) args = .ok values) :
    values.toList.countP (retainsLocation rt.nextLocation) = binderUses id args := by
  have row := evaluatedArguments evaluated
  unfold binderUses
  generalize args.toList = xs, values.toList = vs at row ⊢
  induction row with
  | nil => rfl
  | @cons a v _ _ head _ ih =>
    rw [List.countP_cons, List.countP_cons, ih]
    cases a with
    | erased => cases head; rfl
    | type _ h => nomatch h
    | fvar x =>
      by_cases same : id.name == x.name
      · simp [evalArg, Fir.LeanIR.Impure.bind, lookup, same] at head
        subst v
        simp [retainsLocation, same]
      · have old : evalArg env (.fvar x) = .ok v := by
          simpa [evalArg, Fir.LeanIR.Impure.bind, lookup, same] using head
        have single : evalArgs env #[.fvar x] = .ok #[v] := by
          simp [evalArgs, Array.mapM_eq_mapM_toList, old]
        have before := heapArgumentsBeforeNext invariant envRelated single
        have absent : Value.object (.heap rt.nextLocation) ∉ [v] :=
          fun mem => (Nat.lt_irrefl _) (before rt.nextLocation mem)
        have zero := retainCount_eq_zero.mpr absent
        simp only [List.countP_cons, List.countP_nil, Nat.zero_add] at zero
        simp [zero, same]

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
