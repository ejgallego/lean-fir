import FirBlueprint.Targets.UnifiedScalarFlow

/-! A forward guard scan for arbitrary unified programs. At every
call, join, branch or decrement, drop local facts. Direct bindings
and increments can instead justify later operations in the block. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private caseBodySmaller joinBodySmaller from FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

def checkInc (id : FVarId) (amount : Nat) : Fact → Bool
  | .boxed x _ limit => id == x && decide (limit + amount < UInt32.size)
  | _ => false

def afterInc (amount : Nat) : Fact → Fact
  | .boxed x kind limit => .boxed x kind (limit + amount)
  | _ => .unknown

def checkBody (fact : Fact) : LCNF.Code .impure → Bool
  | .return _ | .jmp .. | .unreach .. => true
  | .let decl tail => checkLet fact decl && checkBody (afterLet fact decl) tail
  | .inc id amount _ _ tail => checkInc id amount fact && checkBody (afterInc amount fact) tail
  | .jp join tail => checkBody .unknown join.value && checkBody .unknown tail
  | .cases cs => cs.alts.attach.all fun alt => checkBody .unknown alt.val.getCode
  | .dec _ _ _ _ _ tail => checkBody .unknown tail
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf

def check (program : ImpureProgram) : Bool :=
  program.decls.all fun decl =>
    match decl.value with
    | .code code => checkBody .unknown code
    | .extern _ => true

def Active (code : LCNF.Code .impure) (rt : RuntimeState) (env : Env) : Prop :=
  ∃ fact, Holds rt env fact ∧ checkBody fact code = true

theorem Active.increment {rt env id amount check persist body rt'}
    (active : Active (.inc id amount check persist body) rt env)
    (step : (persist = true ∧ rt' = rt) ∨ (persist = false ∧ ∃ v, lookupValue env id = .ok v ∧
        incValue rt v amount check = .ok rt')) :
    Active body rt' env := by
  obtain ⟨fact, h, passed⟩ := active
  rw [checkBody, Bool.and_eq_true] at passed
  refine ⟨_, ?_, passed.2⟩
  have ok := passed.1
  cases fact <;> simp only [checkInc, Bool.and_eq_true, beq_iff_eq] at ok <;> try contradiction
  obtain ⟨rfl, _⟩ := ok
  obtain ⟨v, found, bound⟩ := h
  refine ⟨v, found, ?_⟩
  rcases step with ⟨_, rfl⟩ | ⟨_, obj, got, increased⟩
  · exact bound.weaken amount
  · simp [lookupValue, found] at got
    subst obj
    exact bound.increase increased

def policy {p : ImpureProgram} (ok : check p = true) : BlockPolicy p where
  start code := checkBody .unknown code = true
  active := Active
  enter h := ⟨.unknown, trivial, h⟩
  declaration := by
    intro name decl body found code
    have pass := Array.all_eq_true'.mp ok _ (Array.mem_of_find?_eq_some found)
    rw [code] at pass
    exact pass
  binding := by
    rintro s decl body rt action ⟨fact, h, passed⟩ step
    rw [checkBody, Bool.and_eq_true] at passed
    have post := binding h passed.1 step
    have tail := passed.2
    cases action with
    | value => exact ⟨_, post, tail⟩
    | invokeName | invokeValue =>
      change afterLet fact decl = .unknown at post
      rw [post] at tail
      exact tail
  join := by
    rintro rt env decl body ⟨_, _, passed⟩
    rwa [checkBody, Bool.and_eq_true] at passed
  branch := by
    rintro rt env cs alt ⟨_, _, passed⟩ mem
    rw [checkBody, Array.all_eq_true'] at passed
    exact passed ⟨_, Array.mem_toList_iff.mp mem⟩ (by simp)
  increment := Active.increment
  remaining := by
    rintro rt env code body ⟨_, _, pass⟩ next other
    cases code <;> simp only [continuation?, Option.some.injEq] at next <;> try contradiction
    all_goals
      subst body
      simp only [checkBody] at pass
      first | contradiction | exact pass

theorem Active.guard {s : MachineState} {code : LCNF.Code .impure}
    (ctrl : s.control = .code code) (pass : Active code s.runtime s.env) : StepGuard s := by
  obtain ⟨fact, h, passed⟩ := pass
  unfold StepGuard
  rw [ctrl]
  cases code <;> try trivial
  case «let» =>
    rw [checkBody, Bool.and_eq_true] at passed
    exact letGuard h passed.1
  case inc =>
    rw [checkBody, Bool.and_eq_true] at passed
    have allowed := passed.1
    cases fact <;>
      simp only [checkInc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at allowed <;>
      try contradiction
    obtain ⟨rfl, small⟩ := allowed
    obtain ⟨v, found, bound⟩ := h
    intro l c got cell
    rw [found] at got
    cases got
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (bound.bounded cell) _) small

/-- The scan certifies every initial runtime and all arguments. No ABI facts
about the incoming environment are needed. -/
theorem guards {p : ImpureProgram} (ok : check p = true)
    (entry : Name) (args : Array Value) (runtime : RuntimeState) :
    GuardsHold (initialState p entry args runtime) := by
  intro _ s _ path _
  cases ctrl : s.control <;> try solve | simp [StepGuard, ctrl]
  rename_i code
  exact Active.guard ctrl (((policy ok).reachable path).2 code ctrl)

theorem measured_iff {program entry args runtime fuel obs value}
    (checked : check program = true)
    (source : UnifiedProgram program entry)
    (returned : obs.outcome = .returned value) :
    (∃ bytes, measuredProgram fuel program entry args runtime = some (.done obs, bytes)) ↔
      runProgram fuel validationExternals program entry args runtime = .done obs := by
  constructor
  · rintro ⟨_, metered⟩
    exact SourceMeter.run_eq metered
  · intro done
    exact (Diagnostic.returning_iff source done returned).mp
      (guards checked entry args runtime)

private theorem extendsBody (code : LCNF.Code .impure) (fact : Fact)
    (ok : Static.checkBody code = true) : checkBody fact code = true := by
  cases code <;> simp only [Static.checkBody, checkBody, Bool.and_eq_true] at ok ⊢ <;>
    try contradiction
  case «let» decl tail =>
    refine ⟨?_, extendsBody tail _ ok.2⟩
    have pass := ok.1
    unfold checkLet
    cases eq : decl.value <;> rw [eq] at pass <;> first | exact pass | contradiction
  case jp => exact ⟨extendsBody _ _ ok.1, extendsBody _ _ ok.2⟩
  case cases =>
    rw [Array.all_eq_true'] at ok ⊢
    intro alt mem
    exact extendsBody _ _ (ok alt mem)
  case dec => exact extendsBody _ _ ok
termination_by sizeOf code
decreasing_by
  all_goals subst code
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf

theorem of_static {program} (ok : Static.check program = true) : check program = true := by
  apply Array.all_eq_true'.mpr
  intro decl mem
  have pass := Array.all_eq_true'.mp ok decl mem
  cases eq : decl.value <;> rw [eq] at pass
  exact extendsBody _ _ pass

end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
