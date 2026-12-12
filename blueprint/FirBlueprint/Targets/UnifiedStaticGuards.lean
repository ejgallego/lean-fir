import FirBlueprint.Targets.UnifiedPrefixGuard

/-! A syntactic sufficient condition for all four run guards. The
invariant follows the actual machine, including saved continuations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private caseBodySmaller joinBodySmaller from FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Static

/-- Neither the scalar box check nor either Array resource test can
be required by a binding accepted here. -/
def checkValue : LCNF.LetValue .impure → Bool
  | .unbox .. => false
  | .fap name _ => name != ``Array.push && name != ``Array.get!Internal
  | _ => true

def checkBody : LCNF.Code .impure → Bool
  | .return _ | .jmp .. | .unreach .. => true
  | .let decl tail => checkValue decl.value && checkBody tail
  | .jp join tail => checkBody join.value && checkBody tail
  | .cases cs => cs.alts.attach.all fun alt => checkBody alt.val.getCode
  | .dec _ _ _ _ _ tail => checkBody tail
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
    | .code code => checkBody code
    | .extern _ => true

theorem origin_checked {program body} (checked : check program = true)
    (origin : Origin program body) : checkBody body = true := by
  induction origin with
  | declaration found code =>
    have pass := Array.all_eq_true'.mp checked _ (Array.mem_of_find?_eq_some found)
    rw [code] at pass
    exact pass
  | join _ ih =>
    rw [checkBody, Bool.and_eq_true] at ih
    exact ih.1
  | branch _ mem ih =>
    rw [checkBody, Array.all_eq_true'] at ih
    exact ih ⟨_, Array.mem_toList_iff.mp mem⟩ (by simp)
  | @tail rest code _ next ih =>
    cases code <;> simp only [continuation?, Option.some.injEq] at next <;> try contradiction
    all_goals
      subst rest
      simp only [checkBody, Bool.and_eq_true] at ih
      first | contradiction | exact ih.2 | exact ih

/-- The check covers all arguments and initial runtimes at once. -/
theorem guards {program : ImpureProgram} (checked : check program = true)
    (entry : Name) (args : Array Value) (runtime : RuntimeState) :
    GuardsHold (initialState program entry args runtime) := by
  intro _ s _ path _
  unfold StepGuard
  cases ctrl : s.control <;> try trivial
  rename_i code
  have valid := origin_checked checked ((Origin.reachable path).2 code ctrl)
  cases code <;> try trivial
  case inc => simp [checkBody] at valid
  case «let» decl tail =>
    rw [checkBody, Bool.and_eq_true] at valid
    have allowed := valid.1
    change LetGuard s decl
    unfold LetGuard
    cases val : decl.value <;> try trivial
    case unbox => simp [val, checkValue] at allowed
    case fap =>
      simp only [val, checkValue, Bool.and_eq_true, bne_iff_ne] at allowed
      intro target data values found code operands
      exact ⟨fun eq => False.elim (allowed.1 eq), fun eq => False.elim (allowed.2 eq)⟩

/-- For admitted programs passing the scan, a raw return suffices to
obtain a metered return. There is no runtime safety premise. -/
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

end FirBlueprint.Targets.UnifiedFragment.Static
