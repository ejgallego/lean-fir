import FirBlueprint.Targets.NamedSteps
import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.CallSaturation

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem invokeDecl_nullary_cache
    {s : MachineState} {name : Name} {args : Array Value}
    {d : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env}
    (hFind : s.program.findDecl? name = some d)
    (hVal : d.value = .code code)
    (hArgsEmpty : args.isEmpty = true)
    (hSize : args.size = d.params.size)
    (hBind : bindParams d.params args = .ok env) :
    invokeDecl s name args =
      .next { s with
        control := .code code
        env
        joins := []
        frames := .cache name :: s.frames } := by
  have hArgsZero : args.size = 0 := by
    simpa [Array.isEmpty] using hArgsEmpty
  have hParamsEmpty : d.params.isEmpty = true := by
    simp [Array.isEmpty, ← hSize, hArgsZero]
  have hNotLt : ¬ args.size < d.params.size := by omega
  have hExtract : args.extract 0 d.params.size = args := by
    rw [← hSize]
    simp
  have hExtra : (args.extract d.params.size args.size).isEmpty = true := by
    rw [← hSize]
    simp
  simp only [invokeDecl, hFind, hNotLt, ↓reduceIte, hExtract, hBind, hExtra,
    hParamsEmpty, hArgsEmpty, Bool.and_self, hVal]

/-- Exact characterization of when the first core step from `initialState`
directly enters a declaration body with empty joins and empty frame stack,
with no assumptions on `rt`.

Empty-argument calls either hit the global cache (yielding a value),
under-apply a positive-arity declaration (allocating a closure), or push a
`.cache` frame for a nullary declaration; over-saturated calls push an `.apply`
frame. -/
theorem coreStep_initialState_code_iff
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {args : Array Value}
    {rt : RuntimeState} {code : LCNF.Code .impure} {env : Env} :
    coreStep (initialState p name args rt) =
      .next { program := p, control := .code code, env, runtime := rt } ↔
    ∃ d, p.findDecl? name = some d ∧ d.value = .code code ∧
      0 < d.params.size ∧ bindParams d.params args = .ok env := by
  constructor
  · intro hStep
    let s : MachineState := initialState p name args rt
    let t : MachineState := { program := p, control := .code code, env, runtime := rt }
    change coreStep s = .next t at hStep
    by_cases hEmpty : args.isEmpty = true
    · exfalso
      unfold coreStep at hStep
      simp only [s, initialState, hEmpty, ↓reduceIte] at hStep
      cases hGlob : findGlobal? rt.globals name with
      | some value =>
          rw [hGlob] at hStep
          have hCtrl := congrArg MachineState.control (CoreResult.next.inj hStep)
          simp [t] at hCtrl
      | none =>
          rw [hGlob] at hStep
          obtain ⟨d, hFind, hVal, hSize, hBind, _⟩ :=
            invokeDecl_saturated_invert hStep rfl rfl
          have hCache := invokeDecl_nullary_cache hFind hVal hEmpty hSize hBind
          have hFrames :=
            congrArg MachineState.frames (CoreResult.next.inj (hStep.symm.trans hCache))
          simp [t] at hFrames
    · have hNonEmpty : args.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      have hInvoke : invokeDecl s name args = .next t := by
        simpa [coreStep, s, initialState, hNonEmpty] using hStep
      obtain ⟨d, hFind, hVal, hSize, hBind, _⟩ :=
        invokeDecl_saturated_invert hInvoke rfl rfl
      have hPos : 0 < d.params.size := by
        have hArgsNe : args.size ≠ 0 := by
          intro hZero
          exact hEmpty (by simp [Array.isEmpty, hZero])
        omega
      exact ⟨d, hFind, hVal, hPos, hBind⟩
  · rintro ⟨d, hFind, hVal, hPos, hBind⟩
    have hSize : d.params.size = args.size := (bindParams_size_eq hBind).symm
    have hArgsNonEmpty : args.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff]
      intro hEmpty
      simp [hEmpty, hSize] at hPos
    have hParamsNonEmpty : d.params.isEmpty = false := by
      rw [Array.isEmpty_eq_false_iff]
      intro hEmpty
      simp [hEmpty] at hPos
    have hNotLt : ¬ args.size < d.params.size := by omega
    have hExtract : args.extract 0 d.params.size = args := by
      rw [hSize]
      simp
    have hExtra : (args.extract d.params.size args.size).isEmpty = true := by
      rw [hSize]
      simp
    simp only [coreStep, initialState, hArgsNonEmpty, Bool.false_eq_true, ↓reduceIte,
      invokeDecl, hFind, hNotLt, hExtract, hBind, hExtra, hParamsNonEmpty, Bool.and_self, hVal]

/-- A saturated call to a positive-arity declaration enters its code
in one executable step, independently of the external implementation. -/
theorem executeStep_initialState_saturated
    {impl : ExternalImpl} {program : Fir.LeanIR.ImpureProgram} {name : Name}
    {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    {args : Array Value} {runtime : RuntimeState} {env : Env}
    (found : program.findDecl? name = some decl)
    (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) :
    executeStep impl (initialState program name args runtime) =
      .next { program, runtime, env, control := .code body } :=
  executeStep_of_coreStep_next _
    (coreStep_initialState_code_iff.mpr ⟨_, found, code, positive, bound⟩)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
