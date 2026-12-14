import FirBlueprint.Targets.PairScheduleValidation
import FirBlueprint.Targets.PairResults
import FirBlueprint.Targets.PipelineFresh

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.ImpureHygiene

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private codeBinders_rcPrefix from FirBlueprint.Targets.PipelineFresh

private theorem prefix_checks (steps : List (Bool × Nat)) (k : LCNF.Code .impure)
    (scope : Fir.LeanIR.ImpureHygiene.Scope) (contains : scope.vars.contains c = true)
    (facts : ReuseCapacityFacts) (acc : Array Name) :
    codeScoped scope (rcPrefix c steps k) = codeScoped scope k ∧
    reuseCapacitySafeCode facts (rcPrefix c steps k) = reuseCapacitySafeCode facts k ∧
    collectCachedCallsCode acc (rcPrefix c steps k) = collectCachedCallsCode acc k := by
  induction steps with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons step rest ih =>
    obtain ⟨inc, n⟩ := step
    cases inc
    · change codeScoped scope (.dec c n true false none (rcPrefix c rest k)) = _ ∧
        reuseCapacitySafeCode facts (.dec c n true false none (rcPrefix c rest k)) = _ ∧
        collectCachedCallsCode acc (.dec c n true false none (rcPrefix c rest k)) = _
      rw [codeScoped, contains, Bool.true_and, reuseCapacitySafeCode, collectCachedCallsCode]
      exact ih
    · change codeScoped scope (.inc c n true false (rcPrefix c rest k)) = _ ∧
        reuseCapacitySafeCode facts (.inc c n true false (rcPrefix c rest k)) = _ ∧
        collectCachedCallsCode acc (.inc c n true false (rcPrefix c rest k)) = _
      rw [codeScoped, contains, Bool.true_and, reuseCapacitySafeCode, collectCachedCallsCode]
      exact ih

private theorem entry_hygiene (steps : List (Bool × Nat)) :
    declHygienic (entry steps) = true := by
  have skip := (prefix_checks steps (.let applyPair (.return r))
    { vars := [c, u, p] } rfl [] #[]).1
  have eq : (entry steps).value = .code (body steps) := rfl
  have params : paramIds (entry steps).params = [u, p] := rfl
  unfold declHygienic
  simp only [eq, params, body, codeBinders, codeBinders_rcPrefix, codeScoped,
    show capture.fvarId = c from rfl, skip]
  cbv

private theorem entry_safe (steps : List (Bool × Nat)) :
    reuseCapacitySafeCode [] (body steps) = true := by
  have skip := (prefix_checks steps (.let applyPair (.return r))
    { vars := [c, u, p] } rfl [] #[]).2.1
  unfold body
  rw [reuseCapacitySafeCode]
  have start : reuseCapacityLetFacts? [] capture = some [] := rfl
  rw [start]
  exact skip.trans (by cbv)

theorem pair_cache (first : Bool) (steps : List (Bool × Nat)) :
    cachedDeclarationNames (program first steps) = #[] := by
  have skip := (prefix_checks steps (.let applyPair (.return r))
    { vars := [c, u, p] } rfl [] #[]).2.2
  have projectCode : (project first).value = .code (.return (if first then x else y)) := rfl
  have entryCode : (entry steps).value = .code (body steps) := rfl
  simp only [cachedDeclarationNames, ← Array.foldl_toList, program, List.foldl_cons, List.foldl_nil,
    projectCode, entryCode, body, collectCachedCallsCode,
    show capture.value = .pap `project #[.fvar u] from rfl, skip]
  rfl

private theorem target_valid (first : Bool) (steps : List (Bool × Nat)) :
    validateSupportedDecl (program first steps) (project first) = .ok () := by
  have kind (id : FVarId) :
      declarationParamKind? (program first steps) (project first) (param id ty) =
        some .tobject :=
    declarationParamKind?_of_return (id := if first then x else y) rfl abiKind?_tobject
  have locals : addSupportedDeclarationParams? (program first steps) (project first) =
      some [(y, .tobject), (x, .tobject)] := by
    have ps : (project first).params = #[param x ty, param y ty] := rfl
    unfold addSupportedDeclarationParams?
    rw [ps, ← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Option.bind,
      show ∀ id, abiTypeKnown (param id ty).type = true from fun _ => rfl,
      kind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have targetCode : (project first).value = .code (.return (if first then x else y)) := rfl
  simp only [validateSupportedDecl, supportedDecl, locals, targetCode, project_effective_result]
  cases first <;> cbv

private theorem entry_valid (first : Bool) (steps : List (Bool × Nat)) :
    validateSupportedDecl (program first steps) (entry steps) = .ok () := by
  have entryCode : (entry steps).value = .code (body steps) := rfl
  simp only [validateSupportedDecl, entryCode, entry_safe, supportedDecl, entry_hygiene,
    addSupportedDeclarationParams?_entry, entry_effective_result, supportedCode_body]
  cbv

/-- Count changes affect execution safety but introduce no new variable or
reuse requirement in the two-declaration validation pass. -/
theorem pair_validated (first : Bool) (steps : List (Bool × Nat)) :
    validateSupported (program first steps) = .ok () := by
  have decls : (program first steps).decls = #[project first, entry steps] := rfl
  rw [validateSupported, decls]
  simp [Array.forM, Array.foldlM, Array.foldlM.loop, target_valid, entry_valid,
    Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
