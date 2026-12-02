import Batteries.Tactic.OpenPrivate
import FirBlueprint.Contracts.UnifiedFragment

/-! The shared cache collector sees only saturated nonempty named calls in the
unified fragment. The proof covers join bodies, their continuations, and
every branch. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

private theorem foldUnchanged {α β : Type} (xs : List α) (initial : β) (step : β → α → β)
    (unchanged : ∀ x ∈ xs, step initial x = initial) :
    xs.foldl step initial = initial := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, unchanged x (by simp)]
    exact ih fun y member => unchanged y (by simp [member])

private theorem cachedCallsAlt_eq (names : Array Name) (alt : LCNF.Alt .impure) :
    collectCachedCallsAlt names alt = collectCachedCallsCode names alt.getCode := by
  cases alt with
  | alt _ _ _ impossible => nomatch impossible
  | default | ctorAlt => simp [collectCachedCallsAlt, LCNF.Alt.getCode]

open private caseBodySmaller joinBodySmaller joinScope? from FirBlueprint.Contracts.UnifiedFragment

private theorem codeCache (program : ImpureProgram) (locals : LocalKinds)
    (joins : JoinPoints) (result : AbiKind) (code : LCNF.Code .impure) (names : Array Name)
    (checked : checkUnifiedCode program locals joins result code = true) :
    collectCachedCallsCode names code = names := by
  cases equation : code <;> rw [equation] at checked
  case «return» id => exact collectCachedCallsCode_return _ _
  case «let» decl tail =>
    rw [checkUnifiedCode] at checked
    cases annotation : unifiedAbi? decl.type with
    | none => simp [annotation] at checked
    | some declared =>
      cases selected : supportedLetDeclKind? program locals decl with
      | none => simp [annotation, selected] at checked
      | some kind =>
        simp only [annotation, selected, Option.any_some, Bool.and_eq_true] at checked
        have tailCache := codeCache program _ joins result tail names checked.2
        cases source : decl.value with
        | fap target args =>
          have head := checked.1
          rw [source, checkLet, Bool.and_eq_true] at head
          have nonempty : args.isEmpty = false := by simpa using head.1
          rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ source nonempty, tailCache]
        | _ => simpa [collectCachedCallsCode, source] using tailCache
  case jp join tail =>
    rw [checkUnifiedCode] at checked
    simp only [Bool.and_eq_true] at checked
    cases scope : joinScope? locals join with
    | none => simp [scope] at checked
    | some localScope =>
      have bodyCheck := checked.1.2
      simp only [scope, Option.any_some] at bodyCheck
      have bodyCache := codeCache program localScope joins result join.value names bodyCheck
      have tailCache := codeCache program locals _ result tail names checked.2
      rw [collectCachedCallsCode, bodyCache, tailCache]
  case jmp => simp [collectCachedCallsCode]
  case cases cases =>
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at checked
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply foldUnchanged
    intro alt _
    rw [cachedCallsAlt_eq]
    exact codeCache program locals joins result alt.val.getCode names (checked.2 alt (by simp))
  case inc id amount check persist tail _ =>
    simp only [checkUnifiedCode, Bool.and_eq_true] at checked
    simpa [collectCachedCallsCode] using codeCache program locals joins result tail names checked.2
  case dec id amount check persist fields tail _ =>
    simp only [checkUnifiedCode, Bool.and_eq_true] at checked
    simpa [collectCachedCallsCode] using codeCache program locals joins result tail names checked.2
  all_goals simp [checkUnifiedCode] at checked
termination_by sizeOf code
decreasing_by
  all_goals rw [equation]
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf <;> omega

theorem unifiedCacheEmpty {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldUnchanged
  intro decl member
  cases value : decl.value with
  | extern _ => rfl
  | code code =>
    have accepted := source.declarations decl member
    rw [checkUnifiedDecl, Bool.and_eq_true] at accepted
    have body := accepted.2
    cases annotation : unifiedAbi? decl.type with
    | none => simp [annotation] at body
    | some declared =>
      cases params : addSupportedDeclarationParams? program decl with
      | none => simp [annotation, value, params] at body
      | some scope =>
        cases result : effectiveDeclarationResultKind? decl with
        | none => simp [annotation, value, params, result] at body
        | some kind =>
          simp only [annotation, value, params, result, Option.any_some] at body
          simpa only [value] using codeCache program scope [] kind code #[] body

/-- Every admitted fragment program passes the production source validation
used by `lowerSupported`. -/
theorem unifiedValidateSupported {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    validateSupported program = .ok () := by
  have supported := source.supported
  simp only [WasmSupported, supportedProgram, reuseCapacitySafeProgram, Bool.and_eq_true,
    Array.all_eq_true'] at supported
  have checked (decl : LCNF.Decl .impure) (member : decl ∈ program.decls) :
      validateSupportedDecl program decl = .ok () := by
    have shape := supported.1.1 decl member
    have capacity := supported.2 decl member
    cases value : decl.value <;>
      simp_all [validateSupportedDecl, pure, Except.pure]
  change forM program.decls (validateSupportedDecl program) = .ok ()
  rw [← Array.toArray_toList (xs := program.decls), List.forM_toArray]
  have all : ∀ decl ∈ program.decls.toList, validateSupportedDecl program decl = .ok () :=
    fun decl member => checked decl (Array.mem_toList_iff.mp member)
  generalize program.decls.toList = declarations at all ⊢
  induction declarations with
  | nil => rfl
  | cons decl tail ih =>
    change forM (decl :: tail) (validateSupportedDecl program) = .ok ()
    rw [List.forM_cons, all decl (by simp)]
    exact ih fun d member => all d (by simp [member])

end FirBlueprint.Targets.UnifiedFragment
