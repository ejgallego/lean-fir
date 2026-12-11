import FirBlueprint.Targets.JoinFragmentPreservation
import FirBlueprint.Targets.UnifiedInterpreterLet

/-! Replay charged unified derivations in the executable LCNF interpreter.
The interpreter retains joins after a jump. We reuse the Join fragment's
source paths to relate that growing environment to the lexical one. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (codeBinders declBinders declHygienic_binderNamesUnique BinderNamesUnique)
open FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.JoinFragment
open private validationExternals from Fir.Validation.LCNF
open private joinScope? from FirBlueprint.Contracts.UnifiedFragment
open private FirBlueprint.Targets.CoreFragment.altBindersSublist
  from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.invokeSaturated
  FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private FirBlueprint.Targets.JoinFragment.joinNames from FirBlueprint.Targets.JoinFragmentLowering
open private sourceState SourceExit SourceExit.returned SourceExit.transfer RuntimeJoins
  SourcePath SourcePath.call SourcePath.pass SourcePath.catchTransfer SourcePath.prepend
  actualJoinsExtend selectedAlternative from FirBlueprint.Targets.JoinFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment

variable {program : ImpureProgram} {entry : Name}

/-- Only two consequences of static admission are needed during replay.
Fresh binders preserve outer joins. The checker rules out empty argument
lists at internal calls, so those calls bypass the global cache. -/
private structure CheckedBody (program : ImpureProgram) (joins : JoinEnv)
    (code : LCNF.Code .impure) : Prop where
  unique : ((joins.map Prod.fst ++ codeBinders code).map FVarId.name).Nodup
  checked : ∃ locals result, checkUnifiedCode program locals joins result code = true

private theorem checkedDeclaration {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
    (src : UnifiedProgram program entry) {name : Name}
    (found : program.findDecl? name = some decl) (code : decl.value = .code body) :
    CheckedBody program [] body := by
  have member := Array.mem_of_find?_eq_some found
  constructor
  · have unique := declHygienic_binderNamesUnique
      (Array.all_eq_true'.mp src.supported.impureHygienic _ member)
    simp only [declBinders, code] at unique
    simpa [List.Nodup, List.pairwise_map, BinderNamesUnique] using unique.right_of_append
  · have h := src.declarations decl (Array.mem_toList_iff.mpr member)
    rw [checkUnifiedDecl, Bool.and_eq_true] at h
    obtain ⟨_, checked⟩ := h
    cases ann : unifiedAbi? decl.type with
    | none => simp [ann] at checked
    | some k =>
      cases params : addSupportedDeclarationParams? program decl with
      | none => simp [ann, code, params] at checked
      | some locals =>
        cases result : effectiveDeclarationResultKind? decl with
        | none => simp [ann, code, params, result] at checked
        | some kind =>
          exact ⟨locals, kind, by simpa only [ann, code, params, result, Option.any_some] using checked⟩

private theorem CheckedBody.letParts {joins decl tail}
    (h : CheckedBody program joins (.let decl tail)) :
    (∃ locals kind, checkLet program locals kind decl.value = true) ∧
      CheckedBody program joins tail := by
  obtain ⟨unique, locals, result, ok⟩ := h
  rw [checkUnifiedCode] at ok
  cases ann : unifiedAbi? decl.type with
  | none => simp [ann] at ok
  | some kind =>
    cases hk : supportedLetDeclKind? program locals decl with
    | none => simp [ann, hk] at ok
    | some k =>
      simp only [ann, hk, Option.any_some, Bool.and_eq_true] at ok
      rw [codeBinders] at unique
      exact ⟨⟨locals, kind, ok.1⟩, ((List.sublist_cons_self _ _).append_left _ |>.map FVarId.name).nodup unique,
        _, result, ok.2⟩

private theorem CheckedBody.joinParts {joins decl tail}
    (h : CheckedBody program joins (.jp decl tail)) :
    CheckedBody program ((decl.fvarId, decl) :: joins) tail ∧
      CheckedBody program joins decl.value := by
  obtain ⟨unique, locals, result, ok⟩ := h
  obtain ⟨_, enter, body⟩ := FirBlueprint.Targets.JoinFragment.joinNames unique
  simp only [checkUnifiedCode, Bool.and_eq_true] at ok
  cases scope : joinScope? locals decl with
  | none => simp [scope] at ok
  | some inside =>
    exact ⟨⟨enter, _, _, ok.2⟩, body, inside, result, by simpa only [scope, Option.any_some] using ok.1.2⟩

private def UnifiedOutcome.toJoin : UnifiedOutcome → JoinOutcome
  | .returned value => .returned value
  | .transfer label env => .transfer label env

private theorem replay {joins runtime env code final outcome bytes}
    (src : UnifiedProgram program entry)
    (execution : UnifiedExecutionBudget program joins runtime env code final outcome bytes)
    (checked : CheckedBody program joins code) (within : bytes < UInt32.size) :
    ∀ actual, RuntimeJoins joins actual →
      SourcePath program joins runtime env code final outcome.toJoin actual := by
  induction execution with
  | @ret env value _ _ _ found =>
    intro actual _
    refine ⟨1, env, actual, .yielded value, .step ?_ (.refl _), SourceExit.returned env value, fun _ _ => rfl⟩
    simp [executeStep, coreStep, sourceState, lookupValue, found]
  | @letBind _ _ _ _ _ _ _ continuation _ _ _ step _ ih =>
    intro actual agrees
    obtain ⟨_, first⟩ := step.steps src (by omega) actual continuation
    obtain ⟨_, lastEnv, lastJoins, control, next, exit, keeps⟩ :=
      ih checked.letParts.2 (by omega) actual agrees
    obtain ⟨count, ran⟩ := FirTalos.Correctness.ExecSteps.trans first next
    refine ⟨count, lastEnv, lastJoins, control, ran, exit, ?_⟩
    intro label fresh
    exact keeps label (by simp only [codeBinders, List.map_cons, List.mem_cons, not_or] at fresh; exact fresh.2)
  | cases selected body ih =>
    intro actual agrees
    obtain ⟨v, tag, looked, tagged, chosen⟩ := selected
    obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
    obtain ⟨unique, locals, result, ok⟩ := checked
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at ok
    have sub := FirBlueprint.Targets.CoreFragment.altBindersSublist mem
    rw [codeBinders] at unique
    apply SourcePath.prepend (ih ⟨((sub.append_left _).map FVarId.name).nodup unique,
      locals, result, ok.2 ⟨alt, Array.mem_toList_iff.mp mem⟩ (by simp)⟩ within actual agrees)
    · simp [executeStep, coreStep, sourceState, looked, tagged, chosen]
    · rw [codeBinders]
      exact sub
  | call binder operands found body bound _ _ calleeIH tailIH =>
    intro actual agrees
    obtain ⟨⟨_, _, admissible⟩, rest⟩ := checked.letParts
    rw [binder, checkLet, Bool.and_eq_true] at admissible
    refine SourcePath.call binder operands found body ?_ bound
      (calleeIH (checkedDeclaration src found body) (by omega) [] (fun _ _ h => h))
      (tailIH rest (by omega) actual agrees)
    rw [FirBlueprint.Targets.CoreFragment.bindParams_arity bound, FirTalos.Concrete.evalArgs_size_of_ok operands]
    simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using admissible.1
  | inc found updated _ _ ih
  | dec found updated _ ih =>
    intro actual agrees
    obtain ⟨unique, locals, result, ok⟩ := checked
    rw [checkUnifiedCode, Bool.and_eq_true] at ok
    rw [codeBinders] at unique
    apply SourcePath.prepend (ih ⟨unique, locals, result, ok.2⟩ within actual agrees)
    · simp [executeStep, coreStep, sourceState, lookupValue, found, updated]
    · rw [codeBinders]
  | jump found operands bound =>
    intro actual agrees
    refine ⟨1, _, actual, _, .step ?_ (.refl _), SourceExit.transfer _ found, fun _ _ => rfl⟩
    simp [executeStep, coreStep, sourceState, agrees _ _ found, operands, bound]
  | pass _ outward ih =>
    intro actual agrees
    apply SourcePath.pass _ (ih checked.joinParts.1 within _ (actualJoinsExtend agrees _))
    intro dest eq
    apply outward dest
    exact (show Function.Injective UnifiedOutcome.toJoin from by
      intro a b; cases a <;> cases b <;> simp [UnifiedOutcome.toJoin]) eq
  | «catch» _ _ enter body =>
    intro actual agrees
    exact SourcePath.catchTransfer checked.unique agrees
      (enter checked.joinParts.1 (by omega) _ (actualJoinsExtend agrees _))
      (body checked.joinParts.2 (by omega))

/-- Replay a returning body with its exact final runtime. The final join
environment can retain declarations that are no longer in lexical scope. -/
theorem UnifiedExecutionBudget.yields {name : Name} {decl body runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (within : bytes < UInt32.size) :
    ∃ count lastEnv lastJoins, ExecSteps validationExternals count
      { program, runtime, env, control := .code body }
      { program, runtime := final, env := lastEnv, joins := lastJoins, control := .yielded value } := by
  obtain ⟨count, destEnv, destJoins, control, steps, exit, _⟩ :=
    replay source execution (checkedDeclaration source found code) within [] (fun _ _ h => h)
  change SourceExit [] (.returned value) destEnv control at exit
  cases exit
  exact ⟨count, _, destJoins, steps⟩

/-- A finite charged derivation of an admitted declaration body produces the
predicted observable result, heap, world and ordered trace in the interpreter. -/
theorem UnifiedExecutionBudget.evaluates {name : Name} {decl body runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (within : bytes < UInt32.size) :
    ExecEvaluates validationExternals { program, runtime, env, control := .code body }
      (ReturnedObservation final value) := by
  obtain ⟨count, _, _, steps⟩ := execution.yields source found code within
  exact ⟨count, _, steps, rfl⟩

/-- Exactly saturated positive-arity calls enter the charged body without
consulting or publishing a cached global. -/
theorem UnifiedExecutionBudget.entryEvaluates {name : Name} {decl body args runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) (within : bytes < UInt32.size) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  apply FirBlueprint.Targets.NatFragment.prependStep _ (execution.evaluates source found code within)
  rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated
    (state := initialState program name args runtime) rfl found positive bound, code]
  rfl

end FirBlueprint.Targets.UnifiedFragment
