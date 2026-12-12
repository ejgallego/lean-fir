import FirBlueprint.Targets.UnifiedInversion
import FirBlueprint.Targets.UnifiedInterpreterLet

/-! Replay charged unified derivations in the executable LCNF interpreter.
The interpreter retains joins after a jump. We use the Join fragment's
visibility relation to compare that growing environment to the lexical one. -/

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
open private SourceExit SourceExit.returned SourceExit.transfer RuntimeJoins
  actualJoinsExtend selectedAlternative fvarId_eq_of_name_eq from FirBlueprint.Targets.JoinFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment

variable {program : ImpureProgram} {entry : Name}

/-- Only two consequences of static admission are needed during replay.
Fresh binders preserve outer joins. The checker rules out empty argument
lists at internal calls, so those calls bypass the global cache. -/
structure CheckedBody (program : ImpureProgram) (joins : JoinEnv)
    (code : LCNF.Code .impure) : Prop where
  unique : ((joins.map Prod.fst ++ codeBinders code).map FVarId.name).Nodup
  checked : ∃ locals result, checkUnifiedCode program locals joins result code = true

theorem checkedDeclaration {decl : LCNF.Decl .impure} {body : LCNF.Code .impure}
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

theorem CheckedBody.letParts {joins decl tail}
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

theorem CheckedBody.joinParts {joins decl tail}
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

open FirBlueprint.Targets.SourceMeter
open Recovery (atControl outerJoins)

private abbrev Path := ChargedSteps validationExternals LocalCharge

private theorem freeStep {s t u n cost}
    (head : executeStep validationExternals s = .next t)
    (free : LocalCharge s 0) (tail : Path n cost t u) : Path (n + 1) cost s u := by
  simpa only [Nat.zero_add] using ChargedSteps.step head free tail

private def Replay (program : ImpureProgram) (joins : JoinEnv) (runtime : RuntimeState)
    (env : Env) (code : LCNF.Code .impure) (final : RuntimeState) (outcome : UnifiedOutcome)
    (bytes : Nat) (actual : JoinEnv) (frames : List Frame) : Prop :=
  CanReplay bytes (atControl program runtime env actual frames (.code code)) →
  ∃ count lastEnv lastJoins control,
    Path count bytes (atControl program runtime env actual frames (.code code))
      (atControl program final lastEnv lastJoins frames control) ∧
    SourceExit joins outcome.toJoin lastEnv control ∧ RuntimeJoins joins lastJoins

private theorem Replay.prepend {joins runtime env code final outcome bytes actual frames next tail}
    (rest : Replay program joins next env tail final outcome bytes actual frames)
    (step : executeStep validationExternals (atControl program runtime env actual frames (.code code)) =
      .next (atControl program next env actual frames (.code tail)))
    (free : LocalCharge (atControl program runtime env actual frames (.code code)) 0) :
    Replay program joins runtime env code final outcome bytes actual frames := by
  intro allowed
  obtain ⟨_, _, _, _, path, exit, visible⟩ := rest (allowed.advance step)
  exact ⟨_, _, _, _, freeStep step free path, exit, visible⟩

private theorem replayCall {joins runtime env middle value calleeEnv body tail result
    args values actual frames calleeBytes tailBytes final}
    {decl : LCNF.LetDecl .impure} {target : LCNF.Decl .impure}
    (binder : decl.value = .fap target.name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? target.name = some target)
    (code : target.value = .code body) (positive : 0 < target.params.size)
    (bound : bindParams target.params values = .ok calleeEnv)
    (callee : ∀ stack, Replay program [] runtime calleeEnv body middle (.returned value) calleeBytes [] stack)
    (cont : Replay program joins middle (bind env decl.fvarId value) tail final result tailBytes actual frames) :
    Replay program joins runtime env (.let decl tail) final result (calleeBytes + tailBytes) actual frames := by
  intro allowed
  let pending := Frame.bind decl.fvarId tail env actual :: frames
  let staged := atControl program runtime env actual pending (.invokeName target.name values)
  have push : executeStep validationExternals
      (atControl program runtime env actual frames (.code (.let decl tail))) = .next staged := by
    simp [executeStep, coreStep, evalLetValue, binder, operands, pushBindFrame, pending,
      atControl, staged, Bind.bind, Except.bind, pure, Except.pure]
  have enter : executeStep validationExternals staged =
      .next (atControl program runtime calleeEnv [] pending (.code body)) := by
    rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated
      (state := staged) rfl found positive bound, code]
  have inside := (allowed.advance push).advance enter
  obtain ⟨k, calleeLast, calleeJoins, control, path, exit, _⟩ := callee pending (inside.reduce (by omega))
  change SourceExit [] (.returned value) calleeLast control at exit
  cases exit
  obtain ⟨n, lastEnv, lastJoins, last, rest, out, agree⟩ :=
    cont (((inside.after path.execSteps).reduce (by omega)).advance rfl)
  refine ⟨(k + (n + 1)) + 1 + 1, lastEnv, lastJoins, last,
    freeStep push ?_ (freeStep enter rfl (path.trans (freeStep rfl rfl rest))), out, agree⟩
  simp [LocalCharge, LetCharge, binder, found, code]

private theorem replay {joins runtime env code final outcome bytes}
    (src : UnifiedProgram program entry)
    (execution : UnifiedExecutionBudget program joins runtime env code final outcome bytes)
    (checked : CheckedBody program joins code) :
    ∀ actual, RuntimeJoins joins actual →
      ∀ frames, Replay program joins runtime env code final outcome bytes actual frames := by
  induction execution with
  | @ret env value _ _ _ found =>
    intro actual agrees frames _
    refine ⟨1, env, actual, .yielded value, .step ?_ rfl (.refl _), SourceExit.returned env value, agrees⟩
    simp [executeStep, coreStep, lookupValue, found]
  | @letBind _ _ _ _ _ _ _ continuation _ _ _ step _ ih =>
    intro actual agrees frames allowed
    obtain ⟨_, first⟩ := step.chargedStepsUnder src actual continuation frames (allowed.reduce (by omega))
    obtain ⟨_, lastEnv, lastJoins, control, next, exit, keeps⟩ :=
      ih checked.letParts.2 actual agrees frames
        ((allowed.after first.execSteps).reduce (by omega))
    exact ⟨_, lastEnv, lastJoins, control, first.trans next, exit, keeps⟩
  | cases selected body ih =>
    intro actual agrees frames
    obtain ⟨v, tag, looked, tagged, chosen⟩ := selected
    obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
    obtain ⟨unique, locals, result, ok⟩ := checked
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at ok
    have sub := FirBlueprint.Targets.CoreFragment.altBindersSublist mem
    rw [codeBinders] at unique
    refine Replay.prepend (ih ⟨((sub.append_left _).map FVarId.name).nodup unique, locals, result,
        ok.2 ⟨alt, Array.mem_toList_iff.mp mem⟩ (by simp)⟩ actual agrees frames) ?_ rfl
    simp [executeStep, coreStep, looked, tagged, chosen]
  | call binder operands found body bound _ _ calleeIH tailIH =>
    intro actual agrees frames
    obtain ⟨⟨_, _, admissible⟩, rest⟩ := checked.letParts
    rw [binder, checkLet, Bool.and_eq_true] at admissible
    refine replayCall binder operands found body ?_ bound
      (calleeIH (checkedDeclaration src found body) [] (fun _ _ h => h))
      (tailIH rest actual agrees frames)
    rw [FirBlueprint.Targets.CoreFragment.bindParams_arity bound, FirTalos.Concrete.evalArgs_size_of_ok operands]
    simpa [Array.isEmpty, Nat.pos_iff_ne_zero] using admissible.1
  | inc found updated headroom _ ih
  | dec found updated _ ih =>
    intro actual agrees frames
    obtain ⟨unique, locals, result, ok⟩ := checked
    rw [checkUnifiedCode, Bool.and_eq_true] at ok
    rw [codeBinders] at unique
    refine Replay.prepend (ih ⟨unique, locals, result, ok.2⟩ actual agrees frames) ?_ ?_
    · simp [executeStep, coreStep, lookupValue, found, updated]
    · first | rfl | simpa [LocalCharge, found] using headroom
  | jump found operands bound =>
    intro actual agrees frames _
    refine ⟨1, _, actual, _, .step ?_ rfl (.refl _), SourceExit.transfer _ found, agrees⟩
    simp [executeStep, coreStep, agrees _ _ found, operands, bound]
  | pass _ outward ih =>
    intro actual agrees frames allowed
    obtain ⟨n, lastEnv, lastJoins, control, steps, exit, keeps⟩ :=
      ih checked.joinParts.1 _ (actualJoinsExtend agrees _) frames (allowed.advance rfl)
    refine ⟨n + 1, lastEnv, lastJoins, control, freeStep rfl rfl steps, ?_,
      outerJoins (FirBlueprint.Targets.JoinFragment.joinNames checked.unique).1 keeps⟩
    have out : ∀ dest, _ ≠ JoinOutcome.transfer _ dest := fun dest eq =>
      outward dest ((show Function.Injective UnifiedOutcome.toJoin from by
        intro a b; cases a <;> cases b <;> simp [UnifiedOutcome.toJoin]) eq)
    generalize UnifiedOutcome.toJoin _ = result at exit out ⊢
    cases exit with
    | returned => exact SourceExit.returned _ _
    | @transfer label target env found =>
      refine SourceExit.transfer _ ?_
      simp only [Fir.LeanIR.Impure.findJoinPoint?] at found
      split at found
      · rename_i same
        exact False.elim (out lastEnv (by rw [fvarId_eq_of_name_eq (beq_iff_eq.mp same)]))
      · exact found
  | «catch» _ _ enter body =>
    intro actual agrees frames allowed
    obtain ⟨n, nextEnv, nextJoins, control, steps, exit, keeps⟩ :=
      enter checked.joinParts.1 _ (actualJoinsExtend agrees _) frames
        ((allowed.reduce (by omega)).advance rfl)
    cases exit with
    | transfer _ found =>
      simp [Fir.LeanIR.Impure.findJoinPoint?] at found
      cases found
      obtain ⟨m, _, _, _, cont, last, visible⟩ :=
        body checked.joinParts.2 _
          (outerJoins (FirBlueprint.Targets.JoinFragment.joinNames checked.unique).1 keeps) frames
          (((allowed.reduce (by omega)).advance rfl).after steps.execSteps)
      exact ⟨n + m + 1, _, _, _, freeStep rfl rfl (steps.trans cont), last, visible⟩

/-- Replay gives the exact sum of the charges of the interpreter steps,
including the operations in nested calls. -/
theorem UnifiedExecutionBudget.chargedYieldsUnder {name : Name} {decl body runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (frames : List Frame)
    (allowed : CanReplay bytes { program, runtime, env, frames, control := .code body }) :
    ∃ count lastEnv lastJoins, ChargedSteps validationExternals LocalCharge count bytes
      { program, runtime, env, frames, control := .code body }
      { program, runtime := final, env := lastEnv, joins := lastJoins, frames, control := .yielded value } := by
  obtain ⟨count, destEnv, destJoins, control, steps, exit, _⟩ :=
    replay source execution (checkedDeclaration source found code) [] (fun _ _ h => h) frames allowed
  change SourceExit [] (.returned value) destEnv control at exit
  cases exit
  exact ⟨count, _, destJoins, steps⟩

/-- Replay gives the exact sum of the charges of the interpreter steps,
including the operations in nested calls. -/
theorem UnifiedExecutionBudget.chargedYields {name : Name} {decl body runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (within : bytes < UInt32.size) (frames : List Frame) :
    ∃ count lastEnv lastJoins, ChargedSteps validationExternals LocalCharge count bytes
      { program, runtime, env, frames, control := .code body }
      { program, runtime := final, env := lastEnv, joins := lastJoins, frames, control := .yielded value } :=
  execution.chargedYieldsUnder source found code frames (.inl within)

/-- Replay a returning body with its exact final runtime. The final join
environment can retain declarations that are no longer in lexical scope. -/
theorem UnifiedExecutionBudget.yields {name : Name} {decl body runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (within : bytes < UInt32.size) :
    ∃ count lastEnv lastJoins, ExecSteps validationExternals count
      { program, runtime, env, control := .code body }
      { program, runtime := final, env := lastEnv, joins := lastJoins, control := .yielded value } := by
  obtain ⟨count, env, joins, steps⟩ := execution.chargedYields source found code within []
  exact ⟨count, env, joins, steps.execSteps⟩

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
theorem UnifiedExecutionBudget.entryChargedUnder {name : Name} {decl body args runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (allowed : CanReplay bytes (initialState program name args runtime)) :
    ∃ count last, ChargedSteps validationExternals LocalCharge count bytes
      (initialState program name args runtime) last ∧
      executeStep validationExternals last = .done (ReturnedObservation final value) := by
  have enter : executeStep validationExternals (initialState program name args runtime) =
      .next { program, runtime, env, control := .code body } := by
    rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated
      (state := initialState program name args runtime) rfl found positive bound, code]
    rfl
  obtain ⟨count, _, _, steps⟩ := execution.chargedYieldsUnder source found code [] (allowed.advance enter)
  exact ⟨count + 1, _, freeStep enter rfl steps, rfl⟩

/-- Exactly saturated positive-arity calls enter the charged body without
consulting or publishing a cached global. -/
theorem UnifiedExecutionBudget.entryCharged {name : Name} {decl body args runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) (within : bytes < UInt32.size) :
    ∃ count last, ChargedSteps validationExternals LocalCharge count bytes
      (initialState program name args runtime) last ∧
      executeStep validationExternals last = .done (ReturnedObservation final value) :=
  execution.entryChargedUnder source found code positive bound (.inl within)

/-- Named evaluation after forgetting the per-step charges. -/
theorem UnifiedExecutionBudget.entryEvaluates {name : Name} {decl body args runtime env final value bytes}
    (execution : UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes)
    (source : UnifiedProgram program entry) (found : program.findDecl? name = some decl)
    (code : decl.value = .code body) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env) (within : bytes < UInt32.size) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  obtain ⟨count, last, steps, finish⟩ := execution.entryCharged source found code positive bound within
  exact ⟨count, last, steps.execSteps, finish⟩

end FirBlueprint.Targets.UnifiedFragment
