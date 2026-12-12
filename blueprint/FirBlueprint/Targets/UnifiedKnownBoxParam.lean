import FirBlueprint.Targets.UnifiedKnownBox

/-! A source checker for a scalar parameter flowing directly through a box
and unbox. The guard theorem requires the actual entry argument to be a
represented UInt64 scalar; its LCNF ABI annotation alone is not evidence. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Lean.Compiler.LCNF
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.KnownBox
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.KnownBoxParam

def entry : Name := `knownBoxParameterRoundTrip

structure KnownParameterRoundTrip where
  parameter : LCNF.Param .impure
  boxed : LCNF.LetDecl .impure
  result : LCNF.LetDecl .impure
  parameterType : parameter.type = LCNF.ImpureType.uint64
  boxedType : boxed.type = LCNF.ImpureType.tobject
  boxedValue : boxed.value = .box LCNF.ImpureType.uint64 parameter.fvarId
  resultType : result.type = LCNF.ImpureType.uint64
  resultValue : result.value = .unbox boxed.fvarId

def sourceBody (spec : KnownParameterRoundTrip) : LCNF.Code .impure :=
  .let spec.boxed <| .let spec.result <| .return spec.result.fvarId

def declaration (parameter : LCNF.Param .impure) (code : LCNF.Code .impure) :
    LCNF.Decl .impure :=
  { name := entry, type := LCNF.ImpureType.uint64, params := #[parameter],
    levelParams := [], inlineAttr? := none, value := .code code }

def programFromBody (parameter : LCNF.Param .impure) (code : LCNF.Code .impure) :
    ImpureProgram :=
  ⟨#[declaration parameter code]⟩

def checkedProgram (spec : KnownParameterRoundTrip) : ImpureProgram :=
  programFromBody spec.parameter (sourceBody spec)

def representedScalar (x : UInt64) : Value := .scalar (.uint64 x)

/-- Accept only an adjacent box/unbox sequence whose box operand is the
function's UInt64 scalar parameter and whose result is returned. -/
def checkParameterBody (parameter : LCNF.Param .impure) :
    LCNF.Code .impure → Bool
  | .let boxed (.let result (.return returned)) =>
      match boxed.value, result.value with
      | .box boxType operand, .unbox object =>
          sameType parameter.type LCNF.ImpureType.uint64 &&
          (operand == parameter.fvarId) &&
          sameType boxed.type LCNF.ImpureType.tobject &&
          sameType boxType LCNF.ImpureType.uint64 &&
          (object == boxed.fvarId) &&
          sameType result.type LCNF.ImpureType.uint64 &&
          (returned == result.fvarId)
      | _, _ => false
  | _ => false

def state (p : ImpureProgram) (runtime : RuntimeState) (control : Control)
    (env : Env := []) (frames : List Frame := []) : MachineState :=
  { program := p, runtime, control, env, frames }

def parameterEnv (spec : KnownParameterRoundTrip) (x : UInt64) : Env :=
  Fir.LeanIR.Impure.bind [] spec.parameter.fvarId (representedScalar x)

def boxed (runtime : RuntimeState) (x : UInt64) : RuntimeState × Value :=
  (semanticBoxResult runtime (.uint64 x), .object (.heap runtime.nextLocation))

def bodyState (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) runtime (.code (sourceBody spec))
    (parameterEnv spec x) []

def boxState (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime x).1
    (.code (.let spec.result (.return spec.result.fvarId)))
    (Fir.LeanIR.Impure.bind (parameterEnv spec x) spec.boxed.fvarId
      (boxed runtime x).2) []

def unboxedState (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime x).1
    (.code (.return spec.result.fvarId))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (parameterEnv spec x) spec.boxed.fvarId
        (boxed runtime x).2)
      spec.result.fvarId (representedScalar x)) []

def yieldedState (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime x).1
    (.yielded (representedScalar x))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (parameterEnv spec x) spec.boxed.fvarId
        (boxed runtime x).2)
      spec.result.fvarId (representedScalar x)) []

inductive Stage (spec : KnownParameterRoundTrip) (x : UInt64) :
    MachineState → Prop where
  | initial (runtime : RuntimeState) :
      Stage spec x
        (initialState (checkedProgram spec) entry #[representedScalar x] runtime)
  | body (runtime : RuntimeState) : Stage spec x (bodyState spec x runtime)
  | box (runtime : RuntimeState) : Stage spec x (boxState spec x runtime)
  | unboxed (runtime : RuntimeState) : Stage spec x (unboxedState spec x runtime)
  | yielded (runtime : RuntimeState) : Stage spec x (yieldedState spec x runtime)

private theorem box_eq (runtime : RuntimeState) (x : UInt64) :
    Fir.LeanIR.Impure.box runtime LCNF.ImpureType.uint64 (representedScalar x) =
      .ok (boxed runtime x) := by
  simpa [boxed, representedScalar, BoxedScalar.semanticValue, BoxedScalar.kind,
    BoxedScalarKind.semanticType] using
    (semanticBox_split runtime (.uint64 x))

private theorem unbox_boxed (runtime : RuntimeState) (x : UInt64) :
    Fir.LeanIR.Impure.unbox (boxed runtime x).1 LCNF.ImpureType.uint64
      (boxed runtime x).2 = .ok (representedScalar x) := by
  simp [boxed, representedScalar, BoxedScalar.semanticValue, BoxedScalar.kind,
    BoxedScalarKind.semanticType, semanticBoxResult, semanticBoxCell,
    unbox, getLiveCell, findCell?, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem eval_box (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) :
    evalLetValue (bodyState spec x runtime) spec.boxed =
      .ok ((boxed runtime x).1, .value (boxed runtime x).2) := by
  simp [evalLetValue, bodyState, state, spec.boxedValue, lookupValue,
    parameterEnv, representedScalar, Fir.LeanIR.Impure.lookup,
    Fir.LeanIR.Impure.bind]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map]
  rw [show Fir.LeanIR.Impure.box runtime LCNF.ImpureType.uint64
      (.scalar (.uint64 x)) = .ok (boxed runtime x) from by
        simpa [representedScalar] using box_eq runtime x]

private theorem eval_unbox (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) :
    evalLetValue (boxState spec x runtime) spec.result =
      .ok ((boxed runtime x).1, .value (representedScalar x)) := by
  simp [evalLetValue, boxState, state, spec.resultValue, spec.resultType,
    lookupValue, parameterEnv, representedScalar, Fir.LeanIR.Impure.lookup,
    Fir.LeanIR.Impure.bind]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map]
  simp [unbox_boxed]
  rfl

private theorem valueStep {s : MachineState} {decl : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {runtime : RuntimeState} {value : Value}
    (evaluated : evalLetValue { s with control := .code (.let decl tail) } decl =
      .ok (runtime, .value value)) :
    executeStep validationExternals { s with control := .code (.let decl tail) } =
      .next { s with runtime, env := bind s.env decl.fvarId value, control := .code tail } := by
  simp [executeStep, coreStep, evaluated]

private theorem sourceStep (spec : KnownParameterRoundTrip) (x : UInt64)
    {before after : MachineState} (stage : Stage spec x before)
    (step : executeStep validationExternals before = .next after) :
    Stage spec x after := by
  cases stage with
  | initial runtime =>
      have entered : executeStep validationExternals
          (initialState (checkedProgram spec) entry #[representedScalar x] runtime) =
          .next (bodyState spec x runtime) := by
        simp [executeStep, coreStep, initialState, invokeDecl, checkedProgram,
          programFromBody, declaration, sourceBody, bindParams, state, bodyState,
          parameterEnv, representedScalar, Fir.LeanIR.Program.findDecl?,
          Fir.LeanIR.Impure.bind]
      rw [entered] at step
      cases step
      exact .body runtime
  | body runtime =>
      have transition : executeStep validationExternals (bodyState spec x runtime) =
          .next (boxState spec x runtime) := by
        have := valueStep (s := bodyState spec x runtime) (decl := spec.boxed)
          (tail := .let spec.result (.return spec.result.fvarId))
          (eval_box spec x runtime)
        simpa [bodyState, boxState, state, parameterEnv, sourceBody] using this
      rw [transition] at step
      cases step
      exact .box runtime
  | box runtime =>
      have transition : executeStep validationExternals (boxState spec x runtime) =
          .next (unboxedState spec x runtime) := by
        have := valueStep (s := boxState spec x runtime) (decl := spec.result)
          (tail := .return spec.result.fvarId) (eval_unbox spec x runtime)
        simpa [boxState, unboxedState, state, parameterEnv] using this
      rw [transition] at step
      cases step
      exact .unboxed runtime
  | unboxed runtime =>
      have transition : executeStep validationExternals (unboxedState spec x runtime) =
          .next (yieldedState spec x runtime) := by
        simp [executeStep, coreStep, unboxedState, yieldedState, state,
          parameterEnv, representedScalar, lookupValue, Fir.LeanIR.Impure.lookup,
          Fir.LeanIR.Impure.bind]
      rw [transition] at step
      cases step
      exact .yielded runtime
  | yielded runtime =>
      simp [executeStep, coreStep, yieldedState, state, representedScalar] at step

private theorem stage_guard (spec : KnownParameterRoundTrip) (x : UInt64)
    {s next : MachineState} (stage : Stage spec x s)
    (step : executeStep validationExternals s = .next next) : StepGuard s := by
  cases stage with
  | initial _ => trivial
  | body _ => simp [StepGuard, LetGuard, bodyState, sourceBody, state, spec.boxedValue]
  | box runtime =>
      change LetGuard (boxState spec x runtime) spec.result
      unfold LetGuard boxState state
      rw [spec.resultValue]
      intro object found kind type
      have found' : some (boxed runtime x).2 = some object := by
        simpa [lookup, Fir.LeanIR.Impure.bind, parameterEnv] using found
      have objectEq : object = (boxed runtime x).2 := (Option.some.inj found').symm
      subst object
      have kindType : LCNF.ImpureType.uint64 = kind.semanticType :=
        spec.resultType.symm.trans type
      have kindEq : kind = .uint64 := by
        cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! kindType) (by decide +kernel)
      subst kind
      exact (FirBlueprint.Targets.UnifiedFragment.unboxCompatible_iff
        (unbox_boxed runtime x)).mpr ⟨.uint64 x, rfl, rfl⟩
  | unboxed _ => trivial
  | yielded _ => trivial

private theorem stage_of_steps (spec : KnownParameterRoundTrip) (x : UInt64)
    {count : Nat} {start current : MachineState}
    (path : ExecSteps validationExternals count start current)
    (startStage : Stage spec x start) : Stage spec x current := by
  induction path with
  | refl _ => exact startStage
  | @step n first second last head tail ih =>
      exact ih (sourceStep spec x startStage head)

theorem guards (spec : KnownParameterRoundTrip) (x : UInt64)
    (runtime : RuntimeState) :
    GuardsHold
      (initialState (checkedProgram spec) entry #[representedScalar x] runtime) := by
  intro count current next path step
  exact stage_guard spec x (stage_of_steps spec x path (.initial runtime)) step

private theorem sameType_eq {actual expected : Expr}
    (accepted : sameType actual expected = true) : actual = expected := by
  cases actual with
  | const actualName actualLevels =>
    cases expected with
    | const expectedName expectedLevels =>
      simp [sameType, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at accepted
      rcases accepted with ⟨⟨nameEq, rfl⟩, rfl⟩
      rw [nameEq]
    | _ => simp [sameType] at accepted
  | _ => cases expected <;> simp [sameType] at accepted

private theorem checkParameterBody_sound (parameter : LCNF.Param .impure)
    {code : LCNF.Code .impure} (accepted : checkParameterBody parameter code = true) :
    ∃ spec : KnownParameterRoundTrip,
      spec.parameter = parameter ∧ code = sourceBody spec := by
  cases code <;> simp [checkParameterBody] at accepted
  rename_i boxed rest
  cases rest <;> try simp at accepted
  rename_i result rest
  cases rest <;> simp at accepted
  rename_i returned
  cases hBoxValue : boxed.value <;> simp [hBoxValue] at accepted
  rename_i boxKind boxOperand _
  cases hResultValue : result.value <;> simp [hResultValue] at accepted
  rename_i object _
  simp [sameType] at accepted
  rcases accepted with
    ⟨⟨⟨⟨⟨⟨hParameterType, hOperand⟩, hBoxType⟩, hBoxKind⟩, hObject⟩,
      hResultType⟩, hReturn⟩
  have parameterTypeEq := sameType_eq hParameterType
  have boxedTypeEq := sameType_eq hBoxType
  have boxKindEq := sameType_eq hBoxKind
  have resultTypeEq := sameType_eq hResultType
  have boxedValueEq : boxed.value = .box LCNF.ImpureType.uint64 parameter.fvarId := by
    simpa [boxKindEq, hOperand] using hBoxValue
  have resultValueEq : result.value = .unbox boxed.fvarId := by
    simpa [hObject] using hResultValue
  let spec : KnownParameterRoundTrip :=
    { parameter := parameter, boxed := boxed, result := result,
      parameterType := parameterTypeEq, boxedType := boxedTypeEq,
      boxedValue := boxedValueEq, resultType := resultTypeEq,
      resultValue := resultValueEq }
  refine ⟨spec, rfl, ?_⟩
  simp [sourceBody, spec, hReturn]

/-- Any accepted source body is guarded when its entry receives a represented
UInt64 scalar. The checker result is independent of the target and byte budget. -/
theorem checkParameterBody_guards (parameter : LCNF.Param .impure)
    (code : LCNF.Code .impure) (accepted : checkParameterBody parameter code = true)
    (x : UInt64) (runtime : RuntimeState) :
    GuardsHold
      (initialState (programFromBody parameter code) entry #[representedScalar x] runtime) := by
  obtain ⟨spec, rfl, rfl⟩ := checkParameterBody_sound parameter accepted
  exact guards spec x runtime

def parameterId : FVarId := ⟨`unfamiliarScalarParameter⟩
def parameter : LCNF.Param .impure :=
  { fvarId := parameterId, binderName := `differentParameterBinder,
    type := LCNF.ImpureType.uint64, borrow := false }
def boxedId : FVarId := ⟨`unfamiliarParameterBox⟩
def resultId : FVarId := ⟨`unfamiliarParameterResult⟩

def boxDecl : LCNF.LetDecl .impure :=
  { fvarId := boxedId, binderName := `differentBoxBinder,
    type := LCNF.ImpureType.tobject,
    value := .box LCNF.ImpureType.uint64 parameterId }

def unboxDecl : LCNF.LetDecl .impure :=
  { fvarId := resultId, binderName := `differentResultBinder,
    type := LCNF.ImpureType.uint64, value := .unbox boxedId }

def body : LCNF.Code .impure :=
  .let boxDecl <| .let unboxDecl <| .return resultId

theorem checkParameterBody_accepts : checkParameterBody parameter body = true := by
  simp [checkParameterBody, parameter, body, boxDecl, unboxDecl,
    parameterId, boxedId, resultId, sameType]

/-- A non-static positive example: the actual argument is the scalar flowing
through the adjacent box/unbox pair, and the generic checker theorem discharges
the unbox guard on every step. -/
theorem parameterRoundTrip_guards (x : UInt64) (runtime : RuntimeState) :
    GuardsHold
      (initialState (programFromBody parameter body) entry #[representedScalar x] runtime) :=
  checkParameterBody_guards parameter body checkParameterBody_accepts x runtime

def wrongKindParameter : LCNF.Param .impure :=
  { fvarId := parameterId, binderName := `wrongKindParameter,
    type := LCNF.ImpureType.uint32, borrow := false }

def wrongKindBox : LCNF.LetDecl .impure :=
  { fvarId := boxedId, binderName := `wrongKindBox,
    type := LCNF.ImpureType.tobject,
    value := .box LCNF.ImpureType.uint32 parameterId }

def wrongKindBody : LCNF.Code .impure :=
  .let wrongKindBox <| .let unboxDecl <| .return resultId

theorem checkParameterBody_rejects_wrong_kind :
    checkParameterBody wrongKindParameter wrongKindBody = false := by
  simp [checkParameterBody, wrongKindParameter, wrongKindBody, wrongKindBox,
    unboxDecl, parameterId, boxedId, resultId, sameType]

theorem parameterRoundTrip_extends_static :
    checkParameterBody parameter body = true ∧
      FirBlueprint.Targets.UnifiedFragment.Static.check
        (programFromBody parameter body) = false := by
  constructor
  · exact checkParameterBody_accepts
  · simp [FirBlueprint.Targets.UnifiedFragment.Static.check,
      FirBlueprint.Targets.UnifiedFragment.Static.checkBody,
      FirBlueprint.Targets.UnifiedFragment.Static.checkValue,
      programFromBody, declaration, body, boxDecl, unboxDecl,
      parameterId, boxedId, resultId]

end FirBlueprint.Targets.UnifiedFragment.KnownBoxParam
