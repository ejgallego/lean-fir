import FirBlueprint.Targets.UnifiedStaticGuards
import FirBlueprint.Targets.UnboxBoundary

/-! A source-only certificate for the closed literal/box/unbox path.

The checker deliberately recognizes only a canonical UInt64 literal followed
immediately by boxing and unboxing at the same semantic type. In particular,
it never treats a parameter ABI annotation as evidence about the source value.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.KnownBox

def scalarId : FVarId := ⟨`knownBoxScalar⟩
def boxedId : FVarId := ⟨`knownBoxObject⟩
def resultId : FVarId := ⟨`knownBoxResult⟩
def inputId : FVarId := ⟨`knownBoxUnusedInput⟩
def entry : Name := `knownBoxRoundTrip

def inputParam : LCNF.Param .impure :=
  { fvarId := inputId, binderName := inputId.name,
    type := LCNF.ImpureType.tobject, borrow := false }

def scalarDecl (x : UInt64) : LCNF.LetDecl .impure :=
  { fvarId := scalarId, binderName := scalarId.name,
    type := LCNF.ImpureType.uint64, value := .lit (.uint64 x) }

def boxDecl : LCNF.LetDecl .impure :=
  { fvarId := boxedId, binderName := boxedId.name,
    type := LCNF.ImpureType.tobject,
    value := .box LCNF.ImpureType.uint64 scalarId }

def unboxDecl : LCNF.LetDecl .impure :=
  { fvarId := resultId, binderName := resultId.name,
    type := LCNF.ImpureType.uint64, value := .unbox boxedId }

structure KnownRoundTrip where
  scalar : LCNF.LetDecl .impure
  boxed : LCNF.LetDecl .impure
  result : LCNF.LetDecl .impure
  value : UInt64
  scalarType : scalar.type = LCNF.ImpureType.uint64
  scalarValue : scalar.value = .lit (.uint64 value)
  boxedType : boxed.type = LCNF.ImpureType.tobject
  boxedValue : boxed.value = .box LCNF.ImpureType.uint64 scalar.fvarId
  resultType : result.type = LCNF.ImpureType.uint64
  resultValue : result.value = .unbox boxed.fvarId

def sourceBody (spec : KnownRoundTrip) : LCNF.Code .impure :=
  .let spec.scalar <| .let spec.boxed <| .let spec.result <| .return spec.result.fvarId

def body (x : UInt64) : LCNF.Code .impure :=
  sourceBody
    { scalar := scalarDecl x, boxed := boxDecl, result := unboxDecl, value := x,
      scalarType := rfl, scalarValue := rfl, boxedType := rfl, boxedValue := rfl,
      resultType := rfl, resultValue := rfl }

def declaration (code : LCNF.Code .impure) : LCNF.Decl .impure :=
  { name := entry, type := LCNF.ImpureType.uint64, params := #[inputParam],
    levelParams := [], inlineAttr? := none, value := .code code }

def programFromBody (code : LCNF.Code .impure) : ImpureProgram := ⟨#[declaration code]⟩

def program (x : UInt64) : ImpureProgram := programFromBody (body x)

/-- Accept only an adjacent literal, box, unbox sequence with matching
semantic kinds and a return of the unboxed result. -/
def sameType (actual expected : Expr) : Bool :=
  match actual, expected with
  | .const actualName actualLevels, .const expectedName expectedLevels =>
      actualName == expectedName && actualLevels.isEmpty && expectedLevels.isEmpty
  | _, _ => false

def checkBody : LCNF.Code .impure → Bool
  | .let scalar (.let boxed (.let result (.return returned))) =>
      match scalar.value, boxed.value, result.value with
      | .lit (.uint64 _), .box boxType operand, .unbox object =>
          sameType scalar.type LCNF.ImpureType.uint64 &&
          (operand == scalar.fvarId) &&
          sameType boxed.type LCNF.ImpureType.tobject &&
          sameType boxType LCNF.ImpureType.uint64 &&
          (object == boxed.fvarId) &&
          sameType result.type LCNF.ImpureType.uint64 &&
          (returned == result.fvarId)
      | _, _, _ => false
  | _ => false

def state (p : ImpureProgram) (runtime : RuntimeState) (control : Control)
    (env : Env := []) (frames : List Frame := []) : MachineState :=
  { program := p, runtime, control, env, frames }

def scalarValue (x : UInt64) : Value := .scalar (.uint64 x)

def inputEnv (input : Value) : Env := Fir.LeanIR.Impure.bind [] inputId input

def scalarEnv (spec : KnownRoundTrip) (input : Value) : Env :=
  Fir.LeanIR.Impure.bind (inputEnv input) spec.scalar.fvarId (scalarValue spec.value)

def boxed (runtime : RuntimeState) (x : UInt64) : RuntimeState × Value :=
  (semanticBoxResult runtime (.uint64 x), .object (.heap runtime.nextLocation))

def checkedProgram (spec : KnownRoundTrip) : ImpureProgram :=
  programFromBody (sourceBody spec)

def literalState (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) runtime
    (.code (.let spec.boxed (.let spec.result (.return spec.result.fvarId))))
    (scalarEnv spec input) []

def bodyState (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) runtime (.code (sourceBody spec)) (inputEnv input) []

def boxState (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime spec.value).1
    (.code (.let spec.result (.return spec.result.fvarId)))
    (Fir.LeanIR.Impure.bind (scalarEnv spec input) spec.boxed.fvarId
      (boxed runtime spec.value).2) []

def unboxedState (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime spec.value).1
    (.code (.return spec.result.fvarId))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (scalarEnv spec input) spec.boxed.fvarId
        (boxed runtime spec.value).2)
      spec.result.fvarId (scalarValue spec.value)) []

def yieldedState (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) : MachineState :=
  state (checkedProgram spec) (boxed runtime spec.value).1
    (.yielded (scalarValue spec.value))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (scalarEnv spec input) spec.boxed.fvarId
        (boxed runtime spec.value).2)
      spec.result.fvarId (scalarValue spec.value)) []

inductive Stage (spec : KnownRoundTrip) (input : Value) : MachineState → Prop where
  | initial (runtime : RuntimeState) :
      Stage spec input (initialState (checkedProgram spec) entry #[input] runtime)
  | body (runtime : RuntimeState) : Stage spec input (bodyState spec input runtime)
  | literal (runtime : RuntimeState) : Stage spec input (literalState spec input runtime)
  | box (runtime : RuntimeState) : Stage spec input (boxState spec input runtime)
  | unboxed (runtime : RuntimeState) : Stage spec input (unboxedState spec input runtime)
  | yielded (runtime : RuntimeState) : Stage spec input (yieldedState spec input runtime)

private theorem box_eq (runtime : RuntimeState) (x : UInt64) :
    Fir.LeanIR.Impure.box runtime LCNF.ImpureType.uint64 (.scalar (.uint64 x)) =
      .ok (boxed runtime x) := by
  simpa [boxed, scalarValue, BoxedScalar.semanticValue, BoxedScalar.kind,
    BoxedScalarKind.semanticType] using
    (semanticBox_split runtime (.uint64 x))

private theorem unbox_boxed (runtime : RuntimeState) (x : UInt64) :
    Fir.LeanIR.Impure.unbox (boxed runtime x).1 LCNF.ImpureType.uint64 (boxed runtime x).2 =
      .ok (scalarValue x) := by
  simp [boxed, scalarValue, BoxedScalar.semanticValue, BoxedScalar.kind,
    BoxedScalarKind.semanticType, semanticBoxResult, semanticBoxCell,
    unbox, getLiveCell, findCell?, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem eval_box (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) :
    evalLetValue (literalState spec input runtime) spec.boxed =
      .ok ((boxed runtime spec.value).1, .value (boxed runtime spec.value).2) := by
  simp [evalLetValue, literalState, state, spec.boxedValue, lookupValue,
    inputEnv, scalarEnv, scalarValue, Fir.LeanIR.Impure.lookup, Fir.LeanIR.Impure.bind]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure]
  simp [box_eq]

private theorem eval_unbox (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) :
    evalLetValue (boxState spec input runtime) spec.result =
      .ok ((boxed runtime spec.value).1, .value (scalarValue spec.value)) := by
  simp [evalLetValue, boxState, state, spec.resultValue, spec.resultType,
    lookupValue, inputEnv, scalarEnv, scalarValue, Fir.LeanIR.Impure.lookup,
    Fir.LeanIR.Impure.bind]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure]
  simp [unbox_boxed]
  rfl

private theorem valueStep {s : MachineState} {decl : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {runtime : RuntimeState} {value : Value}
    (evaluated : evalLetValue { s with control := .code (.let decl tail) } decl =
      .ok (runtime, .value value)) :
    executeStep validationExternals { s with control := .code (.let decl tail) } =
      .next { s with runtime, env := bind s.env decl.fvarId value, control := .code tail } := by
  simp [executeStep, coreStep, evaluated]

private theorem sourceStep (spec : KnownRoundTrip) (input : Value) {before after : MachineState}
    (stage : Stage spec input before)
    (step : executeStep validationExternals before = .next after) :
    Stage spec input after := by
  cases stage with
  | initial runtime =>
      have entered : executeStep validationExternals
          (initialState (checkedProgram spec) entry #[input] runtime) =
          .next (bodyState spec input runtime) := by
        simp [executeStep, coreStep, initialState, invokeDecl, checkedProgram,
          programFromBody, declaration, sourceBody, inputParam, inputId,
          bindParams, state, bodyState, inputEnv,
          Fir.LeanIR.Program.findDecl?, Fir.LeanIR.Impure.bind]
      rw [entered] at step
      cases step
      exact .body runtime
  | body runtime =>
      have transition : executeStep validationExternals (bodyState spec input runtime) =
          .next (literalState spec input runtime) := by
        simp [executeStep, coreStep, bodyState, literalState, evalLetValue,
          sourceBody, spec.scalarValue, state, inputEnv, scalarEnv, scalarValue,
          Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.literal, Fir.LeanIR.Impure.lookup,
          lookupValue, Bind.bind, Except.bind,
          Pure.pure, Except.pure]
      rw [transition] at step
      cases step
      exact .literal runtime
  | literal runtime =>
      have transition : executeStep validationExternals (literalState spec input runtime) =
          .next (boxState spec input runtime) := by
        have := valueStep (s := literalState spec input runtime) (decl := spec.boxed)
          (tail := .let spec.result (.return spec.result.fvarId)) (eval_box spec input runtime)
        simpa [literalState, boxState, state, inputEnv, scalarEnv] using this
      rw [transition] at step
      cases step
      exact .box runtime
  | box runtime =>
      have transition : executeStep validationExternals (boxState spec input runtime) =
          .next (unboxedState spec input runtime) := by
        have := valueStep (s := boxState spec input runtime) (decl := spec.result)
          (tail := .return spec.result.fvarId) (eval_unbox spec input runtime)
        simpa [boxState, unboxedState, state, inputEnv, scalarEnv] using this
      rw [transition] at step
      cases step
      exact .unboxed runtime
  | unboxed runtime =>
      have transition : executeStep validationExternals (unboxedState spec input runtime) =
          .next (yieldedState spec input runtime) := by
        simp [executeStep, coreStep, unboxedState, yieldedState, state, inputEnv, scalarEnv, scalarValue,
          lookupValue, Fir.LeanIR.Impure.lookup, Fir.LeanIR.Impure.bind]
      rw [transition] at step
      cases step
      exact .yielded runtime
  | yielded runtime =>
      simp [executeStep, coreStep, yieldedState, state, scalarValue] at step

private theorem stage_guard (spec : KnownRoundTrip) (input : Value) {s next : MachineState}
    (stage : Stage spec input s) (step : executeStep validationExternals s = .next next) :
    StepGuard s := by
  cases stage with
  | initial _ => trivial
  | body _ =>
      simp [StepGuard, LetGuard, bodyState, state, sourceBody, spec.scalarValue]
  | literal _ =>
      simp [StepGuard, LetGuard, literalState, state, sourceBody, spec.boxedValue]
  | box runtime =>
      change LetGuard (boxState spec input runtime) spec.result
      unfold LetGuard boxState state
      rw [spec.resultValue]
      intro object found kind type
      have found' : some (boxed runtime spec.value).2 = some object := by
        simpa [lookup, Fir.LeanIR.Impure.bind, scalarEnv, inputEnv] using found
      have objectEq : object = (boxed runtime spec.value).2 := (Option.some.inj found').symm
      subst object
      have kindType : LCNF.ImpureType.uint64 = kind.semanticType :=
        spec.resultType.symm.trans type
      have kindEq : kind = .uint64 := by
        cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! kindType) (by decide +kernel)
      subst kind
      exact (FirBlueprint.Targets.UnifiedFragment.unboxCompatible_iff
        (unbox_boxed runtime spec.value)).mpr
        ⟨.uint64 spec.value, rfl, rfl⟩
  | unboxed _ => trivial
  | yielded _ => trivial

private theorem stage_of_steps (spec : KnownRoundTrip) (input : Value)
    {count : Nat} {start current : MachineState}
    (path : ExecSteps validationExternals count start current)
    (startStage : Stage spec input start) : Stage spec input current := by
  induction path with
  | refl _ => exact startStage
  | @step n first second last head tail ih =>
      exact ih (sourceStep spec input startStage head)

theorem guards (spec : KnownRoundTrip) (input : Value) (runtime : RuntimeState) :
    GuardsHold (initialState (checkedProgram spec) entry #[input] runtime) := by
  intro count current next path step
  exact stage_guard spec input (stage_of_steps spec input path (.initial runtime)) step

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

private theorem checkBody_sound {code : LCNF.Code .impure}
    (accepted : checkBody code = true) :
    ∃ spec : KnownRoundTrip, code = sourceBody spec := by
  cases code <;> try simp [checkBody] at accepted
  rename_i scalar rest
  cases rest <;> try simp [checkBody] at accepted
  rename_i boxed rest
  cases rest <;> try simp [checkBody] at accepted
  rename_i result rest
  cases rest <;> try simp [checkBody] at accepted
  rename_i returned
  cases hScalarValue : scalar.value <;> try simp [checkBody, hScalarValue] at accepted
  rename_i literal
  cases hLiteral : literal <;> try simp [checkBody, hScalarValue, hLiteral] at accepted
  rename_i x
  cases hBoxValue : boxed.value <;> try simp [checkBody, hScalarValue, hLiteral, hBoxValue] at accepted
  rename_i boxKind boxOperand _
  cases hResultValue : result.value <;> try simp [checkBody, hScalarValue, hLiteral, hBoxValue, hResultValue] at accepted
  rename_i object _
  simp [checkBody, hScalarValue, hLiteral, hBoxValue, hResultValue,
    sameType, beq_iff_eq] at accepted
  rcases accepted with
    ⟨⟨⟨⟨⟨⟨hScalarType, hOperand⟩, hBoxType⟩, hBoxKind⟩, hObject⟩,
      hResultType⟩, hReturn⟩
  have scalarTypeEq := sameType_eq hScalarType
  have boxedTypeEq := sameType_eq hBoxType
  have boxKindEq := sameType_eq hBoxKind
  have resultTypeEq := sameType_eq hResultType
  have scalarValueEq : scalar.value = .lit (.uint64 x) := by
    simpa [hLiteral] using hScalarValue
  have boxedValueEq : boxed.value = .box LCNF.ImpureType.uint64 scalar.fvarId := by
    simpa [boxKindEq, hOperand] using hBoxValue
  have resultValueEq : result.value = .unbox boxed.fvarId := by
    simpa [hObject] using hResultValue
  let spec : KnownRoundTrip :=
    { scalar := scalar, boxed := boxed, result := result, value := x,
      scalarType := scalarTypeEq, scalarValue := scalarValueEq,
      boxedType := boxedTypeEq, boxedValue := boxedValueEq,
      resultType := resultTypeEq, resultValue := resultValueEq }
  refine ⟨spec, ?_⟩
  simp [sourceBody, spec, hReturn]

/-- Every body accepted by the source checker is safe in the corresponding
one-entry program, for every object argument and starting runtime. -/
theorem checkBody_guards (code : LCNF.Code .impure)
    (accepted : checkBody code = true) (input : Value) (runtime : RuntimeState) :
    GuardsHold (initialState (programFromBody code) entry #[input] runtime) := by
  obtain ⟨spec, rfl⟩ := checkBody_sound accepted
  exact guards spec input runtime

theorem checkBody_accepts (x : UInt64) :
    checkBody (body x) = true := by
  simp [checkBody, body, sourceBody, scalarDecl, boxDecl, unboxDecl,
    scalarId, boxedId, resultId,
    sameType]

def alphaScalarId : FVarId := ⟨`unfamiliarScalar⟩
def alphaBoxedId : FVarId := ⟨`unfamiliarBoxed⟩
def alphaResultId : FVarId := ⟨`unfamiliarResult⟩

def alphaScalarDecl (x : UInt64) : LCNF.LetDecl .impure :=
  { fvarId := alphaScalarId, binderName := `differentScalarBinder,
    type := LCNF.ImpureType.uint64, value := .lit (.uint64 x) }

def alphaBoxDecl : LCNF.LetDecl .impure :=
  { fvarId := alphaBoxedId, binderName := `differentBoxBinder,
    type := LCNF.ImpureType.tobject,
    value := .box LCNF.ImpureType.uint64 alphaScalarId }

def alphaUnboxDecl : LCNF.LetDecl .impure :=
  { fvarId := alphaResultId, binderName := `differentResultBinder,
    type := LCNF.ImpureType.uint64, value := .unbox alphaBoxedId }

def alphaBody (x : UInt64) : LCNF.Code .impure :=
  .let (alphaScalarDecl x) <| .let alphaBoxDecl <|
    .let alphaUnboxDecl <| .return alphaResultId

theorem checkBody_accepts_alpha (x : UInt64) : checkBody (alphaBody x) = true := by
  simp [checkBody, alphaBody, alphaScalarDecl, alphaBoxDecl, alphaUnboxDecl,
    alphaScalarId, alphaBoxedId, alphaResultId, sameType]

/-- Arbitrary binder IDs and binder names are accepted, and the same generic
checker theorem proves their generated entries guarded. -/
theorem alphaRoundTrip_guards (x : UInt64) (input : Value) (runtime : RuntimeState) :
    GuardsHold (initialState (programFromBody (alphaBody x)) entry #[input] runtime) :=
  checkBody_guards (alphaBody x) (checkBody_accepts_alpha x) input runtime

def mismatchedBody (x : UInt64) : LCNF.Code .impure :=
  .let (scalarDecl x) <| .let boxDecl <|
    .let { unboxDecl with type := LCNF.ImpureType.uint32 } <| .return resultId

theorem unbox_check_rejects_mismatched (x : UInt64) :
    checkBody (mismatchedBody x) = false := by
  simp [checkBody, mismatchedBody, scalarDecl, boxDecl, unboxDecl, scalarId, boxedId,
    resultId, sameType]

def scalar32Decl (x : UInt32) : LCNF.LetDecl .impure :=
  { fvarId := scalarId, binderName := scalarId.name,
    type := LCNF.ImpureType.uint32, value := .lit (.uint32 x) }

def box32Decl : LCNF.LetDecl .impure :=
  { fvarId := boxedId, binderName := boxedId.name,
    type := LCNF.ImpureType.tobject,
    value := .box LCNF.ImpureType.uint32 scalarId }

/- This body boxes an actual UInt32, then asks the runtime to unbox it as
UInt64. The entry also has an unused tobject parameter; its ABI annotation
does not supply the missing scalar-kind evidence. -/
def wrongKindBody (x : UInt32) : LCNF.Code .impure :=
  .let (scalar32Decl x) <| .let box32Decl <| .let unboxDecl <| .return resultId

theorem unbox_check_rejects_wrong_kind (x : UInt32) :
    checkBody (wrongKindBody x) = false := by
  simp [checkBody, wrongKindBody, scalar32Decl, box32Decl,
    unboxDecl, scalarId, boxedId, resultId, sameType]

/- Unboxing an object parameter is outside this checker, regardless of its
source annotation; its runtime boxed kind is not known from the ABI. -/
def parameterUnboxDecl : LCNF.LetDecl .impure :=
  { fvarId := resultId, binderName := resultId.name,
    type := LCNF.ImpureType.uint64, value := .unbox inputId }

def parameterUnboxBody : LCNF.Code .impure :=
  .let parameterUnboxDecl <| .return resultId

theorem parameter_unbox_rejected :
    checkBody parameterUnboxBody = false := by
  simp [checkBody, parameterUnboxBody, parameterUnboxDecl]

/- The accepted round trip contains an unbox, which the existing blanket
static guard scan rejects. -/
theorem roundTrip_extends_static (x : UInt64) :
    checkBody (body x) = true ∧
      FirBlueprint.Targets.UnifiedFragment.Static.check (program x) = false := by
  constructor
  · exact checkBody_accepts x
  · simp [FirBlueprint.Targets.UnifiedFragment.Static.check,
      FirBlueprint.Targets.UnifiedFragment.Static.checkBody,
      FirBlueprint.Targets.UnifiedFragment.Static.checkValue,
      program, programFromBody, declaration, body, sourceBody, scalarDecl, boxDecl,
      unboxDecl, scalarId, boxedId, resultId, sameType]

end FirBlueprint.Targets.UnifiedFragment.KnownBox
