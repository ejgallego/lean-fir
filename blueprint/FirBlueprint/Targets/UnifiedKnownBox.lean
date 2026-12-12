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

def body (x : UInt64) : LCNF.Code .impure :=
  .let (scalarDecl x) <| .let boxDecl <| .let unboxDecl <| .return resultId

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
          (scalar.fvarId == scalarId) &&
          (scalar.binderName == scalarId.name) &&
          sameType scalar.type LCNF.ImpureType.uint64 &&
          (operand == scalar.fvarId) &&
          (boxed.fvarId == boxedId) &&
          (boxed.binderName == boxedId.name) &&
          sameType boxed.type LCNF.ImpureType.tobject &&
          sameType boxType LCNF.ImpureType.uint64 &&
          (object == boxed.fvarId) &&
          (result.fvarId == resultId) &&
          (result.binderName == resultId.name) &&
          sameType result.type LCNF.ImpureType.uint64 &&
          (returned == result.fvarId)
      | _, _, _ => false
  | _ => false

def checkProgramBody (code : LCNF.Code .impure) : Bool := checkBody code

theorem check_positive (x : UInt64) : checkProgramBody (body x) = true := by
  simp [checkProgramBody, body, checkBody, scalarDecl, boxDecl, unboxDecl,
    scalarId, boxedId, resultId, entry, sameType]

def state (p : ImpureProgram) (runtime : RuntimeState) (control : Control)
    (env : Env := []) (frames : List Frame := []) : MachineState :=
  { program := p, runtime, control, env, frames }

def scalarValue (x : UInt64) : Value := .scalar (.uint64 x)

def inputEnv (input : Value) : Env := Fir.LeanIR.Impure.bind [] inputId input

def scalarEnv (input : Value) (x : UInt64) : Env :=
  Fir.LeanIR.Impure.bind (inputEnv input) scalarId (scalarValue x)

def boxed (runtime : RuntimeState) (x : UInt64) : RuntimeState × Value :=
  (semanticBoxResult runtime (.uint64 x), .object (.heap runtime.nextLocation))

def literalState (input : Value) (x : UInt64) (runtime : RuntimeState) : MachineState :=
  state (program x) runtime (.code (.let boxDecl (.let unboxDecl (.return resultId))))
    (scalarEnv input x) []

def bodyState (input : Value) (x : UInt64) (runtime : RuntimeState) : MachineState :=
  state (program x) runtime (.code (body x)) (inputEnv input) []

def boxState (input : Value) (x : UInt64) (runtime : RuntimeState) : MachineState :=
  state (program x) (boxed runtime x).1 (.code (.let unboxDecl (.return resultId)))
    (Fir.LeanIR.Impure.bind (scalarEnv input x) boxedId (boxed runtime x).2) []

def unboxedState (input : Value) (x : UInt64) (runtime : RuntimeState) : MachineState :=
  state (program x) (boxed runtime x).1 (.code (.return resultId))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (scalarEnv input x) boxedId (boxed runtime x).2)
      resultId (scalarValue x))
    []

def yieldedState (input : Value) (x : UInt64) (runtime : RuntimeState) : MachineState :=
  state (program x) (boxed runtime x).1 (.yielded (scalarValue x))
    (Fir.LeanIR.Impure.bind
      (Fir.LeanIR.Impure.bind (scalarEnv input x) boxedId (boxed runtime x).2)
      resultId (scalarValue x)) []

inductive Stage (input : Value) (x : UInt64) : MachineState → Prop where
  | initial (runtime : RuntimeState) :
      Stage input x (initialState (program x) entry #[input] runtime)
  | body (runtime : RuntimeState) : Stage input x (bodyState input x runtime)
  | literal (runtime : RuntimeState) : Stage input x (literalState input x runtime)
  | box (runtime : RuntimeState) : Stage input x (boxState input x runtime)
  | unboxed (runtime : RuntimeState) : Stage input x (unboxedState input x runtime)
  | yielded (runtime : RuntimeState) : Stage input x (yieldedState input x runtime)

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

private theorem eval_box (input : Value) (x : UInt64) (runtime : RuntimeState) :
    evalLetValue (literalState input x runtime) boxDecl =
      .ok ((boxed runtime x).1, .value (boxed runtime x).2) := by
  simp [evalLetValue, literalState, state, boxDecl, lookupValue, inputEnv, scalarEnv, scalarValue,
    Fir.LeanIR.Impure.lookup, Fir.LeanIR.Impure.bind]
  simp only [Bind.bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure]
  simp [box_eq]

private theorem eval_unbox (input : Value) (x : UInt64) (runtime : RuntimeState) :
    evalLetValue (boxState input x runtime) unboxDecl =
      .ok ((boxed runtime x).1, .value (scalarValue x)) := by
  simp [evalLetValue, boxState, state, unboxDecl, lookupValue, inputEnv, scalarEnv, scalarValue,
    Fir.LeanIR.Impure.lookup, Fir.LeanIR.Impure.bind]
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

private theorem sourceStep (input : Value) (x : UInt64) {before after : MachineState}
    (stage : Stage input x before)
    (step : executeStep validationExternals before = .next after) :
    Stage input x after := by
  cases stage with
  | initial runtime =>
      have entered : executeStep validationExternals
          (initialState (program x) entry #[input] runtime) =
          .next (bodyState input x runtime) := by
        simp [executeStep, coreStep, initialState, invokeDecl, program, programFromBody,
          declaration, body, inputParam, inputId, bindParams, state, bodyState, inputEnv,
          Fir.LeanIR.Program.findDecl?, Fir.LeanIR.Impure.bind]
      rw [entered] at step
      cases step
      exact .body runtime
  | body runtime =>
      have transition : executeStep validationExternals (bodyState input x runtime) =
          .next (literalState input x runtime) := by
        simp [executeStep, coreStep, bodyState, literalState, boxState, evalLetValue, body,
          scalarDecl, boxDecl, unboxDecl, state, inputEnv, scalarEnv, scalarValue,
          Fir.LeanIR.Impure.bind, Fir.LeanIR.Impure.literal, Fir.LeanIR.Impure.lookup,
          lookupValue, Bind.bind, Except.bind,
          Pure.pure, Except.pure]
      rw [transition] at step
      cases step
      exact .literal runtime
  | literal runtime =>
      have transition : executeStep validationExternals (literalState input x runtime) =
          .next (boxState input x runtime) := by
        have := valueStep (s := literalState input x runtime) (decl := boxDecl)
          (tail := .let unboxDecl (.return resultId)) (eval_box input x runtime)
        simpa [literalState, boxState, state, inputEnv, scalarEnv, boxDecl, unboxDecl] using this
      rw [transition] at step
      cases step
      exact .box runtime
  | box runtime =>
      have transition : executeStep validationExternals (boxState input x runtime) =
          .next (unboxedState input x runtime) := by
        have := valueStep (s := boxState input x runtime) (decl := unboxDecl)
          (tail := .return resultId) (eval_unbox input x runtime)
        simpa [boxState, unboxedState, state, inputEnv, scalarEnv, unboxDecl] using this
      rw [transition] at step
      cases step
      exact .unboxed runtime
  | unboxed runtime =>
      have transition : executeStep validationExternals (unboxedState input x runtime) =
          .next (yieldedState input x runtime) := by
        simp [executeStep, coreStep, unboxedState, yieldedState, state, inputEnv, scalarEnv, scalarValue,
          lookupValue, Fir.LeanIR.Impure.lookup, Fir.LeanIR.Impure.bind]
      rw [transition] at step
      cases step
      exact .yielded runtime
  | yielded runtime =>
      simp [executeStep, coreStep, yieldedState, state, scalarValue] at step

private theorem stage_guard (input : Value) (x : UInt64) {s next : MachineState}
    (stage : Stage input x s) (step : executeStep validationExternals s = .next next) :
    StepGuard s := by
  cases stage with
  | initial _ => trivial
  | body _ => trivial
  | literal _ => trivial
  | box runtime =>
      change LetGuard (boxState input x runtime) unboxDecl
      unfold LetGuard boxState state unboxDecl
      intro object found kind type
      have found' : some (boxed runtime x).2 = some object := by
        simpa [lookup, Fir.LeanIR.Impure.bind, scalarEnv, inputEnv] using found
      have objectEq : object = (boxed runtime x).2 := (Option.some.inj found').symm
      subst object
      have kindEq : kind = .uint64 := by
        cases kind <;> first | rfl | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
      subst kind
      exact (FirBlueprint.Targets.UnifiedFragment.unboxCompatible_iff
        (unbox_boxed runtime x)).mpr
        ⟨.uint64 x, rfl, rfl⟩
  | unboxed _ => trivial
  | yielded _ => trivial

private theorem stage_of_steps (input : Value) (x : UInt64) (runtime : RuntimeState)
    {count : Nat} {start current : MachineState}
    (path : ExecSteps validationExternals count start current)
    (startStage : Stage input x start) : Stage input x current := by
  induction path with
  | refl _ => exact startStage
  | @step n first second last head tail ih =>
      exact ih (sourceStep input x startStage head)

theorem guards (input : Value) (x : UInt64) (runtime : RuntimeState) :
    GuardsHold (initialState (program x) entry #[input] runtime) := by
  intro count current next path step
  exact stage_guard input x (stage_of_steps input x runtime path (.initial runtime)) step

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
    ∃ x, code = body x := by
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
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hScalarId, hScalarName⟩, hScalarType⟩, hOperand⟩,
      hBoxId⟩, hBoxName⟩, hBoxType⟩, hBoxKind⟩, hObject⟩,
      hResultId⟩, hResultName⟩, hResultType⟩, hReturn⟩
  have hScalarTypeEq := sameType_eq hScalarType
  have hBoxTypeEq := sameType_eq hBoxType
  have hBoxKindEq := sameType_eq hBoxKind
  have hResultTypeEq := sameType_eq hResultType
  have hScalarDecl : scalar = scalarDecl x := by
    cases scalar
    simp_all [scalarDecl, scalarId, hScalarValue, hLiteral]
  have hBoxDecl : boxed = boxDecl := by
    cases boxed
    simp_all [boxDecl, boxedId, hBoxValue, hBoxTypeEq, hBoxKindEq, hOperand]
  have hResultDecl : result = unboxDecl := by
    cases result
    simp_all [unboxDecl, resultId, hResultValue, hResultTypeEq, hObject]
  have hReturn' : returned = resultId := hReturn.trans hResultId
  rw [hScalarDecl, hBoxDecl, hResultDecl, hReturn']
  exact ⟨x, by simp [body, unboxDecl, resultId]⟩

/-- Every body accepted by the source checker is safe in the corresponding
one-entry program, for every object argument and starting runtime. -/
theorem checkProgramBody_guards (code : LCNF.Code .impure)
    (accepted : checkProgramBody code = true) (input : Value) (runtime : RuntimeState) :
    GuardsHold (initialState (programFromBody code) entry #[input] runtime) := by
  obtain ⟨x, rfl⟩ := checkBody_sound accepted
  change GuardsHold (initialState (program x) entry #[input] runtime)
  exact guards input x runtime

theorem unbox_check_accepts (x : UInt64) :
    checkProgramBody (body x) = true := by
  simp [checkProgramBody, checkBody, body, scalarDecl, boxDecl, unboxDecl,
    scalarId, boxedId, resultId,
    sameType]

def mismatchedBody (x : UInt64) : LCNF.Code .impure :=
  .let (scalarDecl x) <| .let boxDecl <|
    .let { unboxDecl with type := LCNF.ImpureType.uint32 } <| .return resultId

theorem unbox_check_rejects_mismatched (x : UInt64) :
    checkProgramBody (mismatchedBody x) = false := by
  simp [checkProgramBody, checkBody, mismatchedBody, scalarDecl, boxDecl, unboxDecl, scalarId, boxedId,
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
    checkProgramBody (wrongKindBody x) = false := by
  simp [checkProgramBody, checkBody, wrongKindBody, scalar32Decl, box32Decl,
    unboxDecl, scalarId, boxedId, resultId, sameType]

/- Unboxing an object parameter is outside this checker, regardless of its
source annotation; its runtime boxed kind is not known from the ABI. -/
def parameterUnboxDecl : LCNF.LetDecl .impure :=
  { fvarId := resultId, binderName := resultId.name,
    type := LCNF.ImpureType.uint64, value := .unbox inputId }

def parameterUnboxBody : LCNF.Code .impure :=
  .let parameterUnboxDecl <| .return resultId

theorem parameter_unbox_rejected :
    checkProgramBody parameterUnboxBody = false := by
  simp [checkProgramBody, checkBody, parameterUnboxBody, parameterUnboxDecl]

/- The accepted round trip contains an unbox, which the existing blanket
static guard scan rejects. -/
theorem roundTrip_extends_static (x : UInt64) :
    checkProgramBody (body x) = true ∧
      FirBlueprint.Targets.UnifiedFragment.Static.check (program x) = false := by
  constructor
  · exact unbox_check_accepts x
  · simp [FirBlueprint.Targets.UnifiedFragment.Static.check,
      FirBlueprint.Targets.UnifiedFragment.Static.checkBody,
      FirBlueprint.Targets.UnifiedFragment.Static.checkValue,
      program, programFromBody, declaration, body, scalarDecl, boxDecl,
      unboxDecl, scalarId, boxedId, resultId, sameType]

end FirBlueprint.Targets.UnifiedFragment.KnownBox
