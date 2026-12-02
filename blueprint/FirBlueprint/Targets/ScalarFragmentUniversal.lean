import FirBlueprint.Targets.ScalarFragmentUniversalLowering
import FirBlueprint.Targets.ScalarFragmentPreservation

/-! Source trace invariants, allocation budgets, and mixed scalar admission witnesses. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.ScalarFragment

open private FirBlueprint.Targets.ScalarFragment.Examples.param
  FirBlueprint.Targets.ScalarFragment.Examples.letBind
  FirBlueprint.Targets.ScalarFragment.Examples.declaration
  from FirBlueprint.Targets.ScalarFragmentLowering
namespace FirBlueprint.Targets.ScalarFragment

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete (BoxedScalarKind boxScalarAllocationBytes constructorAllocationBytes)
open FirTalos.Concrete (SourceUnboxKindCompatible directLetAllocationCost)
open FirTalos.Correctness (ReturnedObservation)

/-- The source interpreter returns a heap box's payload without checking its
kind. At a reached unbox, require that payload's scalar constructor to agree
with the result annotation. The existing source compatibility judgment also
admits tagged operands, whose supported kinds are determined by source
unbox success. -/
def ScalarUnboxesCompatible (state : MachineState) : Prop :=
  match state.control with
  | .code (.let decl _) =>
    match decl.value with
    | .unbox id =>
      ∀ (kind : BoxedScalarKind) (object : Value),
        decl.type = kind.semanticType → lookup state.env id = some object →
          SourceUnboxKindCompatible state.runtime kind object
    | _ => True
  | _ => True

/-- A successful production interpreter run, guarded at every executed
unbox. Retain the terminal runtime itself: the returned observation only
records its heap, world and trace. -/
def ScalarWellTypedTrace : Nat → MachineState → RuntimeState → Value → Prop
  | 0, _, _, _ => False
  | fuel + 1, state, final, value =>
    match executeStep rejectExternals state with
    | .next next => ScalarUnboxesCompatible state ∧ ScalarWellTypedTrace fuel next final value
    | .done returned => state.runtime = final ∧ returned = ReturnedObservation final value

theorem ScalarWellTypedTrace.run_eq {fuel : Nat} {initial : MachineState}
    {final : RuntimeState} {value : Value} (typed : ScalarWellTypedTrace fuel initial final value) :
    run fuel rejectExternals initial = .done (ReturnedObservation final value) := by
  induction fuel generalizing initial with
  | zero => cases typed
  | succ fuel ih =>
    rw [ScalarWellTypedTrace] at typed
    rw [run]
    cases step : executeStep rejectExternals initial with
    | next next =>
      rw [step] at typed
      exact ih typed.2
    | done returned =>
      rw [step] at typed
      rw [typed.2]

/-- The conservative production allocation charge for a single source step.
Only executed lets contribute, including those in recursive callees. -/
def scalarStepAllocationBytes (state : MachineState) : Nat :=
  match state.control with
  | .code (.let decl _) => directLetAllocationCost decl
  | _ => 0

/-- Sum the allocation charges along the same bounded interpreter trace.
For a `ScalarWellTypedTrace` the result covers the complete execution. -/
def scalarTraceAllocationBytes : Nat → MachineState → Nat
  | 0, _ => 0
  | fuel + 1, state =>
    match executeStep rejectExternals state with
    | .next next => scalarStepAllocationBytes state + scalarTraceAllocationBytes fuel next
    | .done _ => 0

/-- A source prefix with its exact step count and accumulated allocation
charge. The unbox guard refers to each active source state. -/
inductive ScalarChargedPrefix : Nat → Nat → MachineState → MachineState → Prop where
  | refl (state : MachineState) : ScalarChargedPrefix 0 0 state state
  | step {count bytes : Nat} {first second last : MachineState}
      (head : executeStep rejectExternals first = .next second)
      (compatible : ScalarUnboxesCompatible first)
      (tail : ScalarChargedPrefix count bytes second last) :
      ScalarChargedPrefix (count + 1) (scalarStepAllocationBytes first + bytes) first last

theorem ScalarChargedPrefix.execSteps {count bytes : Nat} {first last : MachineState}
    (path : ScalarChargedPrefix count bytes first last) : ExecSteps rejectExternals count first last := by
  induction path with
  | refl state => exact .refl state
  | step head _ _ ih => exact .step head ih

theorem ScalarWellTypedTrace.chargedPrefix {fuel : Nat} {initial : MachineState}
    {final : RuntimeState} {value : Value} (typed : ScalarWellTypedTrace fuel initial final value) :
    ∃ count terminal, count < fuel ∧
      ScalarChargedPrefix count (scalarTraceAllocationBytes fuel initial) initial terminal ∧
      terminal.runtime = final ∧
      executeStep rejectExternals terminal = .done (ReturnedObservation final value) := by
  induction fuel generalizing initial with
  | zero => cases typed
  | succ fuel ih =>
    rw [scalarTraceAllocationBytes]
    rw [ScalarWellTypedTrace] at typed
    cases step : executeStep rejectExternals initial with
    | done returned =>
      rw [step] at typed
      exact ⟨0, initial, Nat.zero_lt_succ _, .refl initial, typed.1, by rw [step, typed.2]⟩
    | next next =>
      rw [step] at typed
      obtain ⟨count, terminal, fewer, path, runtime, returned⟩ := ih typed.2
      exact ⟨count + 1, terminal, Nat.succ_lt_succ fewer, .step step typed.1 path, runtime, returned⟩

namespace Examples

theorem uint64BoxRoundTripWellTyped : WellTypedScalarProgram roundTripProgram roundTripEntry := by
  decide +kernel

theorem boolScalarBranchWellTyped : WellTypedScalarProgram boolBranchProgram boolBranchEntry := by
  decide +kernel

theorem uint64BoxRoundTripSourceTrace (value : UInt64) :
    ScalarWellTypedTrace 16
      (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 value)])
      (roundTripRuntime value) (.scalar (.uint64 value)) := by
  cbv
  refine ⟨?_, trivial⟩
  intro kind object type found
  change LCNF.ImpureType.uint64 = kind.semanticType at type
  have lane : kind = .uint64 := by
    cases kind <;> first
      | rfl
      | exact absurd (congrArg Expr.constName! type) (by decide +kernel)
  subst kind
  have reference : some (.object (.heap 0) : Value) = some object := found
  cases reference
  exact .heap _ (.uint64 value) rfl rfl rfl rfl

theorem boolScalarBranchSourceTrace (input : Bool) :
    ScalarWellTypedTrace 8
      (initialState boolBranchProgram boolBranchEntry #[.scalar (.uint8 (boolInput input))])
      {} (.scalar (.uint64 (boolResult input))) := by
  cases input <;> cbv

theorem uint64BoxRoundTripTraceAllocation (value : UInt64) :
    scalarTraceAllocationBytes 16 (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 value)]) =
      boxScalarAllocationBytes + constructorAllocationBytes someInfo := by
  cbv

theorem boolScalarBranchTraceAllocation (input : Bool) :
    scalarTraceAllocationBytes 8
      (initialState boolBranchProgram boolBranchEntry #[.scalar (.uint8 (boolInput input))]) = 0 := by
  cases input <;> cbv

end Examples

namespace ScalarForwarding

open Examples (param letBind declaration)

def entry : Name := .num .anonymous 1

private def callee : Name := .num .anonymous 2

private def input : LCNF.Param .impure := param `input .uint64

private def calleeBody : LCNF.Code .impure := .return input.fvarId

private def callerBody : LCNF.Code .impure :=
  letBind `result .uint64 (.fap callee #[.fvar input.fvarId]) (.return ⟨`result⟩)

private def calleeDecl : LCNF.Decl .impure :=
  declaration callee #[input] .uint64 calleeBody

private def callerDecl : LCNF.Decl .impure :=
  declaration entry #[input] .uint64 callerBody

def program : ImpureProgram := ⟨#[callerDecl, calleeDecl]⟩

theorem wellTyped : WellTypedScalarProgram program entry := by decide +kernel

theorem supported : WasmSupported program :=
  scalarWasmSupported wellTyped

/-- The canonical UInt64 argument retains its scalar lane across the
production caller-to-callee forwarding analysis. -/
theorem parameterRetained :
    declarationParamKind? program callerDecl input = some .uint64 := by
  have retained := scalarParameterRetained wellTyped.toScalarProgram
    (decl := callerDecl) (by simp [program]) input
  simp [declarationParamKind?, show input.type = LCNF.ImpureType.uint64 from rfl,
    abiKind?_uint64, retained]

theorem erasureClassification_of_supported (_supported : WasmSupported program) :
    (erasedParameterCarrierType LCNF.ImpureType.uint64 &&
      erasedParameterSinkType LCNF.ImpureType.uint64) = false := rfl

theorem erasureClassification_of_universalSupport
    (_admission : ∀ (program : ImpureProgram) (entry : Name),
      WellTypedScalarProgram program entry → WasmSupported program) :
    (erasedParameterCarrierType LCNF.ImpureType.uint64 &&
      erasedParameterSinkType LCNF.ImpureType.uint64) = false := rfl

end ScalarForwarding

end FirBlueprint.Targets.ScalarFragment
