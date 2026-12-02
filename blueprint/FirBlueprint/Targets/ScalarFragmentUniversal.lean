import FirBlueprint.Targets.ScalarFragmentUniversalLowering
import FirBlueprint.Targets.ScalarFragmentPreservation

/-! The mixed scalar boundary for declaration-parameter erasure. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.ScalarFragment

open private FirBlueprint.Targets.ScalarFragment.Examples.param
  FirBlueprint.Targets.ScalarFragment.Examples.letBind
  FirBlueprint.Targets.ScalarFragment.Examples.declaration
  from FirBlueprint.Targets.ScalarFragmentLowering
open private fvarUsesOnlyAtErasedParametersAux letValueUsesOnlyAtErasedParametersAux
  namedArgsUseOnlyAtErasedParametersAux argUsesOnlyAtErasedParameterAux
  fvarForwardedToErasedParameterAux letValueForwardsToErasedParameterAux
  namedArgsForwardToErasedParameterAux parameterAcceptsErasedForwardingAux
  from Fir.Wasm.Lower

namespace FirBlueprint.Targets.ScalarFragment

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete (BoxedScalarKind)
open FirTalos.Concrete (SourceUnboxKindCompatible)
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

/-- A run of the production source interpreter, guarded at every
executed unbox. The fuel bounds the same transitions as `run`; it cannot
truncate the path to the specified observation. -/
def ScalarWellTypedTrace : Nat → MachineState → Observation → Prop
  | 0, _, _ => False
  | fuel + 1, state, observation =>
    match executeStep rejectExternals state with
    | .next next => ScalarUnboxesCompatible state ∧ ScalarWellTypedTrace fuel next observation
    | .done returned => returned = observation

theorem ScalarWellTypedTrace.run_eq {fuel : Nat} {initial : MachineState}
    {observation : Observation} (typed : ScalarWellTypedTrace fuel initial observation) :
    run fuel rejectExternals initial = .done observation := by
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
      rw [typed]

namespace Examples

theorem uint64BoxRoundTripWellTyped : WellTypedScalarProgram roundTripProgram roundTripEntry := by
  decide +kernel

theorem boolScalarBranchWellTyped : WellTypedScalarProgram boolBranchProgram boolBranchEntry := by
  decide +kernel

theorem uint64BoxRoundTripSourceTrace (value : UInt64) :
    ScalarWellTypedTrace 16
      (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 value)])
      (ReturnedObservation (roundTripRuntime value) (.scalar (.uint64 value))) := by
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
      (ReturnedObservation {} (.scalar (.uint64 (boolResult input)))) := by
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

private theorem callerErased
    (carrier : erasedParameterCarrierType LCNF.ImpureType.uint64 = true)
    (sink : erasedParameterSinkType LCNF.ImpureType.uint64 = true) :
    erasedOnlyParameter program callerDecl input = true := by
  have keep : ∀ fuel visited,
      parameterAcceptsErasedForwardingAux program fuel visited calleeDecl input = true := by
    intro fuel visited
    rw [parameterAcceptsErasedForwardingAux, show input.type = LCNF.ImpureType.uint64 from rfl, sink]
    rfl
  unfold erasedOnlyParameter
  simp only [show input.type = LCNF.ImpureType.uint64 from rfl, carrier, Bool.true_and,
    show callerDecl.value = .code callerBody from rfl]
  rw [fvarUsesOnlyAtErasedParameters, fvarForwardedToErasedParameter,
    show callerBody = .let _ (.return ⟨`result⟩) from rfl,
    fvarUsesOnlyAtErasedParametersAux, fvarForwardedToErasedParameterAux,
    fvarUsesOnlyAtErasedParametersAux, fvarForwardedToErasedParameterAux]
  simp only [letValueForwardsToErasedParameterAux,
    letValueUsesOnlyAtErasedParametersAux, namedArgsUseOnlyAtErasedParametersAux,
    namedArgsForwardToErasedParameterAux, show program.findDecl? callee = some calleeDecl from rfl]
  have referenced : argsReferenceFVar input.fvarId #[.fvar input.fvarId] = true := by decide +kernel
  rw [referenced]
  have unique : calleeDecl.params = #[input] := rfl
  rw [unique]
  have zip : ((#[input].extract 0 #[LCNF.Arg.fvar (pu := .impure) input.fvarId].size).zip
      #[LCNF.Arg.fvar (pu := .impure) input.fvarId]) = #[(input, .fvar input.fvarId)] := by
    apply Array.toList_inj.mp
    simp
  rw [zip]
  have allowed (fuel : Nat) (visited : List (Name × Name)) :
      (#[(input, LCNF.Arg.fvar (pu := .impure) input.fvarId)]).attach.all
        (fun pair => argUsesOnlyAtErasedParameterAux program fuel visited calleeDecl
          input.fvarId pair.val.1 pair.val.2) = true := by
    apply Array.all_eq_true'.mpr
    intro pair _
    have eq : pair.val = (input, .fvar input.fvarId) := by simpa using pair.property
    rw [eq, argUsesOnlyAtErasedParameterAux, keep]
    exact Bool.or_true _
  have before : sameFVar ⟨`result⟩ input.fvarId = false := rfl
  have after : sameFVar input.fvarId ⟨`result⟩ = false := rfl
  have sizes : decide (#[LCNF.Arg.fvar (pu := .impure) input.fvarId].size ≤ #[input].size) =
      true := by decide +kernel
  simp only [allowed, before, after, sizes, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, Bool.true_and, Bool.or_false]
  apply Array.any_eq_true'.mpr
  refine ⟨⟨(input, .fvar input.fvarId), by simp⟩, by simp, ?_⟩
  change (sameFVar input.fvarId input.fvarId &&
    parameterAcceptsErasedForwardingAux program _ [] calleeDecl input) = true
  rw [keep]
  rfl

private theorem calleeParameter :
    declarationParamKind? program calleeDecl input = some .uint64 := by
  have forwards : fvarForwardedToErasedParameter program input.fvarId calleeBody = false := by
    simp [fvarForwardedToErasedParameter, calleeBody, fvarForwardedToErasedParameterAux]
  have retained : erasedOnlyParameter program calleeDecl input = false := by
    simp [erasedOnlyParameter, show calleeDecl.value = .code calleeBody from rfl, forwards]
  simp [declarationParamKind?, show input.type = LCNF.ImpureType.uint64 from rfl, abiKind?_uint64, retained]

private theorem callerUnsupported
    (carrier : erasedParameterCarrierType LCNF.ImpureType.uint64 = true)
    (sink : erasedParameterSinkType LCNF.ImpureType.uint64 = true) :
    supportedDecl program callerDecl = false := by
  have param : declarationParamKind? program callerDecl input = some .erased := by
    simp [declarationParamKind?, show input.type = LCNF.ImpureType.uint64 from rfl,
      abiKind?_uint64, callerErased carrier sink]
  have locals : addSupportedDeclarationParams? program callerDecl [] =
      some [(input.fvarId, .erased)] := by
    unfold addSupportedDeclarationParams?
    rw [show callerDecl.params = [input].toArray from rfl, List.foldlM_toArray]
    simp only [List.foldlM_cons, param, show abiTypeKnown input.type = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have kinds : declarationParameterKinds? program calleeDecl = some #[.uint64] := by
    simp [declarationParameterKinds?, show calleeDecl.params = #[input] from rfl,
      Array.mapM_eq_mapM_toList, List.mapM_cons, calleeParameter]
  have argMismatch : supportedDeclarationArgumentKinds? program [(input.fvarId, .erased)]
      calleeDecl #[.fvar input.fvarId] = none := by
    simp only [supportedDeclarationArgumentKinds?,
      show calleeDecl.params = #[input] from rfl, kinds]
    cbv
  have named : supportedNamedCall program [(input.fvarId, .erased)] .uint64 callee
      #[.fvar input.fvarId] = false := by
    rw [supportedNamedCall, show program.findDecl? callee = some calleeDecl from rfl]
    cases body : calleeDecl.value <;> simp [argMismatch, body]
  have unsupported : supportedCode program [(input.fvarId, .erased)]
      (effectiveDeclarationResultKind? callerDecl) callerBody = false := by
    simp only [supportedCode, callerBody, letBind, supportedCodeWithJoins,
      supportedLetDeclKind?, show abiValueKind? ScalarAbi.uint64.type = some .uint64 from rfl,
      Bind.bind, Option.bind, named, Bool.false_eq_true, ↓reduceIte]
  simp [supportedDecl, locals, show callerDecl.value = .code callerBody from rfl, unsupported]

/-- Admission of this projection-free scalar call forces the production
carrier and sink classifications to be disjoint at the canonical UInt64 type. -/
theorem erasureClassification_of_supported (supported : WasmSupported program) :
    (erasedParameterCarrierType LCNF.ImpureType.uint64 &&
      erasedParameterSinkType LCNF.ImpureType.uint64) = false := by
  cases carrier : erasedParameterCarrierType LCNF.ImpureType.uint64 <;> simp only [Bool.false_and, Bool.true_and]
  case true =>
    cases sink : erasedParameterSinkType LCNF.ImpureType.uint64
    · rfl
    · simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
      have caller := (Array.all_eq_true'.mp supported.1.1) callerDecl (by simp [program])
      rw [callerUnsupported carrier sink] at caller
      contradiction

/-- The universal static acceptance theorem would imply a closed Boolean
equation at Lean's opaque expression-equality boundary. -/
theorem erasureClassification_of_universalSupport
    (admission : ∀ (program : ImpureProgram) (entry : Name),
      WellTypedScalarProgram program entry → WasmSupported program) :
    (erasedParameterCarrierType LCNF.ImpureType.uint64 &&
      erasedParameterSinkType LCNF.ImpureType.uint64) = false :=
  erasureClassification_of_supported (admission program entry wellTyped)

end ScalarForwarding

end FirBlueprint.Targets.ScalarFragment
