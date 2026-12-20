import FirBlueprint.Targets.NatAdd
import FirTalos.ConcreteStructuredSimulation

open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets

open Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace NatFragment.Source

def ProvidesAdd (impl : ExternalImpl) : Prop :=
  ∀ {req rt a b}, NatAddInputs req rt a b →
    impl.call req rt = .ok (semanticNaturalExternalResponse rt (a + b))

theorem provides : ProvidesAdd validationExternals :=
  fun h => (validation_natAdd h).1

end NatFragment.Source

/-- A validation call fixes the response and price for every implementation
satisfying the addition law. The argument and result ABI checks remain explicit. -/
theorem natAdd_admission {impl : ExternalImpl}
    (provider : NatFragment.Source.ProvidesAdd impl)
    {context : Fir.Wasm.Context} {before after : RuntimeState} {env : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure} {value : Value}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    (site : ExternalCallShape context validationExternals before env decl after value)
    {left right : Nat}
    (inputs : NatAddInputs
      (declarationExternalRequest site.declaration site.semanticArgs) before left right)
    (resultKind : site.resultKind = .tobject)
    (argumentKinds : site.parameterKinds = site.argumentKinds) :
    PureNaturalExternalSupported context impl before env
      decl continuation after value (naturalAllocationBytes (left + right)) := by
  have called := (validation_natAdd inputs).1
  have response : site.response = semanticNaturalExternalResponse before (left + right) :=
    Except.ok.inj (site.semanticCalled.symm.trans called)
  have declarationName : site.declaration.name = site.name := by
    have matching := (Array.find?_eq_some_iff_getElem.mp site.declarationFound).1
    simpa [Fir.LeanIR.Program.findDecl?] using matching
  have name : site.name = ``Nat.add := declarationName.symm.trans inputs.1
  exact .intro site.name site.args site.rawArgumentCode site.argumentCode
    site.argumentKinds site.semanticArgs site.declaration (left + right)
    site.valueEq (by simpa [name] using PureNaturalExternalName.natAdd)
    site.nonempty site.declarationFound site.declarationExternal
    (by simpa [resultKind] using site.valueKind)
    site.argumentsCompiled site.declarationArgumentsCompiled site.argumentsEvaluated
    (by simpa [resultKind, argumentKinds] using site.parameterSignature)
    (by simpa [resultKind] using site.resultCompiled) (provider inputs)
    (by simpa [response] using site.nextRuntimeEq)
    (by simpa [response] using site.sourceValueEq) rfl

/-- An actual successful Nat.add call already supplies the natural-argument
domain. Recover its operands and exact allocation cost before applying the
existing production admission constructor. The call-shape and ABI-alignment
premises remain; this does not establish successful calls from static syntax. -/
theorem validation_natAdd_admission_of_call
    {context : Fir.Wasm.Context} {before after : RuntimeState} {env : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure} {value : Value}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    (site : ExternalCallShape context validationExternals before env decl after value)
    (name : site.name = ``Nat.add)
    (resultKind : site.resultKind = .tobject)
    (argumentKinds : site.parameterKinds = site.argumentKinds) :
    ∃ left right,
      NatAddInputs (declarationExternalRequest site.declaration site.semanticArgs)
        before left right ∧
      PureNaturalExternalSupported context validationExternals before env
        decl continuation after value (naturalAllocationBytes (left + right)) := by
  have declarationName : site.declaration.name = site.name := by
    have matching := (Array.find?_eq_some_iff_getElem.mp site.declarationFound).1
    simpa [Fir.LeanIR.Program.findDecl?] using matching
  have requestName :
      (declarationExternalRequest site.declaration site.semanticArgs).name = ``Nat.add :=
    declarationName.trans name
  obtain ⟨left, right, inputs, _⟩ :=
    (validation_natAdd_iff requestName).mp site.semanticCalled
  exact ⟨left, right, inputs,
    natAdd_admission NatFragment.Source.provides site inputs resultKind argumentKinds⟩

end FirBlueprint.Targets
