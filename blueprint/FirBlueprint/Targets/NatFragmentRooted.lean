import FirBlueprint.Targets.RootedExport
import FirBlueprint.Targets.NatFragmentReturning

/-! Exact selected-ABI return on the original contract's entire entry
domain. Only the successful evaluation supplies the operand meanings.
Uniform address safety is retained here and can be uninhabited. -/

open FirBlueprint.Contracts

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source

variable {p : EntryProfile program entryName} {hosts : ResolvedHosts} {name : String}

theorem selectedBody (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts) : code = p.code := by
  obtain ⟨k, _, lowered⟩ := p.lowered
  have eq := Except.ok.inj (spec.lowered.symm.trans lowered)
  have mem := Array.mem_of_getElem? spec.sourceFunctionFound
  rw [eq] at mem
  change fn ∈ #[p.symbolicFunction k] at mem
  simp at mem
  have name : spec.sourceDeclaration.name = entryName :=
    spec.sourceFunctionName.symm.trans (congrArg Fir.Wasm.Function.name mem)
  have found := spec.sourceDeclarationFound
  rw [name] at found
  have decl := Option.some.inj (found.symm.trans p.findEntry)
  have body := spec.sourceDeclarationBody
  rw [decl] at body
  exact LCNF.DeclValue.code.inj (body.symm.trans p.entryCode)

theorem bodyReady (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (evaluated : ExecEvaluates validationExternals (sourceCodeState ctx rt env code) obs)
    (returned : obs.outcome = .returned answer) :
    ConcreteStructuredReachablySourceReady program sym target hosts validationExternals
      (sourceCodeState ctx rt env code) := by
  have eq : sourceCodeState ctx rt env code = bodyState program rt env p.code := by
    simp [sourceCodeState, bodyState, spec.contextProgram, selectedBody p spec]
  rw [eq] at evaluated ⊢
  intro i current path
  exact returningReady p ⟨evaluated, answer, returned⟩ path

theorem success (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (contract : ExternalSpec) : P_success spec contract validationExternals := by
  obtain ⟨p⟩ := entryProfile source canonical
  intro _ finite space caches facts budget rt env initial w parameters entry obs value evaluated returned
  have ready : ConcreteStructuredReachablySourceReady program sym target hosts validationExternals
      (sourceCodeState ctx rt env code) := by
    intro i current path
    exact bodyReady p spec.toConcreteSupportedFunction evaluated returned path
  exact Rooted.exportReturn spec concreteStructuredReachablySourceReadyLaws finite space caches
    entry ready evaluated returned

theorem compiledSuccess (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ sym target hosts ctx body fn,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      PreservesNamedExecution program entryName target hosts ∧
      ∃ spec : ConcreteSupportedExport program ctx body sym fn target hosts entryName.toString,
        spec.sourceDeclaration.name = entryName ∧ spec.sourceResultKind = .tobject ∧
        ∀ contract, P_success spec contract validationExternals := by
  obtain ⟨_, _, _, _, _, _, lower, valid, adapt, resolve, named, spec, entry, kind, _⟩ :=
    natFragmentAdmission source canonical
  exact ⟨_, _, _, _, _, _, lower, valid, adapt, resolve, named, spec, entry, kind,
    success source canonical spec⟩

end Source

end FirBlueprint.Targets.NatFragment
