import FirBlueprint.Targets.NatFragmentAdmission

/-! Package the actual compiled entry and expose metered admissions at
arbitrary prefixes of any named source return. -/

open FirBlueprint.Targets.UnifiedFragment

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

def AdmitsReturns (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (ctx : Fir.Wasm.Context) (sym : Fir.Wasm.Module) (body : LCNF.Code .impure) (k : AbiKind) : Prop :=
  ∀ {runtime u v fuel observation result},
    runProgram fuel validationExternals program entry #[u, v] runtime = .done observation →
    observation.outcome = .returned result →
    (∀ n, runProgram n validationExternals program entry #[u, v] runtime = .done observation ↔
      advances body + 2 ≤ n) ∧
    (∃ bytes, ∀ n, measuredProgram n program entry #[u, v] runtime = some (.done observation, bytes) ↔
      advances body + 2 ≤ n) ∧
    ∀ {i current code},
      ExecSteps validationExternals i (initialState program entry #[u, v] runtime) current →
      current.control = .code code →
      ∃ price, localCharge? current = some price ∧
        ∀ facts, ConcreteStructuredCodeStepAdmission ctx sym validationExternals k facts
          current.runtime current.env price code

theorem EntryProfile.admitsReturns (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target) :
    AdmitsReturns program entryName ctx sym p.code row.sourceResultKind := by
  intro runtime u v fuel observation result done returned
  have success : Returns observation (initialState program entryName #[u, v] runtime) :=
    ⟨run_done_sound _ _ _ _ done, _, returned⟩
  obtain ⟨sites, ⟨last, steps, terminal⟩, bytes, measured⟩ := p.admitted lower row success
  have threshold (n : Nat) :
      runProgram n validationExternals program entryName #[u, v] runtime = .done observation ↔
        advances p.code + 2 ≤ n := by
    exact (SourceFuel.result_iff steps terminal).trans (and_iff_left rfl)
  refine ⟨threshold, ⟨bytes, fun n => ⟨?_, measured n⟩⟩, ?_⟩
  · intro metered
    exact (threshold n).mp (SourceMeter.run_eq metered)
  · intro i current body path here
    obtain ⟨price, cost, admitted⟩ := sites path
    rw [(p.generated lower row).1]
    exact ⟨price, cost, admitted body here⟩

theorem natFragmentAdmission (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ sym target hosts ctx body fn,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      PreservesNamedExecution program entryName target hosts ∧
      ∃ spec : ConcreteSupportedExport program ctx body sym fn target hosts entryName.toString,
        spec.sourceDeclaration.name = entryName ∧ spec.sourceResultKind = .tobject ∧
        AdmitsReturns program entryName ctx sym body spec.sourceResultKind := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨sym, target, hosts, lower, valid, adapt, resolve, preservation⟩ :=
    natFragmentCompilerPreservation source canonical
  have found : program.findDecl? p.entry.name = some p.entry := by rw [p.entryNamed]; exact p.findEntry
  have entry : abiKind? p.entry.type = .ok (some .tobject) := by
    rw [p.entryType]; exact abiKind?_tobject
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lower).mp (p.wasmSupported source))
    lower adapt resolve found p.entryCode entry
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lower adapt found p.entryCode entry
  let spec : ConcreteSupportedExport program ctx p.code sym fn target hosts entryName.toString := {
    row.toSupportedFunction root with
    exported := by
      conv => lhs; rw [← p.entryNamed]
      exact row.canonicalExport root.programNamesUnique lower adapt }
  exact ⟨_, _, _, _, _, _, lower, valid, adapt, resolve, preservation, spec, p.entryNamed,
    (p.generated lower row).1, p.admitsReturns lower row⟩

end FirBlueprint.Targets.NatFragment
