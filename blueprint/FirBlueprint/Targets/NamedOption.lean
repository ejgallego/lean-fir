import FirBlueprint.Targets.CoreFragmentUniversal
import FirBlueprint.Targets.NamedEvidence

/-! The two option branches reach the same call site through distinct
paths. Neither branch calls an external source declaration. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open Fir.LeanIR.ImpureHygiene (paramIds)
open FirBlueprint.Targets.NatFragment (objectRows)
open private validationExternals from Fir.Validation.LCNF
open private codeOf optionBodyTrace pairInfo
  from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.CoreFragment.Examples

/-- Both branches under the validating interpreter. The same terminal runtime
(including the post-allocation frontier) refines the export with any
caller suffix. Use the existing empty-stack target proof once. -/
theorem optionPairNamed :
    ∃ sym target hosts,
      lowerSupported optionPairProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ isSome : Bool,
        let rt := optionInputRuntime isSome
        let args := #[optionInput isSome]
        let value : Value := .object (.heap rt.nextLocation)
        ∃ (initial : Wasm.Store Host) (word : Word32) (n : Nat) (src : MachineState),
          CoreExportRun optionPairProgram optionPairEntry target hosts initial rt
            (optionInput isSome) word (constructorAllocationBytes pairInfo)
            (optionPairResultRuntime isSome) value ∧
          ExecSteps validationExternals (n + 1) (initialState optionPairProgram optionPairEntry args rt) src ∧
          src.runtime = optionPairResultRuntime isSome ∧ src.control = .yielded value ∧
          src.frames = [] ∧
          (∀ fuel obs, runProgram fuel validationExternals optionPairProgram optionPairEntry args rt = .done obs ↔
            n + 2 ≤ fuel ∧ obs = ReturnedObservation src.runtime value) ∧
          ∀ tail, ConcreteExportTerminatesWith hosts.env target.wasmModule optionPairEntry.toString
            initial (physicalOfLane (.word32 word) :: tail)
            (RefinedReturnPost src.runtime value .tobject tail) := by
  obtain ⟨sym, target, hosts, low, valid, adapted, resolved, executions⟩ :=
    optionPairUniversalPreservation
  have source : CoreProgram optionPairProgram optionPairEntry := by decide +kernel
  have canonical : CanonicalCoreProgram optionPairProgram := by decide +kernel
  obtain ⟨other, lowered, profile⟩ := coreFragmentLowering source canonical
  cases Except.ok.inj (low.symm.trans lowered)
  have found : optionPairProgram.findDecl? optionPairEntry = some optionPairProgram.decls[0] := rfl
  obtain ⟨fn, wasm, index, layout⟩ :=
    coreDeclarationLayout source canonical profile low adapted found
      (code := codeOf optionPairProgram.decls[0]) rfl
  have size : wasm.numParams = 1 := by
    simp [Wasm.Function.numParams, layout.params, layout.profile.params, objectRows, paramIds]
    rfl
  refine ⟨sym, target, hosts, low, valid, adapted, resolved, ?_⟩
  intro isSome rt args value
  obtain ⟨initial, word, ran⟩ := executions isSome
  obtain ⟨n, src, steps, runtime, _, _, done⟩ :=
    (optionBodyTrace isSome).entryTerminal (name := optionPairEntry)
      (decl := optionPairProgram.decls[0]) (args := #[optionInput isSome])
      rfl rfl (by decide +kernel) rfl
  obtain ⟨control, empty, obsEq, runs, suffixes⟩ :=
    namedReturn_of_entryTrace_plain (parameters := [physicalOfLane (.word32 word)])
      steps done (show (ReturnedObservation (optionPairResultRuntime isSome) value).outcome =
        .returned value from rfl)
      layout.exported layout.defined layout.found size.symm (runtime ▸ ran.targetReturns)
  rw [obsEq] at runs
  exact ⟨initial, word, n, src, ran, steps, runtime, control, empty, runs, suffixes⟩

end FirBlueprint.Targets.CoreFragment.Examples
