import FirBlueprint.Targets.UnifiedScalarFlowChain
import FirBlueprint.Targets.UnifiedNaturalAllocation

/-! Termination of a checked scalar chain starting from the fresh module
and a single physical argument. The same compiled module handles every
bit pattern of the declared kind. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

open UnboxFrame.Entry (bytes)

theorem chain_runner {p : ImpureProgram} {entry : Name} {decl : LCNF.Decl .impure}
    {param : LCNF.Param .impure} {code : LCNF.Code .impure} {k : BoxedScalarKind} {n : Nat}
    (source : UnifiedProgram p entry) (found : p.findDecl? entry = some decl)
    (body : decl.value = .code code) (params : decl.params = #[param])
    (input : declarationParameterKinds? p decl = some #[k.abiKind])
    (result : effectiveDeclarationResultKind? decl = some k.abiKind)
    (pass : chain (.scalar param.fvarId k) code = some n) :
    ∃ sym target hosts, lowerSupported p = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ x : BoxedScalar, x.kind = k → heapBase + n * bytes x ≤ wordModulus →
        ∃ rt sourceFuel index wasmFuel,
          (∀ fuel ≥ sourceFuel, runProgram fuel validationExternals p entry #[x.semanticValue] {} =
            .done (ReturnedObservation rt x.semanticValue)) ∧
          target.wasmModule.findExport entry.toString = some index ∧
          ∀ gas ≥ wasmFuel, ∃ last w,
            Wasm.run gas target.wasmModule index (initialStore sym target.wasmModule unifiedProvider)
              [physicalOfLane x.lane] hosts.env = .Success [physicalOfLane x.lane] last ∧
            last.host.failure? = none ∧ ConcreteRuntimeRel last.host.runtime w rt := by
  obtain ⟨sym, target, hosts, lowered, valid, adapted, resolved, executions⟩ :=
    unifiedNamedExecution source found body (by simp [params]) input result
  refine ⟨sym, target, hosts, lowered, valid, adapted, resolved, ?_⟩
  rintro x rfl room
  let env := bind [] param.fvarId x.semanticValue
  have bound : bindParams decl.params #[x.semanticValue] = .ok env := by rw [params]; rfl
  have held : Carries {} env x (.scalar param.fvarId x.kind) := ⟨rfl, lookup_bind_self ..⟩
  obtain ⟨rt, charged⟩ := chain_budget p x held pass
  have args (w) : ConstructorArgumentsRelated w #[x.kind.abiKind].toList
      [physicalOfLane x.lane].reverse #[x.semanticValue].toList :=
    .cons (physicalOfLane_related (x.valueRel _)) .nil
  obtain ⟨⟨sourceFuel, raw⟩, idx, exported, needed, invoke⟩ :=
    executions (physical := [physicalOfLane x.lane])
      (fresh sym target.wasmModule room) bound (args _) charged
  refine ⟨rt, sourceFuel, idx, needed, raw, exported, ?_⟩
  intro gas enough
  obtain ⟨values, last, ran, w, word, related, clean, repr, rfl⟩ := invoke gas enough
  rw [(UnboxFrame.Entry.precise repr).2] at ran
  exact ⟨last, w, ran, clean, related⟩

end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
