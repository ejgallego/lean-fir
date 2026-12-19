import FirBlueprint.Targets.CallEffectiveResult
import FirBlueprint.Targets.ExportResult
import FirBlueprint.Targets.InputStable
import FirBlueprint.Targets.PipelineOperands
import FirBlueprint.Targets.ReturnProjectionSafety

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A validated return of the last binding checks its actual slot
against the effective result. This also gives compatibility with the
declared result when the compiler has refined it. -/
theorem CheckedLocals.returned
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {result slot declared : AbiKind} {locals : LocalKinds} {x : FVarId}
    (h : CheckedLocals program context result (insertLocal locals x slot) (.return x))
    {entry : LCNF.Decl .impure}
    (selected : effectiveDeclarationResultKind? entry = some result)
    (annotated : abiKind? entry.type = .ok (some declared)) :
    slot.leanCompatible declared = true := by
  obtain ⟨_, actualResult, refines⟩ := effectiveDeclarationResultKind?_of_abiKind? entry annotated
  cases Option.some.inj (selected.symm.trans actualResult)
  obtain ⟨_, _, _, focus⟩ := h.focus
  obtain ⟨actual, found, compatible⟩ := focus.return_eq
  rw [Fir.Wasm.findLocalKind?_insertLocal, ite_eq_left rfl] at found
  cases Option.some.inj found
  by_cases eq : result = declared
  · rwa [← eq]
  have general : declared = .tobject := by
    simp [AbiKind.refines, eq] at refines
    exact refines.1
  exact AbiKind.leanCompatible_of_refines
    (projection_result_refines compatible refines (.inr (fun _ => general)))

/-- Classify the declared return of an exactly executed export from its
checked slot. The criterion refers only to the returned source value. -/
theorem compatible_export_iff
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {name : String}
    {initial next : Wasm.Store Host} {args tail : List Wasm.Value} {physical : Wasm.Value}
    {actual expected : AbiKind} {value : Value} {rt : RuntimeState} {w : RefinementWitness}
    (compatible : actual.leanCompatible expected = true)
    (related : ConcreteRuntimeRel next.host.runtime w rt)
    (clear : next.host.failure? = none)
    (represented : PhysicalValueRel w actual physical value)
    (done : ConcreteExportTerminatesWith env m name initial args
      (ExactReturnPost next physical tail)) :
    ConcreteExportTerminatesWith env m name initial args (RefinedReturnPost rt value expected tail) ↔
      (expected = .object → ∃ l, value = .object (.heap l)) ∧
      (expected = .tagged → ∃ n, value = .object (.tagged n)) :=
  (exact_export_post_iff done).trans
    ((represented_return_iff related clear represented).trans
      (NamedEntry.compatible_return_iff compatible represented.semanticValueAtAbi))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
