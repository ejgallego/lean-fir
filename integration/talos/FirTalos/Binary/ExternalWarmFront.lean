import FirTalos.Binary.RoutedLayout
import FirTalos.Binary.ExternalNameFinish

set_option autoImplicit false

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports
open FirTalos.Renaming
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport

/-- A prepared module's initializer names are either source definitions or
source externals. Hierarchical external names cannot be flat linker helpers. -/
theorem prepared_initializer_not_helper_hier {m : Mod}
    (valid : validateModule (BinaryNames.prepare m) = .ok ())
    (hier : ∀ n ∈ Renaming.externals m, ¬FirTalos.Binary.ExternalNames.Flat n)
    {x : Name} (mem : x ∈ (BinaryNames.prepare m).initializers) : ¬Helper x := by
  obtain ⟨_, signature⟩ := Renaming.initializers_known valid x (by simpa using mem)
  have declared := Renaming.declared_of_signature signature
  rcases List.mem_append.mp declared with external | definition
  · have known : x ∈ Renaming.externals m := by
      rw [Renaming.prepare_eq, Renaming.externals_ren] at external
      exact external
    intro helper
    obtain ⟨s, eq, _⟩ := helper
    exact (hier x known) ⟨s, eq⟩
  · unfold Renaming.defined at definition
    rw [BinaryNames.prepare_definitions] at definition
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp definition
    exact FirTalos.Binary.CompiledEntry.binaryName_not_helper n

end FirTalos.Routed

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Binary.HelperExports
open FirTalos.Renaming
open private compiled_plan from FirTalos.Binary.GetTagPlacement
open private installPanic from Fir.Wasm.Emit.ResidentPanicReport

private theorem installPanic_of_hierarchical_externals {m : Mod}
    (hier : ∀ n ∈ Renaming.externals m, ¬FirTalos.Binary.ExternalNames.Flat n) :
    installPanic m = .ok m := by
  have noPanic : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) = none := by
    rw [Array.find?_eq_none]
    intro import_ member found
    have external : ResidentPanicReport.panicFunction.name ∈ Renaming.externals m :=
      Renaming.mem_externals.mpr ⟨import_, member, by simpa using found⟩
    have flat : FirTalos.Binary.ExternalNames.Flat ResidentPanicReport.panicFunction.name := by
      exact ⟨"panicCore", rfl⟩
    exact (hier _ external) flat
  simp [installPanic, noPanic, pure, Except.pure]

private theorem install_shape_hierarchical {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config}
    (hier : ∀ n ∈ Renaming.externals m, ¬FirTalos.Binary.ExternalNames.Flat n)
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    p.imports = m.imports ∧ p.initializers = m.initializers ∧
      p.runtimeOperations = m.runtimeOperations ∧
      p.functions.toList = m.functions.toList ++
        [ResidentPanicReport.appendFunction d, ResidentPanicReport.resetFunction d] := by
  have same := installPanic_of_hierarchical_externals hier
  unfold ResidentPanicReport.installFunctions at ok
  rw [same] at ok
  peel ok
  cases ok
  obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same (by assumption)
  cases ‹(Except.ok m : Except ResidentPanicReport.Error _) = .ok _›
  exact ⟨rfl, rfl, rfl, by simp⟩

/-- The routed front layout also holds when every source external has a
hierarchical name. Panic installation then has no matching flat import. -/
theorem compiled_routed_hier {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {R : Mod}
    (ok : compileBinaryArtifact p entries = .ok art)
    (hier : ∀ n ∈ Renaming.externals art.source,
      ¬FirTalos.Binary.ExternalNames.Flat n)
    (routed : CachedExport.route (BinaryNames.prepare art.source)
      (entries.map binaryName) = .ok R) :
    ∃ pMod d s Rp, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      RoutedOf (artifactFrontPolicy art entries) pMod Rp ∧
      (∀ f ∈ R.functions, f ∈ Rp.functions) ∧ Rp.imports = R.imports ∧
      Rp.initializers = R.initializers := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have preparedHier : ∀ n ∈ Renaming.externals (BinaryNames.prepare art.source),
      ¬FirTalos.Binary.ExternalNames.Flat n := by
    intro n member
    have sourceMember : n ∈ Renaming.externals art.source := by
      rw [Renaming.prepare_eq, Renaming.externals_ren] at member
      exact member
    exact hier n sourceMember
  obtain ⟨pMod, d, s, out, install, front, _⟩ := compiled_plan ok
  obtain ⟨imps, inits, ops, funs⟩ := install_shape_hierarchical preparedHier install
  have reserved : ∀ x ∈ [ResidentPanicReport.appendName, ResidentPanicReport.resetName] ++
      ResidentLinker.allocatorExports.toList,
      x ∉ (BinaryNames.prepare art.source).initializers := by
    intro x member initialized
    have notHelper := Routed.prepared_initializer_not_helper_hier valid hier initialized
    rcases List.mem_append.mp member with report | allocator
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at report
      rcases report with rfl | rfl <;> apply notHelper <;> helper
    · simp only [ResidentLinker.allocatorExports, List.mem_cons,
        List.not_mem_nil, or_false] at allocator
      rcases allocator with rfl | rfl | rfl | rfl <;> apply notHelper <;> helper
  obtain ⟨Rp, routedPrepared, sub, importsSame, initializersSame, _⟩ := Routed.route_wide
    (more := ResidentLinker.allocatorExports.push ResidentPanicReport.resetName)
    imps inits ops funs (Routed.report_plain d)
    (fun g mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact reserved _ (by simp [ResidentPanicReport.appendFunction])
      · exact reserved _ (by simp [ResidentPanicReport.resetFunction]))
    (fun x mem => reserved x (by
      rcases Array.mem_push.mp mem with old | rfl
      · simp [old]
      · simp))
    routed
  refine ⟨pMod, d, s, Rp, install, front, ?_, sub, importsSame, initializersSame⟩
  have routeNames : (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName =
      entries.map binaryName ++ ResidentLinker.allocatorExports.push ResidentPanicReport.resetName := by
    simp
  show CachedExport.route pMod
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName) = .ok Rp
  rw [routeNames]
  exact routedPrepared

end FirTalos.Linker
