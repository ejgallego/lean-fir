import FirBlueprint.Targets.PapScanMinimal
import FirBlueprint.Targets.PapScanOrigin
import FirBlueprint.Targets.PapScanRetention
import FirBlueprint.Targets.PapScanChain
import FirBlueprint.Targets.PapScanOrder

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- In a supported program each collected name has a source declaration.
The selector visits sites in program order. The compiler keeps declarations
in declaration order. With unique names the two lists are permutations. -/
theorem selected_permutation {p : ImpureProgram} (ok : WasmSupported p)
    (unique : p.NamesUnique) :
    (targets p).toList.Perm ((candidates p).toList.map (·.name)) := by
  have nodup : ((candidates p).toList.map (·.name)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.sublist (filteredDecls_sublist_all p (targets p)) unique
  refine (List.perm_ext_iff_of_nodup (targets_nodup p) nodup).mpr ?_
  intro fn
  rw [Array.mem_toList_iff, List.mem_map]
  constructor
  · intro h
    obtain ⟨d, hd, code, body, site⟩ := (mem_targets_iff p fn).mp h
    obtain ⟨target, _, mem, eq⟩ :=
      papSite_retained_in_filteredDecls ok (papCoverage_targets p) hd body site
    exact ⟨target, Array.mem_toList_iff.mpr mem, eq⟩
  · rintro ⟨target, h, rfl⟩
    exact ((mem_filteredDecls_iff p (targets p) target).mp h).2

/-- Among filters satisfying the syntactic origin invariant, the computed
candidate list is least in the sublist order. This does not claim that all
syntactic sites can be reached from one particular entry. -/
theorem programOrigin_iff_sublist {p : ImpureProgram}
    (ok : WasmSupported p) (unique : p.NamesUnique) (names : Array Name) :
    ProgramOrigin p names ↔ (candidates p).toList.Sublist
      (p.decls.filter fun d => names.contains d.name).toList := by
  rw [programOrigin_iff_papCoverage ok unique, papCoverage_some_iff]
  refine ⟨filteredDecls_sublist_of_subset p, ?_⟩
  intro included fn occurrence
  have hit := (selected_permutation ok unique).mem_iff.mp
    (Array.mem_toList_iff.mpr occurrence)
  obtain ⟨target, mem, rfl⟩ := List.mem_map.mp hit
  exact ((mem_filteredDecls_iff p names target).mp (included.subset mem)).2

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
