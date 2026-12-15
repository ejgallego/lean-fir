import FirBlueprint.Targets.PapPhysicalInterface
import FirBlueprint.Targets.PapPhysicalTypes
import FirBlueprint.Targets.PapPhysicalCounts
import FirBlueprint.Targets.PapPhysicalRefs
import FirBlueprint.Targets.PapPhysicalDepth
import FirBlueprint.Targets.PapPhysicalAdapt
import FirBlueprint.Targets.PapPhysicalLength
import FirBlueprint.Targets.PapPhysicalEntry
import Batteries.Tactic.OpenPrivate

open Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private validate_function_module from FirBlueprint.Targets.PairPhysicalValidation

/-- All instructions in the adapted module validate, including those in
the fallback and underapplication branches. -/
theorem filtered_valid (q : Invocation) (i : ScheduleIndices q) :
    (filteredPhysical q (filteredBody q i)).validate = .ok () := by
  let b := filteredBody q i
  let m := filteredPhysical q b
  have proj := filteredPhysical_project_sig q b
  have counts := filteredPhysical_funcSig?_counts q i b
  refine validate_function_module m rfl rfl rfl rfl rfl rfl
    (filteredPhysical_interface q b) ?_ ?_ ?_
  all_goals
    intro f hf
    simp only [m, filteredPhysical, physicalModule, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
  · exact projectionFunc_physicalRefs m q.first
  · exact filtered_entry_refs q i proj counts
  · exact projectionFunc_checkBranchDepth q.first
  · exact filteredBody_checkBranchDepth 0 q i
  · exact projectionFunc_checkFuncStraight m q.first
  · exact q.physical_entry_straight m b (filteredPhysical_entry_types q i proj counts) rfl rfl

/-- The selected lowering, physical adapter and host resolver all succeed.
Both exports are present even though the caller is no longer a closure
candidate. No premise bounds the schedule length or the number of imports. -/
theorem filtered_accepted (q : Invocation) :
    ∃ i : ScheduleIndices q, ∃ target hosts,
      Fir.Wasm.lowerSupportedWithClosureTargets q.source (targets q.source) = .ok (pairModule q) ∧
      FirTalos.adapt (pairModule q) = .ok target ∧
      target.wasmModule = filteredPhysical q (filteredBody q i) ∧
      target.wasmModule.findExport "main" = some ((pairModule q).imports.size + 1) ∧
      FirTalos.Concrete.resolveHosts (pairModule q) = .ok hosts ∧
      hosts.hosts.map (·.key) = (pairModule q).imports.toList.map (·.key) ∧
      hosts.hosts.length = 4 + q.steps.eraseDups.length ∧
      i.body.allInstrs.length = (filteredBody q i).allInstrs.length + 14 := by
  obtain ⟨i, _⟩ := q.numeric_schedule
  obtain ⟨target, adapted, eq⟩ := adapt_pairModule q i (filtered_valid q i)
  obtain ⟨hosts, resolved, keys⟩ := pairModule_resolved q (pairModule_valid q)
  refine ⟨i, target, hosts, pairModule_lowered q, adapted, eq, ?_, resolved, keys,
    (pairModule_resolved_keys_iff q resolved).2.1, body_allInstrs_length_eq_filteredBody_add q i⟩
  rw [eq, filteredPhysical_findExport_main]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
