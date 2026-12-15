import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapScanAdmission
import FirBlueprint.Targets.PairScheduleResolve

open Fir.Wasm FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private ResolvableOp resolvableOp_of_mem_collected resolveImports_ok_of_forall
  from FirBlueprint.Targets.PairScheduleResolve

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem mem_collectRuntimeOps_of_mem_pairModule (q : Invocation) {op : RuntimeOp}
    (hMem : op ∈ (pairModule q).runtimeOperations) :
    op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] := by
  rw [mem_collectRuntimeOps_iff q op]
  rcases (mem_pairModule_runtimeOperations_iff q op).mp hMem with hFixed | ⟨⟨flag, n⟩, hIn, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
    rcases hFixed with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by simp [operations], by simp [partialOp], by simp [partialOp]⟩
    · exact Or.inl ⟨by simp [operations], by simp, by simp⟩
    · exact Or.inl ⟨by simp [operations], by simp, by simp⟩
    · exact Or.inl ⟨by simp [operations], by simp [fieldOp], by simp [fieldOp]⟩
  · exact Or.inr ⟨flag, n, hIn, rfl⟩

/-- Positional import keys of `pairModule q` are exactly the runtime keys of
its collected runtime operations in declaration order. -/
theorem pairModule_imports_keys (q : Invocation) :
    (pairModule q).imports.toList.map (·.key) =
      (pairModule q).runtimeOperations.toList.map ImportKey.runtime := by
  apply List.ext_getElem
  · simp [pairModule]
  · intro i h1 h2
    simp [pairModule, runtimeImport]

/-- Concrete host resolution succeeds for the filtered pair module `pairModule q`
of any `Invocation` whose module validates, preserving all positional import keys
in declaration order. -/
theorem pairModule_resolved (q : Invocation)
    (valid : validateModule (pairModule q) = .ok ()) :
    ∃ hosts,
      resolveHosts (pairModule q) = .ok hosts ∧
      hosts.hosts.map (·.key) = (pairModule q).imports.toList.map (·.key) := by
  have hAll :
      ∀ imp ∈ (pairModule q).imports.toList,
        ∃ op, imp.key = .runtime op ∧ imp.signature = op.signature ∧ ResolvableOp op := by
    intro imp hMem
    have hArr : imp ∈ (pairModule q).runtimeOperations.mapIdx runtimeImport := by
      simpa [pairModule] using hMem
    obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hArr
    have hiOps : i < (pairModule q).runtimeOperations.size := by
      simpa [Array.size_mapIdx] using hi
    let op := (pairModule q).runtimeOperations[i]'hiOps
    have hImpEq : imp = runtimeImport i op := by
      simpa [op] using hEq.symm
    have hOpMem : op ∈ (pairModule q).runtimeOperations :=
      Array.getElem_mem hiOps
    exact ⟨op, by simp [hImpEq, runtimeImport], by simp [hImpEq, runtimeImport],
      resolvableOp_of_mem_collected q (mem_collectRuntimeOps_of_mem_pairModule q hOpMem)⟩
  obtain ⟨resolved, hResolved⟩ :=
    resolveImports_ok_of_forall 0 (pairModule q).imports.toList hAll
  have hHosts : resolveHosts (pairModule q) = .ok { hosts := resolved } := by
    simp only [resolveHosts, valid, hResolved, Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨{ hosts := resolved }, hHosts, resolveHosts_preserves_import_keys hHosts⟩

/-- Exact key, count, and runtime-operation characterization of the resolved hosts
for `pairModule q`: keys follow the collected runtime operations in declaration order,
the host count is `4 + q.steps.eraseDups.length`, and the key set consists of the
4 fixed projection-dispatch operations together with the scheduled reference-count steps. -/
theorem pairModule_resolved_keys_iff (q : Invocation) {hosts : ResolvedHosts}
    (hResolve : resolveHosts (pairModule q) = .ok hosts) :
    hosts.hosts.map (·.key) =
      (pairModule q).runtimeOperations.toList.map ImportKey.runtime ∧
    hosts.hosts.length = 4 + q.steps.eraseDups.length ∧
    ∀ key : ImportKey,
      key ∈ hosts.hosts.map (·.key) ↔
        ∃ op : RuntimeOp, key = .runtime op ∧
          (op ∈ [partialOp `project, .closureMatches `project 2 0,
                 .closureMatches `project 2 1, fieldOp `project] ∨
           ∃ s ∈ q.steps,
             (if s.1 then RuntimeOp.inc s.2 true else RuntimeOp.dec s.2 true none) = op) := by
  have hKeys :
      hosts.hosts.map (·.key) =
        (pairModule q).runtimeOperations.toList.map ImportKey.runtime := by
    rw [resolveHosts_preserves_import_keys hResolve, pairModule_imports_keys q]
  refine ⟨hKeys, ?_, ?_⟩
  · rw [resolveHosts_preserves_import_count hResolve, pairModule_imports_size_eq q]
  · intro key
    rw [hKeys, List.mem_map]
    constructor
    · rintro ⟨op, hMem, rfl⟩
      exact ⟨op, rfl, (mem_pairModule_runtimeOperations_iff q op).mp (Array.mem_toList_iff.mp hMem)⟩
    · rintro ⟨op, rfl, hOp⟩
      exact ⟨op, Array.mem_toList_iff.mpr ((mem_pairModule_runtimeOperations_iff q op).mpr hOp), rfl⟩

/-- Every positional slot of the resolved hosts for `pairModule q` selects the
exact concrete host function for the corresponding collected runtime operation. -/
theorem pairModule_resolved_runtime_at (q : Invocation) {hosts : ResolvedHosts}
    (hResolve : resolveHosts (pairModule q) = .ok hosts)
    {index : Nat} {op : RuntimeOp}
    (hOp : (pairModule q).runtimeOperations[index]? = some op) :
    ∃ host,
      hosts.hosts[index]? = some host ∧
      host.key = .runtime op ∧
      hostFn? op = some host.function := by
  have hImp : (pairModule q).imports[index]? = some (runtimeImport index op) := by
    rw [Array.getElem?_eq_some_iff] at hOp
    obtain ⟨hi, rfl⟩ := hOp
    have hiImp : index < (pairModule q).imports.size := by
      simpa [pairModule] using hi
    rw [Array.getElem?_eq_getElem hiImp]
    simp [pairModule]
  obtain ⟨host1, hAt1, hKey1⟩ := resolveHosts_import_key_at hResolve hImp
  obtain ⟨host2, hAt2, hFn2, _⟩ :=
    resolveHosts_runtime_at (operation := op) hResolve hImp rfl
  rw [hAt1, Option.some.injEq] at hAt2
  subst hAt2
  exact ⟨host1, hAt1, by simpa [runtimeImport] using hKey1, hFn2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
