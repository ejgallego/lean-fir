import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirTalos.ConcreteResolver

open Fir.Wasm FirTalos.Concrete
open private resolveImports representedKind from FirTalos.ConcreteResolver

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private def ResolvableOp (op : RuntimeOp) : Prop :=
  op.abiWellFormed = true ∧
  ∃ fn, hostFn? op = some fn ∧
    (fn.params != op.signature.params.toList.map FirTalos.abiKind) = false ∧
    (fn.results != op.signature.results.toList.map FirTalos.abiKind) = false

private theorem resolvableOp_partialOp (name : Lean.Name) :
    ResolvableOp (partialOp name) := by
  refine ⟨rfl, partialApplyFn name 2 1 #[.tobject] .tobject, ?_, rfl, rfl⟩
  simp [hostFn?, partialOp, representedKind]

private theorem resolvableOp_closureMatches_zero (name : Lean.Name) :
    ResolvableOp (.closureMatches name 2 0) :=
  ⟨rfl, closureMatchesFn name 2 0, rfl, rfl, rfl⟩

private theorem resolvableOp_closureMatches_one (name : Lean.Name) :
    ResolvableOp (.closureMatches name 2 1) :=
  ⟨rfl, closureMatchesFn name 2 1, rfl, rfl, rfl⟩

private theorem resolvableOp_fieldOp (name : Lean.Name) :
    ResolvableOp (fieldOp name) :=
  ⟨rfl, closureProjFn name 2 1 0 .tobject, rfl, rfl, rfl⟩

private theorem resolvableOp_inc (n : Nat) :
    ResolvableOp (.inc n true) :=
  ⟨rfl, incrementFn n true, rfl, rfl, rfl⟩

private theorem resolvableOp_dec (n : Nat) :
    ResolvableOp (.dec n true none) :=
  ⟨rfl, decrementFn n true none, rfl, rfl, rfl⟩

private theorem resolvableOp_of_mem_collected (q : Invocation) {op : RuntimeOp}
    (hMem : op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps]) :
    ResolvableOp op := by
  rcases (mem_collectRuntimeOps_iff q op).mp hMem with ⟨hOps, _, _⟩ | ⟨flag, n, _, rfl⟩
  · simp only [operations, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hOps
    rcases hOps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact resolvableOp_partialOp `project
    · exact resolvableOp_inc 1
    · exact resolvableOp_dec 1
    · exact resolvableOp_closureMatches_zero `project
    · exact resolvableOp_closureMatches_one `project
    · exact resolvableOp_fieldOp `project
    · exact resolvableOp_closureMatches_zero `main
    · exact resolvableOp_partialOp `main
    · exact resolvableOp_closureMatches_one `main
    · exact resolvableOp_fieldOp `main
  · cases flag
    · exact resolvableOp_dec n
    · exact resolvableOp_inc n

private theorem resolveImports_ok_of_forall
    (index : Nat) (imports : List Fir.Wasm.Import)
    (hAll : ∀ imp ∈ imports,
      ∃ op, imp.key = .runtime op ∧ imp.signature = op.signature ∧ ResolvableOp op) :
    ∃ resolved, resolveImports index imports = .ok resolved := by
  induction imports generalizing index with
  | nil =>
      exact ⟨[], rfl⟩
  | cons imp rest ih =>
      obtain ⟨op, hKey, hSig, hAbi, fn, hHost, hParams, hResults⟩ :=
        hAll imp List.mem_cons_self
      obtain ⟨tail, hTail⟩ := ih (index + 1) (fun x hx => hAll x (List.mem_cons_of_mem imp hx))
      refine ⟨{ key := imp.key, function := fn } :: tail, ?_⟩
      have hSigNe : (imp.signature != op.signature) = false := by
        simp [hSig]
      simp only [resolveImports, hKey, hSigNe, hAbi, Bool.not_true, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hHost, hParams, hResults, hTail,
        Bind.bind, Except.bind, pure, Except.pure]

variable (q : Invocation)

/-- Concrete host resolution succeeds for the symbolic module of any `Invocation`
whose module validates, preserving all positional import keys in declaration order. -/
theorem resolved_schedule
    (valid : validateModule q.symbolicModule = .ok ()) :
    ∃ hosts,
      resolveHosts q.symbolicModule = .ok hosts ∧
      hosts.hosts.map (·.key) = q.symbolicModule.imports.toList.map (·.key) := by
  have hAll :
      ∀ imp ∈ q.symbolicModule.imports.toList,
        ∃ op, imp.key = .runtime op ∧ imp.signature = op.signature ∧ ResolvableOp op := by
    intro imp hMem
    have hArr : imp ∈ (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).mapIdx runtimeImport := by
      simpa [symbolicModule] using hMem
    obtain ⟨i, hi, hEq⟩ := Array.mem_iff_getElem.mp hArr
    have hiOps : i < (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).size := by
      simpa [Array.size_mapIdx] using hi
    let op := (collectRuntimeOps #[projectRow q.first, entryRow q.steps])[i]'hiOps
    have hImpEq : imp = runtimeImport i op := by
      simpa [op] using hEq.symm
    have hOpMem : op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] :=
      Array.getElem_mem hiOps
    exact ⟨op, by simp [hImpEq, runtimeImport], by simp [hImpEq, runtimeImport],
      resolvableOp_of_mem_collected q hOpMem⟩
  obtain ⟨resolved, hResolved⟩ := resolveImports_ok_of_forall 0 q.symbolicModule.imports.toList hAll
  have hHosts : resolveHosts q.symbolicModule = .ok { hosts := resolved } := by
    simp only [resolveHosts, valid, hResolved, Bind.bind, Except.bind, pure, Except.pure]
  exact ⟨{ hosts := resolved }, hHosts, resolveHosts_preserves_import_keys hHosts⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
