import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.NatFragmentAcceptance

/-! Import-name uniqueness for the symbolic Wasm module of an arbitrary pair-program
invocation, using the runtime-operation provenance characterization and the index
embedded in `runtimeImport`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private def PairStem (s : String) : Prop :=
  s = "pap" ∨ s = "closure_matches" ∨ s = "closure_proj" ∨ s = "inc" ∨ s = "dec"

private theorem pairStem_of_mem_collectRuntimeOps {op : RuntimeOp}
    (hMem : op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps]) :
    PairStem op.stem := by
  rcases (mem_collectRuntimeOps_iff q op).mp hMem with ⟨hOps, _, _⟩ | ⟨flag, n, _, rfl⟩
  · simp only [operations, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hOps
    rcases hOps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [PairStem, partialOp, fieldOp, RuntimeOp.stem]
  · cases flag <;> simp [PairStem, RuntimeOp.stem]

private def stemTag : List Char → Nat
  | 'p' :: _ => 0
  | 'i' :: _ => 1
  | 'd' :: _ => 2
  | 'c' :: 'l' :: 'o' :: 's' :: 'u' :: 'r' :: 'e' :: '_' :: 'm' :: _ => 3
  | 'c' :: 'l' :: 'o' :: 's' :: 'u' :: 'r' :: 'e' :: '_' :: 'p' :: _ => 4
  | _ => 5

private def tagStem : Nat → String
  | 0 => "pap"
  | 1 => "inc"
  | 2 => "dec"
  | 3 => "closure_matches"
  | _ => "closure_proj"

private theorem tagStem_stemTag {s : String} (hs : PairStem s) (n : Nat) :
    tagStem (stemTag (s!"{s}_{n}").toList) = s := by
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [String.toList_append]
      rfl

private theorem pairStem_index_inj {s₁ s₂ : String} {i j : Nat}
    (hs₁ : PairStem s₁) (hs₂ : PairStem s₂)
    (heq : s!"{s₁}_{i}" = s!"{s₂}_{j}") :
    i = j := by
  have hsEq : s₁ = s₂ := by
    rw [← tagStem_stemTag hs₁ i, ← tagStem_stemTag hs₂ j, heq]
  subst hsEq
  simpa only [String.append_assoc, String.append_right_inj, Nat.toString_eq_repr, Nat.repr_inj]
    using heq

private theorem import_names_nodup :
    ((q.symbolicModule.imports.map fun i => (i.moduleName, i.itemName)).toList).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  have hi' : i < (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).size := by
    simpa [symbolicModule] using hi
  have hj' : j < (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).size := by
    simpa [symbolicModule] using hj
  simp only [symbolicModule, Array.toList_map, List.getElem_map, Array.getElem_toList,
    Array.getElem_mapIdx, runtimeImport, Prod.mk.injEq, true_and] at equal
  exact pairStem_index_inj
    (q.pairStem_of_mem_collectRuntimeOps (Array.getElem_mem hi'))
    (q.pairStem_of_mem_collectRuntimeOps (Array.getElem_mem hj'))
    equal

/-- All runtime import `(moduleName, itemName)` pairs of `q.symbolicModule` are distinct. -/
theorem import_names_unique :
    firstDuplicateIndexed?
      (q.symbolicModule.imports.map fun i => (i.moduleName, i.itemName)) = none :=
  noDuplicate _ q.import_names_nodup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
