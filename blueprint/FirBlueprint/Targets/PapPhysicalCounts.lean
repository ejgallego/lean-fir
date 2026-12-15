import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PapCheckImports
import FirBlueprint.Targets.PapCheckIndices
import FirBlueprint.Targets.PapCheckRelocation

/-! Physical function-signature facts for scheduled reference-count slots in
`filteredPhysical q b` and exact slot-sharing characterization for retained
runtime operations in `pairModule q`. -/

set_option autoImplicit false

open Lean Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem forall₂_mem_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hTail
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hR⟩ := ih hTail
      exact ⟨x, List.mem_cons_of_mem _ hx, hR⟩

private theorem pairModule_imports_eq (q : Invocation) :
    (pairModule q).imports = (pairModule q).runtimeOperations.mapIdx runtimeImport :=
  rfl

private theorem pairModule_runtimeOp_at_of_callIndex (q : Invocation)
    {op : RuntimeOp} {id : Nat}
    (hCall : callIndex? (pairModule q) (.runtime op) = some id) :
    (pairModule q).runtimeOperations[id]? = some op := by
  obtain ⟨imp, hAt, hKey⟩ := runtimeImport_at_of_callIndex hCall
  obtain ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hAt
  have hLtOps : id < (pairModule q).runtimeOperations.size := by
    simpa [pairModule_imports_eq] using hLt
  have hImpEq : imp = runtimeImport id ((pairModule q).runtimeOperations[id]'hLtOps) := by
    rw [← hEq]
    simp [pairModule_imports_eq]
  have hOpEq : (pairModule q).runtimeOperations[id]'hLtOps = op := by
    rw [hImpEq] at hKey
    simpa [runtimeImport] using hKey
  rw [Array.getElem?_eq_getElem hLtOps, hOpEq]

/-- Every scheduled count-update slot in `i.counts` has physical function
signature `[i32] -> []` in `filteredPhysical q b`. -/
theorem filteredPhysical_funcSig?_counts (q : Invocation) (i : ScheduleIndices q)
    (b : Wasm.Program) :
    ∀ id ∈ i.counts,
      (filteredPhysical q b).funcSig? id = some { params := [.i32], results := [] } := by
  intro id hMem
  obtain ⟨step, _, hCall⟩ := forall₂_mem_right (retained_counts q i) hMem
  exact pairModule_funcSig?_step q (m := filteredPhysical q b) rfl hCall

/-- Two resolved numeric `callIndex?` slots in `pairModule q` are equal if and
only if they identify the same runtime operation. -/
theorem pairModule_callIndex?_slot_eq_iff (q : Invocation) {op₁ op₂ : RuntimeOp}
    {id₁ id₂ : Nat}
    (h₁ : callIndex? (pairModule q) (.runtime op₁) = some id₁)
    (h₂ : callIndex? (pairModule q) (.runtime op₂) = some id₂) :
    id₁ = id₂ ↔ op₁ = op₂ := by
  constructor
  · rintro rfl
    exact Option.some.inj
      ((pairModule_runtimeOp_at_of_callIndex q h₁).symm.trans
        (pairModule_runtimeOp_at_of_callIndex q h₂))
  · rintro rfl
    exact Option.some.inj (h₁.symm.trans h₂)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
