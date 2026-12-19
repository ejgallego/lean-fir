import FirBlueprint.Targets.ClosureAllocation

/-! Generalized closure-capture cursor and witness-extension theorem for an
arbitrary warm concrete store and refinement witness. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Any successful capture invocation of `partialApplyStep `project 2 1 #[.tobject] .tobject`
on an arbitrary store satisfying `FrontierInvariant` returns the concrete word at
`initial.host.runtime.heap.heapCursor`, advances the heap cursor by `40` bytes,
and yields exact location-`0` and closure-descriptor lookups in the extended
refinement witness. -/
theorem warm_cursor
    (w : RefinementWitness)
    {initial live : Wasm.Store Host} {args : List Wasm.Value} {word : Word32}
    (frontier : initial.host.runtime.heap.FrontierInvariant)
    (invoked :
      partialApplyStep `project 2 1 #[.tobject] .tobject initial args =
        .Return [.i32 (UInt32.ofNat word.value)] live) :
    let w' := w.bindClosure 0 word `project 2 #[.tobject]
    word.value = initial.host.runtime.heap.heapCursor ∧
    live.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor + 40 ∧
    w'.locations.lookup? 0 = some word ∧
    w'.descriptors.lookup? word = some (.closure `project 2 #[.tobject]) := by
  dsimp only
  obtain ⟨_, _, _, alloc, rfl⟩ := partialApplyStep_return_word invoked
  obtain ⟨base, extent, _⟩ := allocateClosure_extent alloc
  rw [align8_eq_of_mod_eq_zero _ frontier.cursorAligned] at base
  rw [base] at extent
  exact ⟨base, extent, RefinementWitness.lookup_bindClosure_location _ _ _ _ _ _,
    RefinementWitness.lookup_bindClosure_descriptor _ _ _ _ _ _⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
