import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.ClosureAllocation

/-! Store-frame and heap-cursor properties for any successful concrete
`partialApplyFn` host invocation. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Any successful concrete `partialApplyFn` host invocation only updates the
heap (via `replaceHeap`), leaving concrete runtime globals, Wasm globals, and
the installed external implementation unchanged. -/
theorem partialApplyFn_return_replaceHeap
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (invoked : (partialApplyFn function arity fixed fields result).invoke
      initial args = .Return [.i32 v] next) :
    (∃ heap, next = replaceHeap initial heap) ∧
    next.host.runtime.globals = initial.host.runtime.globals ∧
    next.globals = initial.globals ∧
    next.host.externals = initial.host.externals := by
  obtain ⟨_, heap, _, _, _, _, _, hNext⟩ := (partialApplyStep_return_iff (kind := result)).mp invoked
  subst hNext
  exact ⟨⟨heap, rfl⟩, rfl, rfl, rfl⟩

/-- Under `initial.host.runtime.heap.FrontierInvariant`, any successful concrete
`partialApplyFn` host invocation replaces only the heap, preserves concrete
runtime globals, Wasm globals, and externals, returns the old frontier word, and
advances the heap cursor by exactly `(ClosureLayout.ofCaptures fields).allocationBytes`. -/
theorem partialApplyFn_return_store_and_cursor
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (frontier : initial.host.runtime.heap.FrontierInvariant)
    (invoked : (partialApplyFn function arity fixed fields result).invoke
      initial args = .Return [.i32 v] next) :
    (∃ heap,
      next = replaceHeap initial heap ∧
      heap.heapCursor =
        initial.host.runtime.heap.heapCursor +
          (ClosureLayout.ofCaptures fields).allocationBytes) ∧
    next.host.runtime.globals = initial.host.runtime.globals ∧
    next.globals = initial.globals ∧
    next.host.externals = initial.host.externals ∧
    next.host.runtime.heap.heapCursor =
      initial.host.runtime.heap.heapCursor +
        (ClosureLayout.ofCaptures fields).allocationBytes ∧
    v = UInt32.ofNat initial.host.runtime.heap.heapCursor := by
  obtain ⟨_, heap, word, _, _, hAlloc, hv, hNext⟩ := (partialApplyStep_return_iff (kind := result)).mp invoked
  obtain ⟨base, hCursor, _⟩ := allocateClosure_extent hAlloc
  rw [align8_eq_of_mod_eq_zero _ frontier.cursorAligned] at base
  rw [base] at hCursor
  subst hNext
  refine ⟨⟨heap, rfl, hCursor⟩, rfl, rfl, rfl, hCursor, ?_⟩
  rw [Wasm.Value.i32.inj (List.cons.inj hv).1, base]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
