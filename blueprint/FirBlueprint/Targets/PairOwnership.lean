import FirBlueprint.Targets.PairInvariant

/-! Complete observable ownership structure of the singleton closure cell in
every residual state of `PairProgram.Invocation`. -/

open Lean Fir.LeanIR.Impure Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Exact observable shape of invocation `q`'s singleton closure cell:
ordinary non-persistent closure targeting `` `project `` with arity `2` and
captured payload `#[q.left]`, header-representable reference count, liveness
equivalent to a positive count, and no heap descendants. -/
structure ClosureCellShape (cell : HeapCell) : Prop where
  /-- The projection has arity two and captures only the left argument. -/
  object : cell.object = .closure `project 2 #[q.left]
  /-- The cell participates in ordinary reference counting. -/
  persistent : cell.persistent = false
  /-- The count fits the unsigned reference-count field. -/
  rcFits : cell.rc < UInt32.size
  /-- Releasing the last owner marks the cell dead. -/
  liveIffPositive : cell.live = true ↔ 0 < cell.rc
  /-- The tagged capture requires no recursive heap traversal. -/
  noHeapDescendants : ∀ loc, Value.object (.heap loc) ∉ cell.object.ownedValues.toList

/-- Complete observable runtime ownership invariant for a residual state of `q`,
stated directly via `findCell?` and the runtime fields. -/
structure SingletonClosureRuntime (rt : RuntimeState) : Prop where
  /-- The allocated closure occupies the first location. -/
  cellAtZero : ∃ cell, findCell? rt.heap 0 = some cell ∧ q.ClosureCellShape cell
  /-- No other location can be looked up. -/
  uniqueLocation : ∀ loc, loc ≠ 0 → findCell? rt.heap loc = none
  /-- The heap contains no duplicate entries. -/
  heapLength : rt.heap.length = 1
  /-- The next allocation would use location one. -/
  nextLocation : rt.nextLocation = 1
  /-- No global declarations have been cached. -/
  globals : rt.globals = []
  /-- No external operation has advanced the world. -/
  world : rt.world = 0
  /-- The invocation has emitted no events. -/
  trace : rt.trace = #[]

theorem ClosureCellShape.live_eq_decide
    {q : Invocation} {cell : HeapCell} (h : q.ClosureCellShape cell) :
    cell.live = decide (0 < cell.rc) := by
  cases hLive : cell.live
  · symm
    simp only [decide_eq_false_iff_not]
    intro hPos
    have := h.liveIffPositive.mpr hPos
    simp [hLive] at this
  · symm
    simp only [decide_eq_true_eq]
    exact h.liveIffPositive.mp hLive

theorem SingletonClosureRuntime.findCell_eq_some
    {q : Invocation} {rt : RuntimeState} (h : q.SingletonClosureRuntime rt)
    {loc : Location} {cell : HeapCell}
    (found : findCell? rt.heap loc = some cell) :
    loc = 0 ∧ q.ClosureCellShape cell := by
  by_cases hZero : loc = 0
  · subst hZero
    obtain ⟨cell0, hFind0, hShape0⟩ := h.cellAtZero
    rw [hFind0] at found
    cases Option.some.inj found
    exact ⟨rfl, hShape0⟩
  · rw [h.uniqueLocation loc hZero] at found
    contradiction

theorem SingletonClosureRuntime.heap_eq_singleton
    {q : Invocation} {rt : RuntimeState} (h : q.SingletonClosureRuntime rt) :
    ∃ cell, rt.heap = [(0, cell)] ∧ q.ClosureCellShape cell := by
  obtain ⟨cell, hFind, hShape⟩ := h.cellAtZero
  cases hHeap : rt.heap with
  | nil => simp [hHeap, findCell?] at hFind
  | cons entry rest =>
    cases rest with
    | cons _ _ =>
      have := h.heapLength
      simp [hHeap] at this
    | nil =>
      obtain ⟨loc, c⟩ := entry
      rw [hHeap] at hFind
      simp only [findCell?, beq_iff_eq] at hFind
      split at hFind
      · rename_i hLoc
        subst hLoc
        cases Option.some.inj hFind
        exact ⟨cell, rfl, hShape⟩
      · contradiction

/-- Balanced ownership accounting bounds the final reference count `q.owners`. -/
theorem owners_bounds : 0 < q.owners ∧ q.owners < UInt32.size := by
  have h := rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced
  exact ⟨h.1, h.2.1⟩

private theorem left_noHeapDescendants :
    ∀ loc, Value.object (.heap loc) ∉ (HeapObject.closure `project 2 #[q.left]).ownedValues.toList := by
  intro loc
  simp [HeapObject.ownedValues, left]

theorem liveHeap_ownership {n : Nat} (positive : 0 < n) (fits : n < UInt32.size) :
    q.SingletonClosureRuntime (q.liveHeap n) := by
  refine
    { cellAtZero := ⟨{ semanticClosureCell `project 2 #[q.left] with rc := n }, ?_, ?_⟩
      uniqueLocation := ?_
      heapLength := rfl
      nextLocation := rfl
      globals := rfl
      world := rfl
      trace := rfl }
  · rfl
  · exact
      { object := rfl
        persistent := rfl
        rcFits := fits
        liveIffPositive := by simp [semanticClosureCell, positive]
        noHeapDescendants := q.left_noHeapDescendants }
  · intro loc hNe
    simp [liveHeap, findCell?, Ne.symm hNe]

theorem consumed_ownership : q.SingletonClosureRuntime q.consumed := by
  obtain ⟨hPos, hFits⟩ := q.owners_bounds
  refine
    { cellAtZero := ⟨{ semanticClosureCell `project 2 #[q.left] with
          rc := q.owners - 1, live := decide (1 < q.owners) }, ?_, ?_⟩
      uniqueLocation := ?_
      heapLength := rfl
      nextLocation := rfl
      globals := rfl
      world := rfl
      trace := rfl }
  · rfl
  · exact
      { object := rfl
        persistent := rfl
        rcFits := by dsimp only; omega
        liveIffPositive := by
          simp only [decide_eq_true_eq]
          omega
        noHeapDescendants := q.left_noHeapDescendants }
  · intro loc hNe
    simp [consumed, findCell?, Ne.symm hNe]

/-- Every residual state of invocation `q` satisfies the complete singleton
closure ownership invariant. -/
theorem residual_ownership {s : MachineState} (h : q.Residual s) :
    q.SingletonClosureRuntime s.runtime := by
  cases h with
  | counts n rest positive fits _ => exact q.liveHeap_ownership positive fits
  | pending =>
    obtain ⟨hPos, hFits⟩ := q.owners_bounds
    exact q.liveHeap_ownership hPos hFits
  | inside | yielded | resumed | finished => exact q.consumed_ownership

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
