import Fir.LeanIR.Runtime.Heap

/-!
# Heap update and reference count laws for the reference runtime
-/

namespace Fir.LeanIR.Impure

open Lean

/-- Exact semantic-heap frame produced by replacing the first cell at one
location. Besides recording the successful replacement, this packages the
target lookup, every other lookup, and the unchanged heap length. -/
structure HeapReplacePost (before after : Heap) (location : Location)
    (replacement : HeapCell) : Prop where
  replaced : replaceCell before location replacement = some after
  target : findCell? after location = some replacement
  frame : ∀ other, other ≠ location →
    findCell? after other = findCell? before other
  length : after.length = before.length

/-- Replacing a location known to occur in the semantic heap succeeds and
exposes its complete lookup frame. -/
theorem replaceCell_spec_of_find
    (heap : Heap) (location : Location) (current replacement : HeapCell)
    (found : findCell? heap location = some current) :
    ∃ after, HeapReplacePost heap after location replacement := by
  induction heap with
  | nil => simp [findCell?] at found
  | cons entry rest ih =>
      obtain ⟨candidate, cell⟩ := entry
      by_cases here : candidate = location
      · subst candidate
        refine ⟨(location, replacement) :: rest, ?_, ?_, ?_, rfl⟩
        · simp [replaceCell]
        · simp [findCell?]
        · intro other different
          simp [findCell?, Ne.symm different]
      · have tailFound : findCell? rest location = some current := by
          simpa [findCell?, here] using found
        obtain ⟨after, post⟩ := ih tailFound
        refine ⟨(candidate, cell) :: after, ?_, ?_, ?_, ?_⟩
        · simp [replaceCell, here, post.replaced]
        · simp [findCell?, here, post.target]
        · intro other different
          by_cases atHead : candidate = other
          · subst candidate
            simp [findCell?]
          · simp [findCell?, atHead, post.frame other different]
        · simp [post.length]

/-- `setCell` succeeds whenever its source lookup succeeded, changing only
the requested cell while preserving heap length and the non-heap runtime
components. -/
theorem setCell_spec_of_find
    (runtime : RuntimeState) (location : Location) (current replacement : HeapCell)
    (found : findCell? runtime.heap location = some current) :
    ∃ result,
      setCell runtime location replacement = .ok result ∧
      findCell? result.heap location = some replacement ∧
      (∀ other, other ≠ location →
        findCell? result.heap other = findCell? runtime.heap other) ∧
      result.heap.length = runtime.heap.length ∧
      result.nextLocation = runtime.nextLocation ∧
      result.globals = runtime.globals ∧
      result.world = runtime.world ∧
      result.trace = runtime.trace := by
  obtain ⟨after, post⟩ := replaceCell_spec_of_find runtime.heap location current
    replacement found
  refine ⟨{ runtime with heap := after }, ?_, post.target, post.frame,
    post.length, rfl, rfl, rfl, rfl⟩
  unfold setCell
  rw [post.replaced]

/-- Recursive persistence rewrites cell metadata in place and therefore
preserves the semantic heap's allocation count. -/
@[simp] theorem markPersistentLocationFuel_length
    (fuel : Nat) (heap : Heap) (location : Location) :
    (markPersistentLocationFuel fuel heap location).length = heap.length := by
  induction fuel generalizing heap location with
  | zero => rfl
  | succ fuel ih =>
      rw [markPersistentLocationFuel]
      cases found : findCell? heap location with
      | none => rfl
      | some cell =>
          by_cases skip : !cell.live || cell.persistent
          · simp [skip]
          · simp only [skip, Bool.false_eq_true, ite_false]
            let replacement : HeapCell :=
              { cell with rc := 0, persistent := true }
            obtain ⟨after, post⟩ := replaceCell_spec_of_find heap location cell
              replacement found
            have replaced : replaceCell heap location replacement = some after :=
              post.replaced
            rw [replaced]
            have foldLength (values : Array Value) (start : Heap) :
                (values.foldl (init := start) fun next value =>
                  match value with
                  | .object (.heap child) =>
                      markPersistentLocationFuel fuel next child
                  | _ => next).length = start.length := by
              rw [← Array.foldl_toList]
              generalize values.toList = items
              induction items generalizing start with
              | nil => rfl
              | cons value items itemsIH =>
                  simp only [List.foldl]
                  calc
                    _ = (match value with
                        | .object (.heap child) =>
                            markPersistentLocationFuel fuel start child
                        | _ => start).length := itemsIH _
                    _ = start.length := by
                          cases value with
                          | object reference =>
                              cases reference with
                              | tagged => rfl
                              | heap child => exact ih _ child
                          | usize | scalar | erased | reuseToken => rfl
            exact (foldLength cell.object.ownedValues after).trans post.length

@[simp] theorem RuntimeState.markPersistent_heap_length
    (runtime : RuntimeState) (value : Value) :
    (runtime.markPersistent value).heap.length = runtime.heap.length := by
  cases value with
  | object reference =>
      cases reference <;> simp [RuntimeState.markPersistent]
  | usize | scalar | erased | reuseToken => rfl

@[simp] theorem RuntimeState.markPersistent_nextLocation
    (runtime : RuntimeState) (value : Value) :
    (runtime.markPersistent value).nextLocation = runtime.nextLocation := by
  cases value <;> try rfl
  next reference => cases reference <;> rfl

@[simp] theorem RuntimeState.markPersistent_globals
    (runtime : RuntimeState) (value : Value) :
    (runtime.markPersistent value).globals = runtime.globals := by
  cases value <;> try rfl
  next reference => cases reference <;> rfl

@[simp] theorem RuntimeState.markPersistent_world
    (runtime : RuntimeState) (value : Value) :
    (runtime.markPersistent value).world = runtime.world := by
  cases value <;> try rfl
  next reference => cases reference <;> rfl

@[simp] theorem RuntimeState.markPersistent_trace
    (runtime : RuntimeState) (value : Value) :
    (runtime.markPersistent value).trace = runtime.trace := by
  cases value <;> try rfl
  next reference => cases reference <;> rfl

/-- Regression boundary for W6 ownership refinement: the nonrecursive
above-one branch exposes its exact semantic state update. -/
theorem decLocation_above_one
    (runtime : RuntimeState) (location : Location) (cell : HeapCell)
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true) (ordinary : cell.persistent = false)
    (oneLt : 1 < cell.rc) :
    decLocation runtime location =
      setCell runtime location { cell with rc := cell.rc - 1 } := by
  have nonzero : cell.rc ≠ 0 := by omega
  unfold decLocation
  simp only [decLocationFuel, getLiveCell, found, live, ↓reduceIte,
    Bind.bind, Except.bind]
  rw [ite_eq_right (by simp [ordinary])]
  rw [ite_eq_right nonzero, ite_eq_left oneLt]

@[simp] theorem deleteValue_erased (runtime : RuntimeState) :
    deleteValue runtime .erased = .ok runtime := rfl

end Fir.LeanIR.Impure
