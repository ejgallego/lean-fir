module

public import Fir.LeanIR.Runtime.Heap

/-!
# Heap update and reference count laws for the reference runtime
-/

@[expose] public section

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

/-- A successful live-cell lookup exposes the exact semantic heap cell and
its liveness bit. -/
theorem getLiveCell_spec
    (effect : getLiveCell runtime location = .ok cell) :
    findCell? runtime.heap location = some cell ∧ cell.live = true := by
  unfold getLiveCell at effect
  generalize foundEq : findCell? runtime.heap location = found at effect
  cases found with
  | none => simp at effect
  | some foundCell =>
      cases liveEq : foundCell.live with
      | false => simp [liveEq] at effect
      | true =>
          simp [liveEq] at effect
          subst cell
          exact ⟨rfl, liveEq⟩

/-- A heap update preserves the ownership graph when every lookup keeps the
same optional heap object; reference-count and persistence metadata may
change. -/
def HeapOwnershipFrame (before after : Heap) : Prop :=
  ∀ location,
    (findCell? before location).map HeapCell.object =
      (findCell? after location).map HeapCell.object

namespace HeapOwnershipFrame

theorem refl (heap : Heap) : HeapOwnershipFrame heap heap := by
  intro location
  rfl

theorem trans
    (first : HeapOwnershipFrame before middle)
    (second : HeapOwnershipFrame middle after) :
    HeapOwnershipFrame before after := by
  intro location
  exact (first location).trans (second location)

theorem symm
    (frame : HeapOwnershipFrame before after) :
    HeapOwnershipFrame after before := by
  intro location
  exact (frame location).symm

theorem find_none
    (frame : HeapOwnershipFrame before after)
    (found : findCell? before location = none) :
    findCell? after location = none := by
  have objectRead := frame location
  rw [found] at objectRead
  cases afterFound : findCell? after location with
  | none => rfl
  | some cell =>
      simp [afterFound] at objectRead

end HeapOwnershipFrame

/-- Replacing one cell while retaining its heap object preserves the complete
ownership graph. -/
theorem heapOwnershipFrame_replace
    (beforeFound : findCell? before modified = some beforeCell)
    (afterFound : findCell? after modified = some afterCell)
    (frame : ∀ other, other ≠ modified →
      findCell? after other = findCell? before other)
    (objectEq : afterCell.object = beforeCell.object) :
    HeapOwnershipFrame before after := by
  intro location
  by_cases same : location = modified
  · subst location
    simp [beforeFound, afterFound, objectEq]
  · rw [frame location same]

/-- Every fuel-bounded persistence traversal changes metadata only; its
ownership graph is exactly the input graph. -/
theorem heapOwnershipFrame_markPersistentLocationFuel
    (fuel : Nat) (heap : Heap) (location : Location) :
    HeapOwnershipFrame heap
      (markPersistentLocationFuel fuel heap location) := by
  induction fuel generalizing heap location with
  | zero => exact .refl heap
  | succ fuel ih =>
      rw [markPersistentLocationFuel]
      cases found : findCell? heap location with
      | none => exact .refl heap
      | some cell =>
          by_cases skip : !cell.live || cell.persistent
          · simp [skip]
            exact .refl heap
          · simp only [skip, Bool.false_eq_true, ite_false]
            obtain ⟨after, post⟩ :=
              replaceCell_spec_of_find heap location cell
                { cell with rc := 0, persistent := true } found
            rw [post.replaced]
            have parentFrame : HeapOwnershipFrame heap after :=
              heapOwnershipFrame_replace found post.target post.frame rfl
            have foldFrame (values : Array Value) (start : Heap) :
                HeapOwnershipFrame start
                  (values.foldl (init := start) fun next value =>
                    match value with
                    | .object (.heap child) =>
                        markPersistentLocationFuel fuel next child
                    | _ => next) := by
              rw [← Array.foldl_toList]
              generalize values.toList = items
              induction items generalizing start with
              | nil => exact .refl start
              | cons value items itemsIH =>
                  simp only [List.foldl]
                  have headFrame : HeapOwnershipFrame start
                      (match value with
                      | .object (.heap child) =>
                          markPersistentLocationFuel fuel start child
                      | _ => start) := by
                    cases value with
                    | object reference =>
                        cases reference with
                        | tagged payload => exact .refl start
                        | heap child => exact ih start child
                    | usize | scalar | erased | reuseToken =>
                        exact .refl start
                  exact headFrame.trans (itemsIH _)
            exact parentFrame.trans
              (foldFrame cell.object.ownedValues after)

/-- Number of currently live semantic heap entries. Recursive release strictly
decreases this measure before descending into owned children. -/
def liveCellCount : Heap → Nat
  | [] => 0
  | (_, cell) :: rest =>
      (if cell.live then 1 else 0) + liveCellCount rest

theorem liveCellCount_le_length (heap : Heap) :
    liveCellCount heap ≤ heap.length := by
  induction heap with
  | nil => exact Nat.zero_le 0
  | cons entry rest ih =>
      obtain ⟨location, cell⟩ := entry
      simp only [liveCellCount, List.length_cons]
      cases cell.live <;> simp <;> omega

/-- Replacing the first matching heap entry exchanges exactly the liveness
contribution of the old and new cells. -/
theorem replaceCell_liveCellCount
    (found : findCell? before location = some current)
    (replaced : replaceCell before location replacement = some after) :
    liveCellCount after + (if current.live then 1 else 0) =
      liveCellCount before + (if replacement.live then 1 else 0) := by
  induction before generalizing after with
  | nil => simp [findCell?] at found
  | cons entry rest recurse =>
      obtain ⟨candidate, cell⟩ := entry
      by_cases here : candidate = location
      · subst candidate
        simp [findCell?] at found
        subst current
        simp [replaceCell] at replaced
        subst after
        simp only [liveCellCount]
        omega
      · have tailFound : findCell? rest location = some current := by
          simpa [findCell?, here] using found
        generalize tailEq :
          replaceCell rest location replacement = tailResult at replaced
        cases tailResult with
        | none => simp [replaceCell, here, tailEq] at replaced
        | some tailAfter =>
            simp [replaceCell, here, tailEq] at replaced
            subst after
            have tailCount := recurse tailFound tailEq
            simp only [liveCellCount]
            omega

/-- Runtime-level form of `replaceCell_liveCellCount`. -/
theorem setCell_liveCellCount
    (found : findCell? runtime.heap location = some current)
    (effect : setCell runtime location replacement = .ok result) :
    liveCellCount result.heap + (if current.live then 1 else 0) =
      liveCellCount runtime.heap + (if replacement.live then 1 else 0) := by
  unfold setCell at effect
  generalize replacedEq :
    replaceCell runtime.heap location replacement = replaced at effect
  cases replaced with
  | none => simp at effect
  | some heap =>
      simp only at effect
      cases effect
      exact replaceCell_liveCellCount found replacedEq

/-- Successful recursive release never increases the number of live heap
entries. -/
theorem decLocationFuel_liveCellCount_le
    (operation : decLocationFuel fuel runtime location = .ok result) :
    liveCellCount result.heap ≤ liveCellCount runtime.heap := by
  induction fuel generalizing runtime result location with
  | zero =>
      simp [decLocationFuel] at operation
  | succ fuel recurse =>
      generalize cellEq : getLiveCell runtime location = cellResult
      cases cellResult with
      | error fault =>
          simp [decLocationFuel, cellEq, Bind.bind, Except.bind] at operation
      | ok cell =>
          rcases getLiveCell_spec cellEq with ⟨found, live⟩
          by_cases persistent : cell.persistent = true
          · have noop :
                decLocationFuel (fuel + 1) runtime location = .ok runtime := by
              simp only [decLocationFuel, cellEq, Bind.bind, Except.bind]
              rw [if_pos persistent]
              rfl
            rw [noop] at operation
            have resultEq := Except.ok.inj operation
            subst result
            exact Nat.le_refl _
          · by_cases zero : cell.rc = 0
            · simp [decLocationFuel, cellEq, Bind.bind, Except.bind,
                persistent, zero] at operation
            · by_cases above : 1 < cell.rc
              · have count := setCell_liveCellCount found
                  (by simpa [decLocationFuel, cellEq, Bind.bind, Except.bind,
                    persistent, zero, above] using operation)
                simp [live] at count
                omega
              · simp only [decLocationFuel, cellEq, Bind.bind,
                  Except.bind] at operation
                rw [if_neg persistent, if_neg zero, if_neg above] at operation
                generalize parentEq :
                  setCell runtime location { cell with rc := 0, live := false } =
                    parentResult at operation
                cases parentResult with
                | error fault =>
                    simp [parentEq] at operation
                | ok parent =>
                    dsimp only at operation
                    have parentCount := setCell_liveCellCount found parentEq
                    simp [live] at parentCount
                    have foldLe : ∀ (values : List Value)
                        (before after : RuntimeState),
                        values.foldlM (init := before) (fun next value =>
                          match value with
                          | .object (.heap child) =>
                              decLocationFuel fuel next child
                          | _ => .ok next) = .ok after →
                        liveCellCount after.heap ≤
                          liveCellCount before.heap := by
                      intro values
                      induction values with
                      | nil =>
                          intro before after folded
                          have same := Except.ok.inj folded
                          subst after
                          exact Nat.le_refl _
                      | cons value values tailIH =>
                          intro before after folded
                          simp only [List.foldlM_cons, Bind.bind,
                            Except.bind] at folded
                          cases value with
                          | object reference =>
                              cases reference with
                              | tagged payload =>
                                  exact tailIH before after folded
                              | heap child =>
                                  dsimp only at folded
                                  cases childEq :
                                      decLocationFuel fuel before child with
                                  | error fault =>
                                      rw [childEq] at folded
                                      contradiction
                                  | ok middle =>
                                      rw [childEq] at folded
                                      exact Nat.le_trans (tailIH middle after folded)
                                        (recurse childEq)
                          | usize | scalar | erased | reuseToken =>
                              exact tailIH before after folded
                    rw [← Array.foldlM_toList] at operation
                    have finalLe := foldLe cell.object.ownedValues.toList
                      parent result operation
                    omega

end Fir.LeanIR.Impure
