import FirTalos.Binary.RuntimeHeadroomMutation
import FirTalos.ConcreteReuse

/-!
# The heap cursor during release and closure matching

Releasing a block changes the header and possibly the free list. It never
moves the frontier, including when the parent recursively releases children.
Matching a closure can also consume the parent and retain owned captures.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Headroom
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete

/-- Both recursive decrements and retaining captures fold a state transformer
over owned children. The cursor stays fixed across every successful prefix. -/
private theorem fold_cursor
    {step : MemoryState → Word32 → Except ConcreteError MemoryState}
    (same : ∀ {s s' word}, step s word = .ok s' → s'.heapCursor = s.heapCursor)
    {words : List Word32} {state state' : MemoryState}
    (ran : words.foldlM step state = .ok state') :
    state'.heapCursor = state.heapCursor := by
  induction words generalizing state with
  | nil => cases ran; rfl
  | cons word rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at ran
    cases first : step state word with
    | error e => simp [first] at ran
    | ok next =>
      rw [first] at ran
      exact (ih ran).trans (same first)

private theorem deleteObject_cursor {state state' : MemoryState} {object : Word32}
    (ran : deleteObject state object = .ok state') : state'.heapCursor = state.heapCursor := by
  unfold deleteObject at ran
  simp only [bind, Except.bind, pure, Except.pure] at ran
  repeat' split at ran
  all_goals first | exact writeLiveHeader_cursor ran | cases ran
  rfl

private theorem decrementReferenceOnceFuel_cursor (fuel : Nat) (descriptors : ClosureDescriptorTable)
    {state state' : MemoryState} {object : Word32} {check : Bool}
    (ran : decrementReferenceOnceFuel fuel state object check descriptors = .ok state') :
    state'.heapCursor = state.heapCursor := by
  induction fuel generalizing state state' object check with
  | zero =>
    simp only [decrementReferenceOnceFuel, bind, Except.bind, pure, Except.pure] at ran
    repeat' split at ran
    all_goals cases ran
    all_goals rfl
  | succ fuel ih =>
    simp only [decrementReferenceOnceFuel, bind, Except.bind, pure, Except.pure] at ran
    repeat' split at ran
    all_goals
      first
      | exact writeLiveHeader_cursor ran
      | cases ran; done
      | cases ran; rfl
      | rename_i wrote
        exact (fold_cursor (fun h => ih h) ran).trans (writeLiveHeader_cursor wrote)

private theorem decrementReferenceOnce_cursor {descriptors : ClosureDescriptorTable}
    {state state' : MemoryState} {object : Word32} {check : Bool}
    (ran : decrementReferenceOnce state object check descriptors = .ok state') :
    state'.heapCursor = state.heapCursor :=
  decrementReferenceOnceFuel_cursor _ descriptors ran

private theorem decrementReference_cursor (descriptors : ClosureDescriptorTable)
    {state state' : MemoryState} {object : Word32} {amount : Nat} {check : Bool}
    (ran : decrementReference state object amount check descriptors = .ok state') :
    state'.heapCursor = state.heapCursor := by
  unfold decrementReference at ran
  exact fold_cursor (fun h => decrementReferenceOnce_cursor h) ran

private theorem retain_cursor {state state' : MemoryState} {object : Word32}
    (ran : retainClosureCapture state object = .ok state') :
    state'.heapCursor = state.heapCursor := by
  unfold retainClosureCapture at ran
  split at ran
  · cases ran; rfl
  · exact incrementReference_cursor_eq ran

theorem takeClosureApplication_cursor
    {state state' : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {object : Word32} {application : ClosureApplication}
    (taken : takeClosureApplication state dispatch descriptors object = .ok (state', application)) :
    state'.heapCursor = state.heapCursor := by
  unfold takeClosureApplication at taken
  simp only [bind, Except.bind, pure, Except.pure] at taken
  repeat' split at taken
  all_goals cases taken
  all_goals
    first
    | rfl
    | apply deleteObject_cursor
      assumption
    | rename_i dec _ retained
      exact (fold_cursor (fun h => retain_cursor h) retained).trans (decrementReferenceOnce_cursor dec)

private theorem deleteIn_cursor {state state' : MemoryState} {blocks blocks' : ReleasedBlockIndex}
    {object : Word32}
    (ran : deleteIn (state, blocks) object = .ok (state', blocks')) :
    state'.heapCursor = state.heapCursor := by
  have mapped : (deleteIn (state, blocks) object).map Prod.fst = .ok state' := by
    rw [ran]
    rfl
  rw [deleteIn_state] at mapped
  have core : deleteObject state object = .ok state' := by
    cases h : deleteObject state object with
    | error e => simp [h] at mapped
    | ok out =>
        simp [h] at mapped
        cases mapped
        rfl
  exact deleteObject_cursor core

private theorem releaseMany_cursor (descriptors : ClosureDescriptorTable)
    {state state' : MemoryState} {blocks blocks' : ReleasedBlockIndex}
    {object : Word32} {amount : Nat} {check : Bool}
    (ran : releaseMany (state, blocks) object amount check descriptors = .ok (state', blocks')) :
    state'.heapCursor = state.heapCursor := by
  have mapped : (releaseMany (state, blocks) object amount check descriptors).map Prod.fst = .ok state' := by
    rw [ran]
    rfl
  rw [releaseMany_state] at mapped
  cases h : decrementReference state object amount check descriptors with
  | error e => simp [h] at mapped
  | ok out =>
      simp [h] at mapped
      cases mapped
      exact decrementReference_cursor descriptors h

theorem decrementReuse_cursor {amount : Nat} {check : Bool}
    {store after : Wasm.Store Host} {args values : List Wasm.Value}
    (ran : decrementReuse amount check store args = .Return values after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold decrementReuse releaseStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rename_i released
  exact (releaseMany_cursor _ released).symm.le

theorem deleteReuse_cursor
    {store after : Wasm.Store Host} {args values : List Wasm.Value}
    (ran : deleteReuse store args = .Return values after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold deleteReuse releaseStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rename_i released
  exact (deleteIn_cursor released).symm.le

theorem hostCursorGrow_closureMatchesFn (function : Lean.Name) (arity fixed : Nat) :
    ∀ {store after args values}, (closureMatchesFn function arity fixed).invoke store args =
      .Return values after → store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  intro store after args values ran
  unfold closureMatchesFn closureMatchesStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  · rfl
  · rename_i taken
    exact (takeClosureApplication_cursor taken).symm.le

/-! ## The two operations of a closure application with reuse -/

theorem beginApplicationIn_cursor {state state' : MemoryState} {blocks blocks' : ReleasedBlockIndex}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} {object : Word32}
    {application : ClosureApplication} {remaining : Nat}
    (ran : beginApplicationIn (state, blocks) dispatch descriptors object = .ok ((state', blocks'), application, remaining)) :
    state'.heapCursor = state.heapCursor := by
  unfold beginApplicationIn at ran
  simp only [bind, Except.bind, pure, Except.pure] at ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  next taken =>
  repeat' split at ran
  all_goals cases ran
  · exact takeClosureApplication_cursor taken
  · exact takeClosureApplication_cursor taken
  · next wrote => exact writeLiveHeader_cursor wrote

theorem finishApplicationIn_cursor {state state' : MemoryState} {blocks blocks' : ReleasedBlockIndex} {object : Word32}
    (ran : finishApplicationIn (state, blocks) object = .ok (state', blocks')) : state'.heapCursor = state.heapCursor := by
  unfold finishApplicationIn at ran
  simp only [bind, Except.bind, pure, Except.pure] at ran
  repeat' split at ran
  · cases ran
  · cases ran; rfl
  · exact deleteIn_cursor ran

theorem closureMatchesReuse_cursor {function : Lean.Name} {arity fixed : Nat} {store after : Wasm.Store Host}
    {args values : List Wasm.Value} (returned : closureMatchesReuse function arity fixed store args = .Return values after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold closureMatchesReuse at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  · exact Nat.le_refl _
  · next begun => exact (beginApplicationIn_cursor begun).symm.le

theorem closureProjReuse_cursor {function : Lean.Name} {arity fixed index : Nat} {kind : AbiKind}
    {store after : Wasm.Store Host} {args values : List Wasm.Value}
    (returned : closureProjReuse function arity fixed index kind store args = .Return values after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  unfold closureProjReuse at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  · next finished => exact (finishApplicationIn_cursor finished).symm.le
  · exact Nat.le_refl _

end FirTalos.Linking.Headroom
