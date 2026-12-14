import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Resuming from an external call preserves `StateOrigin` whenever the
response heap preserves the closure-origin invariant. Control transitions to
`.yielded response.value`, while the program, join environment, and frame stack
are inherited from `waiting`. -/
theorem resume_origin {p : ImpureProgram} {names : Array Name}
    {request : ExternalRequest} {waiting : MachineState} {response : ExternalResponse}
    (state : StateOrigin p names waiting)
    (heap : ClosureHeap (ClosureOrigin p names) response.heap) :
    StateOrigin p names (resumeExternal request waiting response) :=
  { program := state.program
    heap := heap
    control := trivial
    joins := state.joins
    frames := state.frames }

/-- Any heap transition that does not inject a new live closure payload
preserves `ClosureHeap rule` for an arbitrary `rule : ClosureRule`.
Live closures may move to different locations or change metadata, and
non-closure or dead heap cells may change arbitrarily. -/
theorem ClosureHeap.noInjection {rule : ClosureRule} {oldHeap newHeap : Heap}
    (valid : ClosureHeap rule oldHeap)
    (preserved : ∀ l c fn arity fixed,
      findCell? newHeap l = some c → c.live = true → c.object = .closure fn arity fixed →
      ∃ oldLoc oldCell,
        findCell? oldHeap oldLoc = some oldCell ∧
        oldCell.live = true ∧
        oldCell.object = .closure fn arity fixed) :
    ClosureHeap rule newHeap := by
  intro l c fn arity fixed found live payload
  obtain ⟨oldLoc, oldCell, oldFound, oldLive, oldPayload⟩ :=
    preserved l c fn arity fixed found live payload
  exact valid oldLoc oldCell fn arity fixed oldFound oldLive oldPayload

/-- Concrete sufficient condition for `resume_origin`: an external call
preserves `StateOrigin` whenever every live closure in `response.heap` has a
live closure with the same payload in `waiting.runtime.heap`, regardless of how
non-closure cells, dead cells, or closure locations change. -/
theorem resume_origin_noInjection {p : ImpureProgram} {names : Array Name}
    {request : ExternalRequest} {waiting : MachineState} {response : ExternalResponse}
    (state : StateOrigin p names waiting)
    (preserved : ∀ l c fn arity fixed,
      findCell? response.heap l = some c → c.live = true → c.object = .closure fn arity fixed →
      ∃ oldLoc oldCell,
        findCell? waiting.runtime.heap oldLoc = some oldCell ∧
        oldCell.live = true ∧
        oldCell.object = .closure fn arity fixed) :
    StateOrigin p names (resumeExternal request waiting response) :=
  resume_origin state (state.heap.noInjection preserved)

private theorem findCell?_append_nonClosure {added oldHeap : Heap}
    (noClosures : ∀ entry ∈ added, entry.2.live = true →
      ∀ fn arity fixed, entry.2.object ≠ .closure fn arity fixed)
    {l : Location} {c : HeapCell} {fn : Name} {arity : Nat} {fixed : Array Value}
    (found : findCell? (added ++ oldHeap) l = some c)
    (live : c.live = true)
    (payload : c.object = .closure fn arity fixed) :
    findCell? oldHeap l = some c := by
  induction added with
  | nil => exact found
  | cons head rest ih =>
    simp only [List.cons_append, findCell?] at found
    split at found
    · cases found
      exact absurd payload (noClosures head (by simp) live fn arity fixed)
    · exact ih (fun entry mem => noClosures entry (List.mem_cons_of_mem head mem)) found

/-- Concrete heap-extension corollary of `resume_origin_noInjection`: prepending
any number of non-closure (or dead) cells onto `waiting.runtime.heap`—including
leaving the heap unchanged (`added = []`) or allocating literals, numbers,
constructors, strings, or arrays—preserves `StateOrigin`. -/
theorem resume_origin_prependNonClosures {p : ImpureProgram} {names : Array Name}
    {request : ExternalRequest} {waiting : MachineState} {response : ExternalResponse}
    (state : StateOrigin p names waiting)
    (added : Heap)
    (heapEq : response.heap = added ++ waiting.runtime.heap)
    (noClosures : ∀ entry ∈ added, entry.2.live = true →
      ∀ fn arity fixed, entry.2.object ≠ .closure fn arity fixed) :
    StateOrigin p names (resumeExternal request waiting response) :=
  resume_origin_noInjection state fun l c fn arity fixed found live payload => by
    rw [heapEq] at found
    exact ⟨l, c, findCell?_append_nonClosure noClosures found live payload, live, payload⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
