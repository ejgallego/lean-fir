import FirBlueprint.Targets.OriginReachable

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A handler preserves every property of live closure payloads.
It can freely allocate and rewrite non-closure objects. -/
def PreservesClosures
    (handler : ExternalRequest → RuntimeState → Except RuntimeFault ExternalResponse) : Prop :=
  ∀ {rule : ClosureRule} {req : ExternalRequest} {rt : RuntimeState} {response : ExternalResponse},
    ClosureHeap rule rt.heap → handler req rt = .ok response → ClosureHeap rule response.heap

/-- An arbitrary successful heap replacement certifies that a
previous binding existed, even without a separate lookup premise. -/
private theorem existing_cell_of_replace {heap after : Heap} {l : Location}
    {cell : HeapCell} (ok : replaceCell heap l cell = some after) :
    ∃ c, findCell? heap l = some c := by
  induction heap generalizing after with
  | nil => cases ok
  | cons head rest ih =>
    obtain ⟨x, old⟩ := head
    by_cases same : x = l
    · exact ⟨old, by simp [findCell?, same]⟩
    · cases step : replaceCell rest l cell with
      | none => simp [replaceCell, same, step] at ok
      | some mid =>
        obtain ⟨c, found⟩ := ih step
        exact ⟨c, by simp [findCell?, same, found]⟩

theorem ClosureHeap.setNonClosure {rule : ClosureRule} {rt after : RuntimeState}
    {l : Location} {cell : HeapCell}
    (valid : ClosureHeap rule rt.heap)
    (ok : setCell rt l cell = .ok after)
    (other : ∀ fn arity fixed, cell.live = true → cell.object ≠ .closure fn arity fixed) :
    ClosureHeap rule after.heap := by
  have existsOld : ∃ c, findCell? rt.heap l = some c := by
    unfold setCell at ok
    split at ok
    · exact existing_cell_of_replace (by assumption)
    · contradiction
  obtain ⟨old, found⟩ := existsOld
  exact valid.set found ok fun fn arity fixed live eq => (other fn arity fixed live eq).elim

/-- The universal property instantiated with membership in the
original live payloads is the host condition for origin preservation. -/
theorem PreservesClosures.noInjection {impl : ExternalImpl}
    (all : PreservesClosures impl.call) : impl.Implements NoClosureInjection := by
  intro req rt response ok
  let old : ClosureRule := fun fn arity fixed =>
    ∃ l c, findCell? rt.heap l = some c ∧ c.live = true ∧ c.object = .closure fn arity fixed
  have valid : ClosureHeap old rt.heap :=
    fun l c _ _ _ found live payload => ⟨l, c, found, live, payload⟩
  exact all valid ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
