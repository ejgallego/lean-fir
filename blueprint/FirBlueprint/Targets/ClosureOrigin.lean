import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A property of the payload of a closure. Reference counts and
persistence flags can change without altering this payload. -/
abbrev ClosureRule := Name → Nat → Array Value → Prop

/-- Only live, accessible cells need an origin. This definition uses
the runtime lookup, including its first-match behavior. -/
def ClosureHeap (rule : ClosureRule) (heap : Heap) : Prop :=
  ∀ l c fn arity fixed, findCell? heap l = some c → c.live = true →
    c.object = .closure fn arity fixed → rule fn arity fixed

/-- The selected name has a source declaration, the stored arity is
exact, and at least one argument is still missing. -/
def ClosureOrigin (program : ImpureProgram) (names : Array Name) : ClosureRule :=
  fun fn arity fixed => names.contains fn = true ∧
    ∃ target, program.findDecl? fn = some target ∧
      arity = target.params.size ∧ fixed.size < arity

variable {rule : ClosureRule} {rt after : RuntimeState}
  {l : Location} {c replacement : HeapCell}

theorem ClosureHeap.empty (rule : ClosureRule) : ClosureHeap rule [] := by
  intro _ _ _ _ _ missing
  cases missing

theorem ClosureHeap.alloc (valid : ClosureHeap rule rt.heap)
    (obj : HeapObject) (persistent : Bool)
    (allowed : ∀ fn arity fixed, obj = .closure fn arity fixed → rule fn arity fixed) :
    ClosureHeap rule (Fir.LeanIR.Impure.alloc rt obj persistent).1.heap := by
  intro loc cell fn arity fixed found live payload
  by_cases same : rt.nextLocation = loc
  · simp [Fir.LeanIR.Impure.alloc, findCell?, same] at found
    subst cell
    exact allowed fn arity fixed payload
  · exact valid loc cell fn arity fixed
      (by simpa [Fir.LeanIR.Impure.alloc, findCell?, same] using found) live payload

theorem ClosureHeap.set (valid : ClosureHeap rule rt.heap)
    (found : findCell? rt.heap l = some c)
    (set : setCell rt l replacement = .ok after)
    (allowed : ∀ fn arity fixed, replacement.live = true →
      replacement.object = .closure fn arity fixed → rule fn arity fixed) :
    ClosureHeap rule after.heap := by
  obtain ⟨mid, ok, hit, other, _⟩ := setCell_spec_of_find rt l c replacement found
  cases Except.ok.inj (ok.symm.trans set)
  intro loc cell fn arity fixed lookup live payload
  by_cases same : loc = l
  · subst loc
    cases Option.some.inj (hit.symm.trans lookup)
    exact allowed fn arity fixed live payload
  · rw [other loc same] at lookup
    exact valid loc cell fn arity fixed lookup live payload

theorem liveCell_lookup {rt : RuntimeState} {l : Location} {c : HeapCell}
    (read : getLiveCell rt l = .ok c) :
    findCell? rt.heap l = some c ∧ c.live = true := by
  unfold getLiveCell at read
  split at read
  · split at read
    · cases read
      exact ⟨by assumption, by assumption⟩
    · contradiction
  · contradiction

theorem ClosureHeap.metadata (valid : ClosureHeap rule rt.heap)
    (read : getLiveCell rt l = .ok c)
    (set : setCell rt l replacement = .ok after)
    (same : replacement.object = c.object) :
    ClosureHeap rule after.heap := by
  obtain ⟨found, live⟩ := liveCell_lookup read
  exact valid.set found set fun fn arity fixed _ payload =>
    valid l c fn arity fixed found live (same.symm.trans payload)

theorem ClosureHeap.fold {α : Type} {xs : List α}
    {f : RuntimeState → α → Except RuntimeFault RuntimeState}
    (valid : ClosureHeap rule rt.heap)
    (each : ∀ {s t : RuntimeState} x, ClosureHeap rule s.heap → f s x = .ok t → ClosureHeap rule t.heap)
    (ok : xs.foldlM f rt = .ok after) :
    ClosureHeap rule after.heap := by
  induction xs generalizing rt with
  | nil => cases ok; exact valid
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : f rt x with
    | error err => simp [h, Bind.bind, Except.bind] at ok
    | ok mid =>
      rw [h] at ok
      exact ih (each x valid h) ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
