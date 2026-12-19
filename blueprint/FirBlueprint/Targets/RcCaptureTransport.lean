import Fir.LeanIR.Runtime

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- If every heap location referenced by `captures` is live in `rt.heap` and `l`
is absent from `rt.heap`, then `Value.object (.heap l)` does not appear in
`captures`. This witness is heap-independent, so it remains usable across
allocation at `l` and subsequent reference-count edits on `l`. -/
theorem rcCapture_notCaptured_of_none
    {rt : RuntimeState} {l : Location} {captures : Array Value}
    (refs : ∀ loc, Value.object (.heap loc) ∈ captures.toList →
      ∃ c, findCell? rt.heap loc = some c ∧ c.live = true)
    (absent : findCell? rt.heap l = none) :
    Value.object (.heap l) ∉ captures.toList := by
  intro hMem
  obtain ⟨c, hFound, _⟩ := refs l hMem
  rw [absent] at hFound
  cases hFound

/-- A change at an uncaptured address preserves liveness when given, and every
pointwise property of live captured cells. In particular it preserves
a bound which depends on the cell's persistence flag. -/
theorem rcCapture_transport
    {before after : RuntimeState} {l : Location} {captures : Array Value}
    {P : Location → HeapCell → Prop}
    (same : ∀ x, x ≠ l → findCell? after.heap x = findCell? before.heap x)
    (notCaptured : Value.object (.heap l) ∉ captures.toList)
    (bounds : ∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? before.heap loc = some c → c.live = true →
      P loc c) :
    ((∀ loc, Value.object (.heap loc) ∈ captures.toList →
      ∃ c, findCell? before.heap loc = some c ∧ c.live = true) →
      ∀ loc, Value.object (.heap loc) ∈ captures.toList →
      ∃ c, findCell? after.heap loc = some c ∧ c.live = true) ∧
    (∀ loc c, Value.object (.heap loc) ∈ captures.toList →
      findCell? after.heap loc = some c → c.live = true →
      P loc c) := by
  refine ⟨?_, ?_⟩
  · intro refs loc hMem
    have hNe : loc ≠ l := fun hEq => notCaptured (hEq ▸ hMem)
    obtain ⟨c, hFound, hLive⟩ := refs loc hMem
    exact ⟨c, (same loc hNe).trans hFound, hLive⟩
  · intro loc c hMem hFoundAfter hLive
    have hNe : loc ≠ l := fun hEq => notCaptured (hEq ▸ hMem)
    have hFoundBefore : findCell? before.heap loc = some c :=
      (same loc hNe).symm.trans hFoundAfter
    exact bounds loc c hMem hFoundBefore hLive

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
