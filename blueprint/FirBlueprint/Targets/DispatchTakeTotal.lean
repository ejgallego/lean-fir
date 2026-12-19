import FirBlueprint.Targets.ClosureTakeFrame
import FirBlueprint.Targets.ClosureApplicationTotal
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Consuming the live closure of a saturated call resolution succeeds whenever
the closure is owned or persistent and, in the shared ordinary case,
every heap capture is live. The take preserves the non-heap runtime fields
(`nextLocation`, `globals`, `trace`, and `world`).

The semantic `takeClosureApplication` operates over unbounded `Nat` reference
counts, so no `UInt32.size` capacity bound is required here. -/
theorem saturated_take_safe
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {env : Env} {rt : RuntimeState}
    {site : SaturatedClosureCallSite context decl env}
    (r : SaturatedClosureCallResolution context rt site)
    (rcOrPersistent : 0 < r.cell.rc ∨ r.cell.persistent = true)
    (capturesLive : r.cell.persistent = false → 1 < r.cell.rc → ∀ l, Value.object (.heap l) ∈ r.captures.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) :
    ∃ consumed,
      Fir.LeanIR.Impure.takeClosureApplication rt r.location =
        .ok (consumed, r.function, r.arity, r.captures) ∧
      consumed.nextLocation = rt.nextLocation ∧
      consumed.globals = rt.globals ∧
      consumed.trace = rt.trace ∧
      consumed.world = rt.world := by
  obtain ⟨consumed, hTake⟩ :=
    (takeClosureApplication_iff r.cellFound r.cellLive r.cellObjectEq).mpr
      ⟨rcOrPersistent, capturesLive⟩
  refine ⟨consumed, hTake, ?_⟩
  rw [(closureTake_effect hTake).1]
  exact ⟨rfl, rfl, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
