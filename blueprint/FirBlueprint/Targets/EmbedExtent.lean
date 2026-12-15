import FirBlueprint.Targets.EmbedFrontier
import FirBlueprint.Targets.EmbedType
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry


/-- A successful row consumes exactly its computed byte charge. In
particular, no failed allocation can be hidden behind a cheaper later
parameter. -/
theorem embedRow?_extent {heap final : MemoryState} {ks : List AbiKind} {vs : List Value}
    {tail output : List Wasm.Value} (valid : heap.FrontierInvariant)
    (budget : heap.AddressSpaceBudget 0)
    (encoded : embedRow? heap ks vs tail = some (final, output)) :
    final.heapCursor = heap.heapCursor + rowBytes vs ∧ final.FrontierInvariant ∧
      final.AddressSpaceBudget 0 := by
  induction ks generalizing heap vs tail with
  | nil =>
    cases vs with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj encoded)
      exact ⟨rfl, valid, budget⟩
    | cons => cases encoded
  | cons k ks ih =>
    cases vs with
    | nil => cases encoded
    | cons v vs =>
      cases first : embedLane? heap k v with
      | none => simp [embedRow?, first] at encoded
      | some p =>
        obtain ⟨mid, x⟩ := p
        have step : mid.heapCursor = heap.heapCursor + argumentBytes v ∧
            mid.FrontierInvariant ∧ mid.heapCursor ≤ wordModulus := by
          unfold embedLane? at first
          split at first
          · split at first
            · rename_i result word ok
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first)
              exact encodeTagged_success_extent valid budget ok
            · cases first
          · split at first
            · rename_i result word ok
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj first)
              exact encodeTagged_success_extent valid budget ok
            · cases first
          · obtain ⟨lane, got, eq⟩ := Option.map_eq_some_iff.mp first
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
            have zero : argumentBytes v = 0 := by
              cases v with
              | object ref => simp [basicLane?_object] at got
              | _ => rfl
            exact ⟨by rw [zero, Nat.add_zero], valid, budget.endWithinAddressSpace⟩
        have next : mid.AddressSpaceBudget 0 :=
          ⟨by have := budget.cursorPositive; omega, step.2.2⟩
        simp only [embedRow?, first] at encoded
        obtain ⟨size, frontier, left⟩ := ih step.2.1 next encoded
        exact ⟨by rw [size, step.1, rowBytes_cons, Nat.add_assoc], frontier, left⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
