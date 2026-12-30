import Fir.Wasm.Emit.ResidentString
import Interpreter.Wasm.Syntax
import FirTalos.Correctness.Semantics

open Fir.Wasm

namespace FirTalos.Binary.StringTailGrowth

/-- Adapted Wasm instructions for the emitter's shared String growth-capacity
selection. This is used by both append and pushn proofs, so the capacity cap,
wrap correction, and doubling branch have one proof-side representation. -/
def selectGrowthCapacityProg (exclusiveIdx capacityIdx totalIdx newCapacityIdx oomIdx : Nat) :
    Wasm.Program := [
  .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
  .localGet totalIdx,
  .ltU,
  .iff 0 0 [.call oomIdx] [],
  .localGet exclusiveIdx,
  .iff 0 0
    [.localGet capacityIdx, .localGet totalIdx, .add, .localSet newCapacityIdx]
    [.localGet totalIdx, .localGet totalIdx, .add, .localSet newCapacityIdx],
  .localGet newCapacityIdx,
  .localGet totalIdx,
  .ltU,
  .iff 0 0
    [.const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localSet newCapacityIdx] [],
  .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
  .localGet newCapacityIdx,
  .ltU,
  .iff 0 0
    [.const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
      .localSet newCapacityIdx] []]

/-- The sum of two capped String byte lengths still fits the Wasm32 natural
comparison used before the growth-capacity guard. -/
theorem maxContainerBytes_twice_lt_u32 :
    2 * Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes < UInt32.size := by
  norm_num [Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes, UInt32.size]

/-- The source StringHeaderAt short-length invariant matches the resident allocator cap. -/
theorem maxImmediatePayload_eq_maxContainerBytes :
    Fir.Wasm.Concrete.maxImmediatePayload =
      Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes := by
  decide

/-- Two source strings satisfying `StringHeaderAt.short` have a combined byte length
that does not wrap the Wasm32 addition used by `String.Internal.append`. -/
theorem shortStringPair_total_lt_u32 {left right : Nat}
    (leftShort : left ≤ Fir.Wasm.Concrete.maxImmediatePayload)
    (rightShort : right ≤ Fir.Wasm.Concrete.maxImmediatePayload) :
    left + right < UInt32.size := by
  have leftCap : left ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes := by
    simpa [maxImmediatePayload_eq_maxContainerBytes] using leftShort
  have rightCap : right ≤ Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes := by
    simpa [maxImmediatePayload_eq_maxContainerBytes] using rightShort
  have hTwice := maxContainerBytes_twice_lt_u32
  omega

/-- `UInt32.ofNat` preserves strict order on values already inside Wasm32's range. -/
theorem uint32_ofNat_lt_of_lt {a b : Nat} (ha : a < UInt32.size) (hb : b < UInt32.size)
    (hab : a < b) : UInt32.ofNat a < UInt32.ofNat b := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' ha, UInt32.toNat_ofNat_of_lt' hb]
  exact hab

/-- A call known to trap establishes any postcondition that accepts that trap;
the following instructions are unreachable. -/
private theorem wp_call_trap {n : Wasm.Module} {id : Nat} {rest : Wasm.Program}
    {Q : Wasm.Assertion Unit} {st st' : Wasm.Store Unit} {s : Wasm.Locals}
    {msg : String}
    (hTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n id st s.values {} = .Trap st' msg)
    (hQ : Q (.Trap st' msg)) : Wasm.wp n (.call id :: rest) Q st s {} := by
  unfold Wasm.wp
  obtain ⟨N, hN⟩ := hTrap
  refine ⟨N + 1, fun fuel hle => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [Wasm.exec_call_cons, hN f (by omega)]
  exact hQ

/-- If the generated total exceeds the shared container cap, the first guard
in `selectGrowthCapacityProg` calls OOM and traps. The theorem covers any
suffix because the trap is the returned continuation. This fixed emitter
instance is tagged `program-instance` / `retire-after-linking`. -/
theorem wp_selectGrowthCapacity_oversize
    {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Wasm.Store Unit} {loc : Wasm.Locals} {totalIdx exclusiveIdx capacityIdx newCapacityIdx oomIdx total : Nat}
    (hTotal : UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes <
      UInt32.ofNat total)
    (hGetTotal : loc.get totalIdx = some (.i32 (UInt32.ofNat total)))
    {trapStore : Wasm.Store Unit} {trapMessage : String}
    (hOomTrap : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n oomIdx st loc.values {} = .Trap trapStore trapMessage)
    (hQTrap : Q (.Trap trapStore trapMessage)) :
    Wasm.wp n (selectGrowthCapacityProg exclusiveIdx capacityIdx totalIdx newCapacityIdx oomIdx ++ rest)
      Q st loc {} := by
  have hGuard : Wasm.wp n
      ([.const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
       .localGet totalIdx, .ltU, .iff 0 0 [.call oomIdx] []] ++
        [.localGet exclusiveIdx,
         .iff 0 0
           [.localGet capacityIdx, .localGet totalIdx, .add, .localSet newCapacityIdx]
           [.localGet totalIdx, .localGet totalIdx, .add, .localSet newCapacityIdx],
         .localGet newCapacityIdx, .localGet totalIdx, .ltU,
         .iff 0 0
           [.const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
            .localSet newCapacityIdx] [],
         .const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
         .localGet newCapacityIdx, .ltU,
         .iff 0 0
           [.const (UInt32.ofNat Fir.Wasm.Emit.ResidentContainerLayout.maxContainerBytes),
            .localSet newCapacityIdx] []] ++ rest)
      Q st loc {} := by
    have hGetTotal' := hGetTotal
    unfold Wasm.Locals.get at hGetTotal'
    simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.wp_ltU_cons,
      Wasm.Locals.get, hGetTotal']
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left hTotal]
    exact wp_call_trap hOomTrap (by simpa using hQTrap)
  simpa [selectGrowthCapacityProg, List.append_assoc] using hGuard

end FirTalos.Binary.StringTailGrowth
