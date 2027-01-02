module

public import FirTalos.Binary.NatBankWalk

/-!
# Private two-slot lifetime for the abstract `Nat.pow` walk

This file records the pointer lifetime hidden by `NatBanks.walk`. The run
carries a proof on every product event that the selected slot is disjoint from
the live accumulator, or that an immediate product writes no slot. It does not
refine the Wasm instruction execution of resident `Nat.mul`.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.BankLifetime

open Fir.Compiler.NatBanks
open Fir.Compiler.NatAllocation
open Fir.LeanIR

inductive Slot where
  | first
  | second
  deriving DecidableEq, Repr

def Slot.other : Slot → Slot
  | .first => .second
  | .second => .first

@[simp] theorem Slot.other_other (p : Slot) : p.other.other = p := by cases p <;> rfl
@[simp] theorem Slot.other_ne (p : Slot) : p.other ≠ p := by cases p <;> decide

/-- `next` is the next slot the allocator will return. If the current
accumulator is bank-backed, it occupies the other slot. -/
structure Life where
  next : Slot
  live : Option Slot
  consistent : match live with
    | none => True
    | some p => next = p.other

/-- A proof-carrying multiplication event: small products make no bank write;
a heap product writes `before.next`, and the proof rules out the live slot. -/
structure ProductEvent where
  before : Life
  result : Nat
  noClobber : result ≤ Impure.maxTaggedPayload ∨
    ∀ p, before.live = some p → before.next ≠ p

structure WalkRun where
  value : Nat
  life : Life
  events : List ProductEvent

/-- The selected bank for a heap result; tagged products do not toggle. -/
def writeSlot (s : Life) (n : Nat) : Option Slot :=
  if n ≤ Impure.maxTaggedPayload then none else some s.next

theorem writeSlot_disjoint_live (s : Life) (n : Nat) :
    ∀ p, s.live = some p → writeSlot s n = some s.next → s.next ≠ p := by
  intro p live write
  cases hLive : s.live with
  | none => simp [hLive] at live
  | some q =>
    have qp : p = q := Option.some.inj (live.symm.trans hLive)
    subst p
    have hNext : s.next = q.other := by simpa [hLive] using s.consistent
    intro eq
    exact Slot.other_ne q (hNext.symm.trans eq)

def advance (s : Life) (n : Nat) : Life :=
  if n ≤ Impure.maxTaggedPayload then ⟨s.next, none, trivial⟩
  else ⟨s.next.other, some s.next, rfl⟩

theorem advance_tagged (s : Life) (n : Nat) (small : n ≤ Impure.maxTaggedPayload) :
    (advance s n).next = s.next ∧ (advance s n).live = none := by
  simp [advance, small]

theorem advance_heap (s : Life) (n : Nat) (large : Impure.maxTaggedPayload < n) :
    (advance s n).next = s.next.other ∧ (advance s n).live = some s.next := by
  simp [advance, Nat.not_le.mpr large]

def event (s : Life) (n : Nat) : ProductEvent := by
  by_cases small : n ≤ Impure.maxTaggedPayload
  · exact ⟨s, n, Or.inl small⟩
  · refine ⟨s, n, Or.inr ?_⟩
    intro p live
    apply writeSlot_disjoint_live s n p live
    simp [writeSlot, small]

/-- Carry selector, live accumulator owner and checked write events through
the same schedule as `NatBanks.walk`. -/
def walkSlots (x y : Nat) : Nat → Nat → Life → Option WalkRun
  | 0, acc, state => some ⟨acc, state, []⟩
  | i + 1, acc, state => do
      let sq ← multiply acc acc
      let sqEvent := event state sq
      let stateSq := advance state sq
      let (next, stateNext, stepEvents) ←
        if (y / 2 ^ i) % 2 = 1 then do
          let prod ← multiply sq x
          pure (prod, advance stateSq prod, [event stateSq prod])
        else pure (sq, stateSq, [])
      let tail ← walkSlots x y i next stateNext
      pure ⟨tail.value, tail.life, sqEvent :: (stepEvents ++ tail.events)⟩

/-- Erasing lifetime evidence gives the exact existing walk, with the same
capacity-guarded multiplications. -/
theorem walkSlots_project (x y i acc : Nat) (state : Life) :
    (walkSlots x y i acc state).map WalkRun.value = walk x y i acc := by
  induction i generalizing acc state with
  | zero => rfl
  | succ i ih =>
      cases hsq : multiply acc acc with
      | none => simp [walkSlots, walk, hsq]
      | some sq =>
        by_cases bit : (y / 2 ^ i) % 2 = 1
        · cases hp : multiply sq x with
          | none => simp [walkSlots, walk, hsq, bit, hp]
          | some prod =>
              simp only [walkSlots, walk, hsq, ite_eq_left bit]
              cases htail : walkSlots x y i prod (advance (advance state sq) prod) with
              | none =>
                  have ih' := ih prod (advance (advance state sq) prod)
                  simpa [walkSlots, walk, hsq, bit, hp, htail] using ih'
              | some tail =>
                  have ih' := ih prod (advance (advance state sq) prod)
                  rw [htail] at ih'
                  simpa [walkSlots, walk, hsq, bit, hp, htail] using ih'
        · simp only [walkSlots, walk, hsq, ite_eq_right bit]
          cases htail : walkSlots x y i sq (advance state sq) with
          | none =>
              have ih' := ih sq (advance state sq)
              simpa [htail] using ih'
          | some tail =>
              have ih' := ih sq (advance state sq)
              rw [htail] at ih'
              simpa [walkSlots, walk, hsq, bit, htail] using ih'

theorem walkSlots_of_walk {x y i acc result : Nat}
    (run : walk x y i acc = some result) (state : Life) :
    ∃ checked : WalkRun, walkSlots x y i acc state = some checked ∧
      checked.value = result := by
  cases slots : walkSlots x y i acc state with
  | none =>
      have projection := walkSlots_project x y i acc state
      rw [slots] at projection
      rw [run] at projection
      simp at projection
  | some checked =>
      have projection := walkSlots_project x y i acc state
      rw [slots] at projection
      simp only [Option.map_some] at projection
      rw [run] at projection
      exact ⟨checked, rfl, Option.some.inj projection⟩

/-- The actual binary bit scanner projects to the annotated walk. -/
theorem scanSlots_project {x : Nat} {y : UInt32} {i : Nat} {p : UInt32}
    {acc : Nat} (inv : p.toNat = BankWalk.mask i) (state : Life) :
    (walkSlots x y.toNat i acc state).map WalkRun.value =
      BankWalk.scan x y i p acc := by
  rw [walkSlots_project, BankWalk.scan_eq x y i p acc inv]

/-- Consume an actual successful scanner result and recover the same value
with a checked lifetime event for every square and selected multiply. -/
theorem scanSlots_of_scan {x : Nat} {y : UInt32} {i : Nat} {p : UInt32}
    {acc result : Nat} (inv : p.toNat = BankWalk.mask i)
    (run : BankWalk.scan x y i p acc = some result) (state : Life) :
    ∃ checked : WalkRun, walkSlots x y.toNat i acc state = some checked ∧
      checked.value = result := by
  have walkRun : walk x y.toNat i acc = some result := by
    rw [← BankWalk.scan_eq x y i p acc inv]
    exact run
  exact walkSlots_of_walk walkRun state

/-- Source headroom makes the real tagged-exponent walk succeed for every
base/exponent in the generic domain; its event trace records each safe slot
write while preserving the exact power result. -/
theorem power_lifetime {x y : Nat} (hx : 2 ≤ x) (hy : 0 < y)
    (small : charge (x ^ y) ≤ Fir.Compiler.Contract.floorBytes) :
    ∃ checked : WalkRun,
      walkSlots x y y.log2 x ⟨.first, none, trivial⟩ = some checked ∧
      checked.value = x ^ y := by
  have run := Fir.Compiler.NatBanks.power hx hy small
  exact walkSlots_of_walk run.2 ⟨.first, none, trivial⟩

/-- The selected slot is the address returned before the XOR update. -/
def Slot.addr : Slot → UInt32
  | .first => UInt32.ofNat Fir.Compiler.NatBanks.first
  | .second => UInt32.ofNat Fir.Compiler.NatBanks.second

theorem Slot.flip (s : Slot) : s.other.addr = Fir.Compiler.NatBanks.other s.addr := by
  cases s <;> decide

open Fir.Compiler.Contract FirTalos.Linking.Headroom

/-- After taking a slot, an eight-byte write anywhere in that slot preserves
the entire previous operand and the public frame. The address bounds and
the mapping of a real allocation to this event remain execution premises. -/
theorem ProductEvent.store (e : ProductEvent)
    (heap : Impure.maxTaggedPayload < e.result)
    (m : Wasm.Mem) (ptr : UInt32) (value : UInt64)
    (lo : e.before.next.addr.toNat ≤ ptr.toNat)
    (hi : ptr.toNat + 8 ≤ e.before.next.addr.toNat + floorBytes) :
    let next := Fir.Compiler.NatBanks.other e.before.next.addr
    let out := (m.write32 (UInt32.ofNat selector) next).write64 ptr value
    (advance e.before e.result).next.addr = next ∧
    BankWrites .power m out ∧
    ∀ s, e.before.live = some s → ∀ i, s.addr.toNat ≤ i →
      i < s.addr.toNat + floorBytes → out.bytes i = m.bytes i := by
  intro next out
  have bounds : selector ≤ e.before.next.addr.toNat ∧
      e.before.next.addr.toNat + floorBytes ≤ Area.power.limit := by
    cases e.before.next <;> decide
  refine ⟨?_, ?_, ?_⟩
  · rw [(advance_heap _ _ heap).1, Slot.flip]
  · exact ((BankWrites.refl .power m).select next).write64 ptr value
      (Nat.le_trans bounds.1 lo) (Nat.le_trans hi bounds.2)
  intro s live i low high
  have ne := e.noClobber.resolve_left (Nat.not_le.mpr heap) s live
  have separate : e.before.next.addr.toNat + floorBytes ≤ s.addr.toNat ∨
      s.addr.toNat + floorBytes ≤ e.before.next.addr.toNat := by
    generalize e.before.next = dst at ne ⊢
    cases dst <;> cases s <;> first | decide | exact absurd rfl ne
  have gap : (UInt32.ofNat selector).toNat + 4 ≤ s.addr.toNat := by cases s <;> decide
  unfold out
  rw [mem_write64_byte_outside (by omega), mem_write32_byte_outside (by omega)]

end FirTalos.Linking.BankLifetime
