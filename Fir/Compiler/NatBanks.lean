module

public import Fir.Compiler.NatSourceBudget

/-!
# Private workspace layouts for natural arithmetic

The heap frontier need not have any scratch space. A module which has no
other static bytes can instead place the report after the temporary slots.
A selector word and padding keep both objects aligned. The experiment in
`bugs/repro/NatPrivateWorkspace.lean` reserves this prefix at link time.
The production compiler does not yet request it.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.NatBanks

open Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.NatAllocation

/-- The free-list heads occupy the preceding bytes. -/
def selector := heapBase
def first := selector + 8
def second := first + floorBytes
def maxLimbs := (floorBytes - headerBytes) / naturalLimbBytes

def remainderBytes := floorBytes / 2

/-- Only powers need two temporary products. Division needs one remainder
buffer, and writes the answer with the ordinary result allocator. -/
inductive Area where
  | division
  | power
  deriving DecidableEq

def Area.limit : Area → Nat
  | .division => first + remainderBytes
  | .power => second + floorBytes

/-- A single active byte records the end of the private region in the
module. Both the encoder and the decoder derive report placement from
the end of the data segments. Its *value* is never assumed at entry. -/
def Area.marker (area : Area) : DataSegment :=
  ⟨UInt32.ofNat (area.limit - 1), #[0]⟩

theorem boundaries (area : Area) :
    heapBase ≤ selector ∧ selector + 4 ≤ first ∧ first % 8 = 0 ∧
    first + floorBytes = second ∧ second % 8 = 0 ∧
    first + remainderBytes ≤ area.limit ∧ area.limit % 8 = 0 ∧
    area.limit + align8 (8 + floorReportBytes) + floorBytes < wordModulus ∧
    area.marker.offset.toNat + area.marker.bytes.size = area.limit := by
  cases area <;> decide

/-- The allocator flips the slot selector only on heap results. A tagged
result has no bytes that a following operation could overwrite. -/
def other (p : UInt32) := p ^^^ UInt32.ofNat floorBytes

theorem alternate (p : UInt32) (ok : p.toNat = first ∨ p.toNat = second) :
    (other p).toNat = first ∨ (other p).toNat = second := by
  rw [← (show UInt32.ofNat p.toNat = p from UInt32.ofNat_toNat)]
  rcases ok with h | h <;> rw [h] <;> decide

theorem disjoint (p : UInt32) (ok : p.toNat = first ∨ p.toNat = second) :
    p.toNat + floorBytes ≤ (other p).toNat ∨ (other p).toNat + floorBytes ≤ p.toNat := by
  rw [← (show UInt32.ofNat p.toNat = p from UInt32.ofNat_toNat)]
  rcases ok with h | h <;> rw [h] <;> decide

/-- Every input that lives in a small source heap fits in a slot. -/
theorem count_fits {n : Nat} (small : objectBytes (.natural n) ≤ floorBytes) :
    (naturalLimbs n).length ≤ maxLimbs := by
  rw [NatShortDivision.limb_count]
  unfold maxLimbs
  rw [objectBytes] at small
  unfold naturalLimbBytes headerBytes floorBytes at *
  omega

/-- Guarding the exact multiplication by the *sum* of its input lengths
suffices. The answer can be shorter by one limb. The source charge always
has enough slack for that limb, even at the last product. -/
theorem product_fits {x y u v : Nat} (hx : 2 ≤ x) (le : u + v ≤ y)
    (small : charge (x ^ y) ≤ floorBytes) :
    (naturalLimbs (x ^ u)).length + (naturalLimbs (x ^ v)).length ≤ maxLimbs := by
  have pos (i : Nat) := Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < x) (n := i))
  have logs : (x ^ u).log2 + (x ^ v).log2 ≤ (x ^ y).log2 := by
    refine (Nat.le_log2 (pos y)).2 ?_
    rw [Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.log2_self_le (pos u)) (Nat.log2_self_le (pos v)))
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) le
  have bound : (x ^ y).log2 / 8 + 48 ≤ floorBytes := by
    unfold charge at small
    split at small
    next tag =>
      have bits := (Nat.log2_lt (pos y)).2
        (Nat.lt_of_le_of_lt tag (by decide : Impure.maxTaggedPayload < 2 ^ 31))
      unfold floorBytes
      omega
    next => rw [objectBytes, headerBytes] at small; omega
  rw [NatShortDivision.limb_count, NatShortDivision.limb_count]
  unfold maxLimbs naturalLimbBytes headerBytes floorBytes at *
  omega

/-- Left-to-right exponentiation keeps the original base borrowed. At
each bit the old power is squared, then optionally multiplied by the
base. No later operation needs a value earlier than the current power. -/
def multiply (a b : Nat) : Option Nat :=
  if (naturalLimbs a).length + (naturalLimbs b).length ≤ maxLimbs
  then some (a * b) else none

def walk (x y : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | i + 1, acc => do
    let sq ← multiply acc acc
    let next ← if (y / 2 ^ i) % 2 = 1 then multiply sq x else some sq
    walk x y i next

/-- After reading the high bits, the value is the base raised to that
prefix. Every capacity guard succeeds from the *final* source charge. -/
theorem walk_eq {x y : Nat} (hx : 2 ≤ x) (small : charge (x ^ y) ≤ floorBytes)
    (i : Nat) : walk x y i (x ^ (y / 2 ^ i)) = some (x ^ y) := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    let k := y / 2 ^ (i + 1)
    have bits : y / 2 ^ i % 2 + 2 * k = y / 2 ^ i := by
      rw [show k = y / 2 ^ i / 2 by simp only [k, Nat.pow_succ, Nat.div_div_eq_div_mul]]
      exact Nat.mod_add_div _ _
    have rest := Nat.div_le_self y (2 ^ i)
    have square : multiply (x ^ k) (x ^ k) = some (x ^ (k + k)) := by
      rw [multiply, ite_eq_left (product_fits (u := k) (v := k) hx (by omega) small), Nat.pow_add]
    rw [walk, square]
    simp only [bind, Option.bind]
    split
    next odd =>
      have bound := product_fits (u := k + k) (v := 1) hx (by omega) small
      rw [Nat.pow_one] at bound
      rw [multiply, ite_eq_left bound, ← Nat.pow_succ, show (k + k).succ = y / 2 ^ i by omega]
      exact ih
    next even =>
      rw [show k + k = y / 2 ^ i by omega]
      exact ih

theorem power {x y : Nat} (hx : 2 ≤ x) (hy : 0 < y)
    (small : charge (x ^ y) ≤ floorBytes) :
    y ≤ maxImmediatePayload ∧ walk x y y.log2 x = some (x ^ y) := by
  have limit : y < 2 ^ 23 := by
    by_cases tagged : x ^ y ≤ Impure.maxTaggedPayload
    · have grow := Nat.pow_le_pow_left hx y
      have bits := Nat.lt_of_le_of_lt (Nat.le_trans grow tagged)
        (by decide : Impure.maxTaggedPayload < 2 ^ 31)
      have := Nat.lt_of_not_ge (fun rev => Nat.not_le_of_lt bits
        (Nat.pow_le_pow_right (by decide : 0 < 2) rev))
      omega
    · exact (power_peak hx hy (Nat.lt_of_not_ge tagged) small).1
  have top : y / 2 ^ y.log2 = 1 := by
    have low := Nat.log2_self_le (Nat.ne_of_gt hy)
    have high := Nat.lt_log2_self (n := y)
    rw [Nat.pow_succ] at high
    have p : 0 < 2 ^ y.log2 := Nat.pow_pos (by decide)
    have := (Nat.le_div_iff_mul_le p).2 (by simpa using low : 1 * 2 ^ y.log2 ≤ y)
    have := (Nat.div_lt_iff_lt_mul p).2 (by rwa [Nat.mul_comm] : y < 2 * 2 ^ y.log2)
    omega
  have run := walk_eq hx small y.log2
  rw [top, Nat.pow_one] at run
  exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le limit (by decide)), run⟩


open Fir.Compiler.Primitives

private theorem charged_count {n : Nat} (bound : charge n ≤ floorBytes) :
    (naturalLimbs n).length ≤ maxLimbs := by
  unfold charge at bound
  split at bound
  next small =>
    rw [NatShortDivision.limb_count]
    have bits : n.log2 < 31 := by
      by_cases zero : n = 0
      · simp [zero]
      exact (Nat.log2_lt zero).2 (Nat.lt_of_le_of_lt small
        (by decide : Impure.maxTaggedPayload < 2 ^ 31))
    unfold maxLimbs floorBytes headerBytes naturalLimbBytes
    omega
  next => exact count_fits bound

/-- Count actual argument limbs, including when both arguments refer to
the same source object. The bounds here are per slot, not a sum. -/
theorem argument_count {n : Nat} {h : Spec.Heap .bits32}
    {vs : Array (Spec.Value .bits32)} {cs : List Content}
    (read : contents h vs = some cs) (mem : Leaf.give n ∈ cs) (paid : heapBytes h ≤ floorBytes) :
    (naturalLimbs n).length ≤ maxLimbs := by
  by_cases big : 2 ^ 64 ≤ n
  · have cost := member_cost (operand big read mem)
    unfold heapBytes at paid
    rw [← Array.foldl_toList, foldl_bytes, Nat.zero_add] at paid
    rw [List.map_map] at cost
    exact count_fits (Nat.le_trans cost paid)
  · rw [NatShortDivision.limb_count]
    have bits : n.log2 < 64 := by
      by_cases zero : n = 0
      · simp [zero]
      exact (Nat.log2_lt zero).2 (Nat.lt_of_not_ge big)
    unfold maxLimbs floorBytes headerBytes naturalLimbBytes
    omega

/-- The only public request after private computation is the exact result.
A successful publication always leaves a representable frontier. -/
def Publish (s : MemoryState) (n ceiling : Nat) : Prop :=
  ∃ (t : MemoryState) (rest : ReleasedBlockIndex) (a : Word32),
    allocateIn (fun m => allocateNatural m n) s.released s = .ok (t, rest, a) ∧
    t.heapCursor ≤ ceiling ∧ t.heapCursor < wordModulus

section Calls
variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {entry input time}
    {next : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {event}
    {req : Spec.Request .bits32} {op : Nat → Nat → Nat} {x y base : Nat}
    {h : Spec.Heap .bits32} {w w' v report} {s : MemoryState}
    (small : SmallRun m src entry input)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) time = .inr next)
    (trace : next.rt.trace = tr.push event)
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v next.rt.heap w' report)
    (valid : s.FrontierInvariant) (positive : 0 < s.heapCursor)
    (limit : base + floorBytes < wordModulus)
    (cursor : s.heapCursor ≤ base + heapBytes h + traceBytes tr)

include small reached trace args reply valid positive limit cursor

/-- For either division primitive the left input, the temporary remainder
(the width of the right input), and the answer each fit in one slot.
The same result bound applies to powers. No scratch margin is assumed. -/
theorem call (table : leafTable req.name = some (fn2 op)) :
    (naturalLimbs x).length ≤ maxLimbs ∧ (naturalLimbs y).length ≤ maxLimbs ∧
    (naturalLimbs (op x y)).length ≤ maxLimbs ∧
    Publish s (op x y) (base + heapBytes next.rt.heap + traceBytes next.rt.trace) := by
  have bound := paid_by_small_run small reached trace table args reply
  have heap : heapBytes h ≤ floorBytes := by omega
  have result := result_le_charge (op x y)
  obtain ⟨t, rest, a, ran, extent⟩ := allocate_in_bound valid (op x y) s.released
    ⟨positive, by omega⟩
  refine ⟨argument_count args (by simp) heap, argument_count args (by simp) heap,
    charged_count (by omega), t, rest, a, ran, ?_, by omega⟩
  rw [(source_charge table args reply).1, trace, traceBytes_push]
  omega

/-- Exactly the production fallback's divisor-sized cell fits in the
single half-floor slot. Discharge the guard from actual source operands
and publish the answer using only its own charge. -/
theorem division_call (table : leafTable req.name = some (fn2 op))
    (large : 2^64 ≤ y) (wide : 32 ≤ x.log2 - y.log2) :
    headerBytes + naturalLimbBytes * (naturalLimbs y).length ≤ remainderBytes ∧
    Publish s (op x y) (base + heapBytes next.rt.heap + traceBytes next.rt.trace) := by
  have both := paid_by_small_run small reached trace table args reply
  have cell := (wide_buffers args large wide (by omega)).2
  change align8 (headerBytes + naturalLimbBytes * (naturalLimbs y).length) ≤ _ at cell
  rw [align8_limbs] at cell
  exact ⟨Nat.le_trans cell (by decide),
    (call small reached trace args reply valid positive limit cursor table).2.2.2⟩

/-- The power walk, all intermediate multiplication guards, and the final
publication follow together from the actual source call and cursor bound.
Instruction execution for the private loop is a separate obligation. -/
theorem power_call (operation : req.name = ``Nat.pow) (hx : 2 ≤ x) (hy : 0 < y) :
    y ≤ maxImmediatePayload ∧ walk x y y.log2 x = some (x ^ y) ∧
    Publish s (x ^ y) (base + heapBytes next.rt.heap + traceBytes next.rt.trace) := by
  have table : leafTable req.name = some (fn2 Nat.pow) := by rw [operation]; rfl
  have bound := paid_by_small_run small reached trace table args reply
  change heapBytes h + traceBytes tr + charge (x ^ y) ≤ floorBytes at bound
  obtain ⟨tag, walk⟩ := power hx hy (by omega)
  exact ⟨tag, walk, (call small reached trace args reply valid positive limit cursor table).2.2.2⟩

end Calls

end Fir.Compiler.NatBanks
