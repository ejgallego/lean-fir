import FirTalos.Binary.NatBankWalk
import FirTalos.Binary.NatBankLayout

/-!
# Arithmetic and storage bounds for the wide restoring division scan

The high bits determine the initial remainder. The loop processes each
lower bit once. The result theorem selects the quotient or remainder for
the requested operation and derives the bit counter bounds from the source
heap. Connecting those counters and writes to emitted code is still open.
-/

set_option autoImplicit false

namespace FirTalos.Linking.BankWalk.Division

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.NatBanks Fir.Compiler.Primitives
open Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Linking.Headroom

/-- Number of bits in the high-to-low scan, with the usual one-bit width for 0. -/
def width (x : Nat) : Nat := x.log2 + 1

/-- The value represented by the first `k` bits of `x`, read from the high end. -/
def hiPrefix (x k : Nat) : Nat := x / 2 ^ (width x - k)

/-- The next bit after a hiPrefix of length `k`. -/
def nextBit (x k : Nat) : Nat := hiPrefix x (k + 1) % 2

/-- Quotient and remainder after consuming a high-bit hiPrefix. -/
def stateAt (x y k : Nat) : Nat × Nat := (hiPrefix x k / y, hiPrefix x k % y)

/-- The restoring-division step used by `divMultiStep`: shift the remainder,
append one dividend bit, then subtract the divisor exactly when it fits. -/
def step (y : Nat) (state : Nat × Nat) (bit : Nat) : Nat × Nat :=
  (2 * state.1 + (2 * state.2 + bit) / y, (2 * state.2 + bit) % y)

/-- Run the abstract high-bit loop from any already-consumed hiPrefix. -/
def walkPrefix (x y initial : Nat) : Nat → Nat × Nat
  | 0 => stateAt x y initial
  | steps + 1 => step y (walkPrefix x y initial steps) (nextBit x (initial + steps))

theorem prefix_succ {x k : Nat} (hk : k < width x) :
    hiPrefix x (k + 1) = 2 * hiPrefix x k + nextBit x k := by
  let d := width x - k
  have hd : 0 < d := by
    dsimp [d, width] at hk ⊢
    omega
  have hpow : 2 ^ d = 2 ^ (d - 1) * 2 := by
    calc
      2 ^ d = 2 ^ (d - 1 + 1) := by congr 1; omega
      _ = 2 ^ (d - 1) * 2 := Nat.pow_succ _ _
  have hdiv : x / 2 ^ (d - 1) / 2 = x / 2 ^ d := by
    rw [Nat.div_div_eq_div_mul, hpow]
  unfold hiPrefix nextBit
  rw [show width x - (k + 1) = d - 1 by dsimp [d]; omega,
      show width x - k = d by rfl]
  calc
    x / 2 ^ (d - 1) = (x / 2 ^ (d - 1) / 2) * 2 + (x / 2 ^ (d - 1)) % 2 := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod (x / 2 ^ (d - 1)) 2).symm
    _ = 2 * (x / 2 ^ d) + (x / 2 ^ (d - 1)) % 2 := by rw [hdiv]; omega

theorem stateAt_succ {x y k : Nat} (hy : 0 < y) (hk : k < width x) :
    stateAt x y (k + 1) = step y (stateAt x y k) (nextBit x k) := by
  let p := hiPrefix x k
  let q := p / y
  let r := p % y
  let b := nextBit x k
  have hp : p = q * y + r := by
    simpa [q, r, Nat.mul_comm] using (Nat.div_add_mod p y).symm
  have hnext : hiPrefix x (k + 1) = (2 * q + (2 * r + b) / y) * y + (2 * r + b) % y := by
    rw [prefix_succ hk]
    change 2 * p + b = _
    rw [hp]
    have hsplit := Nat.div_add_mod (2 * r + b) y
    have hsum : 2 * r + b = (2 * r + b) / y * y + (2 * r + b) % y := by
      calc
        2 * r + b = y * ((2 * r + b) / y) + (2 * r + b) % y := hsplit.symm
        _ = (2 * r + b) / y * y + (2 * r + b) % y := by rw [Nat.mul_comm]
    calc
      2 * (q * y + r) + b = 2 * q * y + (2 * r + b) := by ring
      _ = 2 * q * y + ((2 * r + b) / y * y + (2 * r + b) % y) :=
        congrArg (fun z => 2 * q * y + z) hsum
      _ = (2 * q + (2 * r + b) / y) * y + (2 * r + b) % y := by ring
  have qlo : (2 * q + (2 * r + b) / y) * y ≤ hiPrefix x (k + 1) := by
    rw [hnext]
    omega
  have qhi : hiPrefix x (k + 1) < ((2 * q + (2 * r + b) / y) + 1) * y := by
    rw [hnext]
    have remLt := Nat.mod_lt (2 * r + b) hy
    rw [show ((2 * q + (2 * r + b) / y) + 1) * y =
      (2 * q + (2 * r + b) / y) * y + y by ring]
    omega
  have qeq : hiPrefix x (k + 1) / y = 2 * q + (2 * r + b) / y := by
    have low := (Nat.le_div_iff_mul_le hy).2 qlo
    have high := (Nat.div_lt_iff_lt_mul hy).2 qhi
    omega
  have req : hiPrefix x (k + 1) % y = (2 * r + b) % y := by
    calc
      hiPrefix x (k + 1) % y = hiPrefix x (k + 1) - y * (hiPrefix x (k + 1) / y) :=
        Nat.mod_eq_sub_mul_div
      _ = ((2 * q + (2 * r + b) / y) * y + (2 * r + b) % y) -
          y * (2 * q + (2 * r + b) / y) := by rw [qeq, hnext]
      _ = (2 * r + b) % y := by
        rw [Nat.mul_comm (2 * q + (2 * r + b) / y) y]
        exact Nat.add_sub_cancel_left _ _
  change (hiPrefix x (k + 1) / y, hiPrefix x (k + 1) % y) =
    (2 * q + (2 * r + b) / y, (2 * r + b) % y)
  exact Prod.ext qeq req

/-- The invariant holds after every legal number of high bits: the loop state
is exactly the quotient and remainder of the consumed source hiPrefix. -/
theorem walkPrefix_correct {x y initial steps : Nat} (hy : 0 < y)
    (finished_le : initial + steps ≤ width x) :
    walkPrefix x y initial steps = stateAt x y (initial + steps) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have previous_le : initial + steps ≤ width x := by omega
    have hk : initial + steps < width x := by omega
    rw [walkPrefix, ih previous_le]
    simpa [Nat.add_assoc] using
      (stateAt_succ (x := x) (y := y) (k := initial + steps) hy hk).symm

theorem stateAt_invariant {x y k : Nat} (hy : 0 < y) :
    hiPrefix x k = (stateAt x y k).1 * y + (stateAt x y k).2 ∧
    (stateAt x y k).2 < y := by
  refine ⟨?_, ?_⟩
  · simpa [stateAt, Nat.mul_comm] using (Nat.div_add_mod (hiPrefix x k) y).symm
  · exact Nat.mod_lt _ hy

/-- In the restoring arithmetic model, division chooses exactly the quotient
bit appended to the result because the shifted remainder is below twice the divisor. -/
theorem carry_eq_subtract {y r bit : Nat} (hy : 0 < y) (hr : r < y) (hb : bit < 2) :
    (2 * r + bit) / y = if y ≤ 2 * r + bit then 1 else 0 := by
  have lt : 2 * r + bit < 2 * y := by omega
  split_ifs with accepted
  · have low : 1 ≤ (2 * r + bit) / y :=
      (Nat.le_div_iff_mul_le hy).2 (by omega)
    have high : (2 * r + bit) / y < 2 :=
      (Nat.div_lt_iff_lt_mul hy).2 lt
    omega
  · exact Nat.div_eq_of_lt (by omega)

theorem restoring_step {y q r bit : Nat} (hy : 0 < y) (hr : r < y) (hb : bit < 2) :
    step y (q, r) bit =
      (2 * q + (if y ≤ 2 * r + bit then 1 else 0),
       if y ≤ 2 * r + bit then 2 * r + bit - y else 2 * r + bit) := by
  by_cases accepted : y ≤ 2 * r + bit
  · have carry := carry_eq_subtract hy hr hb
    have rem : (2 * r + bit) % y = 2 * r + bit - y := by
      rw [Nat.mod_eq_sub_mul_div, carry]
      simp [accepted]
    simp [step, accepted, carry, rem]
  · have small : 2 * r + bit < y := by omega
    have carry : (2 * r + bit) / y = 0 := Nat.div_eq_of_lt small
    have rem : (2 * r + bit) % y = 2 * r + bit := Nat.mod_eq_of_lt small
    simp [step, accepted, carry, rem]

/-- A processed loop state satisfies the quotient/remainder invariant in an
algebraic form useful to the restoring subtraction proof. -/
theorem walkPrefix_invariant {x y initial steps : Nat} (hy : 0 < y)
    (finished_le : initial + steps ≤ width x) :
    hiPrefix x (initial + steps) =
      (walkPrefix x y initial steps).1 * y + (walkPrefix x y initial steps).2 ∧
    (walkPrefix x y initial steps).2 < y := by
  rw [walkPrefix_correct hy finished_le]
  exact stateAt_invariant hy

/-- The arithmetic index starts at the bit gap and decrements once per step.
This matches the bit order used by `partIndexLocal` in the emitted loop. -/
theorem nextBit_index {x y j : Nat} (_order : y.log2 ≤ x.log2)
    (_j_le : j ≤ x.log2 - y.log2) :
    nextBit x (y.log2 + j) = x / 2 ^ (x.log2 - y.log2 - j) % 2 := by
  unfold nextBit hiPrefix width
  rw [show x.log2 + 1 - (y.log2 + j + 1) = x.log2 - y.log2 - j by omega]

/-- The initial preload in `divMultiLimbBody` is the hiPrefix preceding the
first processed bit. It is smaller than the divisor, so its initial quotient is 0. -/
theorem preload_prefix {x y : Nat} (hy : 0 < y) (order : y.log2 ≤ x.log2) :
    hiPrefix x y.log2 = x / 2 ^ (x.log2 - y.log2 + 1) ∧ hiPrefix x y.log2 < y := by
  have hpow : 2 ^ y.log2 * 2 ^ (x.log2 - y.log2 + 1) = 2 ^ (x.log2 + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have xlt : x < 2 ^ (x.log2 + 1) := Nat.lt_log2_self (n := x)
  have prefixLt : hiPrefix x y.log2 < 2 ^ y.log2 := by
    unfold hiPrefix width
    rw [show x.log2 + 1 - y.log2 = x.log2 - y.log2 + 1 by omega]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).2 (by rw [hpow]; exact xlt)
  have ypow : 2 ^ y.log2 ≤ y := Nat.log2_self_le (Nat.ne_of_gt hy)
  exact ⟨by
    unfold hiPrefix width
    rw [show x.log2 + 1 - y.log2 = x.log2 - y.log2 + 1 by omega],
    Nat.lt_of_lt_of_le prefixLt ypow⟩

def WideSchedule (x y : Nat) : Prop :=
  hiPrefix x y.log2 = x / 2 ^ (x.log2 - y.log2 + 1) ∧
  hiPrefix x y.log2 < y ∧
  (∀ j, j ≤ x.log2 - y.log2 →
    nextBit x (y.log2 + j) = x / 2 ^ (x.log2 - y.log2 - j) % 2) ∧
  walkPrefix x y y.log2 (x.log2 - y.log2 + 1) = (x / y, x % y)

/-- Starting with the preloaded high hiPrefix, the arithmetic scan of
`shift + 1` bits returns mathematical division and remainder. This theorem
models the loop schedule and does not establish machine execution. -/
theorem wide_scan {x y : Nat} (hy : 0 < y) (order : y.log2 ≤ x.log2) :
    walkPrefix x y y.log2 (x.log2 - y.log2 + 1) = (x / y, x % y) := by
  have final : y.log2 + (x.log2 - y.log2 + 1) = width x := by unfold width; omega
  have eq := walkPrefix_correct (x := x) (y := y) (initial := y.log2)
    (steps := x.log2 - y.log2 + 1) hy (by omega)
  rw [final] at eq
  have all : hiPrefix x (width x) = x := by simp [hiPrefix, width]
  simpa [stateAt, all] using eq

theorem wide_schedule {x y : Nat} (hy : 0 < y) (wide : 32 ≤ x.log2 - y.log2) :
    WideSchedule x y := by
  have order : y.log2 ≤ x.log2 := by omega
  obtain ⟨preload, small⟩ := preload_prefix (x := x) (y := y) hy order
  refine ⟨preload, small, ?_, wide_scan (x := x) (y := y) hy order⟩
  intro j jle
  exact nextBit_index order jle

/-- Every supported input limb count bounds the corresponding mathematical
bit width by 64 times the count. The emitted code stores these widths in
`uint32`, so keep the range argument alongside the arithmetic scan proof. -/
theorem bitLength_le_bank (n : Nat)
    (fits : (naturalLimbs n).length ≤ maxLimbs) :
    n.log2 + 1 ≤ 64 * maxLimbs := by
  rw [NatShortDivision.limb_count] at fits
  omega

/-- A full private-bank buffer bounds the scan width by 8,388,352 bits,
leaving it well below the 2^32 Wasm32 word modulus. -/
theorem bank_u32_bound :
    64 * maxLimbs = 8388352 ∧ 8388353 < UInt32.size := by decide

/-- The source-derived limb limit is far below the point where either input
bit count, their difference, or `shift + 1` can wrap in a Wasm32 word. -/
def ScanU32Safe (x y : Nat) : Prop :=
  y.log2 ≤ x.log2 ∧
  x.log2 + 1 < UInt32.size ∧
  y.log2 + 1 < UInt32.size ∧
  x.log2 - y.log2 < UInt32.size ∧
  x.log2 - y.log2 + 1 < UInt32.size

theorem scan_u32_safe {x y : Nat}
    (xFits : (naturalLimbs x).length ≤ maxLimbs)
    (yFits : (naturalLimbs y).length ≤ maxLimbs)
    (wide : 32 ≤ x.log2 - y.log2) : ScanU32Safe x y := by
  have xBits := bitLength_le_bank x xFits
  have yBits := bitLength_le_bank y yFits
  have cap : 64 * maxLimbs < UInt32.size := by
    have ⟨eq, bound⟩ := bank_u32_bound
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;> omega

section SourceResources
variable {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {entry input time}
    {next : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {event}
    {req : Spec.Request .bits32} {op : Nat → Nat → Nat} {x y base : Nat}
    {h : Spec.Heap .bits32} {w w' v report}
    {out : Fir.Wasm.Module} {bytes : ByteArray} {rows : List Wasm.Function} {n : Wasm.Module}
    {T : Table} {g world0 : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} {mem : Wasm.Mem}

/-- Compose the prefix theorem with the source-derived bank and publication
bounds. The final RoomStore clause is conditional on the actual loop's write
footprint; proving that machine execution premise remains a separate task. -/
theorem division_call_resources
    {area : Area} (layout : out.dataSegments = #[area.marker]) (decoded : Decoded out bytes rows n)
    (room : RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a b)
    (small : SmallRun m src entry input)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) time = .inr next)
    (trace : next.rt.trace = tr.push event)
    (table : leafTable req.name = some (fn2 op))
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v next.rt.heap w' report)
    (large : 2 ^ 64 ≤ y) (wide : 32 ≤ x.log2 - y.log2)
    (operation : (req.name = ``Nat.div ∧ op = Nat.div) ∨
      (req.name = ``Nat.mod ∧ op = Nat.mod))
    (limit : base + floorBytes < wordModulus)
    (cursor : a.host.runtime.heap.heapCursor ≤ base + heapBytes h + traceBytes tr) :
    headerBytes + naturalLimbBytes * (naturalLimbs y).length ≤ remainderBytes ∧
    (naturalLimbs x).length ≤ maxLimbs ∧
    (naturalLimbs y).length ≤ maxLimbs ∧
    (naturalLimbs (op x y)).length ≤ maxLimbs ∧
    WideSchedule x y ∧
    ScanU32Safe x y ∧
    (let result := walkPrefix x y y.log2 (x.log2 - y.log2 + 1)
     (req.name = ``Nat.div ∧ result.1 = op x y) ∨
     (req.name = ``Nat.mod ∧ result.2 = op x y)) ∧
    (∀ after, BankWrites .division b.mem after →
      RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a {b with mem := after}) ∧
    Publish a.host.runtime.heap (op x y)
      (base + heapBytes next.rt.heap + traceBytes next.rt.trace) := by
  have positive : 0 < a.host.runtime.heap.heapCursor := by
    exact Nat.lt_of_lt_of_le (by decide : 0 < heapBase)
      (Nat.le_trans room.1.startBase room.1.startLe)
  obtain ⟨buffer, publish⟩ := Fir.Compiler.NatBanks.division_call
    small reached trace args reply room.1.frontier positive limit cursor table large wide
  have counts := Fir.Compiler.NatBanks.call
    small reached trace args reply room.1.frontier positive limit cursor table
  have schedule := wide_schedule (x := x) (y := y) (by omega) wide
  have noWrap := scan_u32_safe (xFits := counts.1) (yFits := counts.2.1) wide
  refine ⟨buffer, counts.1, counts.2.1, counts.2.2.1, schedule, noWrap, ?_, ?_, publish⟩
  · rw [schedule.2.2.2]
    rcases operation with ⟨name, rfl⟩ | ⟨name, rfl⟩
    · exact .inl ⟨name, rfl⟩
    · exact .inr ⟨name, rfl⟩
  · intro after writes
    exact decoded_roomStore_after_banks layout decoded room
      (writes.widen (by cases area <;> decide))

end SourceResources

end FirTalos.Linking.BankWalk.Division
