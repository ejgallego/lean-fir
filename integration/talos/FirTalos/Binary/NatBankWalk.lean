module

public import FirTalos.Binary.NatBankFrame
public import FirTalos.Binary.LinkerNatMulDiv

/-!
# Bit selection in the private power loop

The concrete loop skips the leading one of a positive tagged exponent.
Relate the Talos leading-zero count, shifts and branch condition to the
arithmetic walk, including the empty scan for exponent one.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.BankWalk
open Fir.Compiler.NatBanks Fir.Wasm.Concrete

private theorem bit_nonzero {p y : UInt32} {i : Nat} (mask : p.toNat = 2 ^ i) :
    p &&& y ≠ 0 ↔ y.toNat / 2 ^ i % 2 = 1 := by
  have bit : (p &&& y).toNat = 0 ↔ y.toNat.testBit i = false := by
    rw [UInt32.toNat_and, mask]
    constructor
    · intro zero
      have eq := congrArg (fun n : Nat => n.testBit i) zero
      simpa only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and,
        Nat.zero_testBit] using eq
    · intro miss
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases e : i = j
      · subst j; simp [Nat.testBit_and, miss]
      · simp [Nat.testBit_and, e]
  rw [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_zero, bit, Nat.testBit_eq_decide_div_mod_eq]
  simp

/-- The scan is given enough iterations to reach the first set bit. -/
private theorem leading (k : Nat) (a : UInt32) (nz : a.toNat ≠ 0)
    (bound : k ≤ 32) (enough : 32 ≤ a.toNat.log2 + k) :
    Wasm.clz32 k a + k + a.toNat.log2 = 63 := by
  have lt : a.toNat < 2 ^ 32 := a.toNat_lt
  have bits := (Nat.log2_lt nz).2 lt
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have top : a &&& 0x80000000 ≠ 0 ↔ 2 ^ 31 ≤ a.toNat := by
      rw [UInt32.and_comm, bit_nonzero (i := 31) (by decide)]
      omega
    simp only [Wasm.clz32, top]
    split
    next hi => have := (Nat.le_log2 nz).2 hi; omega
    next lo =>
      have shifted : (a <<< 1).toNat = 2 * a.toNat := by
        rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
        change a.toNat * 2 % 2 ^ 32 = _
        rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      have lg : (a <<< 1).toNat.log2 = a.toNat.log2 + 1 := by
        rw [shifted, Nat.log2_two_mul nz]
      have shiftedNz : (a <<< 1).toNat ≠ 0 := by omega
      have := ih (a <<< 1) shiftedNz (by omega) (by omega) (by omega)
        ((Nat.log2_lt shiftedNz).2 (a <<< 1).toNat_lt)
      omega

/-- When there are i bits left, the mask is the highest of those bits. -/
def mask (i : Nat) : Nat := 2 ^ i / 2

def initial (y : UInt32) : UInt32 :=
  0x40000000 >>> (UInt32.ofNat (Wasm.clz32 32 y) % 32)

theorem initial_eq {y : UInt32} (nz : y.toNat ≠ 0) :
    (initial y).toNat = mask y.toNat.log2 := by
  have count := leading 32 y nz (Nat.le_refl _) (by omega)
  have short : Wasm.clz32 32 y < 32 := by omega
  rw [initial, UInt32.toNat_shiftRight, UInt32.toNat_mod, UInt32.toNat_ofNat_of_lt' (Nat.lt_trans short (by decide))]
  change 2 ^ 30 >>> (Wasm.clz32 32 y % 32 % 32) = _
  rw [Nat.mod_eq_of_lt short, Nat.mod_eq_of_lt short, Nat.shiftRight_eq_div_pow, mask]
  have sum : Wasm.clz32 32 y + y.toNat.log2 = 31 := by omega
  have split : 2 ^ 31 = 2 ^ Wasm.clz32 32 y * 2 ^ y.toNat.log2 := by rw [← Nat.pow_add, sum]
  rw [show 2 ^ 30 = 2 ^ 31 / 2 by decide, split, Nat.div_div_eq_div_mul, Nat.mul_comm 2,
    ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

def scan (x : Nat) (y : UInt32) : Nat → UInt32 → Nat → Option Nat
  | 0, bit, acc => if bit = 0 then some acc else none
  | i + 1, bit, acc => do
    if bit = 0 then return acc
    let sq ← multiply acc acc
    let next ← if bit &&& y ≠ 0 then multiply sq x else some sq
    scan x y i (bit >>> 1) next

theorem scan_eq (x : Nat) (y : UInt32) (i : Nat) (p : UInt32) (acc : Nat)
    (inv : p.toNat = mask i) : scan x y i p acc = walk x y.toNat i acc := by
  induction i generalizing p acc with
  | zero =>
    have zero : p = 0 := UInt32.toNat_inj.mp inv
    simp [scan, walk, zero]
  | succ i ih =>
    have bit : p.toNat = 2 ^ i := by simp [inv, mask, Nat.pow_succ]
    have nz : p ≠ 0 := by
      intro eq
      rw [eq, UInt32.toNat_zero] at bit
      exact Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)) bit.symm
    have next : (p >>> 1).toNat = mask i := by
      rw [UInt32.toNat_shiftRight, bit, Nat.shiftRight_eq_div_pow]; rfl
    simp only [scan, walk, ite_eq_right nz, bit_nonzero bit, ih _ _ next]

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.Binary.CompiledDecode
open FirTalos.Binary.BinaryModel FirTalos.Linking.Headroom
open FirTalos.Linking.NatMulDiv (encNat encNat_shr1_mod32 encNat_and_one)

/-- The decoded marker and source reply supply the layout, exponent tag,
bit scan and final allocation budget together. The implementation still
has to refine the multiplications and confine its stores to the prefix. -/
theorem power_resources {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {entry input time} {next : Spec.State .bits32} {tr : Array (Spec.Event .bits32)} {event}
    {req : Spec.Request .bits32} {x y base : Nat} {h : Spec.Heap .bits32} {w w' v report}
    {out : Fir.Wasm.Module} {bytes : ByteArray} {rows : List Wasm.Function} {n : Wasm.Module}
    {T : Table} {g world0 : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit}
    (layout : out.dataSegments = #[Area.power.marker]) (decoded : Decoded out bytes rows n)
    (room : RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a b)
    (small : SmallRun m src entry input)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) time = .inr next)
    (trace : next.rt.trace = tr.push event)
    (operation : req.name = ``Nat.pow)
    (args : contents h req.args = some [Leaf.give x, Leaf.give y])
    (reply : scalarPrimitives.meaning req h w = .ok v next.rt.heap w' report)
    (hx : 2 ≤ x) (hy : 0 < y)
    (limit : base + floorBytes < wordModulus)
    (cursor : a.host.runtime.heap.heapCursor ≤ base + heapBytes h + traceBytes tr) :
    let word := encNat y >>> ((1 : UInt32) % 32)
    y ≤ maxImmediatePayload ∧ encNat y &&& 1 = 1 ∧
    scan x word y.log2 (initial word) x = some (x ^ y) ∧
    (∀ mem, BankWrites .power b.mem mem →
      RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a {b with mem}) ∧
    Publish a.host.runtime.heap (x ^ y) (base + heapBytes next.rt.heap + traceBytes next.rt.trace) := by
  have pos := Nat.lt_of_lt_of_le (by decide : 0 < heapBase)
    (Nat.le_trans room.1.startBase room.1.startLe)
  obtain ⟨le, answer, paid⟩ :=
    power_call small reached trace args reply room.1.frontier pos limit cursor operation hx hy
  refine ⟨le, encNat_and_one le, ?_,
    fun _ writes => decoded_roomStore_after_banks layout decoded room writes, paid⟩
  have fit : y < UInt32.size := Nat.lt_of_le_of_lt le (by decide)
  have exactWord := UInt32.toNat_ofNat_of_lt' fit
  have start := initial_eq (y := UInt32.ofNat y) (by omega)
  rw [exactWord] at start
  rw [encNat_shr1_mod32 le, scan_eq _ _ _ _ _ start, exactWord]
  exact answer

end FirTalos.Linking.BankWalk
