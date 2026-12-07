import Batteries.Tactic.OpenPrivate
import FirTalos.ConcreteResidentMemory
import FirBlueprint.Targets.Common

/-! Linear-memory inputs for the resident list algorithms. -/

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

open Fir.Wasm.Concrete
open private read32_bits shiftedByte32 from FirTalos.ConcreteResidentMemory

inductive Algorithm where
  | length
  | sum

def Algorithm.result (a : Algorithm) (xs : List Nat) : Nat :=
  match a with
  | .length => xs.length
  | .sum => xs.sum

/-- An immediate natural in the resident ABI. -/
def natWord (n : Nat) : UInt32 := UInt32.ofNat (n * 2 + 1)

/-- The live constructor header and the two object slots read by the
resident list algorithms. The whole allocation fits in wasm32 memory. -/
structure ConsCell (mem : Wasm.Mem) (addr : UInt32) (head tail : UInt32) : Prop where
  base : heapBase ≤ addr.toNat
  aligned : addr.toNat % 8 = 0
  wasm32 : addr.toNat + 48 ≤ UInt32.size
  extent : addr.toNat + 48 ≤ mem.pages * 65536
  kind : mem.read32 addr = ObjectKind.constructor.code
  live : mem.read32 (addr + 4) &&& liveFlag = liveFlag
  allocation : mem.read32 (addr + 12) = 48
  tag : mem.read32 (addr + 16) = 1
  size : mem.read32 (addr + 20) = 2
  headSlot : mem.read32 (addr + 32) = head
  tailSlot : mem.read32 (addr + 40) = tail

/-- Nil is the tagged constructor zero. Each cons has an immediate head and a
tail represented in the same store. The predicate imposes no address order. -/
inductive ResidentImmediateNatList (mem : Wasm.Mem) : UInt32 → List Nat → Prop where
  | nil : ResidentImmediateNatList mem 1 []
  | cons {addr tail : UInt32} {n : Nat} {ns : List Nat}
      (small : n ≤ maxImmediatePayload)
      (cell : ConsCell mem addr (natWord n) tail)
      (rest : ResidentImmediateNatList mem tail ns) :
      ResidentImmediateNatList mem addr (n :: ns)

private def constructorWords (head tail : UInt32) : List UInt32 :=
  (Header.forAllocation .constructor 48 false 1 2).words ++ [head, 0, tail, 0]

private def writeCons (mem : Wasm.Mem) (addr : Nat) (head tail : UInt32) : Wasm.Mem :=
  { mem with bytes := fun i =>
      if addr ≤ i ∧ i < addr + 48 then
        let off := i - addr
        let word := (constructorWords head tail)[off / 4]?.getD 0
        (word >>> UInt32.ofNat (off % 4 * 8)).toUInt8
      else mem.bytes i }

private def listPointer (addr : Nat) : List Nat → UInt32
  | [] => 1
  | _ :: _ => UInt32.ofNat addr

private def seedFrom (mem : Wasm.Mem) (addr : Nat) : List Nat → Wasm.Mem
  | [] => mem
  | n :: ns =>
    seedFrom (writeCons mem addr (natWord n) (listPointer (addr + 48) ns)) (addr + 48) ns

/-- Lay out contiguous, initialized 48-byte constructor objects from the
initial FIR heap frontier, using the initial memory as the background. -/
def seedNatList (xs : List Nat) : Wasm.Mem × UInt32 :=
  let initial := MemoryState.initial
  let mem : Wasm.Mem := {
    pages := initial.memory.size / 65536
    bytes := fun i => initial.memory[i]?.getD 0 }
  (seedFrom mem initial.heapCursor xs, listPointer initial.heapCursor xs)

private theorem seedFrom_pages (mem : Wasm.Mem) (addr : Nat) (xs : List Nat) :
    (seedFrom mem addr xs).pages = mem.pages := by
  induction xs generalizing mem addr with
  | nil => rfl
  | cons n ns ih => exact ih _ _

private theorem seedFrom_before (mem : Wasm.Mem) (addr : Nat) (xs : List Nat)
    (i : Nat) (before : i < addr) : (seedFrom mem addr xs).bytes i = mem.bytes i := by
  induction xs generalizing mem addr with
  | nil => rfl
  | cons n ns ih =>
    rw [seedFrom, ih _ _ (by omega)]
    simp [writeCons, show ¬ addr ≤ i by omega]

private theorem slotAddress (addr slot : Nat) (fits : addr + 4 * slot < UInt32.size) :
    (UInt32.ofNat addr + UInt32.ofNat (4 * slot)).toNat = addr + 4 * slot := by
  rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' fits]

private theorem readSeedSlot (mem : Wasm.Mem) (addr : Nat) (ns : List Nat)
    (head tail : UInt32) (slot : Nat) (inside : slot < 12)
    (fits : addr + 48 ≤ UInt32.size) :
    (seedFrom (writeCons mem addr head tail) (addr + 48) ns).read32
        (UInt32.ofNat addr + UInt32.ofNat (4 * slot)) =
      (constructorWords head tail)[slot]?.getD 0 := by
  have byte (k : Nat) (hk : k < 4) :
      (seedFrom (writeCons mem addr head tail) (addr + 48) ns).bytes
        (addr + 4 * slot + k) =
        (((constructorWords head tail)[slot]?.getD 0) >>> UInt32.ofNat (k * 8)).toUInt8 := by
    rw [seedFrom_before _ _ _ _ (by omega)]
    have within : addr ≤ addr + 4 * slot + k ∧ addr + 4 * slot + k < addr + 48 := by omega
    have off : addr + 4 * slot + k - addr = 4 * slot + k := by omega
    have div : (4 * slot + k) / 4 = slot := by omega
    have mod : (4 * slot + k) % 4 = k := by omega
    simp only [writeCons, ite_eq_left within, off, div, mod]
  have first : (seedFrom (writeCons mem addr head tail) (addr + 48) ns).bytes
      (addr + 4 * slot) = ((constructorWords head tail)[slot]?.getD 0).toUInt8 :=
    byte 0 (by decide)
  apply UInt32.toBitVec_inj.mp
  simp only [read32_bits, slotAddress addr slot (by omega)]
  rw [first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
  generalize (constructorWords head tail)[slot]?.getD 0 = w
  change (w >>> 24).toUInt8.toBitVec ++ (w >>> 16).toUInt8.toBitVec ++
    (w >>> 8).toUInt8.toBitVec ++ w.toUInt8.toBitVec = w.toBitVec
  simp (disch := decide) only [UInt32.toBitVec_toUInt8,
    BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32), shiftedByte32, UInt32.reduceToNat,
    Nat.reduceMod, BitVec.extractLsb'_append_extractLsb'_eq_extractLsb',
    BitVec.extractLsb'_eq_self, Nat.reduceAdd]

private theorem seedFrom_represents (xs : List Nat) (mem : Wasm.Mem) (addr : Nat)
    (base : heapBase ≤ addr) (aligned : addr % 8 = 0)
    (extent : addr + 48 * xs.length ≤ mem.pages * 65536)
    (wasm32 : addr + 48 * xs.length ≤ UInt32.size)
    (small : ∀ n ∈ xs, n ≤ maxImmediatePayload) :
    ResidentImmediateNatList (seedFrom mem addr xs) (listPointer addr xs) xs := by
  induction xs generalizing mem addr with
  | nil => exact .nil
  | cons n ns ih =>
    simp only [List.length_cons] at extent wasm32
    let tail := listPointer (addr + 48) ns
    have fits : addr + 48 ≤ UInt32.size := by omega
    have addrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' (by omega)
    have read := fun slot (h : slot < 12) => readSeedSlot mem addr ns (natWord n) tail slot h fits
    change ResidentImmediateNatList (seedFrom mem addr (n :: ns)) (UInt32.ofNat addr) (n :: ns)
    refine .cons (tail := tail) (small n (by simp)) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · rwa [addrNat]
    · rwa [addrNat]
    · rwa [addrNat]
    · rw [addrNat, seedFrom_pages]
      omega
    · simpa [seedFrom, tail, constructorWords, Header.words, Header.forAllocation]
        using read 0 (by decide)
    · rw [show (seedFrom mem addr (n :: ns)).read32 (UInt32.ofNat addr + 4) = 2 from
        read 1 (by decide)]
      rfl
    · exact read 3 (by decide)
    · exact read 4 (by decide)
    · exact read 5 (by decide)
    · exact read 8 (by decide)
    · exact read 10 (by decide)
    · exact ih (writeCons mem addr (natWord n) tail) (addr + 48) (by omega) (by omega)
        (by change _ ≤ mem.pages * 65536; omega) (by omega) (fun x hx => small x (by simp [hx]))

/-- Every immediate list whose objects fit in the initial page has a concrete
linear-memory representation. -/
theorem seedNatList_represents (xs : List Nat)
    (extent : heapBase + 48 * xs.length ≤ 65536)
    (small : ∀ n ∈ xs, n ≤ maxImmediatePayload) :
    ResidentImmediateNatList (seedNatList xs).1 (seedNatList xs).2 xs := by
  apply seedFrom_represents xs _ _ (by decide) (by decide)
  · simpa [MemoryState.initial, LinearMemory.withPages, wasmPageBytes] using extent
  · have limit : 65536 ≤ UInt32.size := by decide
    exact extent.trans limit
  · exact small

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
