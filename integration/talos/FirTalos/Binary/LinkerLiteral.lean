module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.ResidentLiteral
public import FirTalos.Binary.LinkerAllocBlock
public import FirTalos.ConcreteResidentMemory
import all Fir.Wasm.Emit.ResidentLiteral

/-!
# Linked natural and string literals

`operation_literal` compares emitted helpers with the strict, reusing host.
An immediate natural returns a tagged word without touching memory. Larger
naturals and UTF-8 strings use the shared allocator, zero the entire block
including padding, then write the header and payload. Retagging restores the
saved scratch word at address zero.

The checks performed by `ResidentLiteral.literalFunction` supply the size
bounds on the payload and allocation. The proof covers released blocks,
frontier growth and exhaustion.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Concrete.ResidentMemoryRel FirTalos.Concrete.ResidentAllocator
open FirTalos.Correctness FirTalos.ExecSteps FirTalos.Resident.Reuse
open Wasm

open private addressLocal savedScratchLocal resultLocal u32 checkedWord checkedByteCount store32
  zeroAllocation stringHeaderStores stringByteStores retagAddress
  from Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentLiteral (naturalFunction stringFunction)
open Fir.Wasm.Emit.ResidentLiteral (operationName)

/-! ## 1. Low-level memory writers and byte equations -/

/-- Zero `wordCount` consecutive 32-bit words starting at `addr`. -/
def zeroMemWords (mem : Wasm.Mem) (addr : UInt32) : Nat → Wasm.Mem
  | 0 => mem
  | k + 1 => (zeroMemWords mem addr k).write32 (addr + UInt32.ofNat (4 * k)) 0

@[simp] theorem zeroMemWords_pages (mem : Wasm.Mem) (addr : UInt32) (k : Nat) :
    (zeroMemWords mem addr k).pages = mem.pages := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [zeroMemWords] using ih

theorem zeroMemWords_outside (mem : Wasm.Mem) {addr : UInt32} {k n : Nat}
    (hFit : addr.toNat + 4 * k ≤ UInt32.size)
    (out : n < addr.toNat ∨ addr.toNat + 4 * k ≤ n) :
    (zeroMemWords mem addr k).bytes n = mem.bytes n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hOff : (addr + UInt32.ofNat (4 * k)).toNat = addr.toNat + 4 * k := by
        have hU32 : UInt32.size = 2 ^ 32 := rfl
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      have hDisj : n < (addr + UInt32.ofNat (4 * k)).toNat ∨
          (addr + UInt32.ofNat (4 * k)).toNat + 4 ≤ n := by omega
      rw [zeroMemWords, bytes_write32_of_disjoint _ _ _ _ hDisj]
      exact ih (by omega) (by omega)

theorem zeroMemWords_inside (mem : Wasm.Mem) {addr : UInt32} {k n : Nat}
    (hFit : addr.toNat + 4 * k ≤ UInt32.size)
    (hLo : addr.toNat ≤ n) (hHi : n < addr.toNat + 4 * k) :
    (zeroMemWords mem addr k).bytes n = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
      have hOff : (addr + UInt32.ofNat (4 * k)).toNat = addr.toNat + 4 * k := by
        have hU32 : UInt32.size = 2 ^ 32 := rfl
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hLast : addr.toNat + 4 * k ≤ n
      · rw [zeroMemWords, Wasm.Mem.write32]
        dsimp only
        rw [hOff]
        have hCases : n = addr.toNat + 4 * k ∨ n = addr.toNat + 4 * k + 1 ∨
            n = addr.toNat + 4 * k + 2 ∨ n = addr.toNat + 4 * k + 3 := by omega
        rcases hCases with rfl | rfl | rfl | rfl <;>
          simp [Nat.add_assoc]
      · have hDisj : n < (addr + UInt32.ofNat (4 * k)).toNat ∨
            (addr + UInt32.ofNat (4 * k)).toNat + 4 ≤ n := Or.inl (by omega)
        rw [zeroMemWords, bytes_write32_of_disjoint _ _ _ _ hDisj]
        exact ih (by omega) (by omega)

/-- Write the 8-word concrete object header at `addr`. -/
def writeHeader32 (mem : Wasm.Mem) (addr kindCode aux0 aux1 allocBytes : UInt32) : Wasm.Mem :=
  let m0 := mem.write32 (addr + UInt32.ofNat headerKindOffset) kindCode
  let m1 := m0.write32 (addr + UInt32.ofNat headerFlagsOffset) liveFlag
  let m2 := m1.write32 (addr + UInt32.ofNat headerRefCountOffset) 1
  let m3 := m2.write32 (addr + UInt32.ofNat headerAllocationBytesOffset) allocBytes
  let m4 := m3.write32 (addr + UInt32.ofNat headerAux0Offset) aux0
  let m5 := m4.write32 (addr + UInt32.ofNat headerAux1Offset) aux1
  let m6 := m5.write32 (addr + UInt32.ofNat headerAux2Offset) 0
  m6.write32 (addr + UInt32.ofNat headerAux3Offset) 0

@[simp] theorem writeHeader32_pages (mem : Wasm.Mem) (addr kindCode aux0 aux1 allocBytes : UInt32) :
    (writeHeader32 mem addr kindCode aux0 aux1 allocBytes).pages = mem.pages := rfl

private theorem u32_add_ofNat_toNat {addr : UInt32} {off : Nat}
    (hFit : addr.toNat + off < UInt32.size) :
    (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hFit]

theorem writeHeader32_outside (mem : Wasm.Mem) {addr kindCode aux0 aux1 allocBytes : UInt32} {n : Nat}
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (out : n < addr.toNat ∨ addr.toNat + headerBytes ≤ n) :
    (writeHeader32 mem addr kindCode aux0 aux1 allocBytes).bytes n = mem.bytes n := by
  unfold writeHeader32
  have hB : headerBytes = 32 := rfl
  have h0 : (addr + UInt32.ofNat headerKindOffset).toNat = addr.toNat + 0 :=
    u32_add_ofNat_toNat (by unfold headerKindOffset; omega)
  have h4 : (addr + UInt32.ofNat headerFlagsOffset).toNat = addr.toNat + 4 :=
    u32_add_ofNat_toNat (by unfold headerFlagsOffset; omega)
  have h8 : (addr + UInt32.ofNat headerRefCountOffset).toNat = addr.toNat + 8 :=
    u32_add_ofNat_toNat (by unfold headerRefCountOffset; omega)
  have h12 : (addr + UInt32.ofNat headerAllocationBytesOffset).toNat = addr.toNat + 12 :=
    u32_add_ofNat_toNat (by unfold headerAllocationBytesOffset; omega)
  have h16 : (addr + UInt32.ofNat headerAux0Offset).toNat = addr.toNat + 16 :=
    u32_add_ofNat_toNat (by unfold headerAux0Offset; omega)
  have h20 : (addr + UInt32.ofNat headerAux1Offset).toNat = addr.toNat + 20 :=
    u32_add_ofNat_toNat (by unfold headerAux1Offset; omega)
  have h24 : (addr + UInt32.ofNat headerAux2Offset).toNat = addr.toNat + 24 :=
    u32_add_ofNat_toNat (by unfold headerAux2Offset; omega)
  have h28 : (addr + UInt32.ofNat headerAux3Offset).toNat = addr.toNat + 28 :=
    u32_add_ofNat_toNat (by unfold headerAux3Offset; omega)
  rw [bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega),
      bytes_write32_of_disjoint _ _ _ _ (by omega)]

private theorem write32_in_eq (m1 m2 : Wasm.Mem) (a1 a2 v : UInt32) (off : Nat) (hLt : off < 4) :
    (m1.write32 a1 v).bytes (a1.toNat + off) = (m2.write32 a2 v).bytes (a2.toNat + off) := by
  have hCases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 := by omega
  rcases hCases with rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write32]

private theorem write64_in_eq (m1 m2 : Wasm.Mem) (a1 a2 : UInt32) (v : UInt64) (off : Nat) (hLt : off < 8) :
    (m1.write64 a1 v).bytes (a1.toNat + off) = (m2.write64 a2 v).bytes (a2.toNat + off) := by
  have hCases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨
      off = 4 ∨ off = 5 ∨ off = 6 ∨ off = 7 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write64]

private theorem bytes_write64_of_disjoint (mem : Wasm.Mem) (addr : UInt32) (val : UInt64)
    (n : Nat) (out : n < addr.toNat ∨ addr.toNat + 8 ≤ n) :
    (mem.write64 addr val).bytes n = mem.bytes n := by
  have ne0 : n ≠ addr.toNat := by omega
  have ne1 : n ≠ addr.toNat + 1 := by omega
  have ne2 : n ≠ addr.toNat + 2 := by omega
  have ne3 : n ≠ addr.toNat + 3 := by omega
  have ne4 : n ≠ addr.toNat + 4 := by omega
  have ne5 : n ≠ addr.toNat + 5 := by omega
  have ne6 : n ≠ addr.toNat + 6 := by omega
  have ne7 : n ≠ addr.toNat + 7 := by omega
  simp [Wasm.Mem.write64, ne0, ne1, ne2, ne3, ne4, ne5, ne6, ne7]

private theorem bytes_write8_of_disjoint (mem : Wasm.Mem) (addr : UInt32) (val : UInt8)
    (n : Nat) (out : n ≠ addr.toNat) :
    (mem.write8 addr val).bytes n = mem.bytes n := by
  simp [Wasm.Mem.write8, out]

private theorem bytes_write8_self (mem : Wasm.Mem) (addr : UInt32) (val : UInt8) :
    (mem.write8 addr val).bytes addr.toNat = val := by
  simp [Wasm.Mem.write8]

private theorem writeHeader32_rel_eq (m1 m2 : Wasm.Mem) (a1 a2 kindCode aux0 aux1 allocBytes : UInt32)
    (off : Nat) (h1 : a1.toNat + headerBytes ≤ UInt32.size) (h2 : a2.toNat + headerBytes ≤ UInt32.size)
    (hLt : off < headerBytes) :
    (writeHeader32 m1 a1 kindCode aux0 aux1 allocBytes).bytes (a1.toNat + off) =
    (writeHeader32 m2 a2 kindCode aux0 aux1 allocBytes).bytes (a2.toNat + off) := by
  unfold writeHeader32
  have hB : headerBytes = 32 := rfl
  have step (m1' m2' : Wasm.Mem) (w1 w2 v : UInt32) (base : Nat)
      (hw1 : w1.toNat = a1.toNat + base) (hw2 : w2.toNat = a2.toNat + base)
      (hPrev : (off < base ∨ base + 4 ≤ off) → m1'.bytes (a1.toNat + off) = m2'.bytes (a2.toNat + off)) :
      (m1'.write32 w1 v).bytes (a1.toNat + off) = (m2'.write32 w2 v).bytes (a2.toNat + off) := by
    by_cases hIn : base ≤ off ∧ off < base + 4
    · have hE1 : a1.toNat + off = w1.toNat + (off - base) := by omega
      have hE2 : a2.toNat + off = w2.toNat + (off - base) := by omega
      rw [hE1, hE2]
      exact write32_in_eq m1' m2' w1 w2 v (off - base) (by omega)
    · rw [bytes_write32_of_disjoint _ _ _ _ (by omega),
          bytes_write32_of_disjoint _ _ _ _ (by omega)]
      exact hPrev (by omega)
  have hO0 : headerKindOffset = 0 := rfl
  have hO4 : headerFlagsOffset = 4 := rfl
  have hO8 : headerRefCountOffset = 8 := rfl
  have hO12 : headerAllocationBytesOffset = 12 := rfl
  have hO16 : headerAux0Offset = 16 := rfl
  have hO20 : headerAux1Offset = 20 := rfl
  have hO24 : headerAux2Offset = 24 := rfl
  have hO28 : headerAux3Offset = 28 := rfl
  apply step _ _ _ _ _ 28 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h28
  apply step _ _ _ _ _ 24 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h24
  apply step _ _ _ _ _ 20 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h20
  apply step _ _ _ _ _ 16 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h16
  apply step _ _ _ _ _ 12 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h12
  apply step _ _ _ _ _ 8 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h8
  apply step _ _ _ _ _ 4 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h4
  apply step _ _ _ _ _ 0 (u32_add_ofNat_toNat (by omega))
    (u32_add_ofNat_toNat (by omega)); intro h0
  omega

/-- Write natural limbs sequentially as 64-bit little-endian words starting at
`addr + headerBytes + 8 * startIdx`. -/
def writeLimbsWasm (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) : List UInt64 → Wasm.Mem
  | [] => mem
  | limb :: rest =>
      let mem1 := mem.write64 (addr + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)) limb
      writeLimbsWasm mem1 addr (startIdx + 1) rest

@[simp] theorem writeLimbsWasm_pages (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) (limbs : List UInt64) :
    (writeLimbsWasm mem addr startIdx limbs).pages = mem.pages := by
  induction limbs generalizing mem startIdx with
  | nil => rfl
  | cons limb rest ih =>
      rw [writeLimbsWasm]
      exact (ih ..).trans rfl

theorem writeLimbsWasm_outside (mem : Wasm.Mem) {addr : UInt32} {startIdx n : Nat} {limbs : List UInt64}
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (out : n < addr.toNat + headerBytes + naturalLimbBytes * startIdx ∨
      addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ n) :
    (writeLimbsWasm mem addr startIdx limbs).bytes n = mem.bytes n := by
  induction limbs generalizing mem startIdx with
  | nil => rfl
  | cons limb rest ih =>
      simp only [List.length_cons] at hFit out
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      rw [hB, hL] at hFit out
      rw [writeLimbsWasm]
      dsimp only
      have hOff : (addr + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat =
          addr.toNat + 32 + 8 * startIdx := by
        rw [hB, hL, u32_add_ofNat_toNat (by omega)]; omega
      rw [ih _ (startIdx := startIdx + 1) (by rw [hB, hL]; omega) (by rw [hB, hL]; omega),
          bytes_write64_of_disjoint _ _ _ _ (by omega)]

theorem writeLimbsWasm_rel_eq (m1 m2 : Wasm.Mem) (a1 a2 : UInt32) (startIdx off : Nat) (limbs : List UInt64)
    (h1 : a1.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (h2 : a2.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (hBase : (off < headerBytes + naturalLimbBytes * startIdx ∨
      headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ off) →
      m1.bytes (a1.toNat + off) = m2.bytes (a2.toNat + off)) :
    (writeLimbsWasm m1 a1 startIdx limbs).bytes (a1.toNat + off) =
    (writeLimbsWasm m2 a2 startIdx limbs).bytes (a2.toNat + off) := by
  induction limbs generalizing m1 m2 startIdx with
  | nil => exact hBase (by simp; omega)
  | cons limb rest ih =>
      simp only [List.length_cons] at h1 h2 hBase
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      rw [hB, hL] at h1 h2 hBase
      rw [writeLimbsWasm, writeLimbsWasm]
      have hw1 : (a1 + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat =
          a1.toNat + (32 + 8 * startIdx) := by
        rw [hB, hL]; exact u32_add_ofNat_toNat (by omega)
      have hw2 : (a2 + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat =
          a2.toNat + (32 + 8 * startIdx) := by
        rw [hB, hL]; exact u32_add_ofNat_toNat (by omega)
      apply ih _ _ (startIdx + 1) (by rw [hB, hL]; omega) (by rw [hB, hL]; omega)
      intro hOut
      rw [hB, hL] at hOut
      by_cases hIn : 32 + 8 * startIdx ≤ off ∧ off < 32 + 8 * (startIdx + 1)
      · have hE1 : a1.toNat + off =
            (a1 + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat +
              (off - (32 + 8 * startIdx)) := by omega
        have hE2 : a2.toNat + off =
            (a2 + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat +
              (off - (32 + 8 * startIdx)) := by omega
        rw [hE1, hE2]
        exact write64_in_eq _ _ _ _ limb _ (by omega)
      · rw [bytes_write64_of_disjoint _ _ _ _ (by omega),
            bytes_write64_of_disjoint _ _ _ _ (by omega)]
        exact hBase (by omega)

/-- Write string UTF-8 bytes sequentially starting at `addr + headerBytes + startIdx`. -/
def writeBytesWasm (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) : List UInt8 → Wasm.Mem
  | [] => mem
  | byte :: rest =>
      let mem1 := mem.write8 (addr + UInt32.ofNat (headerBytes + startIdx)) byte
      writeBytesWasm mem1 addr (startIdx + 1) rest

@[simp] theorem writeBytesWasm_pages (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) (bytes : List UInt8) :
    (writeBytesWasm mem addr startIdx bytes).pages = mem.pages := by
  induction bytes generalizing mem startIdx with
  | nil => rfl
  | cons byte rest ih =>
      rw [writeBytesWasm]
      exact (ih ..).trans rfl

theorem writeBytesWasm_outside (mem : Wasm.Mem) {addr : UInt32} {startIdx n : Nat} {bytes : List UInt8}
    (hFit : addr.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (out : n < addr.toNat + headerBytes + startIdx ∨
      addr.toNat + headerBytes + startIdx + bytes.length ≤ n) :
    (writeBytesWasm mem addr startIdx bytes).bytes n = mem.bytes n := by
  induction bytes generalizing mem startIdx with
  | nil => rfl
  | cons byte rest ih =>
      simp only [List.length_cons] at hFit out
      rw [writeBytesWasm]
      dsimp only
      have hOff : (addr + UInt32.ofNat (headerBytes + startIdx)).toNat =
          addr.toNat + headerBytes + startIdx := by
        rw [u32_add_ofNat_toNat (by omega)]; omega
      rw [ih _ (startIdx := startIdx + 1) (by omega) (by omega),
          bytes_write8_of_disjoint _ _ _ _ (by omega)]

theorem writeBytesWasm_rel_eq (m1 m2 : Wasm.Mem) (a1 a2 : UInt32) (startIdx off : Nat) (bytes : List UInt8)
    (h1 : a1.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (h2 : a2.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (hBase : (off < headerBytes + startIdx ∨ headerBytes + startIdx + bytes.length ≤ off) →
      m1.bytes (a1.toNat + off) = m2.bytes (a2.toNat + off)) :
    (writeBytesWasm m1 a1 startIdx bytes).bytes (a1.toNat + off) =
    (writeBytesWasm m2 a2 startIdx bytes).bytes (a2.toNat + off) := by
  induction bytes generalizing m1 m2 startIdx with
  | nil => exact hBase (by simp; omega)
  | cons byte rest ih =>
      simp only [List.length_cons] at h1 h2 hBase
      rw [writeBytesWasm, writeBytesWasm]
      have hw1 : (a1 + UInt32.ofNat (headerBytes + startIdx)).toNat =
          a1.toNat + (headerBytes + startIdx) :=
        u32_add_ofNat_toNat (by omega)
      have hw2 : (a2 + UInt32.ofNat (headerBytes + startIdx)).toNat =
          a2.toNat + (headerBytes + startIdx) :=
        u32_add_ofNat_toNat (by omega)
      apply ih _ _ (startIdx + 1) (by omega) (by omega)
      intro hOut
      by_cases hEq : off = headerBytes + startIdx
      · subst hEq
        rw [← hw1, ← hw2, bytes_write8_self, bytes_write8_self]
      · rw [bytes_write8_of_disjoint _ _ _ _ (by omega),
            bytes_write8_of_disjoint _ _ _ _ (by omega)]
        exact hBase (by omega)

/-- Full memory transform of `ResidentLiteral.naturalFunction` for a big natural. -/
def writeNaturalBytes (mem : Wasm.Mem) (addr : UInt32) (value : Nat) : Wasm.Mem :=
  let limbs := naturalLimbs value
  let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  let m0 := zeroMemWords mem addr (allocSize / 4)
  let m1 := writeHeader32 m0 addr ObjectKind.natural.code bigNaturalMarker
    (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize)
  writeLimbsWasm m1 addr 0 limbs

@[simp] theorem writeNaturalBytes_pages (mem : Wasm.Mem) (addr : UInt32) (value : Nat) :
    (writeNaturalBytes mem addr value).pages = mem.pages := by
  simp [writeNaturalBytes]

theorem writeNaturalBytes_outside (mem : Wasm.Mem) {addr : UInt32} {value n : Nat}
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size)
    (out : n < addr.toNat ∨
      addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ n) :
    (writeNaturalBytes mem addr value).bytes n = mem.bytes n := by
  unfold writeNaturalBytes
  dsimp only
  set allocSize := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign8 : allocSize = 32 + 8 * (naturalLimbs value).length := by
    simp only [allocSize, align8, hB, hL]; omega
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  have hOutLimbs : n < addr.toNat + headerBytes + naturalLimbBytes * 0 ∨
      addr.toNat + headerBytes + naturalLimbBytes * (0 + (naturalLimbs value).length) ≤ n := by
    rw [hB, hL]; omega
  rw [writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
      writeHeader32_outside _ (by rw [hB]; omega) (by rw [hB]; omega),
      zeroMemWords_outside _ (by omega) (by omega)]

theorem writeNaturalBytes_in_eq (m1 m2 : Wasm.Mem) {a1 a2 : UInt32} {value off : Nat}
    (h1 : a1.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size)
    (h2 : a2.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size)
    (hLt : off < align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) :
    (writeNaturalBytes m1 a1 value).bytes (a1.toNat + off) =
    (writeNaturalBytes m2 a2 value).bytes (a2.toNat + off) := by
  unfold writeNaturalBytes
  dsimp only
  set allocSize := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign8 : allocSize = 32 + 8 * (naturalLimbs value).length := by
    simp only [allocSize, align8, hB, hL]; omega
  apply writeLimbsWasm_rel_eq _ _ a1 a2 0 off (naturalLimbs value) (by rw [hB, hL]; omega) (by rw [hB, hL]; omega)
  intro hOut
  rw [hB, hL] at hOut
  have hLtHdr : off < headerBytes := by rw [hB]; omega
  exact writeHeader32_rel_eq _ _ a1 a2 _ _ _ _ off (by rw [hB]; omega) (by rw [hB]; omega) hLtHdr

/-- Full memory transform of `ResidentLiteral.stringFunction` for a string literal. -/
def writeStringBytesWasm (mem : Wasm.Mem) (addr : UInt32) (value : String) : Wasm.Mem :=
  let bytes := stringUtf8Bytes value
  let allocSize := align8 (headerBytes + bytes.length)
  let m0 := zeroMemWords mem addr (allocSize / 4)
  let m1 := writeHeader32 m0 addr ObjectKind.string.code stringUtf8Marker
    (UInt32.ofNat bytes.length) (UInt32.ofNat allocSize)
  writeBytesWasm m1 addr 0 bytes

@[simp] theorem writeStringBytesWasm_pages (mem : Wasm.Mem) (addr : UInt32) (value : String) :
    (writeStringBytesWasm mem addr value).pages = mem.pages := by
  simp [writeStringBytesWasm]

private theorem align8_ge_and_mod (n : Nat) : n ≤ align8 n ∧ align8 n % 8 = 0 := by
  simp only [align8]; omega

theorem writeStringBytesWasm_outside (mem : Wasm.Mem) {addr : UInt32} {value : String} {n : Nat}
    (hFit : addr.toNat + align8 (headerBytes + (stringUtf8Bytes value).length) ≤ UInt32.size)
    (out : n < addr.toNat ∨
      addr.toNat + align8 (headerBytes + (stringUtf8Bytes value).length) ≤ n) :
    (writeStringBytesWasm mem addr value).bytes n = mem.bytes n := by
  unfold writeStringBytesWasm
  dsimp only
  set bytes := stringUtf8Bytes value
  set allocSize := align8 (headerBytes + bytes.length)
  have ⟨hGe, hMod⟩ := align8_ge_and_mod (headerBytes + bytes.length)
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  rw [writeBytesWasm_outside _ (by omega) (by omega),
      writeHeader32_outside _ (by omega) (by omega),
      zeroMemWords_outside _ (by omega) (by omega)]

theorem writeStringBytesWasm_in_eq (m1 m2 : Wasm.Mem) {a1 a2 : UInt32} {value : String} {off : Nat}
    (h1 : a1.toNat + align8 (headerBytes + (stringUtf8Bytes value).length) ≤ UInt32.size)
    (h2 : a2.toNat + align8 (headerBytes + (stringUtf8Bytes value).length) ≤ UInt32.size)
    (hLt : off < align8 (headerBytes + (stringUtf8Bytes value).length)) :
    (writeStringBytesWasm m1 a1 value).bytes (a1.toNat + off) =
    (writeStringBytesWasm m2 a2 value).bytes (a2.toNat + off) := by
  unfold writeStringBytesWasm
  dsimp only
  set bytes := stringUtf8Bytes value
  set allocSize := align8 (headerBytes + bytes.length)
  have ⟨hGe, hMod⟩ := align8_ge_and_mod (headerBytes + bytes.length)
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  apply writeBytesWasm_rel_eq _ _ a1 a2 0 off bytes (by omega) (by omega)
  intro hOut
  by_cases hHdr : off < headerBytes
  · exact writeHeader32_rel_eq _ _ a1 a2 _ _ _ _ off (by omega) (by omega) hHdr
  · -- Trailing alignment padding `[headerBytes + bytes.length, allocSize)` is zeroed on both sides!
    rw [writeHeader32_outside _ (by omega) (Or.inr (by omega)),
        writeHeader32_outside _ (by omega) (Or.inr (by omega)),
        zeroMemWords_inside _ (by omega) (by omega) (by omega),
        zeroMemWords_inside _ (by omega) (by omega) (by omega)]

/-! ## 2. Weakest-precondition lemmas for adapted literal body segments -/

private theorem wp_store32_const_step {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {addr val : UInt32} {off : Nat}
    (hGet : ls.get 0 = some (.i32 addr))
    (hOffFit : addr.toNat + off < UInt32.size)
    (hBnd : addr.toNat + off + 4 ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q
      { st with mem := st.mem.write32 (addr + UInt32.ofNat off) val } ls env) :
    Wasm.wp n ([.localGet 0, .const val, .store32 (UInt32.ofNat off)] ++ rest) Q st ls env := by
  simp only [List.cons_append, Wasm.wp_localGet_cons, hGet,
    Wasm.wp_const_cons, Wasm.wp_store32_cons]
  have hOffNat : (UInt32.ofNat off).toNat = off := UInt32.toNat_ofNat_of_lt' (by omega)
  have hNoTrap : ¬ st.mem.pages * 65536 < addr.toNat + (UInt32.ofNat off).toNat + 4 := by
    rw [hOffNat]; unfold wasmPageBytes at hBnd; omega
  rw [ite_eq_right hNoTrap]
  exact hNext

private def zeroAllocationProgram (wordCount : Nat) : Wasm.Program :=
  (List.range wordCount).flatMap fun index =>
    [.localGet 0, .const 0, .store32 (UInt32.ofNat (4 * index))]

private theorem wp_zeroAllocationProgram {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {addr : UInt32} {wordCount : Nat}
    (hGet : ls.get 0 = some (.i32 addr))
    (hFit : addr.toNat + 4 * wordCount ≤ UInt32.size)
    (hBnd : addr.toNat + 4 * wordCount ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q { st with mem := zeroMemWords st.mem addr wordCount } ls env) :
    Wasm.wp n (zeroAllocationProgram wordCount ++ rest) Q st ls env := by
  induction wordCount generalizing rest with
  | zero => simpa [zeroAllocationProgram, zeroMemWords] using hNext
  | succ k ih =>
      have hProg : zeroAllocationProgram (k + 1) ++ rest =
          zeroAllocationProgram k ++
            ([.localGet 0, .const 0, .store32 (UInt32.ofNat (4 * k))] ++ rest) := by
        simp [zeroAllocationProgram, List.range_succ, List.flatMap_append, List.append_assoc]
      rw [hProg]
      refine ih (by omega) (by omega) ?_
      refine wp_store32_const_step hGet (by omega) ?_ ?_
      · simpa only [zeroMemWords_pages] using (by omega : addr.toNat + 4 * k + 4 ≤ st.mem.pages * wasmPageBytes)
      · exact hNext

private def writeHeader32Program (kindCode aux0 aux1 allocBytes : UInt32) : Wasm.Program :=
  [.localGet 0, .const kindCode, .store32 (UInt32.ofNat headerKindOffset),
   .localGet 0, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
   .localGet 0, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
   .localGet 0, .const allocBytes, .store32 (UInt32.ofNat headerAllocationBytesOffset),
   .localGet 0, .const aux0, .store32 (UInt32.ofNat headerAux0Offset),
   .localGet 0, .const aux1, .store32 (UInt32.ofNat headerAux1Offset),
   .localGet 0, .const 0, .store32 (UInt32.ofNat headerAux2Offset),
   .localGet 0, .const 0, .store32 (UInt32.ofNat headerAux3Offset)]

private theorem wp_writeHeader32Program {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {addr kindCode aux0 aux1 allocBytes : UInt32}
    (hGet : ls.get 0 = some (.i32 addr))
    (hFit : addr.toNat + headerBytes ≤ UInt32.size)
    (hBnd : addr.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q
      { st with mem := writeHeader32 st.mem addr kindCode aux0 aux1 allocBytes } ls env) :
    Wasm.wp n (writeHeader32Program kindCode aux0 aux1 allocBytes ++ rest) Q st ls env := by
  have hB : headerBytes = 32 := rfl
  have hO0 : headerKindOffset = 0 := rfl
  have hO4 : headerFlagsOffset = 4 := rfl
  have hO8 : headerRefCountOffset = 8 := rfl
  have hO12 : headerAllocationBytesOffset = 12 := rfl
  have hO16 : headerAux0Offset = 16 := rfl
  have hO20 : headerAux1Offset = 20 := rfl
  have hO24 : headerAux2Offset = 24 := rfl
  have hO28 : headerAux3Offset = 28 := rfl
  change Wasm.wp n
    ([.localGet 0, .const kindCode, .store32 (UInt32.ofNat headerKindOffset)] ++
     [.localGet 0, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset)] ++
     [.localGet 0, .const 1, .store32 (UInt32.ofNat headerRefCountOffset)] ++
     [.localGet 0, .const allocBytes, .store32 (UInt32.ofNat headerAllocationBytesOffset)] ++
     [.localGet 0, .const aux0, .store32 (UInt32.ofNat headerAux0Offset)] ++
     [.localGet 0, .const aux1, .store32 (UInt32.ofNat headerAux1Offset)] ++
     [.localGet 0, .const 0, .store32 (UInt32.ofNat headerAux2Offset)] ++
     [.localGet 0, .const 0, .store32 (UInt32.ofNat headerAux3Offset)] ++ rest) Q st ls env
  simp only [List.append_assoc]
  refine wp_store32_const_step hGet (by omega) (by omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  refine wp_store32_const_step hGet (by omega) (by simp only [write32_pages]; omega) ?_
  exact hNext

private def writeLimbsProgram (startIdx : Nat) (limbs : List UInt64) : Wasm.Program :=
  (limbs.zipIdx startIdx).flatMap fun (limb, index) =>
    [.localGet 0, .constI64 limb, .store64 (UInt32.ofNat (headerBytes + naturalLimbBytes * index))]

private theorem wp_writeLimbsProgram {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {addr : UInt32} {startIdx : Nat} {limbs : List UInt64}
    (hGet : ls.get 0 = some (.i32 addr))
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (hBnd : addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤
      st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q { st with mem := writeLimbsWasm st.mem addr startIdx limbs } ls env) :
    Wasm.wp n (writeLimbsProgram startIdx limbs ++ rest) Q st ls env := by
  induction limbs generalizing st startIdx with
  | nil => simpa [writeLimbsProgram, writeLimbsWasm] using hNext
  | cons limb tail ih =>
      simp only [List.length_cons] at hFit hBnd
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      rw [hB, hL] at hFit hBnd
      have hOffNat : (UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat =
          32 + 8 * startIdx := by
        rw [hB, hL]; exact UInt32.toNat_ofNat_of_lt' (by omega)
      have hNoTrap : ¬ st.mem.pages * 65536 <
          addr.toNat + (UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx)).toNat + 8 := by
        rw [hOffNat]; unfold wasmPageBytes at hBnd; omega
      change Wasm.wp n
        ([.localGet 0, .constI64 limb, .store64 (UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx))] ++
          (writeLimbsProgram (startIdx + 1) tail ++ rest)) Q st ls env
      simp only [List.cons_append, Wasm.wp_localGet_cons, hGet,
        Wasm.wp_constI64_cons, Wasm.wp_store64_cons, hNoTrap, ite_false]
      exact ih (by rw [hB, hL]; omega)
        (by rw [hB, hL]; change addr.toNat + 32 + 8 * (startIdx + 1 + tail.length) ≤ st.mem.pages * wasmPageBytes; omega) hNext

private def writeBytesProgram (startIdx : Nat) (bytes : List UInt8) : Wasm.Program :=
  (bytes.zipIdx startIdx).flatMap fun (byte, index) =>
    [.localGet 0, .const (UInt32.ofNat byte.toNat), .store8 (UInt32.ofNat (headerBytes + index))]

private theorem uint32_ofNat_uint8_toUInt8 (b : UInt8) : (UInt32.ofNat b.toNat).toUInt8 = b := by
  apply UInt8.toNat_inj.mp
  have hLt : b.toNat < 256 := b.toNat_lt
  have hU32 : UInt32.size = 4294967296 := rfl
  rw [UInt32.toNat_toUInt8, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt hLt]

private theorem wp_writeBytesProgram {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {ls : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host}
    {addr : UInt32} {startIdx : Nat} {bytes : List UInt8}
    (hGet : ls.get 0 = some (.i32 addr))
    (hFit : addr.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (hBnd : addr.toNat + headerBytes + startIdx + bytes.length ≤ st.mem.pages * wasmPageBytes)
    (hNext : Wasm.wp n rest Q { st with mem := writeBytesWasm st.mem addr startIdx bytes } ls env) :
    Wasm.wp n (writeBytesProgram startIdx bytes ++ rest) Q st ls env := by
  induction bytes generalizing st startIdx with
  | nil => simpa [writeBytesProgram, writeBytesWasm] using hNext
  | cons byte tail ih =>
      simp only [List.length_cons] at hFit hBnd
      have hOffNat : (UInt32.ofNat (headerBytes + startIdx)).toNat = headerBytes + startIdx :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hNoTrap : ¬ st.mem.pages * 65536 <
          addr.toNat + (UInt32.ofNat (headerBytes + startIdx)).toNat + 1 := by
        rw [hOffNat]; unfold wasmPageBytes at hBnd; omega
      change Wasm.wp n
        ([.localGet 0, .const (UInt32.ofNat byte.toNat), .store8 (UInt32.ofNat (headerBytes + startIdx))] ++
          (writeBytesProgram (startIdx + 1) tail ++ rest)) Q st ls env
      simp only [List.cons_append, Wasm.wp_localGet_cons, hGet,
        Wasm.wp_const_cons, Wasm.wp_store8_cons, hNoTrap, ite_false, uint32_ofNat_uint8_toUInt8]
      exact ih (by omega)
        (by change addr.toNat + headerBytes + (startIdx + 1) + tail.length ≤ st.mem.pages * wasmPageBytes; omega) hNext

private def retagAddressProgram : Wasm.Program :=
  [.const 0, .load32 0, .localSet 1,
   .const 0, .localGet 0, .store32 0,
   .const 0, .load32 0, .localSet 2,
   .const 0, .localGet 1, .store32 0,
   .localGet 2, .ret]

private theorem wp_retagAddressProgram {host : Type} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {st : Wasm.Store host} {addr v1 v2 : UInt32}
    (hPages : 0 < st.mem.pages) :
    Wasm.wp n retagAddressProgram
      (fun c => c = .Return st [.i32 addr])
      st { locals := [.i32 addr, .i32 v1, .i32 v2], values := [] } env := by
  have hBnd4 : ¬ st.mem.pages * 65536 < (0 : UInt32).toNat + (0 : UInt32).toNat + 4 := by
    have : (0 : UInt32).toNat = 0 := rfl; omega
  have h0Add : (0 : UInt32) + (0 : UInt32) = 0 := rfl
  have hReadSelf : (st.mem.write32 0 addr).read32 0 = addr := read32_write32_self st.mem 0 addr
  have hRestore : (st.mem.write32 0 addr).write32 0 (st.mem.read32 0) = st.mem :=
    write32_restore st.mem 0 addr
  unfold retagAddressProgram
  simp only [Wasm.wp_const_cons, Wasm.wp_load32_cons, Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
    Wasm.wp_store32_cons, Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?,
    hBnd4, ite_false, h0Add, write32_pages, hReadSelf, hRestore,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.set_cons_zero, List.set_cons_succ, Nat.zero_add, Nat.sub_zero,
    show ¬ (0 : Nat) < 0 by omega, show ¬ (1 : Nat) < 0 by omega, show ¬ (2 : Nat) < 0 by omega,
    show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega,
    ite_true]

/-! ## 3. Adaptation lemmas for `ResidentLiteral.naturalFunction` and `stringFunction` -/

private theorem instructions_append (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : FirTalos.LabelContext) (xs ys : List Fir.Wasm.Instruction) :
    FirTalos.instructions sm fn labels (xs ++ ys) =
      (do
        let a ← FirTalos.instructions sm fn labels xs
        let b ← FirTalos.instructions sm fn labels ys
        return a ++ b) := by
  induction xs with
  | nil => simp [FirTalos.instructions]
  | cons x xs ih =>
      simp only [List.cons_append, FirTalos.instructions, bind, Except.bind]
      cases FirTalos.instruction sm fn labels x with
      | error e => rfl
      | ok i =>
          rw [ih]
          simp only [bind, Except.bind]
          cases FirTalos.instructions sm fn labels xs with
          | error e => rfl
          | ok a =>
              cases FirTalos.instructions sm fn labels ys with
              | error e => rfl
              | ok b => rfl

private theorem findFVar_lit_locals (result : AbiKind) :
    FirTalos.findFVar? [(addressLocal, .uint32), (savedScratchLocal, .uint32), (resultLocal, result)]
      addressLocal = some 0 ∧
    FirTalos.findFVar? [(addressLocal, .uint32), (savedScratchLocal, .uint32), (resultLocal, result)]
      savedScratchLocal = some 1 ∧
    FirTalos.findFVar? [(addressLocal, .uint32), (savedScratchLocal, .uint32), (resultLocal, result)]
      resultLocal = some 2 := by
  simp [FirTalos.findFVar?, addressLocal, savedScratchLocal, resultLocal]

private theorem instructions_store32_const (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0)
    (k : AbiKind) (v off : UInt32) :
    FirTalos.instructions sm fn [] (store32 [.i32Const k v] off) =
      .ok [.localGet 0, .const v, .store32 off] := by
  simp [store32, FirTalos.instructions, FirTalos.instruction, hAddr, bind, Except.bind, pure, Except.pure]

private theorem instructions_zeroAllocation (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0)
    (allocSize : Nat) :
    FirTalos.instructions sm fn [] (zeroAllocation allocSize) =
      .ok (zeroAllocationProgram (allocSize / 4)) := by
  unfold zeroAllocation zeroAllocationProgram
  generalize allocSize / 4 = wordCount
  induction wordCount with
  | zero => simp [FirTalos.instructions, pure, Except.pure]
  | succ k ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      rw [instructions_append, ih, instructions_store32_const sm fn hAddr]
      rfl

private theorem instructions_limbs (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0)
    (startIdx : Nat) (limbs : List UInt64) :
    FirTalos.instructions sm fn []
      ((limbs.zipIdx startIdx).flatMap fun (limb, index) => [
        .localGet addressLocal,
        .i64Const .uint64 limb,
        .i64Store .uint64 (u32 (headerBytes + naturalLimbBytes * index))]) =
      .ok (writeLimbsProgram startIdx limbs) := by
  induction limbs generalizing startIdx with
  | nil => simp [writeLimbsProgram, FirTalos.instructions, pure, Except.pure]
  | cons limb rest ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, writeLimbsProgram]
      rw [instructions_append, ih (startIdx + 1)]
      have hStep : FirTalos.instructions sm fn []
          [.localGet addressLocal, .i64Const .uint64 limb,
           .i64Store .uint64 (u32 (headerBytes + naturalLimbBytes * startIdx))] =
          .ok [.localGet 0, .constI64 limb, .store64 (UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx))] := by
        simp [FirTalos.instructions, FirTalos.instruction, hAddr, u32, bind, Except.bind, pure, Except.pure]
      rw [hStep]; rfl

private theorem instructions_stringBytes (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0)
    (startIdx : Nat) (bytes : List UInt8) :
    FirTalos.instructions sm fn []
      ((bytes.zipIdx startIdx).flatMap fun (byte, index) => [
        .localGet addressLocal,
        .i32Const .uint8 (u32 byte.toNat),
        .i32Store8 .uint8 (u32 (headerBytes + index))]) =
      .ok (writeBytesProgram startIdx bytes) := by
  induction bytes generalizing startIdx with
  | nil => simp [writeBytesProgram, FirTalos.instructions, pure, Except.pure]
  | cons byte rest ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons, writeBytesProgram]
      rw [instructions_append, ih (startIdx + 1)]
      have hStep : FirTalos.instructions sm fn []
          [.localGet addressLocal, .i32Const .uint8 (u32 byte.toNat),
           .i32Store8 .uint8 (u32 (headerBytes + startIdx))] =
          .ok [.localGet 0, .const (UInt32.ofNat byte.toNat), .store8 (UInt32.ofNat (headerBytes + startIdx))] := by
        simp [FirTalos.instructions, FirTalos.instruction, hAddr, u32, bind, Except.bind, pure, Except.pure]
      rw [hStep]; rfl

private theorem instructions_retagAddress (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0)
    (hSaved : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 1)
    (hRes : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultLocal = some 2)
    (result : AbiKind) :
    FirTalos.instructions sm fn [] (retagAddress result) = .ok retagAddressProgram := by
  simp [retagAddress, retagAddressProgram, FirTalos.instructions, FirTalos.instruction,
    hAddr, hSaved, hRes, bind, Except.bind, pure, Except.pure]

private theorem functionTerminal_of_last_ret (sm : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hLast : fn.body.getLast? = some .ret) :
    FirTalos.functionTerminal sm fn = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  split
  · split
    · simp [hLast]
    · rfl
  · rfl

private theorem getLast?_append_retag (xs : List Fir.Wasm.Instruction) (result : AbiKind) :
    (xs ++ retagAddress result).getLast? = some .ret := by
  rw [List.getLast?_append_of_ne_nil xs (by simp [retagAddress])]
  rfl

private theorem adapted_immediateNatural {sm : Fir.Wasm.Module} {name : Name} {value : Nat}
    {result : AbiKind} {fn : Fir.Wasm.Function} {tf : Wasm.Function}
    (hSmall : value ≤ maxImmediatePayload)
    (hFn : naturalFunction name value result = .ok fn)
    (adapted : FirTalos.function sm fn = .ok tf) :
    tf = {
      params := []
      locals := []
      results := [.i32]
      body := [.const (UInt32.ofNat (value * 2 + 1)), .ret]
    } ∧ (result = .tagged ∨ result = .tobject) := by
  unfold naturalFunction at hFn
  by_cases hIs : ResidentLiteral.isNaturalLiteral (.literal (.nat value) result) = true
  · simp only [hIs, ↓reduceIte, hSmall, bind, Except.bind, pure, Except.pure] at hFn
    have hRes : result = .tagged ∨ result = .tobject := by
      simp only [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
        ResidentLiteral.isBigNatural, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hIs
      rcases hIs with ⟨_, h | h⟩ | ⟨hGt, _⟩
      · exact .inl h
      · exact .inr h
      · omega
    have hEncLt : value * 2 + 1 < UInt32.size := by
      have : maxImmediatePayload = 2147483647 := rfl
      have : UInt32.size = 4294967296 := rfl
      omega
    simp only [checkedWord, hEncLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hFn
    subst fn
    have hAbi : FirTalos.abiKind result = .i32 := by rcases hRes with rfl | rfl <;> rfl
    unfold FirTalos.function at adapted
    simp only [FirTalos.instructions, FirTalos.instruction, List.map_nil, List.map_cons, hAbi,
      bind, Except.bind, pure, Except.pure, Except.ok.injEq, u32] at adapted
    rw [functionTerminal_of_last_ret sm _ rfl, List.append_nil] at adapted
    exact ⟨adapted.symm, hRes⟩
  · simp [hIs, throw, MonadExcept.throw, bind, Except.bind] at hFn

private theorem adapted_bigNatural {sm : Fir.Wasm.Module} {name : Name} {value allocIdx : Nat}
    {result : AbiKind} {fn : Fir.Wasm.Function} {tf : Wasm.Function}
    (hLarge : maxImmediatePayload < value)
    (hFn : naturalFunction name value result = .ok fn)
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm fn = .ok tf) :
    let limbs := naturalLimbs value
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    limbs.length < UInt32.size ∧ allocSize < UInt32.size ∧
    (result = .object ∨ result = .tobject) ∧
    tf = {
      params := []
      locals := [.i32, .i32, .i32]
      results := [.i32]
      body :=
        [.const (UInt32.ofNat allocSize), .call allocIdx, .localSet 0] ++
        (zeroAllocationProgram (allocSize / 4) ++
          (writeHeader32Program ObjectKind.natural.code bigNaturalMarker
            (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize) ++
          (writeLimbsProgram 0 limbs ++ retagAddressProgram)))
    } := by
  dsimp only
  unfold naturalFunction at hFn
  by_cases hIs : ResidentLiteral.isNaturalLiteral (.literal (.nat value) result) = true
  · have hNotSmall : ¬ value ≤ maxImmediatePayload := by omega
    simp only [hIs, ↓reduceIte, hNotSmall, bind, Except.bind] at hFn
    have hRes : result = .object ∨ result = .tobject := by
      simp only [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
        ResidentLiteral.isBigNatural, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hIs
      rcases hIs with ⟨hLe, _⟩ | ⟨_, h | h⟩
      · omega
      · exact .inl h
      · exact .inr h
    set limbs := naturalLimbs value
    set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    cases hLimbOk : checkedWord .naturalLimbs limbs.length with
    | error e => simp [hLimbOk] at hFn
    | ok limbCount =>
        rw [hLimbOk] at hFn
        cases hAllocOk : checkedWord .naturalBytes allocSize with
        | error e => simp [hAllocOk] at hFn
        | ok allocBytes =>
            simp only [hAllocOk, pure, Except.pure, Except.ok.injEq] at hFn
            have hLimbLt : limbs.length < UInt32.size ∧ limbCount = UInt32.ofNat limbs.length := by
              unfold checkedWord at hLimbOk
              split at hLimbOk
              · cases hLimbOk; exact ⟨by assumption, rfl⟩
              · cases hLimbOk
            have hAllocLt : allocSize < UInt32.size ∧ allocBytes = UInt32.ofNat allocSize := by
              unfold checkedWord at hAllocOk
              split at hAllocOk
              · cases hAllocOk; exact ⟨by assumption, rfl⟩
              · cases hAllocOk
            obtain ⟨hLimbsSmall, rfl⟩ := hLimbLt
            obtain ⟨hAllocSmall, rfl⟩ := hAllocLt
            have hFnParams : fn.params = #[] := by rw [← hFn]
            have hFnLocals : fn.locals =
                #[(addressLocal, .uint32), (savedScratchLocal, .uint32), (resultLocal, result)] := by
              rw [← hFn]
            have hFnResults : fn.results = #[result] := by rw [← hFn]
            have hFnBody : fn.body =
                [.i32Const .uint32 (UInt32.ofNat allocSize),
                 .call (.declaration ResidentAllocator.allocateName),
                 .localSet addressLocal] ++
                zeroAllocation allocSize ++
                store32 [.i32Const .uint32 ObjectKind.natural.code] (u32 headerKindOffset) ++
                store32 [.i32Const .uint32 liveFlag] (u32 headerFlagsOffset) ++
                store32 [.i32Const .uint32 1] (u32 headerRefCountOffset) ++
                store32 [.i32Const .uint32 (UInt32.ofNat allocSize)] (u32 headerAllocationBytesOffset) ++
                store32 [.i32Const .uint32 bigNaturalMarker] (u32 headerAux0Offset) ++
                store32 [.i32Const .uint32 (UInt32.ofNat limbs.length)] (u32 headerAux1Offset) ++
                store32 [.i32Const .uint32 0] (u32 headerAux2Offset) ++
                store32 [.i32Const .uint32 0] (u32 headerAux3Offset) ++
                ((limbs.zipIdx 0).flatMap fun (limb, index) => [
                  .localGet addressLocal,
                  .i64Const .uint64 limb,
                  .i64Store .uint64 (u32 (headerBytes + naturalLimbBytes * index))]) ++
                retagAddress result := by
              rw [← hFn]
            have hAbi : FirTalos.abiKind result = .i32 := by rcases hRes with rfl | rfl <;> rfl
            have hFVars := findFVar_lit_locals result
            have hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0 := by
              rw [hFnParams, hFnLocals]; exact hFVars.1
            have hSaved : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 1 := by
              rw [hFnParams, hFnLocals]; exact hFVars.2.1
            have hResVar : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultLocal = some 2 := by
              rw [hFnParams, hFnLocals]; exact hFVars.2.2
            have hTerm : FirTalos.functionTerminal sm fn = [] :=
              functionTerminal_of_last_ret sm fn (by rw [hFnBody]; exact getLast?_append_retag _ result)
            have hHead : FirTalos.instructions sm fn []
                [.i32Const .uint32 (UInt32.ofNat allocSize),
                 .call (.declaration ResidentAllocator.allocateName),
                 .localSet addressLocal] =
                .ok [.const (UInt32.ofNat allocSize), .call allocIdx, .localSet 0] := by
              simp [FirTalos.instructions, FirTalos.instruction, hAllocIdx, hAddr,
                bind, Except.bind, pure, Except.pure]
            have hU32Abi : FirTalos.abiKind .uint32 = .i32 := rfl
            unfold FirTalos.function at adapted
            rw [hTerm, hFnBody] at adapted
            simp only [instructions_append, hHead, instructions_zeroAllocation sm fn hAddr,
              instructions_store32_const sm fn hAddr,
              instructions_limbs sm fn hAddr 0 limbs,
              instructions_retagAddress sm fn hAddr hSaved hResVar result,
              bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              hFnParams, hFnLocals, hFnResults, List.map_nil, List.map_cons,
              hAbi, hU32Abi, List.append_nil] at adapted
            simp only [u32] at adapted
            refine ⟨hLimbsSmall, hAllocSmall, hRes, ?_⟩
            rw [← adapted]
            congr 1
            simp [writeHeader32Program, List.append_assoc]
  · simp [hIs, throw, MonadExcept.throw, bind, Except.bind] at hFn

private theorem adapted_stringFunction {sm : Fir.Wasm.Module} {name : Name} {value : String}
    {allocIdx : Nat} {result : AbiKind} {fn : Fir.Wasm.Function} {tf : Wasm.Function}
    (hFn : stringFunction name value result = .ok fn)
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (adapted : FirTalos.function sm fn = .ok tf) :
    let bytes := stringUtf8Bytes value
    let allocSize := align8 (headerBytes + bytes.length)
    bytes.length ≤ maxImmediatePayload ∧ allocSize < UInt32.size ∧
    (result = .object ∨ result = .tobject) ∧
    tf = {
      params := []
      locals := [.i32, .i32, .i32]
      results := [.i32]
      body :=
        [.const (UInt32.ofNat allocSize), .call allocIdx, .localSet 0] ++
        (zeroAllocationProgram (allocSize / 4) ++
          (writeHeader32Program ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat bytes.length) (UInt32.ofNat allocSize) ++
          (writeBytesProgram 0 bytes ++ retagAddressProgram)))
    } := by
  dsimp only
  unfold stringFunction at hFn
  by_cases hResB : (result == .object || result == .tobject) = true
  · simp only [hResB, ↓reduceIte, bind, Except.bind] at hFn
    have hRes : result = .object ∨ result = .tobject := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hResB; exact hResB
    set bytes := value.toUTF8.data.toList
    set allocSize := align8 (headerBytes + bytes.length)
    cases hCntOk : checkedByteCount bytes.length with
    | error e => simp [hCntOk] at hFn
    | ok byteCount =>
        rw [hCntOk] at hFn
        cases hAllocOk : checkedWord .stringAllocation allocSize with
        | error e => simp [hAllocOk] at hFn
        | ok allocBytes =>
            simp only [hAllocOk, pure, Except.pure, Except.ok.injEq] at hFn
            have hCntLt : bytes.length ≤ maxImmediatePayload ∧ byteCount = UInt32.ofNat bytes.length := by
              unfold checkedByteCount at hCntOk
              split at hCntOk
              · cases hCntOk; exact ⟨by assumption, rfl⟩
              · cases hCntOk
            have hAllocLt : allocSize < UInt32.size ∧ allocBytes = UInt32.ofNat allocSize := by
              unfold checkedWord at hAllocOk
              split at hAllocOk
              · cases hAllocOk; exact ⟨by assumption, rfl⟩
              · cases hAllocOk
            obtain ⟨hBytesSmall, rfl⟩ := hCntLt
            obtain ⟨hAllocSmall, rfl⟩ := hAllocLt
            have hFnParams : fn.params = #[] := by rw [← hFn]
            have hFnLocals : fn.locals =
                #[(addressLocal, .uint32), (savedScratchLocal, .uint32), (resultLocal, result)] := by
              rw [← hFn]
            have hFnResults : fn.results = #[result] := by rw [← hFn]
            have hFnBody : fn.body =
                [.i32Const .uint32 (UInt32.ofNat allocSize),
                 .call (.declaration ResidentAllocator.allocateName),
                 .localSet addressLocal] ++
                zeroAllocation allocSize ++
                stringHeaderStores (UInt32.ofNat allocSize) (UInt32.ofNat bytes.length) ++
                stringByteStores bytes ++
                retagAddress result := by
              rw [← hFn]
            have hAbi : FirTalos.abiKind result = .i32 := by rcases hRes with rfl | rfl <;> rfl
            have hFVars := findFVar_lit_locals result
            have hAddr : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) addressLocal = some 0 := by
              rw [hFnParams, hFnLocals]; exact hFVars.1
            have hSaved : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 1 := by
              rw [hFnParams, hFnLocals]; exact hFVars.2.1
            have hResVar : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultLocal = some 2 := by
              rw [hFnParams, hFnLocals]; exact hFVars.2.2
            have hTerm : FirTalos.functionTerminal sm fn = [] :=
              functionTerminal_of_last_ret sm fn (by rw [hFnBody]; exact getLast?_append_retag _ result)
            have hHead : FirTalos.instructions sm fn []
                [.i32Const .uint32 (UInt32.ofNat allocSize),
                 .call (.declaration ResidentAllocator.allocateName),
                 .localSet addressLocal] =
                .ok [.const (UInt32.ofNat allocSize), .call allocIdx, .localSet 0] := by
              simp [FirTalos.instructions, FirTalos.instruction, hAllocIdx, hAddr,
                bind, Except.bind, pure, Except.pure]
            have hU32Abi : FirTalos.abiKind .uint32 = .i32 := rfl
            unfold FirTalos.function at adapted
            rw [hTerm, hFnBody] at adapted
            simp only [stringHeaderStores, stringByteStores, instructions_append, hHead,
              instructions_zeroAllocation sm fn hAddr,
              instructions_store32_const sm fn hAddr,
              instructions_stringBytes sm fn hAddr 0 bytes,
              instructions_retagAddress sm fn hAddr hSaved hResVar result,
              bind, Except.bind, pure, Except.pure, Except.ok.injEq,
              hFnParams, hFnLocals, hFnResults, List.map_nil, List.map_cons,
              hAbi, hU32Abi, List.append_nil] at adapted
            simp only [u32] at adapted
            refine ⟨hBytesSmall, hAllocSmall, hRes, ?_⟩
            rw [← adapted]
            congr 1
            simp [writeHeader32Program, List.append_assoc, bytes, allocSize, stringUtf8Bytes]
  · simp [hResB, throw, MonadExcept.throw, bind, Except.bind] at hFn

/-! ## 4. Execution (`*_runs`) for immediate naturals, big naturals, and strings -/

/-- Immediate natural literals (`value ≤ maxImmediatePayload`) run with no allocation,
leaving memory and globals unchanged. -/
theorem immediateNatural_runs {host : Type} {env : Wasm.HostEnv host}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {name : Name} {fn : Fir.Wasm.Function}
    {tf : Wasm.Function} {st : Wasm.Store host} {idx value : Nat}
    {result : AbiKind} {tail : List Wasm.Value}
    (hSmall : value ≤ maxImmediatePayload)
    (hFn : naturalFunction name value result = .ok fn)
    (adapted : FirTalos.function sm fn = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf) :
    Wasm.TerminatesWith env n idx st tail
      (fun st' values => st' = st ∧ values = [.i32 (UInt32.ofNat (value * 2 + 1))] ++ tail) := by
  obtain ⟨rfl, _⟩ := adapted_immediateNatural hSmall hFn adapted
  refine FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found ?_
  simp only [Wasm.Function.toLocals, List.map_nil, Wasm.wp_const_cons, Wasm.wp_ret_cons]
  exact ⟨rfl, rfl⟩

/-- Execution outcome for a heap-allocating literal helper (`naturalFunction` for
`value > maxImmediatePayload` or `stringFunction`) over `FreeLists`. -/
def LiteralHeapOutcome {host : Type} (env : Wasm.HostEnv host) (n : Wasm.Module)
    (idx frontierIndex frontier bytes : Nat) (blocks : ReleasedBlockIndex)
    (writeMem : Wasm.Mem → UInt32 → Wasm.Mem) (st : Wasm.Store host) (tail : List Wasm.Value) : Prop :=
  (∀ b rest, blocks.takeExact bytes = some (b, rest) →
    ∃ place linkVal,
      (place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y) ∧
      FreeLists (st.mem.write32 place linkVal) frontier rest ∧
      Wasm.TerminatesWith env n idx st tail (fun st' values =>
        st' = { st with mem := writeMem (st.mem.write32 place linkVal) (UInt32.ofNat b.address.value) } ∧
        values = [.i32 (UInt32.ofNat b.address.value)] ++ tail)) ∧
  (blocks.takeExact bytes = none → frontier + bytes < UInt32.size →
    pagesFor (frontier + bytes) ≤ st.memoryCap n 0 →
    AtFrontier (bumped st frontierIndex (frontier + bytes)) frontierIndex (frontier + bytes) ∧
    FreeLists (bumped st frontierIndex (frontier + bytes)).mem (frontier + bytes) blocks ∧
    Wasm.TerminatesWith env n idx st tail (fun st' values =>
      st' = { bumped st frontierIndex (frontier + bytes) with
                mem := writeMem (bumped st frontierIndex (frontier + bytes)).mem (UInt32.ofNat frontier) } ∧
      values = [.i32 (UInt32.ofNat frontier)] ++ tail)) ∧
  (blocks.takeExact bytes = none →
    (UInt32.size ≤ frontier + bytes ∨
      st.mem.pages < pagesFor (frontier + bytes) ∧ st.memoryCap n 0 < pagesFor (frontier + bytes)) →
    ∃ fuel, ∀ more ≥ fuel, Wasm.run more n idx st tail env =
      .Trap (setFrontierStore st frontierIndex ResidentAllocator.oomFrontierMark) "unreachable")

/-- Generic driver connecting `ResidentAllocator.allocateFunction` (`alloc_reuse`, `alloc_bump`,
`alloc_oom`) to any post-allocation body that writes `[addr, addr + bytes)` and returns `addr`. -/
private theorem wp_alloc_then_body {host : Type} {env : Wasm.HostEnv host}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {allocFn tf : Wasm.Function}
    {st : Wasm.Store host} {idx allocIdx frontierIndex frontier bytes : Nat}
    {blocks : ReleasedBlockIndex} {bodyRest : Wasm.Program}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem} {tail : List Wasm.Value}
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImport : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (hTf : tf = { params := [], locals := [.i32, .i32, .i32], results := [.i32], body := [.const (UInt32.ofNat bytes), .call allocIdx, .localSet 0] ++ bodyRest })
    (mem32 : n.memIs64 = false)
    (hBytesGe : headerBytes ≤ bytes)
    (hBytesAligned : bytes % 8 = 0)
    (hBytesSmall : bytes < UInt32.size)
    (here : AtFrontier st frontierIndex frontier)
    (lists : FreeLists st.mem frontier blocks)
    (hBody : ∀ (st1 : Wasm.Store host) (addr : UInt32),
      addr.toNat + bytes < UInt32.size →
      addr.toNat + bytes ≤ st1.mem.pages * wasmPageBytes →
      0 < st1.mem.pages →
      Wasm.wp n bodyRest
        (fun c => c = .Return { st1 with mem := writeMem st1.mem addr } [.i32 addr])
        st1 { locals := [.i32 addr, .i32 0, .i32 0], values := [] } env) :
    LiteralHeapOutcome env n idx frontierIndex frontier bytes blocks writeMem st tail := by
  subst hTf
  have callSuccess (st1 : Wasm.Store host) (addr : UInt32)
      (hAlloc : Wasm.TerminatesWith env n allocIdx st [.i32 (UInt32.ofNat bytes)]
        (fun st' vals => st' = st1 ∧ vals = [.i32 addr]))
      (hFit : addr.toNat + bytes < UInt32.size)
      (hBnd : addr.toNat + bytes ≤ st1.mem.pages * wasmPageBytes)
      (hPages : 0 < st1.mem.pages) :
      Wasm.TerminatesWith env n idx st tail
        (fun st' values => st' = { st1 with mem := writeMem st1.mem addr } ∧ values = [.i32 addr] ++ tail) := by
    refine FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found ?_
    change Wasm.wp n ([.const (UInt32.ofNat bytes), .call allocIdx, .localSet 0] ++ bodyRest) _ st
      { locals := [.i32 0, .i32 0, .i32 0], values := [] } env
    simp only [List.cons_append, Wasm.wp_const_cons]
    refine Wasm.wp_call_tw hAlloc ?_
    rintro st' vals ⟨hSt, rfl⟩
    subst hSt
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.sub_zero, show ¬ (0 : Nat) < 0 by omega,
      show (0 : Nat) < 3 by omega, ite_false, ite_true, List.set_cons_zero]
    refine Wasm.wp.conseq ?_ (hBody st' addr hFit hBnd hPages)
    rintro _ rfl
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Reuse
    intro blk rest hTake
    obtain ⟨place, linkVal, hPlace, hLists', hAlloc⟩ :=
      alloc_reuse hAllocAdapted hAllocNotImport hAllocFound here lists hTake
    have hBlkMem : blk ∈ blocks := by
      obtain ⟨before, after, hEq, _, _, _⟩ := takeExact_split hTake
      simp [hEq]
    have hDead := lists.dead blk hBlkMem
    have hBlkSize : blk.bytes = bytes := by
      obtain ⟨_, _, _, _, _, hSz⟩ := takeExact_split hTake; exact hSz
    have hFits := lists.fits
    have hAddrNat : (UInt32.ofNat blk.address.value).toNat = blk.address.value :=
      UInt32.toNat_ofNat_of_lt' (by have := hDead.limit; omega)
    have hFit : (UInt32.ofNat blk.address.value).toNat + bytes < UInt32.size := by
      rw [hAddrNat]; have := hDead.limit; omega
    have hBnd : (UInt32.ofNat blk.address.value).toNat + bytes ≤
        (st.mem.write32 place linkVal).pages * wasmPageBytes := by
      rw [hAddrNat, write32_pages]; have := hDead.limit; have := here.inside; omega
    have hPages : 0 < (st.mem.write32 place linkVal).pages := by
      rw [write32_pages]; have := here.base; have := here.inside
      unfold heapBase wasmPageBytes at *; omega
    exact ⟨place, linkVal, hPlace, hLists',
      callSuccess _ _ hAlloc hFit hBnd hPages⟩
  · -- Bump
    intro hNone hFits hRoom
    obtain ⟨hHere', hLists', hAlloc⟩ :=
      alloc_bump hAllocAdapted hAllocNotImport hAllocFound mem32 here lists hNone
        hBytesGe hBytesAligned hFits hRoom
    have hAddrNat : (UInt32.ofNat frontier).toNat = frontier :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hFit : (UInt32.ofNat frontier).toNat + bytes < UInt32.size := by omega
    have hBnd : (UInt32.ofNat frontier).toNat + bytes ≤
        (bumped st frontierIndex (frontier + bytes)).mem.pages * wasmPageBytes := by
      rw [hAddrNat]; exact hHere'.inside
    have hPages : 0 < (bumped st frontierIndex (frontier + bytes)).mem.pages := by
      have := hHere'.base; have := hHere'.inside
      unfold heapBase wasmPageBytes at *; omega
    exact ⟨hHere', hLists', callSuccess _ _ hAlloc hFit hBnd hPages⟩
  · -- OOM
    intro hNone hFull
    obtain ⟨fuelAlloc, hTrap⟩ :=
      alloc_oom hAllocAdapted hAllocNotImport hAllocFound mem32 here lists hNone
        hBytesGe hBytesAligned hBytesSmall hFull
    refine traps_of_wp notImport found ?_
    change Wasm.wp n ([.const (UInt32.ofNat bytes), .call allocIdx, .localSet 0] ++ bodyRest) _ st
      { locals := [.i32 0, .i32 0, .i32 0], values := [] } env
    simp only [List.cons_append, Wasm.wp_const_cons]
    unfold Wasm.wp
    refine ⟨fuelAlloc + 1, fun fuel hGe => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel =>
        rw [Wasm.exec_call_cons, hTrap fuel (by omega)]

/-- Big natural literals (`value > maxImmediatePayload`) refine reuse, bump, and OOM
over `FreeLists`. -/
theorem bigNatural_runs {host : Type} {env : Wasm.HostEnv host}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {name : Name} {fn : Fir.Wasm.Function}
    {allocFn tf : Wasm.Function} {st : Wasm.Store host}
    {idx allocIdx frontierIndex frontier value : Nat}
    {result : AbiKind} {blocks : ReleasedBlockIndex} {tail : List Wasm.Value}
    (hLarge : maxImmediatePayload < value)
    (hFn : naturalFunction name value result = .ok fn)
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImport : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (adapted : FirTalos.function sm fn = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (mem32 : n.memIs64 = false)
    (here : AtFrontier st frontierIndex frontier)
    (lists : FreeLists st.mem frontier blocks) :
    LiteralHeapOutcome env n idx frontierIndex frontier
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length))
      blocks (fun m a => writeNaturalBytes m a value) st tail := by
  obtain ⟨_, hAllocSmall, _, hTf⟩ := adapted_bigNatural hLarge hFn hAllocIdx adapted
  set limbs := naturalLimbs value
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hAlignEq : allocSize = headerBytes + naturalLimbBytes * limbs.length := by
    have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    simp only [allocSize, align8, hB, hL]; omega
  have hMod8 : allocSize % 8 = 0 := (align8_ge_and_mod _).2
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  refine wp_alloc_then_body hAllocAdapted hAllocNotImport hAllocFound notImport found
    hTf mem32 (by omega) hMod8 hAllocSmall here lists ?_
  intro st1 addr hFit hBnd hPages
  have hGet0 : ({ locals := [.i32 addr, .i32 0, .i32 0], values := [] } : Wasm.Locals).get 0 =
      some (.i32 addr) := rfl
  refine wp_zeroAllocationProgram hGet0 (by omega) (by omega) ?_
  refine wp_writeHeader32Program hGet0 (by omega) (by simp only [zeroMemWords_pages]; omega) ?_
  refine wp_writeLimbsProgram hGet0 (by rw [show headerBytes = 32 from rfl, show naturalLimbBytes = 8 from rfl] at *; omega)
    (by rw [show headerBytes = 32 from rfl, show naturalLimbBytes = 8 from rfl] at *; simp only [writeHeader32_pages, zeroMemWords_pages]; omega) ?_
  exact wp_retagAddressProgram (by rw [writeNaturalBytes_pages]; exact hPages)

/-- String literals refine reuse, bump, and OOM over `FreeLists`. -/
theorem stringLiteral_runs {host : Type} {env : Wasm.HostEnv host}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {name : Name} {fn : Fir.Wasm.Function}
    {allocFn tf : Wasm.Function} {st : Wasm.Store host}
    {idx allocIdx frontierIndex frontier : Nat} {value : String}
    {result : AbiKind} {blocks : ReleasedBlockIndex} {tail : List Wasm.Value}
    (hFn : stringFunction name value result = .ok fn)
    (hAllocIdx : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction frontierIndex) = .ok allocFn)
    (hAllocNotImport : n.imports[allocIdx]? = none)
    (hAllocFound : n.funcs[allocIdx - n.imports.length]? = some allocFn)
    (adapted : FirTalos.function sm fn = .ok tf)
    (notImport : n.imports[idx]? = none)
    (found : n.funcs[idx - n.imports.length]? = some tf)
    (mem32 : n.memIs64 = false)
    (here : AtFrontier st frontierIndex frontier)
    (lists : FreeLists st.mem frontier blocks) :
    LiteralHeapOutcome env n idx frontierIndex frontier
      (align8 (headerBytes + (stringUtf8Bytes value).length))
      blocks (fun m a => writeStringBytesWasm m a value) st tail := by
  obtain ⟨_, hAllocSmall, _, hTf⟩ := adapted_stringFunction hFn hAllocIdx adapted
  set bytes := stringUtf8Bytes value
  set allocSize := align8 (headerBytes + bytes.length)
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + bytes.length)
  have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
  refine wp_alloc_then_body hAllocAdapted hAllocNotImport hAllocFound notImport found
    hTf mem32 (by omega) hMod8 hAllocSmall here lists ?_
  intro st1 addr hFit hBnd hPages
  have hGet0 : ({ locals := [.i32 addr, .i32 0, .i32 0], values := [] } : Wasm.Locals).get 0 =
      some (.i32 addr) := rfl
  refine wp_zeroAllocationProgram hGet0 (by omega) (by omega) ?_
  refine wp_writeHeader32Program hGet0 (by omega) (by simp only [zeroMemWords_pages]; omega) ?_
  refine wp_writeBytesProgram hGet0 (by omega)
    (by simp only [writeHeader32_pages, zeroMemWords_pages]; omega) ?_
  exact wp_retagAddressProgram (by rw [writeStringBytesWasm_pages]; exact hPages)

/-! ## 5. `StoreView` + `ZeroTail` preservation across reuse and bump -/

/-! ### Generic `ResidentMemoryRel` transport for `Header.write`, `writeNaturalLimbs`, `writeStringBytes` -/

private theorem writeByte_memRel {s : MemoryState} {mem : Wasm.Mem} {addr : Nat} {val : UInt8}
    {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hFit : addr < UInt32.size)
    (hWrite : s.memory.writeByte addr val = .ok res) :
    ResidentMemoryRel { s with memory := res } (mem.write8 (UInt32.ofNat addr) val) := by
  have hLt : addr < s.memory.size := by
    unfold LinearMemory.writeByte at hWrite
    split at hWrite
    · assumption
    · cases hWrite
  have hResEq : res = s.memory.set addr val hLt := by
    simp only [LinearMemory.writeByte, hLt, ↓reduceDIte, Except.ok.injEq] at hWrite
    exact hWrite.symm
  have hAddrNat : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' hFit
  refine ⟨by simpa [hResEq, Wasm.Mem.write8] using memRel.size_eq,
    by simpa [hResEq] using memRel.size_le, fun idx hIdx => ?_⟩
  have hIdx' : idx < s.memory.size := by simpa [hResEq] using hIdx
  simp only [Wasm.Mem.write8, hAddrNat]
  by_cases hEq : idx = addr
  · subst hEq; simp [hResEq]
  · simp only [hResEq, hEq, ite_false, memRel.byte_eq idx hIdx']
    exact (Array.getElem_set_ne hLt hIdx' (Ne.symm hEq)).symm

private theorem writeHeader_memRel {s : MemoryState} {mem : Wasm.Mem}
    {addr : Word32} {kind : ObjectKind} {allocSize : Nat} {aux0 aux1 : UInt32}
    {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hFit : addr.value + headerBytes ≤ UInt32.size)
    (hIn : addr.value + headerBytes ≤ s.memory.size)
    (hWrite : (Header.forAllocation kind allocSize false aux0 aux1 0 0).write s.memory addr = .ok res) :
    ResidentMemoryRel { s with memory := res }
      (writeHeader32 mem (UInt32.ofNat addr.value) kind.code aux0 aux1 (UInt32.ofNat allocSize)) := by
  have hFlags : (Header.forAllocation kind allocSize false aux0 aux1 0 0).flags = liveFlag := rfl
  have hB : headerBytes = 32 := rfl
  have h0 : UInt32.ofNat addr.value + UInt32.ofNat headerKindOffset = UInt32.ofNat addr.value := by
    apply UInt32.toNat_inj.mp
    rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; unfold headerKindOffset; omega),
        UInt32.toNat_ofNat_of_lt' (by omega)]
    rfl
  have hOff (k : Nat) (hk : k < headerBytes) :
      UInt32.ofNat addr.value + UInt32.ofNat k = UInt32.ofNat (addr.value + k) := by
    apply UInt32.toNat_inj.mp
    rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
        UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  have step32 {s0 : MemoryState} {m0 : Wasm.Mem} {a : Nat} {v : UInt32} {ws : List UInt32}
      (rel0 : ResidentMemoryRel s0 m0) (hA : a + 3 < s0.memory.size)
      (hw : s0.memory.writeUInt32s a (v :: ws) = .ok res) :
      ∃ m1, m1.size = s0.memory.size ∧
        m1.writeUInt32s (a + 4) ws = .ok res ∧
        ResidentMemoryRel { s0 with memory := m1 } (m0.write32 (UInt32.ofNat a) v) := by
    unfold LinearMemory.writeUInt32s at hw
    simp only [bind, Except.bind] at hw
    cases h1 : s0.memory.writeUInt32 a v with
    | error e => rw [h1] at hw; cases hw
    | ok m1 =>
        rw [h1] at hw
        have r1 := ResidentMemoryRel.writeUInt32 rel0 hA h1
        have hSz : m1.size = s0.memory.size := by
          have e1 := r1.size_eq; simp only [write32_pages] at e1
          exact e1.trans rel0.size_eq.symm
        exact ⟨m1, hSz, hw, r1⟩
  unfold Header.write Header.words at hWrite
  rw [hFlags] at hWrite
  change s.memory.writeUInt32s addr.value
    [kind.code, liveFlag, 1, UInt32.ofNat allocSize, aux0, aux1, 0, 0] = .ok res at hWrite
  obtain ⟨m0, (hs0 : m0.size = s.memory.size), hWrite, r0⟩ := step32 memRel (by omega) hWrite
  obtain ⟨m1, (hs1 : m1.size = m0.size), hWrite, r1⟩ := step32 r0 (by change addr.value + 4 + 3 < m0.size; omega) hWrite
  obtain ⟨m2, (hs2 : m2.size = m1.size), hWrite, r2⟩ := step32 r1 (by change addr.value + 4 + 4 + 3 < m1.size; omega) hWrite
  obtain ⟨m3, (hs3 : m3.size = m2.size), hWrite, r3⟩ := step32 r2 (by change addr.value + 4 + 4 + 4 + 3 < m2.size; omega) hWrite
  obtain ⟨m4, (hs4 : m4.size = m3.size), hWrite, r4⟩ := step32 r3 (by change addr.value + 4 + 4 + 4 + 4 + 3 < m3.size; omega) hWrite
  obtain ⟨m5, (hs5 : m5.size = m4.size), hWrite, r5⟩ := step32 r4 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 3 < m4.size; omega) hWrite
  obtain ⟨m6, (hs6 : m6.size = m5.size), hWrite, r6⟩ := step32 r5 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 4 + 3 < m5.size; omega) hWrite
  obtain ⟨m7, _, hWrite, r7⟩ := step32 r6 (by change addr.value + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 3 < m6.size; omega) hWrite
  simp only [LinearMemory.writeUInt32s, Except.ok.injEq] at hWrite
  subst hWrite
  unfold writeHeader32
  rw [h0, hOff headerFlagsOffset (by decide), hOff headerRefCountOffset (by decide),
      hOff headerAllocationBytesOffset (by decide), hOff headerAux0Offset (by decide),
      hOff headerAux1Offset (by decide), hOff headerAux2Offset (by decide),
      hOff headerAux3Offset (by decide)]
  simpa [headerFlagsOffset, headerRefCountOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset,
    Nat.add_assoc] using r7

private theorem writeNaturalLimbs_memRel {s : MemoryState} {mem : Wasm.Mem}
    {base startIdx : Nat} {limbs : List UInt64} {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hFit : base + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size)
    (hIn : base + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ s.memory.size)
    (hWrite : writeNaturalLimbs s.memory base startIdx limbs = .ok res) :
    ResidentMemoryRel { s with memory := res }
      (writeLimbsWasm mem (UInt32.ofNat base) startIdx limbs) := by
  induction limbs generalizing s mem startIdx with
  | nil =>
      simp only [writeNaturalLimbs, Except.ok.injEq] at hWrite
      subst res
      simpa [writeLimbsWasm] using memRel
  | cons limb rest ih =>
      simp only [List.length_cons] at hFit hIn
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      rw [hB, hL] at hFit hIn
      unfold writeNaturalLimbs at hWrite
      simp only [bind, Except.bind] at hWrite
      cases hw : s.memory.writeUInt64 (base + headerBytes + naturalLimbBytes * startIdx) limb with
      | error e => rw [hw] at hWrite; cases hWrite
      | ok m1 =>
          rw [hw] at hWrite
          have hInSlot : base + headerBytes + naturalLimbBytes * startIdx + 7 < s.memory.size := by
            rw [hB, hL]; omega
          have hSz1 : m1.size = s.memory.size :=
            LinearMemory.size_of_writeUInt64_eq_ok _ _ _ _ hInSlot hw
          have r1 := ResidentMemoryRel.writeUInt64 memRel hInSlot hw
          have hAddrEq : UInt32.ofNat base + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx) =
              UInt32.ofNat (base + headerBytes + naturalLimbBytes * startIdx) := by
            apply UInt32.toNat_inj.mp
            rw [hB, hL]
            rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
                UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
            omega
          rw [writeLimbsWasm, hAddrEq]
          exact ih (s := { s with memory := m1 }) r1 (by rw [hB, hL]; omega)
            (by dsimp only; rw [hSz1, hB, hL]; omega) hWrite

private theorem writeStringBytes_memRel {s : MemoryState} {mem : Wasm.Mem}
    {base startIdx : Nat} {bytes : List UInt8} {res : LinearMemory}
    (memRel : ResidentMemoryRel s mem)
    (hFit : base + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (hIn : base + headerBytes + startIdx + bytes.length ≤ s.memory.size)
    (hWrite : writeStringBytes s.memory base startIdx bytes = .ok res) :
    ResidentMemoryRel { s with memory := res }
      (writeBytesWasm mem (UInt32.ofNat base) startIdx bytes) := by
  induction bytes generalizing s mem startIdx with
  | nil =>
      simp only [writeStringBytes, Except.ok.injEq] at hWrite
      subst res
      simpa [writeBytesWasm] using memRel
  | cons byte rest ih =>
      simp only [List.length_cons] at hFit hIn
      unfold writeStringBytes at hWrite
      simp only [bind, Except.bind] at hWrite
      cases hw : s.memory.writeByte (base + headerBytes + startIdx) byte with
      | error e => rw [hw] at hWrite; cases hWrite
      | ok m1 =>
          rw [hw] at hWrite
          have hInSlot : base + headerBytes + startIdx < s.memory.size := by omega
          have hSz1 : m1.size = s.memory.size := by
            simp only [LinearMemory.writeByte, hInSlot, ↓reduceDIte, Except.ok.injEq] at hw
            subst hw; simp
          have r1 := writeByte_memRel memRel (by omega) hw
          have hAddrEq : UInt32.ofNat base + UInt32.ofNat (headerBytes + startIdx) =
              UInt32.ofNat (base + headerBytes + startIdx) := by
            apply UInt32.toNat_inj.mp
            rw [u32_add_ofNat_toNat (by rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
                UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
            omega
          rw [writeBytesWasm, hAddrEq]
          exact ih (s := { s with memory := m1 }) r1 (by omega) (by dsimp only; rw [hSz1]; omega) hWrite

/-! ### Generic `ObjectWriteSpec` unifying `storeView_alloc_reuse` and `storeView_alloc_bump` -/

/-- Specification of one fixed-size object allocator (`op`) and its matching Wasm
memory writer (`writeMem`), satisfied by both big naturals and strings. -/
structure ObjectWriteSpec (bytes : Nat)
    (op : MemoryState → Except ConcreteError (MemoryState × Word32))
    (writeMem : Wasm.Mem → UInt32 → Wasm.Mem) : Prop where
  least : headerBytes ≤ bytes
  aligned : bytes % 8 = 0
  small : bytes < UInt32.size
  pages : ∀ mem addr, (writeMem mem addr).pages = mem.pages
  outside : ∀ mem {addr : UInt32} {x : Nat},
    addr.toNat + bytes ≤ UInt32.size →
    (x < addr.toNat ∨ addr.toNat + bytes ≤ x) →
    (writeMem mem addr).bytes x = mem.bytes x
  in_eq : ∀ m1 m2 {a1 a2 : UInt32} {off : Nat},
    a1.toNat + bytes ≤ UInt32.size →
    a2.toNat + bytes ≤ UInt32.size →
    off < bytes →
    (writeMem m1 a1).bytes (a1.toNat + off) = (writeMem m2 a2).bytes (a2.toNat + off)
  /-- On any valid frontier state with `s.heapCursor + bytes ≤ UInt32.size`, `op s`
  succeeds, returns `Word32.ofNat s.heapCursor`, advances `heapCursor` by `bytes`,
  preserves `FrontierInvariant` and page-alignment, keeps `s.released`, and matches
  `writeMem` on the grown `Wasm.Mem`. -/
  alloc_ok : ∀ (s : MemoryState),
    s.FrontierInvariant →
    heapBase ≤ s.heapCursor →
    ∀ (_hFit : s.heapCursor + bytes ≤ UInt32.size),
    ∃ s',
      op s = .ok (s', ⟨s.heapCursor, by
        have : UInt32.size = 4294967296 := rfl
        have : wordModulus = 4294967296 := rfl
        have : headerBytes = 32 := rfl
        omega⟩) ∧
      s'.heapCursor = s.heapCursor + bytes ∧
      s'.released = s.released ∧
      s'.memory.size = (s.memory.growToFit (s.heapCursor + bytes)).size ∧
      s'.FrontierInvariant ∧
      (∀ x, x < s.heapCursor ∨ s.heapCursor + bytes ≤ x →
        s'.memory[x]? = (s.memory.growToFit (s.heapCursor + bytes))[x]?) ∧
      (∀ mem, ResidentMemoryRel { s with memory := s.memory.growToFit (s.heapCursor + bytes) } mem →
        ResidentMemoryRel s' (writeMem mem (UInt32.ofNat s.heapCursor)))
  /-- A successful concrete write advances the frontier by precisely the object
  size, even when the caller only knows that the operation returned successfully. -/
  cursor : ∀ (s : MemoryState), s.FrontierInvariant →
    ∀ {s' addr}, op s = .ok (s', addr) → s'.heapCursor = s.heapCursor + bytes

private theorem growToFit_size_eq_of_le (m : LinearMemory) {n : Nat} (h : n ≤ m.size) :
    m.growToFit n = m := by
  simp [LinearMemory.growToFit, h]

private theorem growToFit_bytes_ge (m : LinearMemory) (n : Nat) :
    n ≤ (m.growToFit n).size ∧ m.size ≤ (m.growToFit n).size := by
  unfold LinearMemory.growToFit
  split
  · next h => exact ⟨h, Nat.le_refl _⟩
  · next h =>
      simp only [Array.size_append, Array.size_replicate]
      have hP : wasmPageBytes = 65536 := rfl
      rw [hP]
      omega

private theorem growToFit_getElem?_old (m : LinearMemory) (n x : Nat) (hx : x < m.size) :
    (m.growToFit n)[x]? = m[x]? := by
  unfold LinearMemory.growToFit
  split
  · rfl
  · rw [Array.getElem?_append_left hx]

private theorem growToFit_getElem?_new (m : LinearMemory) (n x : Nat)
    (hGe : m.size ≤ x) (hLt : x < (m.growToFit n).size) :
    (m.growToFit n)[x]? = some 0 := by
  unfold LinearMemory.growToFit at hLt ⊢
  split at hLt
  · omega
  · next h =>
      rw [ite_eq_right h, Array.getElem?_append_right hGe]
      simp only [Array.size_append, Array.size_replicate] at hLt
      rw [Array.getElem?_replicate, ite_eq_left (by omega)]

private theorem growToFit_size_eq_max_pages (m : LinearMemory) (n : Nat)
    (hPos : 0 < n) (hMod : m.size % wasmPageBytes = 0) :
    (m.growToFit n).size = max (m.size / wasmPageBytes) (pagesFor n) * wasmPageBytes := by
  have hP : wasmPageBytes = 65536 := rfl
  unfold LinearMemory.growToFit pagesFor
  split
  · next hLe =>
      rw [hP] at hMod ⊢; omega
  · next hGt =>
      simp only [Array.size_append, Array.size_replicate]
      rw [hP] at hMod ⊢; omega

private theorem growToFit_mod_page (m : LinearMemory) (n : Nat) (hMod : m.size % wasmPageBytes = 0) :
    (m.growToFit n).size % wasmPageBytes = 0 := by
  have hP : wasmPageBytes = 65536 := rfl
  unfold LinearMemory.growToFit
  split
  · exact hMod
  · simp only [Array.size_append, Array.size_replicate]
    rw [hP] at hMod ⊢
    omega

private theorem growToFit_size_le_uint32 (m : LinearMemory) (n : Nat)
    (hPos : 0 < n) (hMod : m.size % wasmPageBytes = 0) (hLe : m.size ≤ UInt32.size) (hN : n ≤ UInt32.size) :
    (m.growToFit n).size ≤ UInt32.size := by
  rw [growToFit_size_eq_max_pages m n hPos hMod]
  have hP : wasmPageBytes = 65536 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  unfold pagesFor
  rw [hP] at hMod ⊢
  omega

private theorem growToFit_frontierInvariant {s : MemoryState} {n : Nat}
    (hF : s.FrontierInvariant) :
    ({ s with memory := s.memory.growToFit n } : MemoryState).FrontierInvariant := by
  have ⟨_, hGe⟩ := growToFit_bytes_ge s.memory n
  refine ⟨hF.cursorAligned, Nat.le_trans hF.cursorInBounds hGe, fun idx hCur hLt => ?_⟩
  by_cases hOld : idx < s.memory.size
  · rw [growToFit_getElem?_old s.memory n idx hOld]
    exact hF.unusedZero idx hCur hOld
  · exact growToFit_getElem?_new s.memory n idx (by omega) hLt

private theorem zeroMemWords_eq_of_unusedZero {s : MemoryState} {mem : Wasm.Mem} {bytes : Nat}
    (hRel : ResidentMemoryRel s mem)
    (hF : s.FrontierInvariant)
    (hPos : 0 < bytes)
    (hMod4 : bytes % 4 = 0)
    (hFit : s.heapCursor + bytes ≤ UInt32.size) :
    ResidentMemoryRel s (zeroMemWords mem (UInt32.ofNat s.heapCursor) (bytes / 4)) := by
  have hCurNat : (UInt32.ofNat s.heapCursor).toNat = s.heapCursor :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hDiv4 : 4 * (bytes / 4) = bytes := by omega
  refine ⟨by simpa only [zeroMemWords_pages] using hRel.size_eq, hRel.size_le, fun idx hIdx => ?_⟩
  by_cases hInBlk : s.heapCursor ≤ idx ∧ idx < s.heapCursor + bytes
  · rw [zeroMemWords_inside mem (by rw [hCurNat]; omega) (by rw [hCurNat]; omega) (by rw [hCurNat]; omega)]
    have hZ := hF.unusedZero idx hInBlk.1 hIdx
    rw [Array.getElem?_eq_getElem hIdx] at hZ
    exact (Option.some.inj hZ).symm
  · rw [zeroMemWords_outside mem (by rw [hCurNat]; omega) (by rw [hCurNat]; omega)]
    exact hRel.byte_eq idx hIdx

private theorem allocateObject_ok {s : MemoryState} {kind : ObjectKind} {payloadBytes : Nat}
    {aux0 aux1 : UInt32}
    (hF : s.FrontierInvariant)
    (hBase : heapBase ≤ s.heapCursor)
    (hFit : s.heapCursor + align8 (headerBytes + payloadBytes) ≤ UInt32.size) :
    let allocSize := align8 (headerBytes + payloadBytes)
    let mGrown := s.memory.growToFit (s.heapCursor + allocSize)
    let addr : Word32 := ⟨s.heapCursor, by
      have hU : UInt32.size = 4294967296 := rfl
      have hW : wordModulus = 4294967296 := rfl
      have hB : headerBytes = 32 := rfl
      have hGe := (align8_ge_and_mod (headerBytes + payloadBytes)).1
      omega⟩
    ∃ mHdr,
      (Header.forAllocation kind allocSize false aux0 aux1 0 0).write mGrown addr = .ok mHdr ∧
      s.allocateObject kind payloadBytes false aux0 aux1 =
        .ok ({ s with memory := mHdr, heapCursor := s.heapCursor + allocSize }, addr) ∧
      mHdr.size = mGrown.size ∧
      (∀ x, x < s.heapCursor ∨ s.heapCursor + headerBytes ≤ x → mHdr[x]? = mGrown[x]?) := by
  dsimp only
  set allocSize := align8 (headerBytes + payloadBytes)
  set mGrown := s.memory.growToFit (s.heapCursor + allocSize)
  have hU : UInt32.size = 4294967296 := rfl
  have hW : wordModulus = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + payloadBytes)
  set addr : Word32 := ⟨s.heapCursor, by omega⟩
  have hAl : align8 s.heapCursor = s.heapCursor := by
    have hCurAl := hF.cursorAligned
    have hAlign8 : target.heapAlignment = 8 := rfl
    rw [hAlign8] at hCurAl
    simp only [align8]; omega
  have hAlReq : align8 allocSize = allocSize := by
    simp only [align8]; omega
  have hWord : Word32.ofNat? s.heapCursor = some addr := by
    have hLt : s.heapCursor < wordModulus := by omega
    simp [Word32.ofNat?, hLt, addr]
  have hClass : addr.classify = .heap := by
    have hPos : 0 < s.heapCursor := by unfold heapBase at hBase; omega
    have hCurAl := hF.cursorAligned
    have hAlign8 : target.heapAlignment = 8 := rfl
    have hEven : s.heapCursor % 2 = 0 := by rw [hAlign8] at hCurAl; omega
    have hMod : s.heapCursor % target.heapAlignment = 0 := hF.cursorAligned
    simp [Word32.classify, addr, show s.heapCursor ≠ 0 by omega, hEven, hMod]
  have hGrownGe : s.heapCursor + allocSize ≤ mGrown.size := (growToFit_bytes_ge s.memory _).1
  have hAlloc : s.allocate allocSize =
      .ok ({ s with memory := mGrown, heapCursor := s.heapCursor + allocSize }, addr) := by
    unfold MemoryState.allocate
    have hNotLt : ¬ allocSize < headerBytes := by omega
    have hNotGt : ¬ wordModulus < s.heapCursor + allocSize := by omega
    simp only [hNotLt, ↓reduceIte, hAlReq, hAl, hNotGt, hWord, hClass, pure, Except.pure]
    rfl
  -- Header write succeeds on mGrown (size ≥ s.heapCursor + allocSize ≥ s.heapCursor + 32)
  obtain ⟨m0, hw0, hs0, hf0⟩ := LinearMemory.writeUInt32_spec mGrown s.heapCursor kind.code (by omega)
  obtain ⟨m1, hw1, hs1, hf1⟩ := LinearMemory.writeUInt32_spec m0 (s.heapCursor + 4)
    (Header.forAllocation kind allocSize false aux0 aux1 0 0).flags (by omega)
  obtain ⟨m2, hw2, hs2, hf2⟩ := LinearMemory.writeUInt32_spec m1 (s.heapCursor + 8) 1 (by omega)
  obtain ⟨m3, hw3, hs3, hf3⟩ := LinearMemory.writeUInt32_spec m2 (s.heapCursor + 12)
    (UInt32.ofNat allocSize) (by omega)
  obtain ⟨m4, hw4, hs4, hf4⟩ := LinearMemory.writeUInt32_spec m3 (s.heapCursor + 16) aux0 (by omega)
  obtain ⟨m5, hw5, hs5, hf5⟩ := LinearMemory.writeUInt32_spec m4 (s.heapCursor + 20) aux1 (by omega)
  obtain ⟨m6, hw6, hs6, hf6⟩ := LinearMemory.writeUInt32_spec m5 (s.heapCursor + 24) 0 (by omega)
  obtain ⟨m7, hw7, hs7, hf7⟩ := LinearMemory.writeUInt32_spec m6 (s.heapCursor + 28) 0 (by omega)
  have hHdrWrite : (Header.forAllocation kind allocSize false aux0 aux1 0 0).write mGrown addr = .ok m7 := by
    have stepW {ma mb mc : LinearMemory} {a : Nat} {v : UInt32} {ws : List UInt32}
        (h1 : ma.writeUInt32 a v = .ok mb) (h2 : mb.writeUInt32s (a + 4) ws = .ok mc) :
        ma.writeUInt32s a (v :: ws) = .ok mc := by
      simp [LinearMemory.writeUInt32s, bind, Except.bind, h1, h2]
    unfold Header.write Header.words
    change mGrown.writeUInt32s s.heapCursor
      [kind.code, (Header.forAllocation kind allocSize false aux0 aux1 0 0).flags,
       1, UInt32.ofNat allocSize, aux0, aux1, 0, 0] = .ok m7
    refine stepW hw0 (stepW hw1 (stepW (by simpa [Nat.add_assoc] using hw2)
      (stepW (by simpa [Nat.add_assoc] using hw3)
        (stepW (by simpa [Nat.add_assoc] using hw4)
          (stepW (by simpa [Nat.add_assoc] using hw5)
            (stepW (by simpa [Nat.add_assoc] using hw6)
              (stepW (by simpa [Nat.add_assoc] using hw7) rfl)))))))
  have hSize7 : m7.size = mGrown.size := by omega
  have hFrame : ∀ x, x < s.heapCursor ∨ s.heapCursor + headerBytes ≤ x → m7[x]? = mGrown[x]? := by
    intro x hx
    have rb : ∀ (a b : LinearMemory), a.size = b.size → a.readByte x = b.readByte x → a[x]? = b[x]? := by
      intro a b hSz hRb
      by_cases hLt : x < a.size
      · have hLtB : x < b.size := by omega
        rw [Array.getElem?_eq_getElem hLt, Array.getElem?_eq_getElem hLtB]
        simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt,
          Array.getElem?_eq_getElem hLtB, Except.ok.injEq] at hRb
        exact congrArg some hRb
      · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    apply rb m7 mGrown hSize7
    rw [hf7.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf6.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf5.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf4.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf3.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf2.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf1.2.2.2.2 x (by omega) (by omega) (by omega) (by omega),
        hf0.2.2.2.2 x (by omega) (by omega) (by omega) (by omega)]
  refine ⟨m7, hHdrWrite, ?_, hSize7, hFrame⟩
  unfold MemoryState.allocateObject
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hAlloc]
  change (do
    let memory ← (Header.forAllocation kind allocSize false aux0 aux1 0 0).write mGrown addr
    return ({ s with memory := memory, heapCursor := s.heapCursor + allocSize }, addr)) = _
  rw [hHdrWrite]
  rfl

private theorem allocateNatural_cursor {s s' : MemoryState} {addr : Word32} {value : Nat}
    (hLarge : maxImmediatePayload < value) (hF : s.FrontierInvariant)
    (ok : allocateNatural s value = .ok (s', addr)) :
    s'.heapCursor = s.heapCursor + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) := by
  unfold allocateNatural at ok
  have maxEq : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
  have large' : Fir.LeanIR.Impure.maxTaggedPayload < value := by rw [← maxEq]; exact hLarge
  have notSmall : ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := Nat.not_le_of_gt large'
  simp only [ite_eq_right notSmall, bind, Except.bind] at ok
  cases hCount : checkedPayloadCount s (naturalLimbBytes * (naturalLimbs value).length)
      "natural limb count" (naturalLimbs value).length with
  | error e =>
      have hCount' : checkedPayloadCount s (8 * (naturalLimbs value).length)
          "natural limb count" (naturalLimbs value).length = .error e := by simpa [naturalLimbBytes] using hCount
      simp [hCount'] at ok
  | ok count =>
      have hCount' : checkedPayloadCount s (8 * (naturalLimbs value).length)
          "natural limb count" (naturalLimbs value).length = .ok count := by simpa [naturalLimbBytes] using hCount
      simp [hCount', liftMemory] at ok
      cases hObj : s.allocateObject .natural (naturalLimbBytes * (naturalLimbs value).length)
          false bigNaturalMarker count with
      | error e =>
          have hObj' : s.allocateObject .natural (8 * (naturalLimbs value).length)
              false bigNaturalMarker count = .error e := by simpa [naturalLimbBytes] using hObj
          simp [hObj'] at ok
      | ok pair =>
          rcases pair with ⟨middle, word⟩
          cases hWrite : writeNaturalLimbs middle.memory word.value 0 (naturalLimbs value) with
          | error e =>
              have hObj' : s.allocateObject .natural (8 * (naturalLimbs value).length)
                  false bigNaturalMarker count = .ok (middle, word) := by simpa [naturalLimbBytes] using hObj
              simp [hObj', hWrite] at ok
          | ok mem =>
              have hObj' : s.allocateObject .natural (8 * (naturalLimbs value).length)
                  false bigNaturalMarker count = .ok (middle, word) := by simpa [naturalLimbBytes] using hObj
              simp [hObj', hWrite] at ok
              have hCursor : s'.heapCursor = middle.heapCursor := by
                have pairEq := Except.ok.inj ok
                have cursorEq := congrArg (fun pair : MemoryState × Word32 => pair.1.heapCursor) pairEq
                simpa using cursorEq.symm
              have hdr := MemoryState.allocateObject_header s middle .natural
                (naturalLimbBytes * (naturalLimbs value).length) false bigNaturalMarker count 0 0 word hObj
              obtain ⟨rawState, rawOk, _, cursorEq, _⟩ := hdr
              have alloc := MemoryState.allocate_spec s rawState
                (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) word
                (by simpa using rawOk)
              calc
                s'.heapCursor = middle.heapCursor := hCursor
                _ = rawState.heapCursor := cursorEq
                _ = s.heapCursor + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) := by
                  rw [alloc.cursor]
                  have hCurAligned : align8 s.heapCursor = s.heapCursor := by
                    have hA : s.heapCursor % target.heapAlignment = 0 := hF.cursorAligned
                    change s.heapCursor % 8 = 0 at hA
                    unfold align8
                    omega
                  have hBytesAligned :
                      align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) % 8 = 0 := by
                    simp [align8]
                  rw [hCurAligned, align8_eq_of_mod_eq_zero _ hBytesAligned]

private theorem allocateString_cursor {s s' : MemoryState} {addr : Word32} {value : String}
    (hF : s.FrontierInvariant)
    (ok : allocateString s value = .ok (s', addr)) :
    s'.heapCursor = s.heapCursor + align8 (headerBytes + (stringUtf8Bytes value).length) := by
  rw [allocateString_eq (allocateString_small ok)] at ok
  simp only [bind, Except.bind] at ok
  cases hCount : checkedPayloadCount s (stringUtf8Bytes value).length
      "string UTF-8 byte count" (stringUtf8Bytes value).length with
  | error e => simp [hCount] at ok
  | ok count =>
      simp [hCount, liftMemory] at ok
      cases hObj : s.allocateObject .string (stringUtf8Bytes value).length false stringUtf8Marker count with
      | error e => simp [hObj] at ok
      | ok pair =>
          rcases pair with ⟨middle, word⟩
          cases hWrite : writeStringBytes middle.memory word.value 0 (stringUtf8Bytes value) with
          | error e => simp [hObj, hWrite] at ok
          | ok mem =>
              simp [hObj, hWrite] at ok
              have hCursor : s'.heapCursor = middle.heapCursor := by
                have pairEq := Except.ok.inj ok
                have cursorEq := congrArg (fun pair : MemoryState × Word32 => pair.1.heapCursor) pairEq
                simpa using cursorEq.symm
              have hdr := MemoryState.allocateObject_header s middle .string
                (stringUtf8Bytes value).length false stringUtf8Marker count 0 0 word hObj
              obtain ⟨rawState, rawOk, _, cursorEq, _⟩ := hdr
              have alloc := MemoryState.allocate_spec s rawState
                (align8 (headerBytes + (stringUtf8Bytes value).length)) word
                (by simpa using rawOk)
              calc
                s'.heapCursor = middle.heapCursor := hCursor
                _ = rawState.heapCursor := cursorEq
                _ = s.heapCursor + align8 (headerBytes + (stringUtf8Bytes value).length) := by
                  rw [alloc.cursor]
                  have hCurAligned : align8 s.heapCursor = s.heapCursor := by
                    have hA : s.heapCursor % target.heapAlignment = 0 := hF.cursorAligned
                    change s.heapCursor % 8 = 0 at hA
                    unfold align8
                    omega
                  have hBytesAligned :
                      align8 (headerBytes + (stringUtf8Bytes value).length) % 8 = 0 := by
                    simp [align8]
                  rw [hCurAligned, align8_eq_of_mod_eq_zero _ hBytesAligned]

/-- `ObjectWriteSpec` instance for big natural literals (`value > maxImmediatePayload`). -/
theorem bigNatural_objectWriteSpec {value : Nat}
    (hLarge : maxImmediatePayload < value)
    (hLimbsSmall : (naturalLimbs value).length < UInt32.size)
    (hAllocSmall : align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) < UInt32.size) :
    ObjectWriteSpec
      (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length))
      (allocateNatural · value)
      (fun m a => writeNaturalBytes m a value) := by
  set limbs := naturalLimbs value
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hAlignEq : allocSize = headerBytes + naturalLimbBytes * limbs.length := by
    have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    simp only [allocSize, align8, hB, hL]; omega
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + naturalLimbBytes * limbs.length)
  have hNotSmall : ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl
    omega
  refine {
    least := by omega
    aligned := hMod8
    small := hAllocSmall
    pages := fun mem addr => writeNaturalBytes_pages mem addr value
    outside := fun mem {_ _} hFit out => writeNaturalBytes_outside mem hFit out
    in_eq := fun m1 m2 {_ _ _} h1 h2 hLt => writeNaturalBytes_in_eq m1 m2 h1 h2 hLt
    cursor := fun s hF {_ _} hOk => allocateNatural_cursor hLarge hF hOk
    alloc_ok := fun s hF hBase hFit => by
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      have hAlign8 : target.heapAlignment = 8 := rfl
      obtain ⟨mHdr, hHdrWrite, hObjAlloc, hHdrSize, hHdrFrame⟩ :=
        allocateObject_ok (kind := .natural) (payloadBytes := naturalLimbBytes * limbs.length)
          (aux0 := bigNaturalMarker) (aux1 := UInt32.ofNat limbs.length) hF hBase hFit
      have hGrownGe : s.heapCursor + allocSize ≤ (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        (growToFit_bytes_ge s.memory (s.heapCursor + allocSize)).1
      have hHdrSz' : mHdr.size = (s.memory.growToFit (s.heapCursor + allocSize)).size := hHdrSize
      have hLimbFitHdr : s.heapCursor + headerBytes + naturalLimbBytes * (0 + limbs.length) ≤ mHdr.size := by
        rw [hHdrSz', Nat.zero_add, hB, hL]
        have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
        rw [hB, hL] at h1
        omega
      obtain ⟨mFinal, hLimbWrite, hLimbPost⟩ :=
        writeNaturalLimbs_spec mHdr s.heapCursor 0 limbs hLimbFitHdr
      have hCnt : checkedPayloadCount s (naturalLimbBytes * limbs.length) "natural limb count" limbs.length =
          .ok (UInt32.ofNat limbs.length) := by
        simp [checkedPayloadCount, uint32Field, hLimbsSmall]
      have hAllocNat : allocateNatural s value =
          .ok ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
               ⟨s.heapCursor, by
                 have : UInt32.size = 4294967296 := rfl
                 have : wordModulus = 4294967296 := rfl
                 omega⟩) := by
        unfold allocateNatural
        rw [ite_eq_right hNotSmall]
        simp only [bind, Except.bind, pure, Except.pure, liftMemory]
        rw [hCnt]
        dsimp only
        rw [hObjAlloc]
        dsimp only
        rw [hLimbWrite]
      have hFinalSize : mFinal.size = (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        hLimbPost.size.trans hHdrSz'
      have hFrame : ∀ x, x < s.heapCursor ∨ s.heapCursor + allocSize ≤ x →
          mFinal[x]? = (s.memory.growToFit (s.heapCursor + allocSize))[x]? := by
        intro x hx
        have hLimbByte := hLimbPost.byteFrame x (by
          have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
          rw [Nat.zero_add, hB, hL]
          rw [hB, hL] at h1
          omega)
        have hHdrEq := hHdrFrame x (by omega)
        by_cases hLt : x < mFinal.size
        · have hLtH : x < mHdr.size := by rw [← hLimbPost.size]; exact hLt
          rw [Array.getElem?_eq_getElem hLt, ← hHdrEq, Array.getElem?_eq_getElem hLtH]
          simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt,
            Array.getElem?_eq_getElem hLtH, Except.ok.injEq] at hLimbByte
          exact congrArg some hLimbByte
        · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
      have hF' : ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize } : MemoryState).FrontierInvariant := by
        refine ⟨?_, ?_, fun idx hCur hLt => ?_⟩
        · have hCurAl := hF.cursorAligned; change (s.heapCursor + allocSize) % target.heapAlignment = 0
          rw [hAlign8] at hCurAl ⊢; omega
        · change s.heapCursor + allocSize ≤ mFinal.size; rw [hFinalSize]; exact hGrownGe
        · change s.heapCursor + allocSize ≤ idx at hCur
          change idx < mFinal.size at hLt
          rw [hFrame idx (Or.inr hCur)]
          exact (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF).unusedZero idx
            (by change s.heapCursor ≤ idx; omega) (by rw [← hFinalSize]; exact hLt)
      refine ⟨{ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
        hAllocNat, rfl, rfl, hFinalSize, hF', hFrame, fun mem hMemRel => ?_⟩
      have hZeroRel := zeroMemWords_eq_of_unusedZero hMemRel
        (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF) (by omega) (by omega) hFit
      have hHdrRel := writeHeader_memRel hZeroRel (by dsimp only; omega)
        (by dsimp only; omega) hHdrWrite
      have hLimbRel := writeNaturalLimbs_memRel hHdrRel
        (by
          have h1 : headerBytes + naturalLimbBytes * limbs.length ≤ allocSize := hGe
          rw [Nat.zero_add, hB, hL]
          rw [hB, hL] at h1
          omega)
        (by dsimp only; exact hLimbFitHdr)
        hLimbWrite
      exact ⟨hLimbRel.size_eq, hLimbRel.size_le, hLimbRel.byte_eq⟩
  }

/-- `ObjectWriteSpec` instance for string literals (`value : String`). -/
theorem stringLiteral_objectWriteSpec {value : String}
    (hShort : (stringUtf8Bytes value).length ≤ maxImmediatePayload)
    (hAllocSmall : align8 (headerBytes + (stringUtf8Bytes value).length) < UInt32.size) :
    ObjectWriteSpec
      (align8 (headerBytes + (stringUtf8Bytes value).length))
      (allocateString · value)
      (fun m a => writeStringBytesWasm m a value) := by
  have hBytesSmall : (stringUtf8Bytes value).length < UInt32.size :=
    Nat.lt_of_le_of_lt hShort (by decide)
  set bytes := stringUtf8Bytes value
  set allocSize := align8 (headerBytes + bytes.length)
  have ⟨hGe, hMod8⟩ := align8_ge_and_mod (headerBytes + bytes.length)
  refine {
    least := by omega
    aligned := hMod8
    small := hAllocSmall
    pages := fun mem addr => writeStringBytesWasm_pages mem addr value
    outside := fun mem {_ _} hFit out => writeStringBytesWasm_outside mem hFit out
    in_eq := fun m1 m2 {_ _ _} h1 h2 hLt => writeStringBytesWasm_in_eq m1 m2 h1 h2 hLt
    cursor := fun s hF {_ _} hOk => allocateString_cursor hF hOk
    alloc_ok := fun s hF hBase hFit => by
      have hB : headerBytes = 32 := rfl
      have hAlign8 : target.heapAlignment = 8 := rfl
      obtain ⟨mHdr, hHdrWrite, hObjAlloc, hHdrSize, hHdrFrame⟩ :=
        allocateObject_ok (kind := .string) (payloadBytes := bytes.length)
          (aux0 := stringUtf8Marker) (aux1 := UInt32.ofNat bytes.length) hF hBase hFit
      have hGrownGe : s.heapCursor + allocSize ≤ (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        (growToFit_bytes_ge s.memory (s.heapCursor + allocSize)).1
      have hHdrSz' : mHdr.size = (s.memory.growToFit (s.heapCursor + allocSize)).size := hHdrSize
      obtain ⟨mFinal, hStrWrite, hStrPost⟩ :=
        writeStringBytes_spec mHdr s.heapCursor 0 bytes (by rw [hHdrSz']; omega)
      have hCnt : checkedPayloadCount s bytes.length "string UTF-8 byte count" bytes.length =
          .ok (UInt32.ofNat bytes.length) := by
        simp [checkedPayloadCount, uint32Field, hBytesSmall]
      have hAllocStr : allocateString s value =
          .ok ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
               ⟨s.heapCursor, by
                 have : UInt32.size = 4294967296 := rfl
                 have : wordModulus = 4294967296 := rfl
                 omega⟩) := by
        rw [allocateString_eq hShort]
        simp only [bind, Except.bind, pure, Except.pure, liftMemory]
        rw [hCnt]
        dsimp only
        rw [hObjAlloc]
        dsimp only
        rw [hStrWrite]
      have hFinalSize : mFinal.size = (s.memory.growToFit (s.heapCursor + allocSize)).size :=
        hStrPost.size.trans hHdrSz'
      have hFrame : ∀ x, x < s.heapCursor ∨ s.heapCursor + allocSize ≤ x →
          mFinal[x]? = (s.memory.growToFit (s.heapCursor + allocSize))[x]? := by
        intro x hx
        have hStrByte := hStrPost.byteFrame x (by omega)
        have hHdrEq := hHdrFrame x (by omega)
        by_cases hLt : x < mFinal.size
        · have hLtH : x < mHdr.size := by rw [← hStrPost.size]; exact hLt
          rw [Array.getElem?_eq_getElem hLt, ← hHdrEq, Array.getElem?_eq_getElem hLtH]
          simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt,
            Array.getElem?_eq_getElem hLtH, Except.ok.injEq] at hStrByte
          exact congrArg some hStrByte
        · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
      have hF' : ({ s with memory := mFinal, heapCursor := s.heapCursor + allocSize } : MemoryState).FrontierInvariant := by
        refine ⟨?_, ?_, fun idx hCur hLt => ?_⟩
        · have hCurAl := hF.cursorAligned; change (s.heapCursor + allocSize) % target.heapAlignment = 0
          rw [hAlign8] at hCurAl ⊢; omega
        · change s.heapCursor + allocSize ≤ mFinal.size; rw [hFinalSize]; exact hGrownGe
        · change s.heapCursor + allocSize ≤ idx at hCur
          change idx < mFinal.size at hLt
          rw [hFrame idx (Or.inr hCur)]
          exact (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF).unusedZero idx
            (by change s.heapCursor ≤ idx; omega) (by rw [← hFinalSize]; exact hLt)
      refine ⟨{ s with memory := mFinal, heapCursor := s.heapCursor + allocSize },
        hAllocStr, rfl, rfl, hFinalSize, hF', hFrame, fun mem hMemRel => ?_⟩
      have hZeroRel := zeroMemWords_eq_of_unusedZero hMemRel
        (growToFit_frontierInvariant (n := s.heapCursor + allocSize) hF) (by omega) (by omega) hFit
      have hHdrRel := writeHeader_memRel hZeroRel (by dsimp only; omega)
        (by dsimp only; omega) hHdrWrite
      have hStrRel := writeStringBytes_memRel hHdrRel (by omega)
        (by dsimp only; rw [hHdrSz']; omega) hStrWrite
      exact ⟨hStrRel.size_eq, hStrRel.size_le, hStrRel.byte_eq⟩
  }

/-! ### Generic `StoreView + ZeroTail` preservation across reuse and bump -/

private theorem initial_frontierInvariant : MemoryState.initial.FrontierInvariant := by
  refine ⟨by decide, by simp [MemoryState.initial, LinearMemory.withPages, heapBase, wasmPageBytes], fun idx _ hLt => ?_⟩
  have hSz : idx < 1 * wasmPageBytes := by simpa [MemoryState.initial, LinearMemory.withPages] using hLt
  change (Array.replicate (1 * wasmPageBytes) (0 : UInt8))[idx]? = some 0
  rw [Array.getElem?_replicate, ite_eq_left hSz]

private theorem initial_residentMemoryRel {bytes : Nat} (hFit : heapBase + bytes ≤ UInt32.size) :
    ResidentMemoryRel { MemoryState.initial with memory := MemoryState.initial.memory.growToFit (heapBase + bytes) }
      { pages := (MemoryState.initial.memory.growToFit (heapBase + bytes)).size / wasmPageBytes,
        bytes := fun x => (MemoryState.initial.memory.growToFit (heapBase + bytes)).getD x 0 } := by
  have hInitMod : MemoryState.initial.memory.size % wasmPageBytes = 0 := by
    simp [MemoryState.initial, LinearMemory.withPages]
  have hInitLe : MemoryState.initial.memory.size ≤ UInt32.size := by
    simp [MemoryState.initial, LinearMemory.withPages, wasmPageBytes]; decide
  have hMod := growToFit_mod_page MemoryState.initial.memory (heapBase + bytes) hInitMod
  have hLe := growToFit_size_le_uint32 MemoryState.initial.memory (heapBase + bytes)
    (by unfold heapBase; omega) hInitMod hInitLe hFit
  refine ⟨by dsimp only; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod)).symm, hLe, fun idx hIdx => ?_⟩
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hIdx]

/-- Reuse step for ANY `ObjectWriteSpec`: unlinking `blk` and running `writeMem`
preserves `StoreView start g`, `FrontierInvariant`, page alignment, `ZeroTail`,
and bytes in `[heapBase, start)`. -/
theorem storeView_alloc_reuse {start g bytes : Nat} {a : Store Host} {b : Store Unit}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {place linkVal : UInt32}
    (spec : ObjectWriteSpec bytes op writeMem)
    (sv : StoreView start g a b)
    (hStartLe : heapBase ≤ start)
    (hAboveBlk : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = some (blk, rest))
    (hPlace : place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y)
    (hLists1 : FreeLists (b.mem.write32 place linkVal) a.host.runtime.heap.heapCursor rest) :
    ∃ s',
      allocateIn op a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, blk.address) ∧
      StoreView start g (setHeap (clearFailure a) s' rest)
        { b with mem := writeMem (b.mem.write32 place linkVal) (UInt32.ofNat blk.address.value) } ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = a.host.runtime.heap.heapCursor ∧
      (∀ r ∈ rest, start ≤ r.address.value) ∧
      (∀ x, (writeMem (b.mem.write32 place linkVal) (UInt32.ofNat blk.address.value)).pages * wasmPageBytes ≤ x →
        (writeMem (b.mem.write32 place linkVal) (UInt32.ofNat blk.address.value)).bytes x = 0) ∧
      (∀ x, heapBase ≤ x → x < start →
        (writeMem (b.mem.write32 place linkVal) (UInt32.ofNat blk.address.value)).bytes x = b.mem.bytes x) := by
  set s := a.host.runtime.heap
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  obtain ⟨before, after, hRelEq, _, _, hBlkBytes⟩ := takeExact_split hTake
  have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
  have hRestSub : ∀ r ∈ rest, r ∈ s.released := by
    intro r hr
    have hPerm : s.released.Perm (blk :: rest) :=
      takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    exact hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
  have hRestAbove : ∀ r ∈ rest, start ≤ r.address.value := fun r hr => hAboveBlk r (hRestSub r hr)
  have hDeadBlk := sv.lists.dead blk hBlkMem
  have hLimBlk : blk.address.value + blk.bytes ≤ s.heapCursor := hDeadBlk.limit
  have hFits : s.heapCursor < UInt32.size := sv.lists.fits
  have hCurLeS : s.heapCursor ≤ s.memory.size := hSF.cursorInBounds
  have hSMirLeT : s.memory.size ≤ t.memory.size := hMir.size
  have hCurLeT : s.heapCursor ≤ t.memory.size := by rw [← hMir.cursor]; exact hMir.frontier.cursorInBounds
  have hBlkAddrStart : start ≤ blk.address.value := hAboveBlk blk hBlkMem
  have hBlkFit : blk.address.value + bytes < UInt32.size := by omega
  have hBlkInS : blk.address.value + bytes ≤ s.memory.size := by omega
  have hBlkInT : blk.address.value + bytes ≤ t.memory.size := by omega
  have hBlkAddrNat : (UInt32.ofNat blk.address.value).toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  -- `op .initial` succeeds since `heapBase + bytes ≤ blk.address.value + bytes < UInt32.size`
  have hInitFit : MemoryState.initial.heapCursor + bytes ≤ UInt32.size := by
    change heapBase + bytes ≤ UInt32.size; omega
  obtain ⟨t0, hOpInit, hT0Cur, _, hT0Size, _, _, hT0MemRel⟩ :=
    spec.alloc_ok .initial initial_frontierInvariant (Nat.le_refl _) hInitFit
  have hCurDiff : t0.heapCursor - MemoryState.initial.heapCursor = bytes := by
    rw [hT0Cur]; omega
  set s' := s.moveTo t0 ⟨MemoryState.initial.heapCursor, by
    have : MemoryState.initial.heapCursor = 1024 := rfl
    have : wordModulus = 4294967296 := rfl
    omega⟩ blk
  have hAllocIn : allocateIn op s.released s = .ok (s', rest, blk.address) := by
    unfold allocateIn
    rw [hOpInit]
    dsimp only
    rw [hCurDiff, hTake]
  have hS'Size : s'.memory.size = s.memory.size := by
    simp [s', MemoryState.moveTo]
  have hS'Cur : s'.heapCursor = s.heapCursor := rfl
  have hExtSz : (t0.memory.extract MemoryState.initial.heapCursor
      (MemoryState.initial.heapCursor + blk.bytes)).size = blk.bytes := by
    rw [Array.size_extract, hT0Size]
    have hGe := (growToFit_bytes_ge MemoryState.initial.memory (MemoryState.initial.heapCursor + bytes)).1
    change min (heapBase + blk.bytes) _ - heapBase = blk.bytes
    have : MemoryState.initial.heapCursor = heapBase := rfl
    omega
  have hS'F : s'.FrontierInvariant := by
    refine ⟨hSF.cursorAligned, by rw [hS'Size]; exact hSF.cursorInBounds, fun idx hCur hLt => ?_⟩
    have hLtS : idx < s.memory.size := by rw [← hS'Size]; exact hLt
    have hOut : idx < blk.address.value ∨ blk.address.value + blk.bytes ≤ idx := by
      change s.heapCursor ≤ idx at hCur; omega
    have hEq : s'.memory[idx]? = s.memory[idx]? := by
      simp only [s', MemoryState.moveTo]
      exact LinearMemory.paste_other _ _ (by rw [hExtSz]; exact hOut)
    rw [hEq]
    exact hSF.unusedZero idx hCur hLtS
  -- Check `mem1` and `mem2`
  set mem1 := b.mem.write32 place linkVal
  set mem2 := writeMem mem1 (UInt32.ofNat blk.address.value)
  -- `blk` is disjoint from every `y ∈ rest` and from `place`
  have hBlkApartRest : ∀ y ∈ rest, Apart blk y := by
    have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
    have hPW : (blk :: rest).Pairwise Apart := (hPerm.pairwise_iff Apart.symm).mp sv.lists.apart
    exact (List.pairwise_cons.mp hPW).1
  have hPlaceRange : place.toNat + 4 ≤ start ∨
      ∃ y ∈ rest, y.address.value + headerAux3Offset ≤ place.toNat ∧ place.toNat + 4 ≤ y.address.value + leastReusable := by
    rcases hPlace with rfl | ⟨y, hy, rfl⟩
    · left
      have hSlotLt : slot bytes < 256 := slot_lt bytes
      have hEnt : (entryAt (slot bytes)).toNat = 4 * slot bytes := entry_toNat hSlotLt
      have hHB : heapBase = 1024 := rfl
      omega
    · right
      have hDeadY := hLists1.dead y hy
      have hLeastY := hMir.least y (hRestSub y hy)
      have hAux3 : headerAux3Offset = 28 := rfl
      have hHeader : headerBytes = 32 := rfl
      have hLinkNat : (linkAt y).toNat = y.address.value + headerAux3Offset := by
        unfold linkAt
        have := hDeadY.limit
        have hB : headerBytes = 32 := rfl
        have hLR : leastReusable = 32 := rfl
        exact UInt32.toNat_ofNat_of_lt' (by omega)
      exact ⟨y, hy, by omega, by unfold leastReusable; omega⟩
  -- FreeLists preserved after `writeMem` at `blk` (disjoint from `[0, heapBase)` and all `y ∈ rest`)
  have hLists2 : FreeLists mem2 s.heapCursor rest := by
    have hPages2 : mem2.pages = mem1.pages := spec.pages ..
    have hOutWord : ∀ w : UInt32,
        w.toNat + 4 ≤ UInt32.size →
        (w.toNat + 4 ≤ blk.address.value ∨ blk.address.value + bytes ≤ w.toNat) →
        mem2.read32 w = mem1.read32 w := by
      intro w hWF hDisj
      have hEqW : w = UInt32.ofNat w.toNat := (UInt32.ofNat_toNat).symm
      rw [hEqW]
      refine read32_congr (by omega) fun k hkLo hkHi => ?_
      exact spec.outside mem1 (by rw [hBlkAddrNat]; omega) (by rw [hBlkAddrNat]; omega)
    refine ⟨hLists1.fits, fun r hr => ?_, hLists1.least, hLists1.apart, fun i hi => ?_⟩
    · have hDeadR := hLists1.dead r hr
      have hAp := hBlkApartRest r hr
      have hLeastR := hMir.least r (hRestSub r hr)
      refine hDeadR.congr (Nat.le_refl _) fun j hj => ?_
      have hB : headerBytes = 32 := rfl
      have hLR : leastReusable = 32 := rfl
      have hLimR : r.address.value + r.bytes ≤ s.heapCursor := hDeadR.limit
      apply hOutWord
      · rw [UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      · rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        unfold Apart at hAp
        rcases hAp with hL | hR
        · omega
        · omega
    · have hHB : heapBase = 1024 := rfl
      have hEntNat : (entryAt i).toNat = 4 * i := entry_toNat hi
      have hEntEq : mem2.read32 (entryAt i) = mem1.read32 (entryAt i) :=
        hOutWord (entryAt i) (by omega) (Or.inl (by omega))
      rw [hEntEq]
      refine (hLists1.chain i hi).congr fun r hr => ?_
      have hrMem : r ∈ rest := (List.mem_filter.mp hr).1
      have hDeadR := hLists1.dead r hrMem
      have hLeastR := hMir.least r (hRestSub r hrMem)
      have hAp := hBlkApartRest r hrMem
      have hB : headerBytes = 32 := rfl
      have hLR : leastReusable = 32 := rfl
      have hLimR : r.address.value + r.bytes ≤ s.heapCursor := hDeadR.limit
      have hAux3 : headerAux3Offset = 28 := rfl
      have hHeader : headerBytes = 32 := rfl
      have hLinkNat : (linkAt r).toNat = r.address.value + headerAux3Offset := by
        unfold linkAt; exact UInt32.toNat_ofNat_of_lt' (by omega)
      apply hOutWord (linkAt r) (by omega)
      unfold Apart at hAp
      rcases hAp with hL | hR
      · omega
      · omega
  -- Construct `t'` from `mem2` mirroring `s'`
  let tm2 : LinearMemory := Array.ofFn (n := t.memory.size) fun i => mem2.bytes i.val
  have hTm2Size : tm2.size = t.memory.size := by simp [tm2]
  have hRel2 : ResidentMemoryRel { t with memory := tm2 } mem2 := by
    refine ⟨by rw [hTm2Size, spec.pages, write32_pages]; exact hRel.size_eq,
      by rw [hTm2Size]; exact hRel.size_le, fun idx hIdx => ?_⟩
    have hIdxT : idx < t.memory.size := by rw [← hTm2Size]; exact hIdx
    simp [tm2]
  -- Initial reference memory `mem0` for `t0` to compare bytes inside `[blk, blk + bytes)`
  let mem0 : Wasm.Mem :=
    { pages := (MemoryState.initial.memory.growToFit (heapBase + bytes)).size / wasmPageBytes
      bytes := fun x => (MemoryState.initial.memory.growToFit (heapBase + bytes)).getD x 0 }
  have hRelT0 : ResidentMemoryRel t0 (writeMem mem0 (UInt32.ofNat heapBase)) :=
    hT0MemRel mem0 (initial_residentMemoryRel hInitFit)
  have hMir2 : Mirrors start { s' with released := rest } { t with memory := tm2 } := by
    refine {
      bytes := fun x hOwn hLt => ?_
      size := by simpa [hTm2Size, hS'Size] using hMir.size
      cursor := hMir.cursor
      frontier := by
        refine ⟨hMir.frontier.cursorAligned, by rw [hTm2Size]; exact hMir.frontier.cursorInBounds,
          fun idx hCur hLt => ?_⟩
        have hLtT : idx < t.memory.size := by rw [← hTm2Size]; exact hLt
        rw [Array.getElem?_eq_getElem hLt]
        simp only [tm2, Array.getElem_ofFn]
        have hOutBlk : idx < blk.address.value ∨ blk.address.value + bytes ≤ idx := by
          have hCurS : s.heapCursor ≤ idx := by rw [← hMir.cursor]; exact hCur
          omega
        rw [spec.outside mem1 (by rw [hBlkAddrNat]; omega) (by rw [hBlkAddrNat]; omega)]
        have hOutPlace : idx < place.toNat ∨ place.toNat + 4 ≤ idx := by
          have hCurS : s.heapCursor ≤ idx := by rw [← hMir.cursor]; exact hCur
          rcases hPlaceRange with hLo | ⟨y, hy, hLo, hHi⟩
          · omega
          · have hDeadY := hLists1.dead y hy
            have hLimY : y.address.value + y.bytes ≤ s.heapCursor := hDeadY.limit
            have hLeastY := hMir.least y (hRestSub y hy); unfold leastReusable at hHi hLeastY; omega
        rw [bytes_write32_of_disjoint _ _ _ _ hOutPlace, hRel.byte_eq idx hLtT, ← Array.getElem?_eq_getElem hLtT]
        exact hMir.frontier.unusedZero idx hCur hLtT
      low := fun x hLow v hGot => by
        have hOutBlk : x < blk.address.value ∨ blk.address.value + blk.bytes ≤ x := Or.inl (by omega)
        have hEq : s'.memory[x]? = s.memory[x]? := by
          simp only [s', MemoryState.moveTo]
          exact LinearMemory.paste_other _ _ (by rw [hExtSz]; exact hOutBlk)
        exact hMir.low x hLow v (hEq.symm.trans hGot)
      aligned := hMir.aligned
      least := fun r hr => hMir.least r (hRestSub r hr)
    }
    -- Prove `tm2[x]? = s'.memory[x]?` for `Own start rest x` and `x < s'.memory.size`
    have hLtS : x < s.memory.size := by simpa [hS'Size] using hLt
    have hLtT : x < t.memory.size := Nat.lt_of_lt_of_le hLtS hMir.size
    rw [Array.getElem?_eq_getElem (by rw [hTm2Size]; exact hLtT)]
    simp only [tm2, Array.getElem_ofFn]
    by_cases hInBlk : blk.address.value ≤ x ∧ x < blk.address.value + bytes
    · -- Inside the reused block: compare via `spec.in_eq` and `hRelT0`!
      set off := x - blk.address.value
      have hXEq : x = blk.address.value + off := by omega
      have hOffLt : off < bytes := by omega
      have hHB : (UInt32.ofNat heapBase).toNat = heapBase := UInt32.toNat_ofNat_of_lt' (by decide)
      have hByteEq : mem2.bytes x = (writeMem mem0 (UInt32.ofNat heapBase)).bytes (heapBase + off) := by
        rw [hXEq, ← hBlkAddrNat, ← hHB]
        exact spec.in_eq mem1 mem0 (by rw [hBlkAddrNat]; omega) (by rw [hHB]; omega) hOffLt
      have hT0Lt : heapBase + off < t0.memory.size := by
        rw [hT0Size]
        have := (growToFit_bytes_ge MemoryState.initial.memory (MemoryState.initial.heapCursor + bytes)).1
        change heapBase + bytes ≤ _ at this; omega
      have hT0Byte : (writeMem mem0 (UInt32.ofNat heapBase)).bytes (heapBase + off) = t0.memory[heapBase + off] :=
        hRelT0.byte_eq (heapBase + off) hT0Lt
      have hS'Byte : s'.memory[x]? = some t0.memory[heapBase + off] := by
        simp only [s', MemoryState.moveTo]
        rw [hXEq, LinearMemory.paste_byte _ _ (by rw [hExtSz]; omega) (by omega)]
        rw [Array.getElem?_eq_getElem (by rw [hExtSz]; omega), Array.getElem_extract]
        rfl
      exact (congrArg some (hByteEq.trans hT0Byte)).trans hS'Byte.symm
    · -- Outside the reused block: `writeMem` frames, `place` is outside `Own start rest x`, `paste` frames!
      have hOutBlk : x < blk.address.value ∨ blk.address.value + bytes ≤ x := by omega
      rw [spec.outside mem1 (by rw [hBlkAddrNat]; omega) (by rw [hBlkAddrNat]; omega)]
      have hOutPlace : x < place.toNat ∨ place.toNat + 4 ≤ x := by
        rcases hPlaceRange with hLo | ⟨y, hy, hLo, hHi⟩
        · have := hOwn.1; omega
        · have hLeastY := hMir.least y (hRestSub y hy)
          rcases hOwn.2 y hy with hL | hR <;> omega
      rw [bytes_write32_of_disjoint _ _ _ _ hOutPlace, hRel.byte_eq x hLtT]
      have hOwnOld : Own start s.released x := by
        refine ⟨hOwn.1, fun r hr => ?_⟩
        have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
        rcases List.mem_cons.mp (hPerm.mem_iff.mp hr) with hEqR | hrRest
        · subst hEqR
          have := hMir.least r hBlkMem; unfold leastReusable at this; omega
        · exact hOwn.2 r hrRest
      have hMirOld := hMir.bytes x hOwnOld hLtS
      rw [Array.getElem?_eq_getElem hLtT] at hMirOld
      have hPasteOut : s'.memory[x]? = s.memory[x]? := by
        simp only [s', MemoryState.moveTo]
        exact LinearMemory.paste_other _ _ (by rw [hExtSz]; omega)
      exact hMirOld.trans hPasteOut.symm
  -- Zero tail and `[heapBase, start)` preservation
  have hZero2 : ∀ x, mem2.pages * wasmPageBytes ≤ x → mem2.bytes x = 0 := by
    intro x hx
    have hPages2 : mem2.pages = b.mem.pages := by rw [spec.pages, write32_pages]
    rw [hPages2] at hx
    have hTSizeEq : b.mem.pages * wasmPageBytes = t.memory.size := hRel.size_eq.symm
    have hOutBlk : x < blk.address.value ∨ blk.address.value + bytes ≤ x := Or.inr (by omega)
    rw [spec.outside mem1 (by rw [hBlkAddrNat]; omega) (by rw [hBlkAddrNat]; omega)]
    have hOutPlace : x < place.toNat ∨ place.toNat + 4 ≤ x := by
      rcases hPlaceRange with hLo | ⟨y, hy, hLo, hHi⟩
      · have hPos : start ≤ t.memory.size := by omega
        omega
      · have hDeadY := hLists1.dead y hy
        have hLimY : y.address.value + y.bytes ≤ s.heapCursor := hDeadY.limit
        have hLeastY := hMir.least y (hRestSub y hy)
        unfold leastReusable at hHi hLeastY; omega
    rw [bytes_write32_of_disjoint _ _ _ _ hOutPlace]
    exact hZero x hx
  have hReport : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x := by
    intro x hLo hHi
    rw [spec.outside mem1 (by rw [hBlkAddrNat]; omega) (Or.inl (by rw [hBlkAddrNat]; omega))]
    have hOutPlace : x < place.toNat ∨ place.toNat + 4 ≤ x := by
      rcases hPlaceRange with hPLo | ⟨y, hy, hPLo, _⟩
      · rcases hPlace with rfl | ⟨y, hy, rfl⟩
        · have hSlotLt : slot bytes < 256 := slot_lt bytes
          have hEnt : (entryAt (slot bytes)).toNat = 4 * slot bytes := entry_toNat hSlotLt
          have hHB : heapBase = 1024 := rfl
          omega
        · have := hRestAbove y hy
          have hDeadY := hLists1.dead y hy
          have hLeastY := hMir.least y (hRestSub y hy)
          have hAux3 : headerAux3Offset = 28 := rfl
          have hHeader : headerBytes = 32 := rfl
          have hLinkNat : (linkAt y).toNat = y.address.value + headerAux3Offset := by
            unfold linkAt; unfold leastReusable at hLeastY
            exact UInt32.toNat_ofNat_of_lt' (by have := hDeadY.limit; omega)
          omega
      · have := hRestAbove y hy; omega
    exact bytes_write32_of_disjoint _ _ _ _ hOutPlace
  refine ⟨s', hAllocIn, ?_, hS'F, by rw [hS'Size]; exact hSPage, hS'Cur, hRestAbove, hZero2, hReport⟩
  exact {
    memory := ⟨{ t with memory := tm2 }, hRel2, hMir2⟩
    lists := hLists2
    frontier := sv.frontier
  }

/-- Bump step for ANY `ObjectWriteSpec`: bumping the frontier (with optional page
growth) and running `writeMem` preserves `StoreView start g`, `FrontierInvariant`,
page alignment, `ZeroTail`, and bytes in `[heapBase, start)`. -/
theorem storeView_alloc_bump {start g bytes : Nat} {a : Store Host} {b : Store Unit}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem}
    (spec : ObjectWriteSpec bytes op writeMem)
    (sv : StoreView start g a b)
    (hStartLe : heapBase ≤ start)
    (hCurStart : start ≤ a.host.runtime.heap.heapCursor)
    (hSF : a.host.runtime.heap.FrontierInvariant)
    (hSPage : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZero : ∀ x, b.mem.pages * wasmPageBytes ≤ x → b.mem.bytes x = 0)
    (hNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = none)
    (hFits : a.host.runtime.heap.heapCursor + bytes < UInt32.size) :
    let frontier := a.host.runtime.heap.heapCursor
    let b1 := bumped b g (frontier + bytes)
    ∃ s',
      frontier < wordModulus ∧
      allocateIn op a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', a.host.runtime.heap.released, ⟨frontier, by
          have : UInt32.size = 4294967296 := rfl
          have : wordModulus = 4294967296 := rfl
          omega⟩) ∧
      StoreView start g (setHeap (clearFailure a) s' a.host.runtime.heap.released)
        { b1 with mem := writeMem b1.mem (UInt32.ofNat frontier) } ∧
      s'.FrontierInvariant ∧
      s'.memory.size % wasmPageBytes = 0 ∧
      s'.heapCursor = frontier + bytes ∧
      (∀ x, (writeMem b1.mem (UInt32.ofNat frontier)).pages * wasmPageBytes ≤ x →
        (writeMem b1.mem (UInt32.ofNat frontier)).bytes x = 0) ∧
      (∀ x, heapBase ≤ x → x < start →
        (writeMem b1.mem (UInt32.ofNat frontier)).bytes x = b.mem.bytes x) := by
  dsimp only
  set s := a.host.runtime.heap
  set frontier := s.heapCursor
  set b1 := bumped b g (frontier + bytes)
  obtain ⟨t, hRel, hMir⟩ := sv.memory
  have hFrontLt : frontier < wordModulus := by
    have : UInt32.size = 4294967296 := rfl
    have : wordModulus = 4294967296 := rfl
    omega
  have hFrontNat : (UInt32.ofNat frontier).toNat = frontier :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hBytesPos : 0 < bytes := by have := spec.least; unfold headerBytes at this; omega
  have hFrontPos : 0 < frontier + bytes := by omega
  obtain ⟨s', hOpS, hS'Cur, hS'Rel, hS'Size, hS'F, hS'Frame, hS'MemRel⟩ :=
    spec.alloc_ok s hSF (Nat.le_trans hStartLe hCurStart) (by omega)
  have hAllocIn : allocateIn op s.released s =
      .ok (s', s.released, ⟨frontier, hFrontLt⟩) := by
    unfold allocateIn
    cases hInit : op .initial with
    | error _ => simp only [hOpS, Except.map]; rfl
    | ok pair =>
        rcases pair with ⟨t0, a0⟩
        have hInitFit : MemoryState.initial.heapCursor + bytes ≤ UInt32.size := by
          change heapBase + bytes ≤ UInt32.size; omega
        obtain ⟨t0', hOpInit', hT0Cur, _⟩ :=
          spec.alloc_ok .initial initial_frontierInvariant (Nat.le_refl _) hInitFit
        have hEq := Except.ok.inj (hInit.symm.trans hOpInit')
        have hT0Eq : t0 = t0' := congrArg Prod.fst hEq
        subst hT0Eq
        have hDiff : t0.heapCursor - MemoryState.initial.heapCursor = bytes := by
          rw [hT0Cur]; omega
        simp only [hDiff, hNone, hOpS, Except.map]; rfl
  -- `FreeLists` on `b1` and after `writeMem`
  have hB1Pages : b1.mem.pages = max b.mem.pages (pagesFor (frontier + bytes)) := by
    simp [b1, bumped, setFrontierStore]
  have hB1Bytes : b1.mem.bytes = b.mem.bytes := by
    simp [b1, bumped, setFrontierStore]
  set mem' := writeMem b1.mem (UInt32.ofNat frontier)
  have hLists2 : FreeLists mem' (frontier + bytes) s.released := by
    refine free_lists_frame sv.lists (Nat.le_add_right frontier bytes) hFits fun x hx => ?_
    have hxF : x < frontier := by
      rcases hx with hLo | ⟨r, hr, _, hHi⟩
      · omega
      · have hLim : r.address.value + r.bytes ≤ frontier := (sv.lists.dead r hr).limit
        have hLeast := sv.lists.least r hr
        omega
    rw [← hB1Bytes]
    exact spec.outside b1.mem (by rw [hFrontNat]; omega) (Or.inl (by rw [hFrontNat]; omega))
  -- Build `t1` (grown `t`) matching `b1.mem`, then `t'` matching `mem'`
  have hTSizeEq : t.memory.size = b.mem.pages * wasmPageBytes := hRel.size_eq
  have hTGrowPages : (t.memory.growToFit (frontier + bytes)).size = b1.mem.pages * wasmPageBytes := by
    have hTMod' : t.memory.size % wasmPageBytes = 0 := by rw [hTSizeEq]; exact Nat.mul_mod_left ..
    rw [hB1Pages, growToFit_size_eq_max_pages t.memory (frontier + bytes) hFrontPos hTMod', hTSizeEq,
      Nat.mul_div_cancel _ (by decide : 0 < wasmPageBytes)]
  have hTMod : t.memory.size % wasmPageBytes = 0 := by rw [hTSizeEq]; exact Nat.mul_mod_left ..
  have hTGrowLe : (t.memory.growToFit (frontier + bytes)).size ≤ UInt32.size :=
    growToFit_size_le_uint32 t.memory (frontier + bytes) hFrontPos hTMod hRel.size_le (by omega)
  have hRel1 : ResidentMemoryRel { t with memory := t.memory.growToFit (frontier + bytes) } b1.mem := by
    refine ⟨hTGrowPages, hTGrowLe, fun idx hIdx => ?_⟩
    rw [hB1Bytes]
    by_cases hOld : idx < t.memory.size
    · have hEq := growToFit_getElem?_old t.memory (frontier + bytes) idx hOld
      rw [Array.getElem?_eq_getElem hIdx, Array.getElem?_eq_getElem hOld] at hEq
      exact (hRel.byte_eq idx hOld).trans (Option.some.inj hEq).symm
    · have hNew := growToFit_getElem?_new t.memory (frontier + bytes) idx (by omega) hIdx
      rw [Array.getElem?_eq_getElem hIdx] at hNew
      rw [Option.some.inj hNew]
      exact hZero idx (by rw [← hTSizeEq]; omega)
  -- Reference `memS` for `s.memory.growToFit (frontier + bytes)` so `hS'MemRel` relates `s'` to `writeMem memS frontier`
  have hSModGrow := growToFit_mod_page s.memory (frontier + bytes) hSPage
  have hSGrowLe : (s.memory.growToFit (frontier + bytes)).size ≤ UInt32.size :=
    growToFit_size_le_uint32 s.memory (frontier + bytes) hFrontPos hSPage (Nat.le_trans hMir.size hRel.size_le) (by omega)
  let memS : Wasm.Mem :=
    { pages := (s.memory.growToFit (frontier + bytes)).size / wasmPageBytes
      bytes := fun x => (s.memory.growToFit (frontier + bytes)).getD x 0 }
  have hRelSGrow : ResidentMemoryRel { s with memory := s.memory.growToFit (frontier + bytes) } memS := by
    refine ⟨by dsimp only [memS]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hSModGrow)).symm,
      hSGrowLe, fun idx hIdx => ?_⟩
    simp [memS, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hIdx]
  have hRelS' : ResidentMemoryRel s' (writeMem memS (UInt32.ofNat frontier)) :=
    hS'MemRel memS hRelSGrow
  -- Build `tm'` from `mem'`
  let tm' : LinearMemory := Array.ofFn (n := b1.mem.pages * wasmPageBytes) fun i => mem'.bytes i.val
  have hTm'Size : tm'.size = b1.mem.pages * wasmPageBytes := by simp [tm']
  have hRel2 : ResidentMemoryRel { t with memory := tm', heapCursor := frontier + bytes } mem' := by
    refine ⟨by rw [hTm'Size, spec.pages], by rw [hTm'Size, ← hTGrowPages]; exact hTGrowLe, fun idx hIdx => ?_⟩
    simp [tm']
  have hFrontInB1 : frontier + bytes ≤ b1.mem.pages * wasmPageBytes := by
    rw [← hTGrowPages]; exact (growToFit_bytes_ge t.memory (frontier + bytes)).1
  have hMir2 : Mirrors start { s' with released := s.released } { t with memory := tm', heapCursor := frontier + bytes } := by
    have hSizeLe : s'.memory.size ≤ tm'.size := by
      rw [hS'Size, hTm'Size, ← hTGrowPages,
          growToFit_size_eq_max_pages s.memory (frontier + bytes) hFrontPos hSPage,
          growToFit_size_eq_max_pages t.memory (frontier + bytes) hFrontPos hTMod]
      exact Nat.mul_le_mul_right _
        (Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_div_right hMir.size) (Nat.le_max_left ..), Nat.le_max_right ..⟩)
    refine {
      bytes := fun x hOwn hLt => ?_
      size := hSizeLe
      cursor := hS'Cur.symm
      frontier := by
        refine ⟨?_, by rw [hTm'Size]; exact hFrontInB1, fun idx hCur hLt => ?_⟩
        · have hCurAl : s.heapCursor % 8 = 0 := hSF.cursorAligned
          have hBytesAl := spec.aligned
          change (frontier + bytes) % 8 = 0
          omega
        · rw [Array.getElem?_eq_getElem hLt]
          simp only [tm', Array.getElem_ofFn]
          have hCurF : frontier + bytes ≤ idx := hCur
          rw [spec.outside b1.mem (by rw [hFrontNat]; omega) (Or.inr (by rw [hFrontNat]; omega)), hB1Bytes]
          by_cases hOld : idx < t.memory.size
          · rw [hRel.byte_eq idx hOld, ← Array.getElem?_eq_getElem hOld]
            exact hMir.frontier.unusedZero idx (by rw [hMir.cursor]; change frontier ≤ idx; omega) hOld
          · exact congrArg some (hZero idx (by rw [← hTSizeEq]; omega))
      low := fun x hLow v hGot => by
        have hEq := hS'Frame x (Or.inl (by change x < frontier; omega))
        rw [hEq] at hGot
        by_cases hOld : x < s.memory.size
        · rw [growToFit_getElem?_old _ _ _ hOld] at hGot
          exact hMir.low x hLow v hGot
        · have hLtG : x < (s.memory.growToFit (frontier + bytes)).size := by
            by_contra hGe
            rw [Array.getElem?_eq_none (by change (s.memory.growToFit (frontier + bytes)).size ≤ x; omega)] at hGot
            cases hGot
          rw [growToFit_getElem?_new _ _ _ (by omega) hLtG] at hGot
          exact (Option.some.inj hGot).symm
      aligned := hMir.aligned
      least := hMir.least
    }
    -- Prove `tm'[x]? = s'.memory[x]?` for `Own start s.released x` and `x < s'.memory.size`
    have hLtT' : x < tm'.size := Nat.lt_of_lt_of_le hLt hSizeLe
    rw [Array.getElem?_eq_getElem hLtT']
    simp only [tm', Array.getElem_ofFn]
    by_cases hInBlk : frontier ≤ x ∧ x < frontier + bytes
    · set off := x - frontier
      have hXEq : x = frontier + off := by omega
      have hByteEq : mem'.bytes x = (writeMem memS (UInt32.ofNat frontier)).bytes x := by
        have hIn := spec.in_eq (a1 := UInt32.ofNat frontier) (a2 := UInt32.ofNat frontier) (off := off)
          b1.mem memS (by rw [hFrontNat]; omega) (by rw [hFrontNat]; omega) (by omega)
        rw [hFrontNat, ← hXEq] at hIn
        exact hIn
      rw [hByteEq, hRelS'.byte_eq x hLt, Array.getElem?_eq_getElem hLt]
    · have hOutBlk : x < frontier ∨ frontier + bytes ≤ x := by omega
      rw [spec.outside b1.mem (by rw [hFrontNat]; omega) (by rw [hFrontNat]; omega), hB1Bytes]
      have hS'Eq := hS'Frame x hOutBlk
      rw [hS'Eq]
      by_cases hOldS : x < s.memory.size
      · have hOldT : x < t.memory.size := Nat.lt_of_lt_of_le hOldS hMir.size
        rw [hRel.byte_eq x hOldT, growToFit_getElem?_old _ _ _ hOldS]
        have hMirOld := hMir.bytes x hOwn hOldS
        rw [Array.getElem?_eq_getElem hOldT] at hMirOld
        exact hMirOld
      · have hLtSG : x < (s.memory.growToFit (frontier + bytes)).size := by rw [← hS'Size]; exact hLt
        rw [growToFit_getElem?_new _ _ _ (by omega) hLtSG]
        by_cases hOldT : x < t.memory.size
        · rw [hRel.byte_eq x hOldT, ← Array.getElem?_eq_getElem hOldT]
          have hCurT : t.heapCursor ≤ x := by
            have hCurEq : t.heapCursor = s.heapCursor := hMir.cursor
            have hCurBnd : s.heapCursor ≤ s.memory.size := hSF.cursorInBounds
            omega
          exact hMir.frontier.unusedZero x hCurT hOldT
        · exact congrArg some (hZero x (by rw [← hTSizeEq]; omega))
  have hZero2 : ∀ x, mem'.pages * wasmPageBytes ≤ x → mem'.bytes x = 0 := by
    intro x hx
    rw [spec.pages] at hx
    rw [spec.outside b1.mem (by rw [hFrontNat]; omega) (Or.inr (by rw [hFrontNat]; omega)), hB1Bytes]
    have hLePages : b.mem.pages ≤ b1.mem.pages := by rw [hB1Pages]; exact Nat.le_max_left ..
    exact hZero x (Nat.le_trans (Nat.mul_le_mul_right _ hLePages) hx)
  have hReport : ∀ x, heapBase ≤ x → x < start → mem'.bytes x = b.mem.bytes x := by
    intro x _ hHi
    rw [spec.outside b1.mem (by rw [hFrontNat]; omega) (Or.inl (by rw [hFrontNat]; omega)), hB1Bytes]
  have hFrontG' : ({ b1 with mem := mem' } : Store Unit).globals.globals[g]? =
      some (.i32 (UInt32.ofNat (frontier + bytes))) := by
    have hGLt := (List.getElem?_eq_some_iff.mp sv.frontier).1
    simp [b1, bumped, setFrontierStore, hGLt]
  refine ⟨s', hFrontLt, hAllocIn, ?_, hS'F, by rw [hS'Size]; exact hSModGrow, hS'Cur, hZero2, hReport⟩
  exact {
    memory := ⟨{ t with memory := tm', heapCursor := frontier + bytes }, hRel2, hMir2⟩
    lists := by simpa only [setHeap, replaceHeap, clearFailure, hS'Cur] using hLists2
    frontier := by simpa only [setHeap, replaceHeap, clearFailure, hS'Cur] using hFrontG'
  }

private theorem allocateIn_cursor {bytes : Nat}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem}
    (spec : ObjectWriteSpec bytes op writeMem)
    {s s' : MemoryState} {blocks blocks' : ReleasedBlockIndex} {word : Word32}
    (frontier : s.FrontierInvariant)
    (none_ : blocks.takeExact bytes = none)
    (done : allocateIn op blocks s = .ok (s', blocks', word)) :
    s'.heapCursor = s.heapCursor + bytes := by
  unfold allocateIn at done
  dsimp only at done
  cases hInit : op MemoryState.initial with
  | error e =>
      have plain : (op s).map (fun p => (p.1, blocks, p.2)) = .ok (s', blocks', word) := by
        simpa [hInit] using done
      have hOp : op s = .ok (s', word) := by
        cases hS : op s with
        | error err => simp [hS, Except.map] at plain
        | ok pair =>
            rcases pair with ⟨state, addr⟩
            have pairEq : (state, blocks, addr) = (s', blocks', word) := by
              simpa [hS, Except.map] using plain
            rcases pairEq with ⟨rfl, _, rfl⟩
            rfl
      exact spec.cursor s frontier hOp
  | ok pair =>
      rcases pair with ⟨initialState, initialWord⟩
      have initialCursor := spec.cursor MemoryState.initial MemoryState.initial_frontierInvariant hInit
      have delta : initialState.heapCursor - MemoryState.initial.heapCursor = bytes := by
        simp [MemoryState.initial] at initialCursor ⊢
        omega
      have hTake : blocks.takeExact (initialState.heapCursor - MemoryState.initial.heapCursor) = none := by
        rw [delta]
        exact none_
      have plain : (op s).map (fun p => (p.1, blocks, p.2)) = .ok (s', blocks', word) := by
        simpa [hInit, hTake] using done
      have hOp : op s = .ok (s', word) := by
        cases hS : op s with
        | error err => simp [hS, Except.map] at plain
        | ok pair =>
            rcases pair with ⟨state, addr⟩
            have pairEq : (state, blocks, addr) = (s', blocks', word) := by
              simpa [hS, Except.map] using plain
            rcases pairEq with ⟨rfl, _, rfl⟩
            rfl
      exact spec.cursor s frontier hOp

/-! ## 6. Unified `Linking.Operation` for all emitted literal helpers -/

/-- Helper connecting any `ObjectWriteSpec` + `LiteralHeapOutcome` to `operation_call`
directly over the shared `Allocating` interface. -/
private theorem operation_alloc_literal_of_invocations {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i start g bytes : Nat} {opLit : Fir.Wasm.RuntimeOp}
    {imp : ImportDecl} {hf impl : HostFn Host} {tf : Wasm.Function}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {writeMem : Wasm.Mem → UInt32 → Wasm.Mem}
    (alloc : Allocating n R view full ends start g)
    (spec : ObjectWriteSpec bytes op writeMem)
    (hInvoke : ∀ store, hf.invoke store [] = allocStep op (clearFailure store))
    (closed : n.imports = []) (emitted : Emitted n)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 0)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some impl)
    (returns : ∀ {a a' : Store Host} {b : Store Unit} {args vs}, R a b →
      impl.invoke a args = .Return vs a' →
      (CallGuard.strict.wrap opLit hf).invoke a args = .Return vs a' ∧
        ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
          cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)))
    (traps : ∀ {a a' : Store Host} {b : Store Unit} {args msg}, R a b →
      impl.invoke a args = .Trap a' msg → ends a' →
      (CallGuard.strict.wrap opLit hf).invoke a args = .Trap a' msg ∧
        cut (setFrontierStore b g ResidentAllocator.oomFrontierMark))
    (hRuns : ∀ (a : Store Host) (b : Store Unit) (tail : List Wasm.Value),
      R a b →
      LiteralHeapOutcome {} n i g a.host.runtime.heap.heapCursor bytes
        a.host.runtime.heap.released writeMem b tail) :
    Operation m n env R view cut ends z k [.call i] := by
  refine operation_call closed emitted found ?_ ?_
  · -- Returns branch
    intro a a' b vs vs' fuel rel ran
    simp only [run, imported, host] at ran
    split at ran
    · next out st invoked =>
      cases ran
      simp only [paramsLen, List.take_zero, List.reverse_nil, List.drop_zero] at invoked ⊢
      obtain ⟨wrapped, guarantee⟩ := returns rel invoked
      obtain ⟨_, raw⟩ := strict_return wrapped
      rw [hInvoke] at raw
      unfold allocStep at raw
      have hClearHeap : (clearFailure a).host.runtime.heap = a.host.runtime.heap := rfl
      rw [hClearHeap] at raw
      cases hAlloc : allocateIn op a.host.runtime.heap.released a.host.runtime.heap with
      | error e => simp [hAlloc, trap] at raw
      | ok res =>
          rcases res with ⟨heap', blocks', word⟩
          simp only [hAlloc, Wasm.HostResult.Return.injEq] at raw
          obtain ⟨rfl, rfl⟩ := raw
          have sv := alloc.store rel
          have hOut := hRuns a b vs rel
          cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes with
          | some pair =>
              rcases pair with ⟨blk, rest⟩
              obtain ⟨place, linkVal, hPlace, hLists1, hTerm⟩ := hOut.1 blk rest hTake
              obtain ⟨s', hAlloc', sv', hS'F, hS'Page, hS'Cur, hRestAbove, hZero', hReport⟩ :=
                storeView_alloc_reuse spec sv alloc.startBase (alloc.releasedAbove rel)
                  (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
              have hEq := Except.ok.inj (hAlloc.symm.trans hAlloc')
              obtain ⟨rfl, rfl, rfl⟩ : heap' = s' ∧ blocks' = rest ∧ word = blk.address := by
                cases hEq; exact ⟨rfl, rfl, rfl⟩
              obtain ⟨N, hTermN⟩ := hTerm
              obtain ⟨out', b', hRun', hSt', hOutEq⟩ := hTermN N (Nat.le_refl _)
              subst hSt'
              refine .inl ⟨N, _, by simpa [hOutEq, resultsLen] using hRun', ?_⟩
              exact alloc.keep rel sv'
                (by rw [hS'Cur]; exact alloc.startLe rel)
                hRestAbove
                ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
                hS'Page hZero'
                (by simpa only [spec.pages, write32_pages, Wasm.Store.memoryCap] using alloc.cap rel)
                rfl rfl (fun _ _ => rfl) hReport
          | none =>
              by_cases hRoom : a.host.runtime.heap.heapCursor + bytes < UInt32.size ∧
                  pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0
              · obtain ⟨hFits, hCapOk⟩ := hRoom
                obtain ⟨_, _, hTerm⟩ := hOut.2.1 hTake hFits hCapOk
                obtain ⟨s', _, hAlloc', sv', hS'F, hS'Page, hS'Cur, hZero', hReport⟩ :=
                  storeView_alloc_bump spec sv alloc.startBase (alloc.startLe rel)
                    (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hFits
                have hEq := Except.ok.inj (hAlloc.symm.trans hAlloc')
                obtain ⟨rfl, rfl, rfl⟩ : heap' = s' ∧ blocks' = a.host.runtime.heap.released ∧
                    word = ⟨a.host.runtime.heap.heapCursor, by
                      have : UInt32.size = 4294967296 := rfl
                      have : wordModulus = 4294967296 := rfl
                      omega⟩ := by
                  cases hEq; exact ⟨rfl, rfl, rfl⟩
                obtain ⟨N, hTermN⟩ := hTerm
                obtain ⟨out', b', hRun', hSt', hOutEq⟩ := hTermN N (Nat.le_refl _)
                subst hSt'
                let mem' := writeMem (bumped b g (a.host.runtime.heap.heapCursor + bytes)).mem
                  (UInt32.ofNat a.host.runtime.heap.heapCursor)
                have hCap' : mem'.pages ≤
                    ({ bumped b g (a.host.runtime.heap.heapCursor + bytes) with mem := mem' } :
                      Store Unit).memoryCap n 0 := by
                  rw [spec.pages]
                  change max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + bytes)) ≤ b.memoryCap n 0
                  exact Nat.max_le.mpr ⟨alloc.cap rel, hCapOk⟩
                obtain ⟨hBFrame, hGLen, hGOther⟩ :=
                  bumped_globals_frame b g (a.host.runtime.heap.heapCursor + bytes) mem'
                refine .inl ⟨N, _, by simpa [hOutEq, resultsLen] using hRun', ?_⟩
                exact alloc.keep rel sv'
                  (by rw [hS'Cur]; have := alloc.startLe rel; omega)
                  (alloc.releasedAbove rel)
                  ⟨hS'F.cursorAligned, hS'F.cursorInBounds, hS'F.unusedZero⟩
                  hS'Page hZero' hCap' hBFrame hGLen hGOther hReport
              · -- OOM on target (either frontier + bytes ≥ UInt32.size or pagesFor > memoryCap)
                have hCursorEq : heap'.heapCursor =
                    a.host.runtime.heap.heapCursor + bytes :=
                  allocateIn_cursor spec (alloc.frontier rel) hTake hAlloc
                rcases guarantee with ⟨hPostCursor, hPostCap⟩ | hCut
                · have hFits : a.host.runtime.heap.heapCursor + bytes < UInt32.size := by
                    rw [← hCursorEq]
                    simpa [clearFailure, setHeap, replaceHeap] using hPostCursor
                  have hCapOk : pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0 := by
                    rw [← hCursorEq]
                    calc
                      pagesFor heap'.heapCursor ≤ 65536 := by
                        unfold pagesFor
                        have hPage : wasmPageBytes = 65536 := rfl
                        have hSize : UInt32.size = 4294967296 := rfl
                        rw [hPage]
                        have hPostCursor' : heap'.heapCursor < UInt32.size := by
                          simpa [clearFailure, setHeap, replaceHeap] using hPostCursor
                        rw [hSize] at hPostCursor'
                        omega
                      _ = b.memoryCap n 0 := hPostCap.symm
                  exact False.elim (hRoom ⟨hFits, hCapOk⟩)
                ·
                  have hFullCond : UInt32.size ≤ a.host.runtime.heap.heapCursor + bytes ∨
                    b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + bytes) ∧
                    b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + bytes) := by
                    by_cases hF : a.host.runtime.heap.heapCursor + bytes < UInt32.size
                    · right
                      have hCapGt : b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor + bytes) := by omega
                      exact ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hCapGt, hCapGt⟩
                    · exact .inl (by omega)
                  obtain ⟨fuelOom, hOom⟩ := hOut.2.2 hTake hFullCond
                  obtain ⟨_, hView⟩ := alloc.oom rel
                  exact .inr ⟨fuelOom, setFrontierStore b g ResidentAllocator.oomFrontierMark,
                    "unreachable", hOom fuelOom (Nat.le_refl _), hCut, hView⟩
    all_goals cases ran
  · -- Traps branch
    intro a a' b vs fuel msg rel ran ended
    simp only [run, imported, host] at ran
    split at ran
    case h_2 st msg' invoked =>
      cases ran
      simp only [paramsLen, List.take_zero, List.reverse_nil] at invoked ⊢
      obtain ⟨wrapped, hCut⟩ := traps rel invoked ended
      rcases strict_trap wrapped with rfl | ⟨_, raw⟩
      · exact absurd ended (alloc.not_ends_refused a)
      · rw [hInvoke] at raw
        unfold allocStep at raw
        have hClearHeap : (clearFailure a).host.runtime.heap = a.host.runtime.heap := rfl
        rw [hClearHeap] at raw
        cases hAlloc : allocateIn op a.host.runtime.heap.released a.host.runtime.heap with
        | ok res => simp [hAlloc] at raw
        | error failure =>
            have hOut := hRuns a b vs rel
            -- `allocateIn = error` implies `takeExact = none` and `op s = error`!
            have hNone : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = none := by
              cases hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes with
              | none => rfl
              | some pair =>
                  rcases pair with ⟨blk, rest⟩
                  obtain ⟨place, linkVal, hPlace, hLists1, _⟩ := hOut.1 blk rest hTake
                  obtain ⟨s', hAlloc', _⟩ :=
                    storeView_alloc_reuse spec (alloc.store rel) alloc.startBase (alloc.releasedAbove rel)
                      (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
                  rw [hAlloc'] at hAlloc; cases hAlloc
            have hGt : UInt32.size ≤ a.host.runtime.heap.heapCursor + bytes := by
              by_contra hLt
              push Not at hLt
              obtain ⟨s', _, hAlloc', _⟩ :=
                storeView_alloc_bump spec (alloc.store rel) alloc.startBase (alloc.startLe rel)
                  (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) hNone hLt
              rw [hAlloc'] at hAlloc; cases hAlloc
            obtain ⟨fuelOom, hOom⟩ := hOut.2.2 hNone (Or.inl hGt)
            obtain ⟨_, hView⟩ := alloc.oom rel
            exact ⟨fuelOom, setFrontierStore b g ResidentAllocator.oomFrontierMark,
              "unreachable", hOom fuelOom (Nat.le_refl _), hCut, hView⟩
    all_goals cases ran

/-- Unified `Linking.Operation` for **all emitted resident literal helpers**
(`ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f`:
immediate naturals, arbitrary-limb heap naturals, and UTF-8 strings) under
`CallGuard.strict.wrap (.literal value result) hf` (`reusingFn?`), directly
over the shared `Allocating` interface.
- Requires ZERO `nonOomTrap` or width-range premises.
- Covers reuse, frontier bump (preserving `final.mem.pages ≤ final.memoryCap n 0`
  and `ZeroTail`), and OOM exhaustion uniformly over `StoreView start g`. -/
theorem operation_literal_of_invocations {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i allocIdx start g ordinal : Nat}
    {value : Lean.Compiler.LCNF.LitValue} {result : AbiKind}
    {imp : ImportDecl} {hf impl : HostFn Host}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (hFn : ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f)
    (hReusing : reusingFn? (.literal value result) = some hf)
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (hAllocFound : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 0)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some impl)
    (returns : ∀ {a a' : Store Host} {b : Store Unit} {args vs}, R a b →
      impl.invoke a args = .Return vs a' →
      (CallGuard.strict.wrap (.literal value result) hf).invoke a args = .Return vs a' ∧
        ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
          cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)))
    (traps : ∀ {a a' : Store Host} {b : Store Unit} {args msg}, R a b →
      impl.invoke a args = .Trap a' msg → ends a' →
      (CallGuard.strict.wrap (.literal value result) hf).invoke a args = .Trap a' msg ∧
        cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)) :
    Operation m n env R view cut ends z k [.call i] := by
  have hNotImp : n.imports[i]? = none := by rw [closed]; rfl
  have hFound' : n.funcs[i - n.imports.length]? = some tf := by rw [closed]; exact found
  unfold ResidentLiteral.literalFunction at hFn
  by_cases hWF : (RuntimeOp.literal value result).abiWellFormed = true
  · simp only [hWF, ↓reduceIte] at hFn
    cases value with
    | nat val =>
        have hHf : hf = { naturalLiteralFn val with invoke := naturalLiteralReuse val } := by
          simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReusing
          exact hReusing.symm
        subst hHf
        by_cases hSmall : val ≤ maxImmediatePayload
        · -- Immediate natural literal: no allocation, store unchanged
          refine operation_call closed emitted found ?_ ?_
          · intro a a' b vs vs' fuel rel ran
            simp only [run, imported, host] at ran
            split at ran
            · next out st invoked =>
              cases ran
              simp only [paramsLen, List.take_zero, List.reverse_nil, List.drop_zero] at invoked ⊢
              obtain ⟨wrapped, _⟩ := returns rel invoked
              obtain ⟨_, raw⟩ := strict_return wrapped
              have hTag : val ≤ Fir.LeanIR.Impure.maxTaggedPayload := hSmall
              have hValLt : val < UInt64.size := by
                have : maxImmediatePayload = 2147483647 := rfl
                have : UInt64.size = 18446744073709551616 := rfl
                omega
              have hEncOk : encodeTagged a.host.runtime.heap (UInt64.ofNat val) =
                  .ok (a.host.runtime.heap, Word32.encodeImmediate val hSmall) := by
                simp [encodeTagged, UInt64.toNat_ofNat_of_lt' hValLt, hSmall]
              have hInitEncOk : encodeTagged MemoryState.initial (UInt64.ofNat val) =
                  .ok (MemoryState.initial, Word32.encodeImmediate val hSmall) := by
                simp [encodeTagged, UInt64.toNat_ofNat_of_lt' hValLt, hSmall]
              have hNoZero : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none := by
                cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 with
                | none => rfl
                | some pair =>
                    rcases pair with ⟨blk, rest⟩
                    obtain ⟨before, after, hEq, _, _, hSz⟩ := takeExact_split hT
                    obtain ⟨_, _, hMir⟩ := (alloc.store rel).memory
                    have hLeast := hMir.least blk (by rw [hEq]; simp)
                    unfold leastReusable headerBytes at hLeast; omega
              have hAllocNat : allocateIn (allocateNatural · val) a.host.runtime.heap.released
                  a.host.runtime.heap =
                  .ok (a.host.runtime.heap, a.host.runtime.heap.released, Word32.encodeImmediate val hSmall) := by
                unfold allocateIn allocateNatural
                simp only [hTag, ↓reduceIte, hInitEncOk, Nat.sub_self, hNoZero, hEncOk, Except.map]
              simp only [naturalLiteralReuse, allocStep, show (clearFailure a).host.runtime.heap = a.host.runtime.heap from rfl,
                hAllocNat, Wasm.HostResult.Return.injEq] at raw
              obtain ⟨rfl, rfl⟩ := raw
              have hSetSelf : setHeap (clearFailure a) a.host.runtime.heap a.host.runtime.heap.released =
                  clearFailure a := by
                simp [setHeap, replaceHeap, clearFailure]
              rw [hSetSelf]
              have hImmVal : (Word32.encodeImmediate val hSmall).value = val * 2 + 1 := rfl
              obtain ⟨N, hTermN⟩ := immediateNatural_runs (env := {}) (tail := vs) hSmall hFn adapted hNotImp hFound'
              obtain ⟨out', b', hRun', rfl, hOutEq⟩ := hTermN N (Nat.le_refl _)
              exact .inl ⟨N, b, by simpa [hOutEq, hImmVal, resultsLen] using hRun', alloc.clear rel⟩
            all_goals cases ran
          · intro a a' b vs fuel msg rel ran ended
            simp only [run, imported, host] at ran
            split at ran
            case h_2 st msg' invoked =>
              cases ran
              simp only [paramsLen, List.take_zero, List.reverse_nil] at invoked ⊢
              obtain ⟨wrapped, _⟩ := traps rel invoked ended
              rcases strict_trap wrapped with rfl | ⟨_, raw⟩
              · exact absurd ended (alloc.not_ends_refused a)
              · exfalso
                have hTag : val ≤ Fir.LeanIR.Impure.maxTaggedPayload := hSmall
                have hValLt : val < UInt64.size := by
                  have : maxImmediatePayload = 2147483647 := rfl
                  have : UInt64.size = 18446744073709551616 := rfl
                  omega
                have hEncOk : encodeTagged a.host.runtime.heap (UInt64.ofNat val) =
                    .ok (a.host.runtime.heap, Word32.encodeImmediate val hSmall) := by
                  simp [encodeTagged, UInt64.toNat_ofNat_of_lt' hValLt, hSmall]
                have hInitEncOk : encodeTagged MemoryState.initial (UInt64.ofNat val) =
                    .ok (MemoryState.initial, Word32.encodeImmediate val hSmall) := by
                  simp [encodeTagged, UInt64.toNat_ofNat_of_lt' hValLt, hSmall]
                have hNoZero : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 = none := by
                  cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 0 with
                  | none => rfl
                  | some pair =>
                      rcases pair with ⟨blk, rest⟩
                      obtain ⟨before, after, hEq, _, _, hSz⟩ := takeExact_split hT
                      obtain ⟨_, _, hMir⟩ := (alloc.store rel).memory
                      have hLeast := hMir.least blk (by rw [hEq]; simp)
                      unfold leastReusable headerBytes at hLeast; omega
                have hAllocNat : allocateIn (allocateNatural · val) a.host.runtime.heap.released
                    a.host.runtime.heap =
                    .ok (a.host.runtime.heap, a.host.runtime.heap.released, Word32.encodeImmediate val hSmall) := by
                  unfold allocateIn allocateNatural
                  simp only [hTag, ↓reduceIte, hInitEncOk, Nat.sub_self, hNoZero, hEncOk, Except.map]
                simp [naturalLiteralReuse, allocStep, show (clearFailure a).host.runtime.heap = a.host.runtime.heap from rfl,
                  hAllocNat] at raw
            all_goals cases ran
        · -- Big natural literal (`val > maxImmediatePayload`)
          have hLarge : maxImmediatePayload < val := by omega
          have hNotImm : ¬ ResidentLiteral.isImmediateNatural (.literal (.nat val) result) := by
            simp [ResidentLiteral.isImmediateNatural, hSmall]
          have hAIdx := hAllocIdx hNotImm
          have hAAd := hAllocAdapted hNotImm
          have hAFnd := hAllocFound hNotImm
          have hANotImp : n.imports[allocIdx]? = none := by rw [closed]; rfl
          have hAFnd' : n.funcs[allocIdx - n.imports.length]? = some allocFn := by rw [closed]; exact hAFnd
          obtain ⟨hLimbsSmall, hAllocSmall, _, _⟩ := adapted_bigNatural hLarge hFn hAIdx adapted
          exact operation_alloc_literal_of_invocations alloc
            (bigNatural_objectWriteSpec hLarge hLimbsSmall hAllocSmall)
            (fun store => by simp [naturalLiteralReuse])
            closed emitted found imported paramsLen resultsLen host returns traps
            (fun a b tail rel =>
              bigNatural_runs hLarge hFn hAIdx hAAd hANotImp hAFnd' adapted hNotImp hFound' mem32
                (atFrontier_of_storeView (alloc.store rel) (Nat.le_trans alloc.startBase (alloc.startLe rel)))
                (alloc.store rel).lists)
    | str val =>
        have hHf : hf = { stringLiteralFn val with invoke := stringLiteralReuse val } := by
          simp only [reusingFn?, hostFn?, reuseStep?, Option.map_some, Option.some.injEq] at hReusing
          exact hReusing.symm
        subst hHf
        have hNotImm : ¬ ResidentLiteral.isImmediateNatural (.literal (.str val) result) := by
          simp [ResidentLiteral.isImmediateNatural]
        have hAIdx := hAllocIdx hNotImm
        have hAAd := hAllocAdapted hNotImm
        have hAFnd := hAllocFound hNotImm
        have hANotImp : n.imports[allocIdx]? = none := by rw [closed]; rfl
        have hAFnd' : n.funcs[allocIdx - n.imports.length]? = some allocFn := by rw [closed]; exact hAFnd
        obtain ⟨hBytesSmall, hAllocSmall, _, _⟩ := adapted_stringFunction hFn hAIdx adapted
        exact operation_alloc_literal_of_invocations alloc
          (stringLiteral_objectWriteSpec hBytesSmall hAllocSmall)
          (fun store => by simp [stringLiteralReuse])
          closed emitted found imported paramsLen resultsLen host returns traps
          (fun a b tail rel =>
            stringLiteral_runs hFn hAIdx hAAd hANotImp hAFnd' adapted hNotImp hFound' mem32
              (atFrontier_of_storeView (alloc.store rel) (Nat.le_trans alloc.startBase (alloc.startLe rel)))
              (alloc.store rel).lists)
    | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
        simp [throw, MonadExcept.throw] at hFn
  · simp [hWF, throw, MonadExcept.throw, bind, Except.bind] at hFn

/-- Compatibility corollary for the original strict-wrapped host contract. -/
theorem operation_literal {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i allocIdx start g ordinal : Nat}
    {value : Lean.Compiler.LCNF.LitValue} {result : AbiKind}
    {imp : ImportDecl} {hf : HostFn Host}
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {allocFn tf : Wasm.Function}
    (alloc : Allocating n R view full ends start g)
    (hFn : ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f)
    (hReusing : reusingFn? (.literal value result) = some hf)
    (closed : n.imports = []) (emitted : Emitted n) (mem32 : n.memIs64 = false)
    (hAllocIdx : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hAllocAdapted : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (hAllocFound : ¬ ResidentLiteral.isImmediateNatural (.literal value result) →
      n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf)
    (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 0)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.literal value result) hf)) :
    Operation m n env R view full ends z k [.call i] := by
  exact operation_literal_of_invocations (cut := full)
    (impl := CallGuard.strict.wrap (.literal value result) hf)
    alloc hFn hReusing closed emitted mem32 hAllocIdx hAllocAdapted hAllocFound adapted found
    imported paramsLen resultsLen host
    (fun rel ran => ⟨ran, Or.inr (alloc.oom rel).1⟩)
    (fun rel ran _ => ⟨ran, (alloc.oom rel).1⟩)

end FirTalos.Linking
