module

public import FirTalos.Binary.LinkerLiteral
public import FirTalos.Binary.ContainerTail
public import FirTalos.Binary.ContainerAlloc
import all FirTalos.Binary.LinkerLiteral

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete
open Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentContainerLayout
open FirTalos.Concrete.ResidentMemoryRel

open private writeHeader32_rel_eq from FirTalos.Binary.LinkerLiteral

/-- Initialize a string header and clear only the padding after its payload. -/
def stringBlock (mem : Wasm.Mem) (addr : UInt32) (len : Nat) : Wasm.Mem :=
  let alloc := align8 (headerBytes + len)
  FirTalos.Binary.ContainerTail.zeroTailFill
    (writeHeader32 mem addr ObjectKind.string.code stringUtf8Marker
      (UInt32.ofNat len) (UInt32.ofNat alloc))
    addr (UInt32.ofNat (headerBytes + len)) (UInt32.ofNat alloc)

@[simp] theorem stringBlock_pages (mem : Wasm.Mem) (addr : UInt32) (len : Nat) :
    (stringBlock mem addr len).pages = mem.pages := by
  simp [stringBlock]

/-- The byte written at any position in a sequential payload write. -/
theorem writeBytesWasm_inside (mem : Wasm.Mem) {addr : UInt32} {startIdx : Nat}
    {bytes : List UInt8} {i : Nat}
    (hFit : addr.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (hi : i < bytes.length) :
    (writeBytesWasm mem addr startIdx bytes).bytes (addr.toNat + headerBytes + startIdx + i) =
      bytes[i] := by
  induction bytes generalizing mem startIdx i with
  | nil => cases hi
  | cons b rest ih =>
    rw [writeBytesWasm]
    have hPos : (addr + UInt32.ofNat (headerBytes + startIdx)).toNat =
        addr.toNat + headerBytes + startIdx := by
      have hU32 : UInt32.size = 4294967296 := rfl
      rw [UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by simp only [List.length_cons] at hFit; omega),
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at hFit; omega)]
      omega
    cases i with
    | zero =>
      rw [writeBytesWasm_outside _ (by simp only [List.length_cons] at hFit; omega)
        (Or.inl (by omega))]
      simp only [Wasm.Mem.write8, Nat.add_zero, List.getElem_cons_zero]
      rw [hPos]
      simp
    | succ j =>
      have hStep := ih (mem.write8 (addr + UInt32.ofNat (headerBytes + startIdx)) b)
        (startIdx := startIdx + 1) (i := j)
        (by simp only [List.length_cons] at hFit; omega)
        (by simp only [List.length_cons] at hi; omega)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hStep

private theorem stringPayload_add_toNat {addr : UInt32} {off : Nat}
    (fit : addr.toNat + off < UInt32.size) :
    (addr + UInt32.ofNat off).toNat = addr.toNat + off := by
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt fit]

private theorem stringPayload_mem_ext {left right : Wasm.Mem}
    (pages : left.pages = right.pages) (bytes : ∀ n, left.bytes n = right.bytes n) :
    left = right := by
  cases left
  cases right
  simp only [Wasm.Mem.mk.injEq]
  exact ⟨pages, funext bytes⟩

theorem stringBlock_write (mem : Wasm.Mem) (addr : UInt32) (value : String)
    (short : (stringUtf8Bytes value).length ≤ maxContainerBytes)
    (fit : addr.toNat + align8 (headerBytes + (stringUtf8Bytes value).length) ≤ UInt32.size) :
    writeBytesWasm (stringBlock mem addr (stringUtf8Bytes value).length) addr 0
        (stringUtf8Bytes value) =
      writeStringBytesWasm mem addr value := by
  unfold stringBlock writeStringBytesWasm
  dsimp only
  set bytes := stringUtf8Bytes value
  set alloc := align8 (headerBytes + bytes.length)
  set mHeader := writeHeader32 mem addr ObjectKind.string.code stringUtf8Marker
    (UInt32.ofNat bytes.length) (UInt32.ofNat alloc)
  set mZeroHeader := writeHeader32 (zeroMemWords mem addr (alloc / 4)) addr
    ObjectKind.string.code stringUtf8Marker (UInt32.ofNat bytes.length) (UInt32.ofNat alloc)
  set mTail := FirTalos.Binary.ContainerTail.zeroTailFill mHeader addr
    (UInt32.ofNat (headerBytes + bytes.length)) (UInt32.ofNat alloc)
  have allocLt : alloc < UInt32.size := by
    change Fir.Wasm.Bits32.align8 (Fir.Wasm.Bits32.headerBytes + bytes.length) < UInt32.size
    exact FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32
      (by simpa [bytes] using short)
  have allocFit : addr.toNat + alloc ≤ UInt32.size := by simpa [alloc, bytes] using fit
  have allocGe : headerBytes + bytes.length ≤ alloc := by
    simpa [alloc] using align8_ge (headerBytes + bytes.length)
  have allocMod : alloc % 8 = 0 := by simp [alloc, align8]
  have wordsFit : addr.toNat + 4 * (alloc / 4) ≤ UInt32.size := by
    have words : 4 * (alloc / 4) = alloc := by omega
    omega
  have payloadFit : addr.toNat + headerBytes + bytes.length ≤ UInt32.size := by omega
  have headerFit : addr.toNat + headerBytes ≤ UInt32.size := by omega
  have cursorLt : headerBytes + bytes.length < UInt32.size := by omega
  have cursorNat : (UInt32.ofNat (headerBytes + bytes.length)).toNat =
      headerBytes + bytes.length := UInt32.toNat_ofNat_of_lt' cursorLt
  have allocNat : (UInt32.ofNat alloc).toNat = alloc := UInt32.toNat_ofNat_of_lt' allocLt
  have words : 4 * (alloc / 4) = alloc := by omega
  have tailByte (n : Nat) :
      mTail.bytes n =
        if addr.toNat + (headerBytes + bytes.length) ≤ n ∧ n < addr.toNat + alloc then
          0 else mHeader.bytes n := by
    simp only [mTail]
    rw [FirTalos.Binary.ContainerTail.zeroTailFill_bytes, cursorNat, allocNat]
  apply stringPayload_mem_ext
  · simp only [writeBytesWasm_pages, mTail, FirTalos.Binary.ContainerTail.zeroTailFill_pages,
      mHeader, writeHeader32_pages, mZeroHeader, zeroMemWords_pages]
  · intro n
    by_cases outside : n < addr.toNat ∨ addr.toNat + alloc ≤ n
    · have leftWrite := writeBytesWasm_outside mTail (startIdx := 0) (n := n) (bytes := bytes)
        (by omega) (by
          rcases outside with h | h
          · left; omega
          · right; omega)
      have outsideTail : ¬ (addr.toNat + (headerBytes + bytes.length) ≤ n ∧
          n < addr.toNat + alloc) := by
        rcases outside with before | after <;> omega
      have leftTail : mTail.bytes n = mHeader.bytes n := by
        rw [tailByte n]
        simp [outsideTail]
      have outHeader : n < addr.toNat ∨ addr.toNat + headerBytes ≤ n := by
        rcases outside with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have leftHeader := writeHeader32_outside mem (addr := addr) (kindCode := ObjectKind.string.code)
        (aux0 := stringUtf8Marker) (aux1 := UInt32.ofNat bytes.length)
        (allocBytes := UInt32.ofNat alloc) headerFit outHeader
      have rightWrite := writeBytesWasm_outside mZeroHeader (startIdx := 0) (n := n)
        (bytes := bytes) (by omega)
        (by
          rcases outside with h | h
          · left; omega
          · right; omega)
      have rightHeader := writeHeader32_outside (zeroMemWords mem addr (alloc / 4))
        (addr := addr) (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker)
        (aux1 := UInt32.ofNat bytes.length) (allocBytes := UInt32.ofNat alloc) headerFit outHeader
      have outsideWords : n < addr.toNat ∨ addr.toNat + 4 * (alloc / 4) ≤ n := by
        rcases outside with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [words]; exact h)
      have rightZero := zeroMemWords_outside mem (addr := addr) (k := alloc / 4) (n := n)
        wordsFit outsideWords
      calc
        (writeBytesWasm mTail addr 0 bytes).bytes n = mTail.bytes n := leftWrite
        _ = mHeader.bytes n := leftTail
        _ = mem.bytes n := leftHeader
        _ = (zeroMemWords mem addr (alloc / 4)).bytes n := rightZero.symm
        _ = mZeroHeader.bytes n := rightHeader.symm
        _ = (writeBytesWasm mZeroHeader addr 0 bytes).bytes n := rightWrite.symm
    · have low : addr.toNat ≤ n := by omega
      have high : n < addr.toNat + alloc := by omega
      by_cases inHeader : n < addr.toNat + headerBytes
      · have leftWrite := writeBytesWasm_outside mTail (startIdx := 0) (n := n)
          (bytes := bytes) (by omega) (Or.inl (by omega))
        have outsideTail : ¬ (addr.toNat + (headerBytes + bytes.length) ≤ n ∧
            n < addr.toNat + alloc) := by omega
        have leftTail : mTail.bytes n = mHeader.bytes n := by
          rw [tailByte n]
          simp [outsideTail]
        have headerEq := writeHeader32_rel_eq
          (zeroMemWords mem addr (alloc / 4)) mem addr addr ObjectKind.string.code stringUtf8Marker
          (UInt32.ofNat bytes.length) (UInt32.ofNat alloc) (n - addr.toNat)
          headerFit headerFit (by omega)
        have rightWrite := writeBytesWasm_outside mZeroHeader (startIdx := 0) (n := n)
          (bytes := bytes) (by omega) (Or.inl (by omega))
        have atN : addr.toNat + (n - addr.toNat) = n := by omega
        have headerAt : mZeroHeader.bytes n = mHeader.bytes n := by
          calc
            mZeroHeader.bytes n = mZeroHeader.bytes (addr.toNat + (n - addr.toNat)) :=
              congrArg mZeroHeader.bytes atN.symm
            _ = mHeader.bytes (addr.toNat + (n - addr.toNat)) := headerEq
            _ = mHeader.bytes n := congrArg mHeader.bytes atN
        calc
          (writeBytesWasm mTail addr 0 bytes).bytes n = mTail.bytes n := leftWrite
          _ = mHeader.bytes n := leftTail
          _ = mZeroHeader.bytes n := headerAt.symm
          _ = (writeBytesWasm mZeroHeader addr 0 bytes).bytes n := rightWrite.symm
      · have afterHeader : addr.toNat + headerBytes ≤ n := by omega
        by_cases inPayload : n < addr.toNat + headerBytes + bytes.length
        · let i := n - (addr.toNat + headerBytes)
          have iLt : i < bytes.length := by dsimp [i]; omega
          have atPayload : n = addr.toNat + headerBytes + i := by dsimp [i]; omega
          have leftInside := writeBytesWasm_inside mTail (addr := addr) (startIdx := 0)
            (bytes := bytes) (i := i) (by omega) iLt
          have rightInside := writeBytesWasm_inside mZeroHeader (addr := addr) (startIdx := 0)
            (bytes := bytes) (i := i) (by omega) iLt
          rw [atPayload]
          simpa [Nat.add_assoc] using leftInside.trans rightInside.symm
        · have afterPayload : addr.toNat + headerBytes + bytes.length ≤ n := by omega
          have leftWrite := writeBytesWasm_outside mTail (startIdx := 0) (n := n)
            (bytes := bytes) (by omega) (Or.inr (by omega))
          have insideTail : addr.toNat + (headerBytes + bytes.length) ≤ n ∧
              n < addr.toNat + alloc := by omega
          have leftTail : mTail.bytes n = 0 := by
            rw [tailByte n]
            simp [insideTail]
          have rightWrite := writeBytesWasm_outside mZeroHeader (startIdx := 0) (n := n)
            (bytes := bytes) (by omega) (Or.inr (by omega))
          have rightHeader := writeHeader32_outside (zeroMemWords mem addr (alloc / 4))
            (addr := addr) (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker)
            (aux1 := UInt32.ofNat bytes.length) (allocBytes := UInt32.ofNat alloc) headerFit
            (Or.inr (by omega))
          have rightZero := zeroMemWords_inside mem (addr := addr) (k := alloc / 4) (n := n)
            wordsFit low (by rw [show 4 * (alloc / 4) = alloc by omega]; exact high)
          calc
            (writeBytesWasm mTail addr 0 bytes).bytes n = mTail.bytes n := leftWrite
            _ = 0 := leftTail
            _ = (zeroMemWords mem addr (alloc / 4)).bytes n := rightZero.symm
            _ = mZeroHeader.bytes n := rightHeader.symm
            _ = (writeBytesWasm mZeroHeader addr 0 bytes).bytes n := rightWrite.symm

end FirTalos.Linking
