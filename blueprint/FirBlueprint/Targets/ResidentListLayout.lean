import FirBlueprint.Targets.ResidentListAgreement

/-! A concrete input layout from a mathematical list. Allocation here
prepares the calling memory, outside the execution of the export. -/

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete
open private constructorWords seedFrom writeCons listPointer seedFrom_represents seedFrom_pages seedFrom_before
  from FirBlueprint.Targets.ResidentListAlgorithmsWasmBytesMemory

namespace FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes

variable {xs : List Nat} {mem : Wasm.Mem} {addr : Nat}

private theorem seedFrom_after (mem : Wasm.Mem) (addr : Nat) (xs : List Nat)
    (i : Nat) (after : addr + 48 * xs.length ≤ i) :
    (seedFrom mem addr xs).bytes i = mem.bytes i := by
  induction xs generalizing mem addr with
  | nil => rfl
  | cons n xs ih =>
    rw [List.length_cons] at after
    rw [seedFrom, ih _ _ (by omega)]
    simp [writeCons, show ¬ i < addr + 48 by omega]

private def cellByte (head tail : UInt32) (off : Nat) : UInt8 :=
  let word := (constructorWords head tail)[off / 4]?.getD 0
  (word >>> UInt32.ofNat (off % 4 * 8)).toUInt8

private def nextPointer (base length idx : Nat) : UInt32 :=
  if idx + 1 < length then UInt32.ofNat (base + 48 * (idx + 1)) else 1

private theorem seedFrom_at (xs : List Nat) (mem : Wasm.Mem) (addr index off : Nat)
    (inside : index < xs.length) (byte : off < 48) :
    (seedFrom mem addr xs).bytes (addr + 48 * index + off) =
      cellByte (natWord xs[index]) (nextPointer addr xs.length index) off := by
  induction xs generalizing mem addr index with
  | nil => contradiction
  | cons n ns ih =>
    cases index with
    | zero =>
      rw [seedFrom, seedFrom_before _ _ _ _ (by omega)]
      have pointer : nextPointer addr (n :: ns).length 0 = listPointer (addr + 48) ns := by
        cases ns <;> rfl
      rw [pointer]
      simp [writeCons, byte, cellByte]
    | succ k =>
      have smaller : k < ns.length := Nat.lt_of_succ_lt_succ inside
      have pointer : nextPointer addr (n :: ns).length (k + 1) =
          nextPointer (addr + 48) ns.length k := by
        simp only [nextPointer, List.length_cons, Nat.succ_lt_succ_iff]
        rw [show addr + 48 * (k + 1 + 1) = addr + 48 + 48 * (k + 1) by omega]
      rw [seedFrom, show addr + 48 * (k + 1) + off = addr + 48 + 48 * k + off by omega,
        ih _ _ _ smaller, pointer]
      rfl

/-- Precompute one array of heads. Each byte read selects a cell directly
without traversing any of the later writes. -/
def indexedImage (mem : Wasm.Mem) (addr : Nat) (xs : List Nat) : Wasm.Mem :=
  let heads := xs.toArray
  { mem with bytes := fun i =>
      if addr ≤ i ∧ i < addr + 48 * heads.size then
        let j := (i - addr) / 48
        cellByte (natWord (heads[j]?.getD 0)) (nextPointer addr heads.size j) ((i - addr) % 48)
      else mem.bytes i }

theorem indexedImage_eq (mem : Wasm.Mem) (addr : Nat) (xs : List Nat) :
    indexedImage mem addr xs = seedFrom mem addr xs := by
  have pages : (indexedImage mem addr xs).pages = (seedFrom mem addr xs).pages :=
    (seedFrom_pages mem addr xs).symm
  have bytes : (indexedImage mem addr xs).bytes = (seedFrom mem addr xs).bytes := by
    funext i
    simp only [indexedImage, List.size_toArray, List.getElem?_toArray]
    split
    · rename_i region
      have inside : (i - addr) / 48 < xs.length := by omega
      rw [List.getElem?_eq_getElem inside]
      have atByte := seedFrom_at xs mem addr _ ((i - addr) % 48) inside (by omega)
      rw [show addr + 48 * ((i - addr) / 48) + (i - addr) % 48 = i by omega] at atByte
      exact atByte.symm
    · rename_i outside
      by_cases before : i < addr
      · exact (seedFrom_before _ _ _ i before).symm
      · exact (seedFrom_after _ _ _ i (by omega)).symm
  exact congrArg₂ Wasm.Mem.mk pages bytes

/-- A contiguous layout occupies 48 bytes per cell. The supplied interval
must be available to the caller. -/
def place? (mem : Wasm.Mem) (addr : Nat) (xs : List Nat) : Option (Wasm.Mem × UInt32) :=
  if heapBase ≤ addr ∧ addr % 8 = 0 ∧ addr + 48 * xs.length ≤ mem.pages * 65536 ∧
      addr + 48 * xs.length ≤ UInt32.size ∧ xs.all (fun n => decide (n ≤ maxImmediatePayload)) then
    some (indexedImage mem addr xs, listPointer addr xs)
  else none

/-- Reading after placement returns exactly the list supplied. Neither
the page count nor bytes outside the selected interval change. -/
theorem placement {after : Wasm.Mem} {ptr : UInt32}
    (placed : place? mem addr xs = some (after, ptr)) :
    readList? after ptr = some xs ∧ after.pages = mem.pages ∧
      ∀ i, i < addr ∨ addr + 48 * xs.length ≤ i → after.bytes i = mem.bytes i := by
  unfold place? at placed
  rw [indexedImage_eq] at placed
  split at placed
  · rename_i ok
    cases placed
    obtain ⟨base, aligned, extent, within, all⟩ := ok
    have small : ∀ n ∈ xs, n ≤ maxImmediatePayload := by simpa using all
    refine ⟨readList?_iff.mpr (seedFrom_represents xs mem addr base aligned extent within small),
      seedFrom_pages _ _ _, ?_⟩
    rintro i (before | later)
    · exact seedFrom_before _ _ _ _ before
    · exact seedFrom_after _ _ _ _ later
  · contradiction

/-- Least number of pages that fits the reserved region and the contiguous
list starting at the initial heap cursor. -/
def pagesFor (length : Nat) : Nat := (heapBase + 48 * length + 65535) / 65536

theorem pagesFor_le_iff (length pages : Nat) :
    pagesFor length ≤ pages ↔ heapBase + 48 * length ≤ pages * 65536 := by
  unfold pagesFor
  omega

theorem pagesFor_wasm32 (length : Nat) :
    pagesFor length ≤ 65536 ↔ length ≤ 89478464 := by
  rw [pagesFor_le_iff]
  unfold heapBase
  omega

/-- Use a zeroed background with the least page count. -/
def image? (xs : List Nat) : Option (Wasm.Mem × UInt32) :=
  place? (Wasm.Mem.empty (pagesFor xs.length)) heapBase xs

theorem image?_iff :
    (∃ mem ptr, image? xs = some (mem, ptr)) ↔
      xs.length ≤ 89478464 ∧ ∀ n ∈ xs, n ≤ maxImmediatePayload := by
  have room := (pagesFor_le_iff xs.length _).mp (Nat.le_refl _)
  have size : heapBase + 48 * xs.length ≤ UInt32.size ↔ xs.length ≤ 89478464 :=
    (pagesFor_le_iff xs.length 65536).symm.trans (pagesFor_wasm32 xs.length)
  simp [image?, place?, Wasm.Mem.empty, room, size, show heapBase % 8 = 0 from rfl]

theorem image_roundTrip {ptr : UInt32} (made : image? xs = some (mem, ptr)) :
    readList? mem ptr = some xs ∧ mem.pages = pagesFor xs.length ∧ mem.pages ≤ 65536 := by
  obtain ⟨read, pages, _⟩ := placement made
  change mem.pages = pagesFor xs.length at pages
  exact ⟨read, pages, pages.symm ▸ (pagesFor_wasm32 _).mpr (image?_iff.mp ⟨_, _, made⟩).1⟩

/-- Choose the binary before the list. The calling store receives a
concrete input image, and the decoded export leaves that store unchanged. -/
theorem Algorithm.contiguousAgreement (a : Algorithm) :
    ∃ bytes decoded, lowerSupported a.source = .ok a.symbolic ∧
      ResidentLinker.linkModule a.policy a.symbolic = .ok a.linked ∧
      validateModule a.linked = .ok () ∧ FirTalos.adapt a.linked = .ok a.target ∧
      ProductionBinary a bytes decoded ∧
      ∀ xs : List Nat, xs.length ≤ 89478464 → (∀ n ∈ xs, n ≤ maxImmediatePayload) →
        (a = .sum → xs.sum ≤ maxImmediatePayload) →
        ∃ mem ptr, image? xs = some (mem, ptr) ∧ mem.pages = pagesFor xs.length ∧
          a.SourceResult mem ptr xs ∧
          ∀ s : Wasm.Store Host, Wasm.TerminatesWith Wasm.HostEnv.empty decoded 0
            { s with mem } [.i32 ptr]
            (fun final out => final = { s with mem } ∧ out = [.i32 (natWord (a.result xs))]) := by
  obtain ⟨bytes, decoded, low, linked, valid, adapted, binary, agree⟩ := a.agreement
  refine ⟨bytes, decoded, low, linked, valid, adapted, binary, ?_⟩
  intro xs size small fits
  obtain ⟨mem, ptr, made⟩ := image?_iff.mpr ⟨size, small⟩
  obtain ⟨read, pages, _⟩ := image_roundTrip made
  exact ⟨mem, ptr, made, pages, a.sourceResult read fits,
    fun s => (agree { s with mem } ptr xs read fits).2⟩

end FirBlueprint.Targets.ResidentListAlgorithmsWasmBytes
