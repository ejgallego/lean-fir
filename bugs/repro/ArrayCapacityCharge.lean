import Fir.Compiler.Contract

/-!
Which blocks of the emitted helpers does the contract's charge cover?
See `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`.
-/

open Fir.Compiler.Contract Fir.Wasm.Concrete

abbrev V := Fir.LeanIR.Spec.Value .bits32

/-! ## Covered since the contract counts capacity -/

/-- `ResidentArray.growCapacityBody` turns the capacity `n` of a full array into
`2 * (n + 1)`. The charge of the new array covers the block. -/
theorem push_covered (n : Nat) (xs : Array V) (size : xs.size = n + 1) :
    residentArrayAllocationBytes (2 * (n + 1)) ≤ objectBytes (.array xs) := by
  simp only [residentArrayAllocationBytes, align8, objectBytes, headerBytes, target, size]; omega

/-- `Array.mkEmpty 1000`. The request pays for the slots. -/
example : residentArrayAllocationBytes 1000 = 4032 ∧
    objectBytes (.array #[]) + reservedBytes ``Array.mkEmpty #[.erased, .tagged 1000] = 4048 := by decide

/-! ## Still open: copies of shared arrays -/

/-- A copy keeps the old capacity. Copying one element out of 1000 reserved
slots allocates all of them again, and no request pays for the copy. -/
example (x : V) : objectBytes (.array #[x]) = 56 ∧ residentArrayAllocationBytes 1000 = 4032 := by
  constructor
  · rfl
  · decide

/-- `sharedPushCapacityBody` grows a capacity of 20 to 42 for eleven elements. -/
example (xs : Array V) (size : xs.size = 11) :
    objectBytes (.array xs) < residentArrayAllocationBytes 42 := by
  simp only [objectBytes, headerBytes, size]; decide

/-! ## Still open: strings -/

/-- `ResidentString.expectedAllocationFunction`. -/
def stringBlock (capacity : Nat) : Nat := align8 (headerBytes + capacity)

/-- `String.append` reserves twice the length, and the charge counts it once. -/
theorem append_uncharged (s : String) (big : 17 ≤ s.utf8ByteSize) :
    objectBytes (.string s) < stringBlock (2 * s.utf8ByteSize) := by
  simp only [stringBlock, align8, objectBytes, headerBytes]; omega

/-- `USize.repr` reserves 20 bytes for every number. -/
example : objectBytes (.string "0") = 49 ∧ stringBlock 20 = 56 := by decide
