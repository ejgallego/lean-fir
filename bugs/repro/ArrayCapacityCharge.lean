import Fir.Compiler.Contract

/-!
The contract charges an array by its size. The emitted helpers allocate by
capacity. See `bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`.
-/

open Fir.Compiler.Contract Fir.Wasm.Concrete

/-- Source growth when `Array.push` makes a new array of `n + 1` elements. -/
theorem charged (xs : Array (Fir.LeanIR.Spec.Value .bits32)) :
    objectBytes (.array xs) = 48 + 4 * xs.size := by
  simp only [objectBytes, headerBytes]; omega

/-- The block for `ResidentArray.growCapacityBody`, which turns the capacity
`n` of a full array into `2 * (n + 1)`. -/
theorem grown (n : Nat) : residentArrayAllocationBytes (2 * (n + 1)) = 40 + 8 * n := by
  simp only [residentArrayAllocationBytes, align8, headerBytes, target]; omega

/-- From five elements on, the block is larger than the charge, by an amount
that has no bound. -/
theorem uncharged (n : Nat) (big : 4 ≤ n) : 48 + 4 * (n + 1) < residentArrayAllocationBytes (2 * (n + 1)) := by
  rw [grown]; omega

/-- `Array.mkEmpty 1000` is charged like `#[]`. -/
example : objectBytes (.array #[]) = 48 ∧ residentArrayAllocationBytes 1000 = 4032 := by decide
