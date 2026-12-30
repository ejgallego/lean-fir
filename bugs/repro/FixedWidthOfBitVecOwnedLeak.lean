import Fir.Wasm.Emit.ResidentFixedWidth
import Fir.Compiler.OwnedArguments

/-!
Checks `bugs/FIR-BUG-wasm-none-fixed-width-ofbitvec-owned-leak.md`:
1. The emitted helpers for `UInt8.ofBitVec`, `UInt32.ofBitVec`, and `UInt64.ofBitVec`
   release their owned `valueParam` via `ResidentRelease.decrementOnceName`.
2. `callPrimitives` answers owned `UInt32.ofBitVec (2^31)` and `UInt64.ofBitVec (2^63 + 5)`
   (matching Lean `v4.37.1`'s `lean_uint{8,32,64}_of_nat_mk` owned-argument signature) and
   releases the heap-allocated `Nat`, whereas borrowing-only `scalarPrimitives` refuses them.
-/

open Lean Fir.LeanIR Fir.Compiler.Primitives Fir.Wasm Fir.Wasm.Emit
open Lean.Compiler.LCNF

namespace FixedWidthOfBitVecOwnedLeak

private partial def hasDecrement : List Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest =>
      (n == ResidentRelease.decrementOnceName) || hasDecrement rest
  | .call (.runtime (.dec ..)) :: _ => true
  | .block _ body :: rest => hasDecrement body || hasDecrement rest
  | .loop _ body :: rest => hasDecrement body || hasDecrement rest
  | .ifElse t e :: rest => hasDecrement t || hasDecrement e || hasDecrement rest
  | _ :: rest => hasDecrement rest

#guard hasDecrement ResidentFixedWidth.uint8OfBitVecFunction.body
#guard hasDecrement ResidentFixedWidth.uint32OfBitVecFunction.body
#guard hasDecrement ResidentFixedWidth.uint64OfBitVecFunction.body

private def heapWith32 : Spec.Heap .bits32 :=
  #[{ object := .natural (2 ^ 31), rc := 1, live := true, persistent := false }]

private def heapWith64 : Spec.Heap .bits32 :=
  #[{ object := .natural (2 ^ 63 + 5), rc := 1, live := true, persistent := false }]

private def ownedUInt32OfBitVecReq : Spec.Request .bits32 :=
  { name := ``UInt32.ofBitVec
    params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := ImpureType.tobject, borrow := false }]
    result := .scalar .uint32
    args := #[.object (.heap 0)]
    publicIO := false
    attr := { entries := [.standard `all "lean_uint32_of_nat_mk"] }
    resultMode := .owned }

private def ownedUInt64OfBitVecReq : Spec.Request .bits32 :=
  { name := ``UInt64.ofBitVec
    params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := ImpureType.tobject, borrow := false }]
    result := .scalar .uint64
    args := #[.object (.heap 0)]
    publicIO := false
    attr := { entries := [.standard `all "lean_uint64_of_nat_mk"] }
    resultMode := .owned }

#guard match scalarPrimitives.meaning ownedUInt32OfBitVecReq heapWith32 0 with
  | .refuse _ => true
  | _ => false

#guard match scalarPrimitives.meaning ownedUInt64OfBitVecReq heapWith64 0 with
  | .refuse _ => true
  | _ => false

#guard match callPrimitives.meaning ownedUInt32OfBitVecReq heapWith32 0 with
  | .ok (.scalar (.uint32 v)) heap _ none => v == UInt32.ofNat (2 ^ 31) && heap[0]?.any (!·.live)
  | _ => false

#guard match callPrimitives.meaning ownedUInt64OfBitVecReq heapWith64 0 with
  | .ok (.scalar (.uint64 v)) heap _ none => v == UInt64.ofNat (2 ^ 63 + 5) && heap[0]?.any (!·.live)
  | _ => false

end FixedWidthOfBitVecOwnedLeak
