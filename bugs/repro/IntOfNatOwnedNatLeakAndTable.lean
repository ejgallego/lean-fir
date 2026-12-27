import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Compiler.PrimitiveTable

/-!
Reproduces `bugs/FIR-BUG-wasm-none-int-ofnat-owned-nat-leak-and-table.md`:
1. `ResidentBigNumeric.intOfNatFunction` and `ResidentNumeric.intOfNatFunction`
   never decrement their owned `valueParam` argument.
2. `scalarPrimitives` (`PrimitiveTable.intTable` -> `leafPrimitives`) refuses
   `Int.ofNat (2^31)` when the parameter is owned (`borrow = false`), matching
   Lean 4.37.1's actual LCNF signature.
-/

open Lean Fir.LeanIR Fir.Compiler.Primitives Fir.Wasm Fir.Wasm.Emit
open Lean.Compiler.LCNF

namespace IntOfNatOwnedNatLeakAndTable

private def hasDecrement : List Instruction → Bool
  | [] => false
  | .call (.declaration n) :: rest =>
      (n == ResidentRelease.decrementOnceName) || hasDecrement rest
  | .call (.runtime (.dec ..)) :: _ => true
  | .block _ body :: rest => hasDecrement body || hasDecrement rest
  | .loop _ body :: rest => hasDecrement body || hasDecrement rest
  | .ifElse t e :: rest => hasDecrement t || hasDecrement e || hasDecrement rest
  | _ :: rest => hasDecrement rest

#guard hasDecrement ResidentBigNumeric.intOfNatFunction.body == false
#guard hasDecrement ResidentNumeric.intOfNatFunction.body == false

private def heapWithBigNat : Spec.Heap .bits32 :=
  #[{ object := .natural (2 ^ 31), rc := 1, live := true, persistent := false }]

private def ownedIntOfNatReq : Spec.Request .bits32 :=
  { name := ``Int.ofNat
    params := #[{ fvarId := ⟨`a⟩, binderName := `a, type := ImpureType.tobject, borrow := false }]
    result := .tobject
    args := #[.object (.heap 0)]
    publicIO := false
    attr := { entries := [.standard `all "lean_nat_to_int"] }
    resultMode := .owned }

#guard match scalarPrimitives.meaning ownedIntOfNatReq heapWithBigNat 0 with
  | .refuse _ => true
  | _ => false

end IntOfNatOwnedNatLeakAndTable
