module

public import Fir.Wasm.ABI
public import Std.Data.HashSet.Lemmas
import Fir.LeanIR.CoreBodies

/-!
# Equality of symbolic Wasm runtime operations

The ordered runtime index uses a hash set as its membership cache. Its
keys compare entire operations, including constructor metadata, literal
values and closure descriptors.
-/

@[expose] public section

namespace Fir.Wasm

open Lean Lean.Compiler

local instance : LawfulBEq LCNF.LitValue := Fir.LeanIR.CoreBodies.litValue_lawfulBEq
local instance : LawfulBEq LCNF.CtorInfo := Fir.LeanIR.CoreBodies.ctorInfo_lawfulBEq

deriving instance ReflBEq, LawfulBEq for AbiKind
deriving instance ReflBEq, LawfulBEq for RuntimeOp

instance : LawfulHashable RuntimeOp where
  hash_eq := by
    intro a b h
    have : a = b := LawfulBEq.eq_of_beq h
    subst this
    rfl

end Fir.Wasm
