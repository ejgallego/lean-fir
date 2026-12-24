import Fir.Wasm.ABI
import Std.Data.HashSet.Lemmas

/-!
# Equality of symbolic Wasm runtime operations

The ordered runtime index uses a hash set as its membership cache. Its
keys compare entire operations, including constructor metadata, literal
values and closure descriptors.
-/

namespace Fir.Wasm

open Lean Lean.Compiler

local instance : LawfulBEq LCNF.LitValue where
  rfl := by intro a; cases a <;> simp [BEq.beq, LCNF.instBEqLitValue.beq]
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, LCNF.instBEqLitValue.beq]

local instance : LawfulBEq LCNF.CtorInfo where
  rfl := by
    intro a
    change ((a.name == a.name) && ((a.cidx == a.cidx) &&
      ((a.size == a.size) && ((a.usize == a.usize) && (a.ssize == a.ssize))))) = true
    simp
  eq_of_beq := by
    intro a b h
    change ((a.name == b.name) && ((a.cidx == b.cidx) &&
      ((a.size == b.size) && ((a.usize == b.usize) && (a.ssize == b.ssize))))) = true at h
    cases a; cases b
    simpa [Bool.and_eq_true] using h

deriving instance ReflBEq, LawfulBEq for AbiKind
deriving instance ReflBEq, LawfulBEq for RuntimeOp

instance : LawfulHashable RuntimeOp where
  hash_eq := by
    intro a b h
    have : a = b := LawfulBEq.eq_of_beq h
    subst this
    rfl

end Fir.Wasm
