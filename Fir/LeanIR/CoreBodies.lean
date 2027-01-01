module

public import Lean.Compiler.LCNF.Basic
public import Lean.Compiler.LCNF.Types
import all Init.Prelude
import all Init.Data.ToString.Name
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Init.Data.String.Substring
import all Init.Data.String.Basic
import all Init.Data.String.Slice.Pattern
import all Init.Data.Stream
import all Init.Data.Repr
import all Init.Data.Array.Subarray.Split
import all Lean.Expr
import all Lean.Compiler.LCNF.Basic
import all Lean.Compiler.LCNF.Types

/-!
# Facts that depend on definition bodies hidden by Lean core

**For Lean developers:** this file lists what FIR needs from Lean core
beyond its public interface. Each section names the definitions whose bodies
are not exposed and says why FIR needs them. An upstream `@[expose]`, or an
upstream lemma with the same statement, would let us delete the section.

**For FIR developers:** this is the place for `import all` of a Lean core
module in proofs. State the smallest rewriting lemma about the core
definition here, then use that lemma elsewhere. Statements mention only
Lean core, never FIR definitions. If a Lean update breaks a hidden body,
the failure should appear in this file.
-/

public section

namespace Fir.LeanIR.CoreBodies

open Lean
open Lean.Compiler

/-! ## LCNF projections

Hidden: `LCNF.Cases.alts`, `LCNF.Cases.discr`, `LCNF.FunDecl.value` and
`LCNF.Alt.getCode`.

These are ordinary functions because the types are mutual inductives.
Recursive functions over `LCNF.Code` need their values on constructors to
prove termination. -/

theorem cases_alts_mk {pu : LCNF.Purity} (typeName : Name) (resultType : Expr)
    (discr : FVarId) (alts : Array (LCNF.Alt pu)) :
    (LCNF.Cases.mk typeName resultType discr alts).alts = alts := by rfl

theorem cases_discr_mk {pu : LCNF.Purity} (typeName : Name) (resultType : Expr)
    (discr : FVarId) (alts : Array (LCNF.Alt pu)) :
    (LCNF.Cases.mk typeName resultType discr alts).discr = discr := by rfl

theorem funDecl_value_mk {pu : LCNF.Purity} (fvarId : FVarId) (binderName : Name)
    (params : Array (LCNF.Param pu)) (type : Expr) (value : LCNF.Code pu) :
    (LCNF.FunDecl.mk fvarId binderName params type value).value = value := by rfl

theorem alt_getCode_ctorAlt {pu : LCNF.Purity} (info : LCNF.CtorInfo)
    (code : LCNF.Code pu) (h : pu = .impure) :
    (LCNF.Alt.ctorAlt info code h).getCode = code := by rfl

theorem alt_getCode_default {pu : LCNF.Purity} (code : LCNF.Code pu) :
    (LCNF.Alt.default code).getCode = code := by rfl

theorem alt_getCode_size {pu : LCNF.Purity} (alt : LCNF.Alt pu) :
    sizeOf alt.getCode < sizeOf alt := by
  cases alt <;> simp [LCNF.Alt.getCode] <;> omega

/-! ## Constructor descriptions

Hidden: `LCNF.CtorInfo.isRef`.

A constructor without fields is a tagged number instead of a heap object.
Layout and allocation proofs need the exact test. -/

theorem ctorInfo_isRef (info : LCNF.CtorInfo) :
    info.isRef = (decide (info.size > 0) || decide (info.usize > 0) || decide (info.ssize > 0)) := by
  rfl

/-! ## Impure types

Hidden: `LCNF.ImpureType.Lean.Expr.isScalar`,
`LCNF.ImpureType.Lean.Expr.isObj` and `Expr.constName`.

The runtime model chooses the representation of a boxed value from its
impure type. The type constants themselves are exposed, but not the
functions that classify them. -/

open LCNF.ImpureType.Lean.Expr (isScalar isObj)

theorem isScalar_uint8 : isScalar LCNF.ImpureType.uint8 = true := by rfl
theorem isScalar_uint16 : isScalar LCNF.ImpureType.uint16 = true := by rfl
theorem isScalar_uint32 : isScalar LCNF.ImpureType.uint32 = true := by rfl
theorem isScalar_uint64 : isScalar LCNF.ImpureType.uint64 = true := by rfl
theorem isScalar_usize : isScalar LCNF.ImpureType.usize = true := by rfl
theorem isScalar_float32 : isScalar LCNF.ImpureType.float32 = true := by rfl
theorem isScalar_float : isScalar LCNF.ImpureType.float = true := by rfl
theorem isScalar_object : isScalar LCNF.ImpureType.object = false := by rfl
theorem isScalar_tobject : isScalar LCNF.ImpureType.tobject = false := by rfl
theorem isScalar_tagged : isScalar LCNF.ImpureType.tagged = false := by rfl
theorem isScalar_erased : isScalar LCNF.ImpureType.erased = false := by rfl
theorem isScalar_void : isScalar LCNF.ImpureType.void = false := by rfl

theorem isObj_object : isObj LCNF.ImpureType.object = true := by rfl
theorem isObj_tobject : isObj LCNF.ImpureType.tobject = true := by rfl
theorem isObj_tagged : isObj LCNF.ImpureType.tagged = true := by rfl
theorem isObj_void : isObj LCNF.ImpureType.void = true := by rfl
theorem isObj_erased : isObj LCNF.ImpureType.erased = false := by rfl

theorem constName_const (name : Name) (levels : List Level) :
    (Expr.const name levels).constName = name := by rfl

theorem boxed_cases (type : Expr) :
    LCNF.ImpureType.Lean.Expr.boxed type = LCNF.ImpureType.object ∨
      LCNF.ImpureType.Lean.Expr.boxed type = LCNF.ImpureType.tagged ∨
      LCNF.ImpureType.Lean.Expr.boxed type = LCNF.ImpureType.tobject := by
  unfold LCNF.ImpureType.Lean.Expr.boxed
  split <;> simp

/-! ## Decimal digits

Hidden: `Nat.toDigitsCore` and `Nat.toDigits`.

Generated import names end in a printed number. Proofs that these names
differ read the digits back. -/

theorem nat_toDigitsCore_zero (base n : Nat) (digits : List Char) :
    Nat.toDigitsCore base 0 n digits = digits := by rfl

theorem nat_toDigitsCore_succ (base fuel n : Nat) (digits : List Char) :
    Nat.toDigitsCore base (fuel + 1) n digits =
      if n / base = 0 then Nat.digitChar (n % base) :: digits
      else Nat.toDigitsCore base fuel (n / base) (Nat.digitChar (n % base) :: digits) := by rfl

theorem nat_toDigits_eq (base n : Nat) :
    Nat.toDigits base n = Nat.toDigitsCore base (n + 1) n [] := by rfl

/-! ## Comparing names

Hidden: `Name.beq`.

These equations let comparisons of literal names finish by computation.
The strings use `decide` because here `==` on strings elaborates to an
instance whose proofs use `Quot.sound`. -/

theorem name_beq_anonymous : (Name.anonymous == Name.anonymous) = true := by rfl

theorem name_beq_str (parent parent' : Name) (part part' : String) :
    (Name.str parent part == Name.str parent' part') =
      (decide (part = part') && parent == parent') := by rfl

/-! ## Equality of identifiers and literals

Hidden: the derived `BEq` instances of `FVarId`, `LCNF.LitValue` and
`LCNF.CtorInfo`.

Validators and lookup tables compare these values with `==`. Their proofs
need that this comparison is equality. Files that use these facts declare
them as local instances. -/

theorem fvarId_lawfulBEq : LawfulBEq FVarId where
  rfl := by
    intro x
    cases x with
    | mk name => exact (show (name == name) = true by simp)
  eq_of_beq := by
    rintro ⟨left⟩ ⟨right⟩ equal
    change (left == right) = true at equal
    exact congrArg FVarId.mk (beq_iff_eq.mp equal)

theorem litValue_lawfulBEq : LawfulBEq LCNF.LitValue where
  rfl := by intro a; cases a <;> simp [BEq.beq, LCNF.instBEqLitValue.beq]
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, LCNF.instBEqLitValue.beq]

theorem ctorInfo_lawfulBEq : LawfulBEq LCNF.CtorInfo where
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

/-! ## Arrays as streams

Hidden: `Std.Stream.next?` and `Std.toStream` on arrays, and the array
slices behind them, including `Subarray.drop`.

A loop `for x in xs, y in ys` walks `ys` as a stream. The semantics binds
parameters to arguments with such a loop. -/

theorem toStream_array {α : Type u} (xs : Array α) :
    Std.toStream xs = xs[*...*] := by rfl

theorem stream_next?_drop {α : Type u} {s : Subarray α} (h : s.start < s.stop) :
    Std.Stream.next? s =
      some (s.array[s.start]'(Nat.lt_of_lt_of_le h s.stop_le_array_size), s.drop 1) := by
  simp only [Std.Stream.next?, h, ↓reduceDIte]
  simp [Subarray.drop, Nat.min_eq_left h]
  rfl

theorem stream_pair_first {α : Type u} (v w : α) :
    Std.Stream.next? (Std.toStream #[v, w]) =
      some (v, (Std.toStream #[v, w]).drop 1) := by rfl

theorem stream_pair_second {α : Type u} (v w : α) :
    Std.Stream.next? ((Std.toStream #[v, w]).drop 1) =
      some (w, ((Std.toStream #[v, w]).drop 1).drop 1) := by rfl

/-! ## Printing names

Hidden: `Name.toString`, `Name.toStringWithToken`, `Name.toStringWithSep`,
`Name.isInaccessibleUserName` and `String.isPrefixOf`.

A name whose root starts with `#` prints without escaping. FIR uses such a
root for encoded Wasm symbols, and proves that distinct source names get
distinct symbols. -/

theorem toString_str_str_of_hash (root part : String) (hash : root.startsWith "#" = true) :
    (Name.str (.str .anonymous root) part).toString = root ++ "." ++ part := by
  have isPrefix : "#".isPrefixOf root = true := hash
  unfold Name.toString Name.toStringWithToken
  change Name.toStringWithSep "."
    (true && !(Name.str (.str .anonymous root) part).isInaccessibleUserName &&
      !(Name.str (.str .anonymous root) part).hasMacroScopes &&
      !(if Name.str (.str .anonymous root) part == `_ then true
        else ("#".isPrefixOf root || "?".isPrefixOf root)))
    (Name.str (.str .anonymous root) part) (fun _ => false) = _
  simp only [isPrefix, Bool.true_or, ite_self, Bool.not_true, Bool.and_false]
  rfl

/-- `readByte` prints as it is written. The linked test program exports this name. -/
theorem toString_readByte : (`readByte : Name).toString = "readByte" := by
  have nonempty : 0 < "readByte".utf8ByteSize := by decide
  have first : Lean.isIdFirst "readByte".front = true := by cbv
  have rest : ("readByte".toRawSubstring.drop 1).all Lean.isIdRest = true := by cbv
  have escaped : Name.escapePart "readByte" false = some "readByte" := by
    unfold Name.escapePart
    rw [dite_eq_left nonempty]
    refine ite_eq_left ?_
    exact (Bool.or_eq_true _ _).mpr (Or.inr (by rw [first, rest]; rfl))
  simp [Name.toString, Name.toStringWithToken, Name.toStringWithSep, Name.toStringWithSep.maybeEscape, escaped]

end Fir.LeanIR.CoreBodies
