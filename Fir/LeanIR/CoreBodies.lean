module

public import Lean.Compiler.LCNF.Basic
public import Lean.Compiler.LCNF.Types
import Init.Data.String.Lemmas.Search
import Init.Data.String.Lemmas.Iterate
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import all Init.Prelude
import all Init.Data.BitVec.BasicAux
import all Init.Data.ToString.Name
import all Init.Data.String.TakeDrop
import all Init.Meta.Defs
import all Init.Data.String.Substring
import all Init.Data.String.Legacy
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

Hidden: `LCNF.Cases.alts`, `LCNF.Cases.discr`, `LCNF.FunDecl.value`,
`LCNF.FunDecl.params`, `LCNF.FunDecl.type` and `LCNF.Alt.getCode`.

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

theorem funDecl_params_mk {pu : LCNF.Purity} (fvarId : FVarId) (binderName : Name)
    (params : Array (LCNF.Param pu)) (type : Expr) (value : LCNF.Code pu) :
    (LCNF.FunDecl.mk fvarId binderName params type value).params = params := by rfl

theorem funDecl_type_mk {pu : LCNF.Purity} (fvarId : FVarId) (binderName : Name)
    (params : Array (LCNF.Param pu)) (type : Expr) (value : LCNF.Code pu) :
    (LCNF.FunDecl.mk fvarId binderName params type value).type = type := by rfl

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
`Name.escapePart`, `isIdFirst`, `isIdRest`,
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

private theorem slice_all (slice : String.Slice) (p : Char → Bool)
    (all : slice.str.toList.all p = true) : slice.all p = true := by
  rw [String.Slice.all_bool_eq, List.all_eq_true]
  intro c member
  obtain ⟨pos, _, rfl⟩ := String.Slice.mem_toList_copy_iff_exists_get.mp member
  refine List.all_eq_true.mp all _ (String.mem_toList_iff_exists_get.mpr ?_)
  exact ⟨pos.str, _, String.Slice.Pos.get_eq_get_str.symm⟩

/-- An identifier of letters, digits and underscores prints as it is written. -/
theorem toString_mkSimple (s : String)
    (letter : s.toList.head?.any (fun c => c.isAlpha || c == '_') = true)
    (plain : s.toList.all (fun c => c.isAlphanum || c == '_') = true) :
    (Name.mkSimple s).toString = s := by
  have first : s.toList.head?.any isIdFirst = true := by
    cases chars : s.toList.head? with
    | none => simp [chars] at letter
    | some c =>
      rw [chars] at letter
      simp only [Option.any_some, isIdFirst, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at letter ⊢
      exact .inl letter
  have rest : s.toList.all isIdRest = true := by
    rw [List.all_eq_true] at plain ⊢
    intro c member
    have := plain c member
    simp only [isIdRest, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    rcases this with h | h <;> simp [h]
  have nonempty : 0 < s.utf8ByteSize := by
    rcases Nat.eq_zero_or_pos s.utf8ByteSize with h | h
    · rw [String.utf8ByteSize_eq_zero_iff.mp h] at first; simp at first
    · exact h
  have front : isIdFirst s.front = true := by
    cases chars : s.toList with
    | nil => simp [chars] at first
    | cons c cs => simpa [String.front, String.front?_eq, chars] using first
  have tail : (s.toRawSubstring.drop 1).all isIdRest = true := by
    unfold Substring.Raw.all Substring.Raw.toSlice?
    split
    · exact slice_all _ _ rest
    · exact slice_all _ _ (by rfl)
  have escaped : Name.escapePart s false = some s := by
    unfold Name.escapePart
    rw [dite_eq_left nonempty]
    refine ite_eq_left ?_
    exact (Bool.or_eq_true _ _).mpr (Or.inr ((Bool.and_eq_true _ _).mpr ⟨front, tail⟩))
  simp [Name.mkSimple, Name.toString, Name.toStringWithToken, Name.toStringWithSep,
    Name.toStringWithSep.maybeEscape, escaped]

/-- `readByte` prints as it is written. The linked test program exports this name. -/
theorem toString_readByte : (`readByte : Name).toString = "readByte" :=
  toString_mkSimple "readByte" (by decide) (by decide)

/-- A name of one component prints as it is written or between `«` and `»`. -/
theorem toString_simple_cases (s : String) :
    (Name.str .anonymous s).toString = s ∨
      (Name.str .anonymous s).toString = "«" ++ s ++ "»" := by
  unfold Name.toString Name.toStringWithToken
  simp only [Name.toStringWithSep, Name.toStringWithSep.maybeEscape]
  split
  · unfold Name.escapePart
    split
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr rfl
    · exact .inr rfl
  · exact .inl rfl

/-! ## Splitting strings

Hidden: `String.splitOn` and `String.splitOnAux`.

FIR reads printed names back by splitting them at the dots. -/

private theorem split_length (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    r.length + 1 ≤ (String.splitOnAux s sep b i j r).length := by
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i _ r _ =>
    change _ ≤ (List.reverse (String.Pos.Raw.extract s b i :: r)).length
    simp
  | case2 _ _ _ _ _ _ _ _ _ ih => exact Nat.le_of_succ_le ih
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih
  | case4 _ _ _ _ _ _ ih => exact ih

/-- When a text has one part, the part starts with the first character of the text. -/
private theorem split_first {s sep p : String} {c : Char} {cs : List Char}
    (text : s.toList = c :: cs) (i j : String.Pos.Raw)
    (one : String.splitOnAux s sep 0 i j [] = [p]) : ∃ rest, p.toList = c :: rest := by
  generalize hb : (0 : String.Pos.Raw) = b at one
  generalize hr : ([] : List String) = r at one
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r last =>
    subst hb hr
    have one : [String.Pos.Raw.extract s 0 i] = [p] := one
    cases one
    have size : 0 < s.utf8ByteSize := by
      rcases Nat.eq_zero_or_pos s.utf8ByteSize with zero | pos
      · rw [String.utf8ByteSize_eq_zero_iff.mp zero] at text; simp at text
      · exact pos
    have past : 0 < i.byteIdx := by
      simp only [String.Pos.Raw.atEnd, ge_iff_le, decide_eq_true_eq] at last
      exact Nat.lt_of_lt_of_le size last
    have start : (0 : String.Pos.Raw) ≠ i := by rintro rfl; exact absurd past (by simp)
    refine ⟨String.Pos.Raw.extract.go₂ cs ((0 : String.Pos.Raw) + c) i, ?_⟩
    unfold String.Pos.Raw.extract
    dsimp only
    rw [ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp past), String.toList_ofList, text]
    simp only [String.Pos.Raw.extract.go₁, ite_true, String.Pos.Raw.extract.go₂,
      ite_eq_right start]
  | case2 b i j r _ _ i' j' _ ih =>
    subst hr
    have := split_length s sep i' i' 0 [String.Pos.Raw.extract s b (i'.unoffsetBy j')]
    rw [one] at this
    simp at this
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih hb hr one
  | case4 _ _ _ _ _ _ ih => exact ih hb hr one

/-- When a text has one part between dots, the part starts with the first character. -/
theorem splitOn_dot_single {s p : String} {c : Char} {cs : List Char}
    (text : s.toList = c :: cs) (one : s.splitOn "." = [p]) :
    ∃ rest, p.toList = c :: rest := by
  unfold String.splitOn at one
  rw [ite_eq_right (by decide)] at one
  exact split_first text 0 0 one

/-! ## Names with macro scopes -/

/-- A view without macro scopes stands for its plain name. -/
theorem macroScopesView_review_nil (name imported ctx : Name) :
    (Lean.MacroScopesView.mk name imported ctx []).review = name := by rfl

/-- A view with macro scopes stands for a name that ends in its numbers. -/
theorem macroScopesView_review_cons (name imported ctx : Name) (x : Nat) (xs : List Nat) :
    ∃ base, (Lean.MacroScopesView.mk name imported ctx (x :: xs)).review =
      xs.foldl Name.mkNum (Name.mkNum base x) := ⟨_, rfl⟩

/-- The numbers of a view with macro scopes follow a part named `_hyg`. -/
theorem macroScopesView_review_hyg (name imported ctx : Name) (x : Nat) (xs : List Nat) :
    ∃ parent, (Lean.MacroScopesView.mk name imported ctx (x :: xs)).review =
      (x :: xs).foldl Name.mkNum (Name.mkStr parent "_hyg") := ⟨_, by rfl⟩

/-! ## Clamped words

Hidden: `BitVec.ofNatClamp`. -/

theorem bitVec_ofNatClamp (w n : Nat) :
    BitVec.ofNatClamp w n =
      if h : n < 2 ^ w then BitVec.ofNatLT n h
      else BitVec.ofNatLT (2 ^ w - 1) (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) := by rfl

end Fir.LeanIR.CoreBodies
