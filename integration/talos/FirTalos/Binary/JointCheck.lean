import FirTalos.Binary.CoreRuntimeCheck
import FirTalos.Binary.JointTheorem

/-!
# The program premises of the table contract as one check

`tableContract?` checks program and binary premises for diagnostics. A successful result carries the proof.
The two premises on the source oracle stay open.

The regression checks exercise a closure call and the distinction between declared and called imports.
The theorem is independent of these checks.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint.Check

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linking FirTalos.Linking.Joint FirTalos.Linker
open Fir.Compiler.PrimitiveSignatures (Row Declared declared? negSucc stringByte)
open FirTalos.Binary.NatDecisionContract FirTalos.Linking.NatDecision FirTalos.Linking.FixedWidthNat
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)

/-- A decision that keeps only the positive proof. -/
local notation:max "Proof" p:max => Option (PLift p)

private def check (p : Prop) [Decidable p] : Proof p := if h : p then some ⟨h⟩ else none
private def orElse {p q : Prop} (a : Proof p) (b : Unit → Proof q) : Proof (p ∨ q) :=
  match a with
  | some ⟨h⟩ => some ⟨.inl h⟩
  | none => (b ()).map fun ⟨h⟩ => ⟨.inr h⟩

private def each {α : Type} {p : α → Prop} (f : ∀ x, Proof (p x)) : (xs : List α) → Proof (∀ x ∈ xs, p x)
  | [] => some ⟨fun _ h => nomatch h⟩
  | x :: xs => do
    let ⟨h⟩ ← f x
    let ⟨t⟩ ← each f xs
    return ⟨fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (t _)⟩

/-! ## The signatures of the table -/

section
variable (m : Spec.Module) (n : Name)

/-- The external declaration of a name. -/
private structure Ext where
  d : Spec.Decl
  attr : ExternAttrData
  found : m.program.findDecl? n = some d
  ext : d.value = .extern attr
  quiet : Spec.isPanicCore n attr = false

private def ext? : Option (Ext m n) :=
  match found : m.program.findDecl? n with
  | none => none
  | some d =>
    match ext : d.value with
    | .code _ => none
    | .extern attr => if quiet : Spec.isPanicCore n attr = false then some ⟨d, attr, found, ext, quiet⟩ else none

variable {m n}

private theorem Ext.unique (e : Ext m n) {d : Spec.Decl} (found : m.program.findDecl? n = some d) : d = e.d :=
  Option.some.inj (found.symm.trans e.found)

private theorem Ext.attr_unique (e : Ext m n) {attr : ExternAttrData} (ext : e.d.value = .extern attr) :
    attr = e.attr := by
  have := ext.symm.trans e.ext
  cases this; rfl

private abbrev ty (p : Spec.Param) := ImpureType.ofExpr? p.type

variable (e : Ext m n)

private def fixed? : Proof (Fixed.Typed m n) :=
  let _ : Decidable (SupportedWidth n) := by unfold SupportedWidth; infer_instance
  if width : SupportedWidth n then
    match made : LinkerFixedWidth.emittedHelper n with
    | none => none
    | some f =>
      let _ : Decidable (DeclSignature e.d f) := by unfold DeclSignature; infer_instance
      if sig : DeclSignature e.d f then
        some ⟨e.d, e.attr, e.found, e.ext, width, e.quiet, fun g made' => by
          cases made.symm.trans made'; exact sig⟩
      else none
  else none

private def isDecision? : Proof (IsNatDecisionDecl n) :=
  let kinds : List DecisionKind := [.eq, .lt, .le]
  kinds.findSome? fun k =>
    if h : n = natDecisionDecl k then some ⟨.inl ⟨k, h⟩⟩
    else if h : n = intDecisionDecl k then some ⟨.inr ⟨k, h⟩⟩ else none

private def decision? : Proof (Decision.Typed m n) := do
  let ⟨name⟩ ← isDecision? (n := n)
  let ⟨a⟩ ← check (e.d.params.toList.map ty = [some .tobject, some .tobject])
  let ⟨b⟩ ← check (e.d.params.toList.all (·.borrow) = true)
  let ⟨c⟩ ← check (ImpureType.ofExpr? e.d.type = some (.scalar .uint8))
  return ⟨name, fun d found attr ext => by
    cases e.unique found; cases e.attr_unique ext; exact ⟨e.quiet, name, a, b, c⟩⟩

private def arraySize? : Proof (ArraySize.Typed m n) := do
  let ⟨name⟩ ← check (n = `Array.size)
  match ps : e.d.params with
  | #[a, p] =>
    let ⟨h⟩ ← check (ty a = some .erased ∧ p.borrow = true ∧ ImpureType.ofExpr? e.d.type = some .tagged)
    return ⟨name, e.d, e.attr, a, p, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def arrayUsize? : Proof (ArrayRead.UsizeTyped m n) := do
  let ⟨name⟩ ← check (n = `Array.usize)
  match ps : e.d.params with
  | #[a, p] =>
    let ⟨h⟩ ← check (ty a = some .erased ∧ p.borrow = true ∧ ImpureType.ofExpr? e.d.type = some (.scalar .usize))
    return ⟨name, e.d, e.attr, a, p, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

/-- The four reads of an array element have the same shape. -/
private def element? (name : Name) (index : ImpureType) : Proof (n = name ∧ ∃ d attr a arr idx prf,
    m.program.findDecl? n = some d ∧ d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧
    d.params = #[a, arr, idx, prf] ∧ ImpureType.ofExpr? a.type = some .erased ∧ arr.borrow = true ∧
    ImpureType.ofExpr? idx.type = some index ∧ ImpureType.ofExpr? prf.type = some .erased ∧
    ImpureType.ofExpr? d.type = some .tobject) := do
  let ⟨name⟩ ← check (n = name)
  match ps : e.d.params with
  | #[a, arr, idx, prf] =>
    let ⟨h⟩ ← check (ty a = some .erased ∧ arr.borrow = true ∧ ty idx = some index ∧ ty prf = some .erased ∧
      ImpureType.ofExpr? e.d.type = some .tobject)
    return ⟨name, e.d, e.attr, a, arr, idx, prf, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def stringCmp? : Proof (StringRead.StringCmpTyped m n) := do
  let ⟨name⟩ ← check (n = ``String.compare ∨ n = ``String.decEq ∨ n = ``String.decidableLT)
  match ps : e.d.params with
  | #[a, b] =>
    let ⟨h⟩ ← check (a.borrow = true ∧ b.borrow = true ∧ ImpureType.ofExpr? e.d.type = some (.scalar .uint8))
    return ⟨name, e.d, e.attr, a, b, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def posRaw? : Proof (StringPosRaw.ReadTyped m n) := do
  let ⟨name⟩ ← check (n = ``String.Pos.Raw.get ∨ n = ``String.Pos.Raw.isValid)
  let ⟨a⟩ ← check (e.d.params.toList.map ty = [some .object, some .tobject])
  let ⟨b⟩ ← check (e.d.params.toList.all (·.borrow) = true)
  let ⟨c⟩ ← check (ImpureType.ofExpr? e.d.type =
    some (if n = ``String.Pos.Raw.get then .scalar .uint32 else .scalar .uint8))
  return ⟨name, fun d found attr ext => by
    cases e.unique found; cases e.attr_unique ext; exact ⟨e.quiet, a, b, c⟩⟩

private def objects? (k : Nat) : Proof (∃ d attr, m.program.findDecl? n = some d ∧ d.value = .extern attr ∧
    Spec.isPanicCore n attr = false ∧
    d.params.toList.map (fun p => ImpureType.ofExpr? p.type) = List.replicate k (some .tobject) ∧
    d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? d.type = some .tobject) := do
  let ⟨h⟩ ← check (e.d.params.toList.map ty = List.replicate k (some .tobject) ∧
    e.d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? e.d.type = some .tobject)
  return ⟨e.d, e.attr, e.found, e.ext, e.quiet, h⟩

private def byteUget? : Proof (StringRead.ByteArrayUgetTyped m n) := do
  let ⟨name⟩ ← check (n = ``ByteArray.uget)
  match ps : e.d.params with
  | #[a, b, c] =>
    let ⟨h⟩ ← check (a.borrow = true ∧ ty b = some (.scalar .usize) ∧ ty c = some .erased ∧
      ImpureType.ofExpr? e.d.type = some (.scalar .uint8))
    return ⟨name, e.d, e.attr, a, b, c, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def fromNat? (k : NonAllocNatConv) : Proof (FixedWidthNat.NonAllocTyped m n) := do
  let ⟨name⟩ ← check (k.declName = n)
  let ⟨r⟩ ← check (ImpureType.ofExpr? e.d.type = some (.scalar k.resultScalar))
  if proof : k.hasProof = true then
    match ps : e.d.params with
    | #[a, b] =>
      let ⟨h⟩ ← check (ty a = some .tobject ∧ a.borrow = true ∧ ty b = some .erased)
      return ⟨k, name, e.d, e.attr, e.found, e.ext, e.quiet, by rw [if_pos proof]; exact ⟨a, b, ps, h⟩, r⟩
    | _ => none
  else
    match ps : e.d.params with
    | #[a] =>
      let ⟨h⟩ ← check (ty a = some .tobject ∧ a.borrow = true)
      return ⟨k, name, e.d, e.attr, e.found, e.ext, e.quiet, by rw [if_neg proof]; exact ⟨a, ps, h⟩, r⟩
    | _ => none

private def toNat? (k : AllocNatConv) : Proof (FixedWidthNat.AllocTyped m n) := do
  let ⟨name⟩ ← check (k.declName = n)
  match ps : e.d.params with
  | #[a] =>
    let ⟨h⟩ ← check (ty a = some (.scalar (FixedWidthNat.allocParamScalar k)) ∧
      ImpureType.ofExpr? e.d.type = some .tobject)
    return ⟨k, name, e.d, e.attr, a, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def int? (op : IntArith.CleanIntOp) : Proof (IntArith.CleanIntTyped m n) := do
  let ⟨name⟩ ← check (n = op.declName)
  if one : op.isUnary = true then
    let ⟨h⟩ ← objects? e 1
    return ⟨op, name, by rw [if_pos one]; exact h⟩
  else
    let ⟨h⟩ ← objects? e 2
    return ⟨op, name, by rw [if_neg one]; exact h⟩

private def stringSize? : Proof (StringSize.StringSizeTyped m n) := do
  let ⟨name⟩ ← check (n = ``String.utf8ByteSize ∨ n = ``String.length)
  match ps : e.d.params with
  | #[a] =>
    let ⟨h⟩ ← check (a.borrow = true ∧ ImpureType.ofExpr? e.d.type = some .tagged)
    return ⟨name, e.d, e.attr, a, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def byteArraySize? : Proof (ByteArraySize.ByteArraySizeTyped m n) := do
  let ⟨name⟩ ← check (n = ``ByteArray.size)
  match ps : e.d.params with
  | #[a] =>
    let ⟨h⟩ ← check (a.borrow = true ∧ ImpureType.ofExpr? e.d.type = some .tagged)
    return ⟨name, e.d, e.attr, a, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def byteAt? (name : Name) : Proof (n = name ∧ ∃ d attr p0 p1 p2, m.program.findDecl? n = some d ∧
    d.value = .extern attr ∧ Spec.isPanicCore n attr = false ∧ d.params = #[p0, p1, p2] ∧ p0.borrow = true ∧
    p1.borrow = true ∧ ImpureType.ofExpr? p2.type = some .erased ∧
    ImpureType.ofExpr? d.type = some (.scalar .uint8)) := do
  let ⟨name⟩ ← check (n = name)
  match ps : e.d.params with
  | #[a, b, c] =>
    let ⟨h⟩ ← check (a.borrow = true ∧ b.borrow = true ∧ ty c = some .erased ∧
      ImpureType.ofExpr? e.d.type = some (.scalar .uint8))
    return ⟨name, e.d, e.attr, a, b, c, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def posAlloc? (name : Name) (args : List (Option ImpureType)) (out : ImpureType) :
    Proof (n = name ∧ ∀ d, m.program.findDecl? n = some d → ∀ attr, d.value = .extern attr →
      Spec.isPanicCore n attr = false ∧ d.params.toList.map ty = args ∧
      d.params.toList.all (·.borrow) = true ∧ ImpureType.ofExpr? d.type = some out) := do
  let ⟨name⟩ ← check (n = name)
  let ⟨a⟩ ← check (e.d.params.toList.map ty = args)
  let ⟨b⟩ ← check (e.d.params.toList.all (·.borrow) = true)
  let ⟨c⟩ ← check (ImpureType.ofExpr? e.d.type = some out)
  return ⟨name, fun d found attr ext => by
    cases e.unique found; cases e.attr_unique ext; exact ⟨e.quiet, a, b, c⟩⟩

private def usizeRepr? : Proof (USizeRepr.USizeReprTyped m n) := do
  let ⟨name⟩ ← check (n = ``USize.repr)
  match ps : e.d.params with
  | #[a] =>
    let ⟨h⟩ ← check (ty a = some (.scalar .usize) ∧ ImpureType.ofExpr? e.d.type = some .object)
    return ⟨name, e.d, e.attr, a, e.found, e.ext, e.quiet, ps, h⟩
  | _ => none

private def float? : Proof (Floats.Covers (fun _ => True) m n) :=
  match FloatPrimitives.find? n with
  | none => none
  | some op =>
    if name : n = op.entry.name then
      let _ : Decidable (DeclSignature e.d (ResidentFloat.helper op)) := by
        unfold DeclSignature; infer_instance
      if sig : DeclSignature e.d (ResidentFloat.helper op) then
        some ⟨op, name, trivial, e.d, e.attr, name ▸ e.found, e.ext, name ▸ e.quiet, sig⟩
      else none
    else none

variable (m n)

/-- The table covers an external declaration. The order is that of `All.entry`. -/
def covers? : Proof (All.entry.covers m (.declaration n)) := do
  let e ← ext? m n
  let some' {p : Name → Prop} (x : Proof (p n)) : Proof (∃ k, CallTarget.declaration n = .declaration k ∧ p k) :=
    x.map fun ⟨h⟩ => ⟨n, rfl, h⟩
  let reads := orElse (orElse (orElse (some' (arraySize? e)) fun _ => some' (arrayUsize? e))
    fun _ => some' (element? e `Array.ugetBorrowed (.scalar .usize))) fun _ => some' (element? e `Array.uget (.scalar .usize))
  let named {p : Prop} (name : Name) (signature : Unit → Proof p) : Proof (n = name ∧ p) := do
    let ⟨eq⟩ ← check (n = name)
    let ⟨proof⟩ ← signature ()
    return ⟨eq, proof⟩
  let sums := orElse (some' (p := Add.Typed m) (named ``Nat.add fun _ => objects? e 2))
    fun _ => some' (p := NatAddSub.Sub.Typed m) (named ``Nat.sub fun _ => objects? e 2)
  let first := orElse (orElse (orElse (orElse (orElse (some' (p := Fixed.Typed m) (fixed? e))
    fun _ => some' (p := Decision.Typed m) (decision? e)) fun _ => reads) fun _ => some' (stringCmp? e))
    fun _ => some' (posRaw? e)) fun _ => sums
  let conversions := orElse (some' (p := FixedWidthNat.NonAllocTyped m) ([.uint8OfNat, .uint8OfNatLT, .uint16OfNat,
      .uint32OfNat, .uint32OfNatLT, .uint64OfNat, .uint64OfNatLT, .usizeOfNat,
      .usizeOfNatLT].findSome? (fromNat? e)))
    fun _ => some' (p := FixedWidthNat.AllocTyped m) ([.uint32ToNat, .uint64ToNat, .usizeToNat].findSome? (toNat? e))
  let internal := orElse (some' (element? e `Array.getInternalBorrowed .tobject))
    fun _ => some' (element? e `Array.getInternal .tobject)
  let bytes := orElse (some' (byteAt? e ``ByteArray.get)) fun _ => some' (byteArraySize? e)
  let row (r : Row) : Proof (n = r.name ∧ Declared m r) := do
    let ⟨a⟩ ← check (n = r.name); let ⟨h⟩ ← declared? m r; return ⟨a, h⟩
  let bitwise := orElse (orElse (orElse
    (some' (p := NatBitwise.Log2.Typed m) (named ``Nat.log2 fun _ => objects? e 1))
    fun _ => some' (p := NatBitwise.Land.Typed m) (named ``Nat.land fun _ => objects? e 2))
    fun _ => some' (p := NatBitwise.Lor.Typed m) (named ``Nat.lor fun _ => objects? e 2))
    fun _ => some' (p := NatBitwise.ShiftRight.Typed m) (named ``Nat.shiftRight fun _ => objects? e 2)
  let cursor (name : Name) := posAlloc? e name [some .object, some .tobject] .tobject
  let move := orElse (some' (cursor ``String.Pos.Raw.next)) fun _ => some' (cursor ``String.Pos.Raw.prev)
  let extract := posAlloc? e ``String.Pos.Raw.extract [some .object, some .tobject, some .tobject] .object
  let bitwiseAndStrings := orElse (orElse (orElse bitwise fun _ => move)
    fun _ => some' extract) fun _ => orElse (some' (usizeRepr? e))
      fun _ => some' (p := Platform.Typed m) (row Platform.row)
  let smallToNat : Proof (SmallToNat.Typed m n) :=
    ([SmallToNat.Op.uint8ToNat, .uint8ToBitVec, .uint16ToNat] : List SmallToNat.Op).findSome?
      fun op => (row op.row).map fun ⟨h⟩ => ⟨op, h⟩
  let natDivMod := orElse (some' (p := NatDiv.Typed m) (named ``Nat.div fun _ => objects? e 2))
    fun _ => some' (p := NatMod.Typed m) (named ``Nat.mod fun _ => objects? e 2)
  let natDivModPow := orElse natDivMod
    fun _ => some' (p := NatPow.Pow.Typed m) (named ``Nat.pow fun _ => objects? e 2)
  let floatsAndMul := orElse (orElse (orElse (orElse (orElse (orElse
    (some' (p := Floats.Covers (fun _ => True) m) (float? e))
    fun _ => some' (p := NatMul.Mul.Typed m) (named ``Nat.mul fun _ => objects? e 2))
    fun _ => some' (p := UInt32DecEq.UInt32DecEqTyped m) (row UInt32DecEq.uint32DecEqRow))
    fun _ => some' (p := SmallToNat.Typed m) smallToNat)
    fun _ => some' (p := NatShiftLeft.ShiftLeft.Typed m) (named ``Nat.shiftLeft fun _ => objects? e 2))
    fun _ => some' (p := IntMul.IntMul.Typed m) (named ``Int.mul fun _ => objects? e 2))
    fun _ => natDivModPow
  let erasedBorrow := e.d.params[0]?.any (·.borrow)
  let alloc (_ : Unit) : Proof (ArrayAlloc.ArrayAllocTyped m n) := do
    let ⟨yes⟩ ← check (isArrayAlloc n = true)
    let ⟨decl⟩ ← declared? m (ArrayAlloc.allocRow n erasedBorrow)
    return ⟨ArrayAlloc.arrayAllocTyped_iff.mpr ⟨isArrayAlloc_iff.mp yes, erasedBorrow, decl⟩⟩
  let push (_ : Unit) : Proof (ArrayWrite.ArrayPushTyped m n) := do
    let ⟨typed⟩ ← row (ArrayWrite.pushRow erasedBorrow)
    return ⟨typed.1, erasedBorrow, typed.2⟩
  let ofBitVec : Proof (OfBitVec.OfBitVecTyped m n) :=
    ([OfBitVec.Op.uint8, .uint32, .uint64] : List OfBitVec.Op).findSome?
      fun op => (row op.row).map fun ⟨h⟩ => ⟨op, h⟩
  let byteArrayWrites := orElse (orElse (some' (row ByteArrayEmpty.byteArrayEmptyRow))
    fun _ => some' (row ByteArrayPush.byteArrayPushRow))
    fun _ => some' (row ByteArrayCopySlice.byteArrayCopySliceRow)
  let owned := orElse (orElse (some' (row negSucc)) fun _ => some' (row stringByte))
    fun _ => orElse (orElse (some' (row IntOfNat.intOfNatRow)) fun _ => some' ofBitVec)
      fun _ => orElse (orElse (some' (alloc ())) fun _ => some' (push ()))
        fun _ => byteArrayWrites
  let initial := orElse (orElse (orElse (orElse (orElse (orElse first fun _ => some' (byteUget? e)) fun _ => conversions)
    fun _ => some' (p := IntArith.CleanIntTyped m) ([.natAbs, .neg, .add, .sub].findSome? (int? e)))
    fun _ => internal) fun _ => some' (stringSize? e)) fun _ => bytes
  let lent := orElse (orElse initial fun _ => bitwiseAndStrings) fun _ => floatsAndMul
  let ⟨h⟩ ← orElse lent fun _ => owned
  return ⟨h⟩
end

/-! ## Signature checks for the additional borrowing and owned rows -/

section
open Lean.Compiler.LCNF.ImpureType (erased object tobject tagged usize uint8 uint16 uint32 uint64 float)

private def checksSignature (n : Name) (types : List Expr) (result : Expr)
    (borrow := true) : Bool :=
  let ps := types.toArray.mapIdx fun i ty =>
    (⟨⟨.num `x i⟩, .num `x i, ty, borrow⟩ : Spec.Param)
  let d : Spec.Decl :=
    { name := n, params := ps, levelParams := [], type := result, inlineAttr? := none, value := .extern ⟨[]⟩ }
  let m := Spec.Module.ofProgram ⟨#[d]⟩ (fun _ => {publicIO := false})
  (covers? m n).isSome

#guard checksSignature ``Nat.log2 [tobject] tobject
#guard [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.land, ``Nat.lor, ``Nat.shiftRight,
    ``Nat.shiftLeft, ``Int.mul, ``Nat.div, ``Nat.mod, ``Nat.pow].all fun n =>
  checksSignature n [tobject, tobject] tobject
#guard [``String.Pos.Raw.next, ``String.Pos.Raw.prev].all fun n =>
  checksSignature n [object, tobject] tobject
#guard checksSignature ``String.Pos.Raw.extract [object, tobject, tobject] object
#guard checksSignature ``USize.repr [usize] object
#guard !(checksSignature `System.Platform.getNumBits [tagged] tobject)
#guard !(checksSignature `System.Platform.getNumBits [tobject] tobject false)
#guard !(checksSignature `System.Platform.getNumBits [tagged] tagged false)
#guard [``UInt64.toFloat, `Float.ofModel, ``Float.ofBits].all fun n =>
  checksSignature n [uint64] float
#guard [``Float.add, ``Float.sub, ``Float.mul, ``Float.div].all fun n =>
  checksSignature n [float, float] float
#guard [``Float.neg, ``Float.abs, ``Float.sqrt, ``Float.floor, ``Float.round].all fun n =>
  checksSignature n [float] float
#guard [``Float.beq, ``Float.decLt, ``Float.decLe].all fun n =>
  checksSignature n [float, float] uint8
#guard checksSignature ``Float.toUInt64 [float] uint64
#guard checksSignature ``UInt32.decEq [uint32, uint32] uint8 false
#guard checksSignature ``UInt8.toNat [uint8] tagged false
#guard checksSignature ``UInt8.toBitVec [uint8] tobject false
#guard checksSignature ``UInt16.toNat [uint16] tagged false
#guard checksSignature ``Int.ofNat [tobject] tobject false
#guard checksSignature ``UInt8.ofBitVec [tobject] uint8 false
#guard checksSignature ``UInt32.ofBitVec [tobject] uint32 false
#guard checksSignature ``UInt64.ofBitVec [tobject] uint64 false
#guard [``Array.mkEmpty, ``Array.emptyWithCapacity].all fun n =>
  checksSignature n [erased, tobject] object &&
  !(checksSignature n [erased, tobject] object false) &&
  !(checksSignature n [object, tobject] object) &&
  !(checksSignature n [erased, tobject] tobject)
#guard checksSignature ``Array.push [erased, object, tobject] object false
#guard !(checksSignature ``Array.push [erased, object, tobject] object)
#guard !(checksSignature ``Array.push [object, object, tobject] object false)
#guard checksSignature ``ByteArray.emptyWithCapacity [tobject] object
#guard !(checksSignature ``ByteArray.emptyWithCapacity [tobject] object false)
#guard !(checksSignature ``ByteArray.emptyWithCapacity [tobject] tobject)
#guard checksSignature ``ByteArray.push [object, uint8] object false
#guard !(checksSignature ``ByteArray.push [object, uint8] object)
#guard !(checksSignature ``ByteArray.push [object, uint8] tobject false)
#guard !(checksSignature ``ByteArray.copySlice [object, tobject, object, tobject, tobject, uint8] object true)
#guard !(checksSignature ``ByteArray.copySlice [object, tobject, object, tobject, tobject, uint8] object false)
#guard !(checksSignature ``Nat.log2 [tobject, tobject] tobject)
#guard !(checksSignature ``Nat.mul [tobject, tobject] tobject false)
#guard !(checksSignature ``Nat.mul [tobject] tobject)
#guard !(checksSignature ``Nat.div [tobject, tobject] tobject false)
#guard !(checksSignature ``Nat.div [tobject] tobject)
#guard !(checksSignature ``Nat.mod [tobject, tobject] tobject false)
#guard !(checksSignature ``Nat.mod [tobject] tobject)
#guard !(checksSignature ``Nat.pow [tobject, tobject] tobject false)
#guard !(checksSignature ``Nat.pow [tobject] tobject)
#guard !(checksSignature ``Nat.land [tobject, tobject] tobject false)
#guard !(checksSignature ``String.Pos.Raw.next [object, tobject] tobject false)
#guard !(checksSignature ``String.Pos.Raw.extract [object, tobject] object)
#guard !(checksSignature ``USize.repr [usize] tobject)
#guard !(checksSignature ``Float.add [float] float)
#guard !(checksSignature ``Float.beq [float, float] float)
#guard !(checksSignature ``Float.toUInt64 [uint64] float)
#guard !(checksSignature ``UInt64.toFloat [float] float)
#guard !(checksSignature ``UInt32.decEq [uint32, uint32] uint8 true)
#guard !(checksSignature ``UInt32.decEq [uint32] uint8 false)
#guard !(checksSignature ``UInt32.decEq [uint32, uint32] uint32 false)
#guard !(checksSignature ``UInt8.toNat [uint8] tagged true)
#guard !(checksSignature ``UInt8.toNat [uint8] tobject false)
#guard !(checksSignature ``UInt8.toBitVec [uint8] tagged false)
#guard !(checksSignature ``UInt8.toBitVec [uint8] tobject true)
#guard !(checksSignature ``UInt16.toNat [uint16] tagged true)
#guard !(checksSignature ``UInt16.toNat [uint8] tagged false)
#guard !(checksSignature ``Int.ofNat [tobject] tobject true)
#guard !(checksSignature ``Int.ofNat [tobject, tobject] tobject false)
#guard !(checksSignature ``UInt8.ofBitVec [tobject] uint8 true)
#guard !(checksSignature ``UInt8.ofBitVec [tobject] uint32 false)
#guard !(checksSignature ``UInt8.ofBitVec [tobject, erased] uint8 false)
#guard !(checksSignature ``UInt32.ofBitVec [tobject] uint32 true)
#guard !(checksSignature ``UInt32.ofBitVec [tobject] uint8 false)
#guard !(checksSignature ``UInt32.ofBitVec [tobject, erased] uint32 false)
#guard !(checksSignature ``UInt64.ofBitVec [tobject] uint64 true)
#guard !(checksSignature ``UInt64.ofBitVec [tobject] uint32 false)
#guard !(checksSignature ``UInt64.ofBitVec [tobject, erased] uint64 false)

end

/-! ## The whole check -/

private def import? (mod : Spec.Module) (source : FwModule) (i : Fir.Wasm.Import) :
    Proof ((∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∨
      (All.entry.covers mod (targetOf source i) ∨ (ClosureEntry.pair callHost).covers (targetOf source i))) :=
  match key : i.key with
  | .external n => (covers? mod n).map fun ⟨h⟩ => ⟨.inr (.inl (by unfold targetOf; rw [key]; exact h))⟩
  | .runtime op =>
    if core : coreOrCache op = true then some ⟨.inl ⟨op, rfl, (coreOrCache_iff op).mp core⟩⟩
    else
      let op' := Renaming.renOp (BinaryNames.reference source) op
      if closure : ResidentRuntime.supportsClosureProjection op' = true ∨ ResidentRuntime.isClosureMatch op' = true then
        some ⟨.inr (.inr ⟨op', by unfold targetOf; rw [key], closure⟩)⟩
      else none

/-- Lowering retains unused externals. Only require a helper for a row that
a function of the routed module calls, as in `ImportsCovered`. -/
private def imports? (mod : Spec.Module) (entries : Array Name) (source : FwModule) :
    Proof (ImportsCovered (fun m t => All.entry.covers m t ∨ ClosureCall t) mod entries source) := do
  -- Defer routing until the first uncovered row and share the call list.
  let used : Thunk (Option (List CallTarget)) := Thunk.mk fun _ => do
    let before ← (CachedExport.route (prepare source) (entries.map Fir.Wasm.Symbol.binaryName)).toOption
    return before.functions.toList.flatMap fun f => targets f.body
  let ⟨rows⟩ ← each (fun i => orElse (import? mod source i) fun _ =>
    check (used.get.any (fun ts => !ts.contains (targetOf source i)) = true)) source.imports.toList
  return ⟨fun R eq i mem called => by
    refine (rows i (Array.mem_toList_iff.mpr mem)).elim id (fun unused => False.elim ?_)
    obtain ⟨f, member, hit⟩ := called
    simp [used, Thunk.get, eq, Except.toOption, Option.any] at unused
    exact unused f member hit⟩

private def private? (mod : Spec.Module) : Proof (PrivatePrimitives mod) := do
  let ⟨h⟩ ← each (p := fun d => ∀ attr, d.value = .extern attr → Spec.isPanicCore d.name attr = false →
      (mod.metaOf d.name).publicIO = false)
    (fun d => match value : d.value with
      | .code _ => some ⟨fun _ e => by cases e⟩
      | .extern a => if io : Spec.isPanicCore d.name a = false → (mod.metaOf d.name).publicIO = false then
          some ⟨fun _ e quiet => by cases e; exact io quiet⟩ else none)
    mod.program.decls.toList
  return ⟨fun f d found attr ext => by
    have name : d.name = f := by simpa [Program.findDecl?] using Array.find?_some found
    subst name
    exact h d (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)) attr ext⟩

/-- The externals that a run can enter are in the table, and no import has a name of one part. -/
private def externals? (mod : Spec.Module) (entry : Name) (source : FwModule) :
    Proof (InScope (All.entry.scope mod) mod entry source) := do
  let constants := mod.program.decls.toList.filter fun d => d.params.isEmpty
  let reached n := (Unrefined.entered mod entry).contains n || constants.any fun d => (Unrefined.entered mod d.name).contains n
  let ⟨h⟩ ← each (p := fun d => ∀ attr, d.value = .extern attr → reached d.name = true → All.entry.scope mod d.name)
    (fun d => match value : d.value with
      | .code _ => some ⟨fun _ e => by cases e⟩
      | .extern _ => if hit : reached d.name = true then (covers? mod d.name).map fun ⟨c⟩ => ⟨fun _ _ _ => c⟩
          else some ⟨fun _ _ yes => absurd yes hit⟩)
    mod.program.decls.toList
  let ⟨names⟩ ← each (p := fun n => ¬ ExternalNames.Flat n)
    (fun n => match n with
      | .str .anonymous _ => none
      | .anonymous => some ⟨fun ⟨_, e⟩ => by cases e⟩
      | .num _ _ => some ⟨fun ⟨_, e⟩ => by cases e⟩
      | .str (.str _ _) _ => some ⟨fun ⟨_, e⟩ => by cases e⟩
      | .str (.num _ _) _ => some ⟨fun ⟨_, e⟩ => by cases e⟩)
    (Renaming.externals source)
  return ⟨⟨fun n ⟨d, found, attr, ext⟩ enters => by
    have name : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
    subst name
    refine h d (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)) attr ext ?_
    rcases enters with mem | ⟨c, e, at_, bare, mem⟩
    · simp [reached, mem]
    · have same : e.name = c := by simpa [Program.findDecl?] using Array.find?_some at_
      subst same
      have here : e ∈ constants := by
        simp [constants, bare, Array.mem_of_find?_eq_some at_]
      simp only [reached, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨e, here, by simpa using mem⟩, names⟩⟩

/-- A compiled entry with its contract, for every source oracle that agrees with the table. -/
structure Covered (mod : Spec.Module) (entries : Array Name) (entry : Name) where
  artifact : CompiledArtifact typedBinaryBackend mod.program entries entry
  contract : ∀ src, Spec.ExternalOracle.Admissible mod src → Interprets mod callPrimitives src →
    ∀ tgt, MeetsContract binaryModel artifact src tgt

/-- Compile the program and decide the premises of `tableContract`. The error names the first premise that fails. -/
def tableContract? (mod : Spec.Module) (entries : Array Name) (entry : Name) : Except String (Covered mod entries entry) :=
  let need {p : Prop} (what : String) : Proof p → Except String (PLift p)
    | some h => .ok h
    | none => .error what
  if accepted : accepts mod entry = true then
    match compiled : typedBinaryBackend.compile mod.program entries with
    | .error _ => .error "compile"
    | .ok art =>
      match exported : typedBinaryBackend.lookupExport art entry with
      | none => .error "export"
      | some (symbol, abi) => do
        let ⟨priv⟩ ← need "private" (private? mod)
        let ⟨externals⟩ ← need "externals" (externals? mod entry art.source)
        let ⟨imports⟩ ← need "imports" (imports? mod entries art.source)
        return ⟨⟨art, symbol, abi, compiled, exported⟩, fun _ admissible agrees _ =>
          tableContract _ (accepted_of_accepts accepted) priv admissible agrees externals
            imports (warmUnchanged _ _)⟩
  else .error "accepted"

-- Test the actual impure signature through compilation and the joint table.
run_cmd Elab.Command.liftCoreM do
  let some sig ← LCNF.getImpureSignature? `System.Platform.getNumBits
    | throwError "missing platform signature"
  let m := Spec.Module.ofProgram (InventoryProbes.singleCall sig) (fun _ => { publicIO := false })
  match tableContract? m #[`caller] `caller with
  | .error msg => throwError "getNumBits failed the table contract at {msg}"
  | .ok ⟨compiled, _⟩ =>
    unless compiled.artifact.source.imports.any (·.declaration? == some sig.name) do
      throwError "the platform probe did not exercise the import"

/-! ## A program that creates and applies a closure -/

open Lean.Compiler.LCNF.ImpureType (object tobject)

private def v (n : Name) : FVarId := ⟨n⟩
private def param (n : Name) (t : Expr) : Spec.Param := ⟨v n, n, t, false⟩
private def decl (n : Name) (ps : Array Spec.Param) (body : Spec.Code) : Spec.Decl :=
  { name := n, params := ps, levelParams := [], type := tobject, inlineAttr? := none, value := .code body }

/-- The function of the closure drops its first argument and returns the second one. -/
private def second := decl `second #[param `x tobject, param `y tobject]
  (.dec (v `x) 1 true false none (.return (v `y)))
/-- `entry x y = (second x) y`, where `second x` is a closure. -/
private def entry := decl `entry #[param `x tobject, param `y tobject]
  (.let ⟨v `k, `k, object, .pap `second #[.fvar (v `x)]⟩
    (.let ⟨v `r, `r, tobject, .fvar (v `k) #[.fvar (v `y)]⟩ (.return (v `r))))
private def mod := Spec.Module.ofProgram ⟨#[second, entry]⟩

#guard match tableContract? mod #[`entry] `entry with
  | .error _ => false
  | .ok ⟨compiled, _⟩ =>
    let uses (p : RuntimeOp → Bool) := compiled.artifact.source.imports.any fun i =>
      match i.key with | .runtime op => p op | .external _ => false
    uses (fun | .partialApply .. => true | _ => false) && uses ResidentRuntime.isClosureMatch
-- The check without closures refuses it.
#guard !(Spec.checkTier1Ownership .bits32 mod `entry).isOk

/-! ## Declared, called and reachable imports -/

-- The table requires borrowed arguments for Nat.land. Lowering still imports
-- this declaration with owned arguments when there are no calls to it.
private def landControl (withCaller : Bool) : Spec.Module :=
  let identity := decl `entry #[param `x tobject] (.return (v `x))
  let caller := decl `other #[param `x tobject, param `y tobject]
    (.let ⟨v `r, `r, tobject, .fap ``Nat.land #[.fvar (v `x), .fvar (v `y)]⟩ (.return (v `r)))
  let land : Spec.Decl := { caller with name := ``Nat.land, value := .extern ⟨[]⟩ }
  Spec.Module.ofProgram ⟨if withCaller then #[identity, land, caller] else #[identity, land]⟩
    (fun _ => { publicIO := false })

#guard match tableContract? (landControl false) #[`entry] `entry with
  | .ok ⟨compiled, _⟩ => compiled.artifact.source.imports.any fun i =>
    match i.key with | .external f => f == ``Nat.land | _ => false
  | .error _ => false

-- A call in a different function still counts, even when the entry cannot reach it.
#guard match tableContract? (landControl true) #[`entry] `entry with
  | .error "imports" => true
  | _ => false
#guard match tableContract? (landControl true) #[`other] `other with
  | .error "externals" => true
  | _ => false

end FirTalos.Linking.Joint.Check
