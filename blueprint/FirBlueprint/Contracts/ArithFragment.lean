import FirBlueprint.Contracts.CoreFragment
import Fir.Wasm.ABI

/-! Final impure LCNF with object operations, saturated direct calls, and
the six arithmetic and decision imports. -/

open Lean Lean.Compiler
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (declBinders paramIds)

namespace FirBlueprint.Contracts.ArithFragment

open CoreFragment

inductive NatOperation where
  | add | sub | mul | eq | lt | le
  deriving DecidableEq, Repr

def NatOperation.name : NatOperation → Name
  | .add => ``Nat.add
  | .sub => ``Nat.sub
  | .mul => ``Nat.mul
  | .eq => ``Nat.decEq
  | .lt => ``Nat.decLt
  | .le => ``Nat.decLe

def NatOperation.ofName (name : Name) : Option NatOperation :=
  if name == ``Nat.add then some .add
  else if name == ``Nat.sub then some .sub
  else if name == ``Nat.mul then some .mul
  else if name == ``Nat.decEq then some .eq
  else if name == ``Nat.decLt then some .lt
  else if name == ``Nat.decLe then some .le
  else none

@[simp] theorem NatOperation.ofName_name (op : NatOperation) : ofName op.name = some op := by
  cases op <;> rfl

theorem NatOperation.name_of_ofName {name : Name} {op : NatOperation}
    (found : ofName name = some op) : op.name = name := by
  unfold ofName at found
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  split at found
  · cases found; exact (beq_iff_eq.mp (by assumption)).symm
  · contradiction

def NatOperation.resultKind : NatOperation → Fir.Wasm.AbiKind
  | .add | .sub | .mul => .tobject
  | .eq | .lt | .le => .uint8

def NatOperation.resultType : NatOperation → Expr
  | .add | .sub | .mul => LCNF.ImpureType.tobject
  | .eq | .lt | .le => LCNF.ImpureType.uint8

@[simp] theorem NatOperation.abiKind_resultType (op : NatOperation) :
    Fir.Wasm.abiKind op.resultType = .ok op.resultKind := by
  cases op <;> rfl

/-- Core syntax and lexical scope are independent of representation.
Externals have two parameters and name one of the arithmetic operations. -/
def ArithDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => CoreCode program { vars := (paramIds decl.params).map (·.name) } body
    | .extern _ => (NatOperation.ofName decl.name).isSome = true ∧ decl.params.size = 2

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (ArithDecl program decl) := by
  unfold ArithDecl
  split <;> infer_instance

private def decConstType (type : Expr) (name : Name) : Decidable (type = .const name []) := by
  cases type with
  | const actual levels =>
    cases levels with
    | nil => exact decidable_of_iff (actual = name) (by simp)
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.tobject) :=
  decConstType type `tobj

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.uint8) :=
  decConstType type ``UInt8

private instance (type : Expr) (op : NatOperation) : Decidable (type = op.resultType) := by
  cases op <;> unfold NatOperation.resultType <;> infer_instance

/-- Only imported decisions introduce scalar bindings. Other lets produce
objects, and direct compiled functions take and return objects. -/
def letOperation? (program : ImpureProgram) (value : LCNF.LetValue .impure) :
    Option NatOperation :=
  match value with
  | .fap name _ =>
    (program.findDecl? name).bind fun decl =>
      if isCodeDecl decl then none else NatOperation.ofName name
  | _ => none

def letResultType (program : ImpureProgram) (value : LCNF.LetValue .impure) : Expr :=
  match letOperation? program value with
  | some op => op.resultType
  | none => LCNF.ImpureType.tobject

private def checkLetType (program : ImpureProgram) (decl : LCNF.LetDecl .impure) : Bool :=
  match letOperation? program decl.value with
  | some op => decide (decl.type = op.resultType)
  | none => decide (decl.type = LCNF.ImpureType.tobject)

private theorem checkLetType_iff (program : ImpureProgram) (decl : LCNF.LetDecl .impure) :
    checkLetType program decl = true ↔ decl.type = letResultType program decl.value := by
  unfold checkLetType letResultType
  split <;> simp

def bindScalars (scalars : List Name) (decl : LCNF.LetDecl .impure) : List Name :=
  if decl.type = LCNF.ImpureType.uint8 then decl.fvarId.name :: scalars
  else scalars.filter (· != decl.fvarId.name)

private def objectArg (scalars : List Name) : LCNF.Arg .impure → Bool
  | .fvar id => decide (id.name ∉ scalars)
  | .erased => false
  | .type _ impossible => nomatch impossible

def objectOperands (scalars : List Name) : LCNF.LetValue .impure → Bool
  | .ctor _ args | .fap _ args => args.all (objectArg scalars)
  | .oproj _ id => decide (id.name ∉ scalars)
  | _ => true

private def scalarCaseTags (alts : Array (LCNF.Alt .impure)) : Bool :=
  alts.all fun
    | .ctorAlt info _ => decide (info.cidx < UInt8.size)
    | .default _ => true
    | .alt _ _ _ impossible => nomatch impossible

private theorem caseBodySmaller (cases : LCNF.Cases .impure) (alt : LCNF.Alt .impure)
    (member : alt ∈ cases.alts) : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  cases alt <;> simp_all [LCNF.Cases.alts, LCNF.Alt.getCode] <;> omega

/-- The scalar environment is lexical. A decision may be tested with
cases; using it in an object argument, projection, or return is rejected. -/
def checkArithAnnotations (program : ImpureProgram) (scalars : List Name) :
    LCNF.Code .impure → Bool
  | .return id => decide (id.name ∉ scalars)
  | .let decl tail =>
      checkLetType program decl && objectOperands scalars decl.value &&
        checkArithAnnotations program (bindScalars scalars decl) tail
  | .cases cases =>
      decide (cases.resultType = LCNF.ImpureType.tobject) &&
        (decide (cases.discr.name ∉ scalars) || scalarCaseTags cases.alts) &&
        cases.alts.attach.all (fun alt => checkArithAnnotations program scalars alt.val.getCode)
  | _ => false
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property

def CanonicalArithDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  (∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) ∧
    match decl.value with
    | .code body =>
        decl.type = LCNF.ImpureType.tobject ∧ checkArithAnnotations program [] body = true
    | .extern _ =>
        ((NatOperation.ofName decl.name).any fun op => decide (decl.type = op.resultType)) = true

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (CanonicalArithDecl program decl) := by
  unfold CanonicalArithDecl
  split <;> infer_instance

def CanonicalArithProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls.toList, CanonicalArithDecl program decl

instance (program : ImpureProgram) : Decidable (CanonicalArithProgram program) :=
  inferInstanceAs (Decidable (∀ decl ∈ program.decls.toList, CanonicalArithDecl program decl))

/-- Admission checks lexical scope, calls, and all representation annotations. -/
structure ArithProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, ArithDecl program decl
  canonical : CanonicalArithProgram program

def checkArithProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (ArithDecl program decl)) &&
    decide (CanonicalArithProgram program)

theorem checkArithProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkArithProgram program entryName = true ↔ ArithProgram program entryName := by
  simp only [checkArithProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨unique, exports⟩, entry⟩, decls⟩, canonical⟩
    exact ⟨unique, exports, entry, decls, canonical⟩
  · intro source
    exact ⟨⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩, source.declarations⟩, source.canonical⟩

instance (program : ImpureProgram) (entryName : Name) : Decidable (ArithProgram program entryName) :=
  decidable_of_iff _ (checkArithProgram_iff program entryName)

theorem arithAnnotations_let {program : ImpureProgram} {scalars : List Name}
    {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (typed : checkArithAnnotations program scalars (.let decl tail) = true) :
    decl.type = letResultType program decl.value ∧ objectOperands scalars decl.value = true ∧
      checkArithAnnotations program (bindScalars scalars decl) tail = true := by
  rw [checkArithAnnotations, Bool.and_eq_true, Bool.and_eq_true, checkLetType_iff] at typed
  exact ⟨typed.1.1, typed.1.2, typed.2⟩

theorem arithAnnotations_cases {program : ImpureProgram} {scalars : List Name}
    {cases : LCNF.Cases .impure}
    (typed : checkArithAnnotations program scalars (.cases cases) = true) :
    cases.resultType = LCNF.ImpureType.tobject ∧
      (cases.discr.name ∈ scalars → scalarCaseTags cases.alts = true) ∧
      ∀ alt ∈ cases.alts.toList, checkArithAnnotations program scalars alt.getCode = true := by
  rw [checkArithAnnotations, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Array.all_eq_true'] at typed
  refine ⟨typed.1.1, fun scalar => ?_,
    fun alt member => typed.2 ⟨alt, by simpa using member⟩ (by simp)⟩
  simpa [scalar] using typed.1.2

end FirBlueprint.Contracts.ArithFragment
