import FirBlueprint.Contracts.CoreFragment

/-!
# Mixed object and scalar LCNF

This judgment checks lexical scope and canonical ABI annotations on final
impure LCNF. Constructor fields use the object ABI. Calls are saturated,
non-nullary, and local. The object and UInt8 case lanes use different tag
bounds, matching production FIR's two case modes.
-/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.ScalarFragment

open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (declBinders)
open CoreFragment (isCodeDecl)

inductive ScalarAbi where
  | tobject | uint64 | uint32 | uint8
  deriving DecidableEq, Repr

def ScalarAbi.type : ScalarAbi → Expr
  | .tobject => LCNF.ImpureType.tobject
  | .uint64 => LCNF.ImpureType.uint64
  | .uint32 => LCNF.ImpureType.uint32
  | .uint8 => LCNF.ImpureType.uint8

def scalarAbi? : Expr → Option ScalarAbi
  | LCNF.ImpureType.tobject => some .tobject
  | LCNF.ImpureType.uint64 => some .uint64
  | LCNF.ImpureType.uint32 => some .uint32
  | LCNF.ImpureType.uint8 => some .uint8
  | _ => none

@[simp] theorem scalarAbi?_type (abi : ScalarAbi) : scalarAbi? abi.type = some abi := by
  cases abi <;> rfl

theorem type_of_scalarAbi? {type : Expr} {abi : ScalarAbi}
    (found : scalarAbi? type = some abi) : type = abi.type := by
  unfold scalarAbi? at found
  split at found <;> cases found <;> rfl

abbrev Scope := List (Name × ScalarAbi)

def scopeAbi? (scope : Scope) (id : FVarId) : Option ScalarAbi :=
  (scope.lookup id.name)

def argAbi? (scope : Scope) : LCNF.Arg .impure → Option ScalarAbi
  | .fvar id => scopeAbi? scope id
  | .erased => none
  | .type _ impossible => nomatch impossible

def paramScope? (decl : LCNF.Decl .impure) : Option Scope :=
  decl.params.toList.mapM fun param =>
    (param.fvarId.name, ·) <$> scalarAbi? param.type

def literalAbi? : LCNF.LitValue → Option ScalarAbi
  | .nat _ => some .tobject
  | .uint64 _ => some .uint64
  | .uint32 _ => some .uint32
  | .uint8 _ => some .uint8
  | _ => none

def callAbi? (program : ImpureProgram) (scope : Scope)
    (name : Name) (args : Array (LCNF.Arg .impure)) : Option ScalarAbi := do
  let target ← program.findDecl? name
  let .code _ := target.value | none
  let params ← paramScope? target
  let operands ← args.toList.mapM (argAbi? scope)
  if !params.isEmpty && operands == params.map Prod.snd then scalarAbi? target.type
  else none

def letAbi? (program : ImpureProgram) (scope : Scope) (expected : ScalarAbi) :
    LCNF.LetValue .impure → Option ScalarAbi
  | .lit lit => literalAbi? lit
  | .box type id => do
      let source ← scalarAbi? type
      if source != .tobject && scopeAbi? scope id == some source then some .tobject
      else none
  | .unbox id =>
      if expected != .tobject && scopeAbi? scope id == some .tobject then some expected
      else none
  | .ctor info args =>
      if decide (CoreFragment.ObjectConstructor info args.size ∧ info.size < UInt32.size) &&
          args.all (fun arg => argAbi? scope arg == some .tobject) then some .tobject
      else none
  | .oproj _ id => if scopeAbi? scope id == some .tobject then some .tobject else none
  | .fap name args => callAbi? program scope name args
  | _ => none

def letScope? (program : ImpureProgram) (scope : Scope) (decl : LCNF.LetDecl .impure) :
    Option Scope := do
  let abi ← scalarAbi? decl.type
  if letAbi? program scope abi decl.value == some abi then
    some ((decl.fvarId.name, abi) :: scope)
  else none

def caseTagBound? : ScalarAbi → Option Nat
  | .tobject => some UInt64.size
  | .uint8 => some UInt8.size
  | .uint64 | .uint32 => none

/-- Constructor alternatives are tested in source order. The optional
default is last. -/
def checkCaseTable (bound : Nat) : List (LCNF.Alt .impure) → Bool
  | [] => true
  | .ctorAlt info _ :: rest => decide (info.cidx < bound) && checkCaseTable bound rest
  | .default _ :: rest => rest.isEmpty
  | .alt _ _ _ impossible :: _ => nomatch impossible

def checkCases (scope : Scope) (result : ScalarAbi) (cases : LCNF.Cases .impure) : Bool :=
  scalarAbi? cases.resultType == some result &&
    ((scopeAbi? scope cases.discr).bind caseTagBound?).any
      (fun bound => checkCaseTable bound cases.alts.toList)

inductive ScalarCode (program : ImpureProgram) (result : ScalarAbi) :
    Scope → LCNF.Code .impure → Prop where
  | ret {scope id} (localType : scopeAbi? scope id = some result) :
      ScalarCode program result scope (.return id)
  | letBind {scope extended decl tail}
      (bound : letScope? program scope decl = some extended)
      (next : ScalarCode program result extended tail) :
      ScalarCode program result scope (.let decl tail)
  | cases {scope cases}
      (table : checkCases scope result cases = true)
      (branches : ∀ alt ∈ cases.alts.toList, ScalarCode program result scope alt.getCode) :
      ScalarCode program result scope (.cases cases)

private theorem caseBodySmaller (cases : LCNF.Cases .impure) (alt : LCNF.Alt .impure)
    (member : alt ∈ cases.alts) : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  cases alt <;> simp_all [LCNF.Cases.alts, LCNF.Alt.getCode] <;> omega

def checkScalarCode (program : ImpureProgram) (result : ScalarAbi) (scope : Scope) :
    LCNF.Code .impure → Bool
  | .return id => scopeAbi? scope id == some result
  | .let decl tail =>
      (letScope? program scope decl).any fun extended =>
        checkScalarCode program result extended tail
  | .cases cases =>
      checkCases scope result cases &&
        cases.alts.attach.all (fun alt => checkScalarCode program result scope alt.val.getCode)
  | _ => false
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property

private theorem checkScalarCode_sound (program : ImpureProgram) (result : ScalarAbi)
    (scope : Scope) (code : LCNF.Code .impure)
    (accepted : checkScalarCode program result scope code = true) :
    ScalarCode program result scope code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkScalarCode, beq_iff_eq] at accepted
    exact .ret accepted
  case «let» decl tail =>
    rw [checkScalarCode] at accepted
    cases extended : letScope? program scope decl with
    | none => simp [extended] at accepted
    | some row =>
      exact .letBind extended
        (checkScalarCode_sound program result row tail (by simpa [extended] using accepted))
  case cases cases =>
    rw [checkScalarCode, Bool.and_eq_true, Array.all_eq_true'] at accepted
    refine .cases accepted.1 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkScalarCode_sound program result scope alt.getCode
      (accepted.2 ⟨alt, member'⟩ (by simp))
  all_goals simp [checkScalarCode] at accepted
termination_by sizeOf code
decreasing_by
  · subst code
    simp_wf
    omega
  · rw [equation]
    exact caseBodySmaller _ _ member'

theorem checkScalarCode_iff (program : ImpureProgram) (result : ScalarAbi) (scope : Scope)
    (code : LCNF.Code .impure) :
    checkScalarCode program result scope code = true ↔ ScalarCode program result scope code := by
  refine ⟨checkScalarCode_sound program result scope code, ?_⟩
  intro valid
  induction valid with
  | ret localType => simp [checkScalarCode, localType]
  | letBind bound _ ih => simp [checkScalarCode, bound, ih]
  | cases table _ ih =>
    rw [checkScalarCode, Bool.and_eq_true, Array.all_eq_true']
    exact ⟨table, fun alt _ => ih alt.val (by simpa using alt.property)⟩

instance (program : ImpureProgram) (result : ScalarAbi) (scope : Scope)
    (code : LCNF.Code .impure) : Decidable (ScalarCode program result scope code) :=
  decidable_of_iff _ (checkScalarCode_iff program result scope code)

def ScalarDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match scalarAbi? decl.type, paramScope? decl, decl.value with
    | some result, some scope, .code body => ScalarCode program result scope body
    | _, _, _ => False

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (ScalarDecl program decl) := by
  unfold ScalarDecl
  cases scalarAbi? decl.type <;> cases paramScope? decl <;> cases decl.value <;>
    infer_instance

structure ScalarProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : (program.decls.toList.map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, ScalarDecl program decl

def checkScalarProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (program.decls.toList.map (·.name.toString)).Nodup &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (ScalarDecl program decl))

theorem checkScalarProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkScalarProgram program entryName = true ↔ ScalarProgram program entryName := by
  simp only [checkScalarProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩, source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) : Decidable (ScalarProgram program entryName) :=
  decidable_of_iff _ (checkScalarProgram_iff program entryName)

end FirBlueprint.Contracts.ScalarFragment
