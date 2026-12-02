import FirBlueprint.Contracts.CoreFragment

/-! Scoped object code with saturated array externals. The source `.erased`
operand occupies the first argument slot of each array import. -/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.ArrayFragment

open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (declBinders paramIds)
open FirBlueprint.Contracts.CoreFragment

/-- Arity including the source type argument. -/
def arrayArity? (name : Name) : Option Nat :=
  if name == ``Array.emptyWithCapacity || name == ``Array.size then some 2
  else if name == ``Array.push then some 3
  else if name == ``Array.get!Internal then some 4
  else none

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.erased) := by
  cases type with
  | const name levels =>
    cases levels with
    | nil => exact decidable_of_iff (name = ``lcErased) (by simp [LCNF.ImpureType.erased])
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.tobject) := by
  cases type with
  | const name levels =>
    cases levels with
    | nil => exact decidable_of_iff (name = `tobj) (by simp [LCNF.ImpureType.tobject])
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)


/-- The erased sentinel and scoped variables each have an exact raw
parameter lane. Canonical array declarations place the erased lane first. -/
def Operand (scope : Scope) (param : LCNF.Param .impure) : LCNF.Arg .impure → Prop
  | .erased => param.type = LCNF.ImpureType.erased
  | .fvar id => param.type = LCNF.ImpureType.tobject ∧ id.name ∈ scope.vars
  | .type _ impossible => nomatch impossible

instance (scope : Scope) (param : LCNF.Param .impure) (arg : LCNF.Arg .impure) :
    Decidable (Operand scope param arg) := by
  cases arg with
  | erased => exact inferInstanceAs (Decidable (param.type = LCNF.ImpureType.erased))
  | fvar id => exact inferInstanceAs
      (Decidable (param.type = LCNF.ImpureType.tobject ∧ id.name ∈ scope.vars))
  | type _ impossible => nomatch impossible

private def isObjectArgument : LCNF.Arg .impure → Bool
  | .fvar _ => true
  | .erased => false
  | .type _ impossible => nomatch impossible

/-- Array calls carry one erased argument at slot zero. Other calls carry
only scoped variables, including saturated calls back into the program. -/
private def checkCallErasure (name : Name) : List (LCNF.Arg .impure) → Bool
  | .erased :: tail => (arrayArity? name).isSome && tail.all isObjectArgument
  | args => (arrayArity? name).isNone && args.all isObjectArgument

def CallOperands (program : ImpureProgram) (scope : Scope) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Prop :=
  match program.findDecl? name with
  | some target =>
    target.params.toList.length = args.toList.length ∧
      (∀ pair ∈ target.params.toList.zip args.toList, Operand scope pair.1 pair.2) ∧
      checkCallErasure name args.toList = true
  | none => False

instance (program : ImpureProgram) (scope : Scope) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Decidable (CallOperands program scope name args) := by
  unfold CallOperands
  split <;> infer_instance

/-- Final impure object projection uses `oproj`. The stable-lane premise
allows parameters, ordinary let results, and `Nat.add` results. Internal
call results can still be returned, tested, passed, or stored in fields. -/
inductive ArrayLet (program : ImpureProgram) (scope : Scope) : LCNF.LetValue .impure → Prop where
  | literal (n : Nat) : ArrayLet program scope (.lit (.nat n))
  | ctor {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
      (layout : ObjectConstructor info args.size) (fields : ScopedArgs scope args) :
      ArrayLet program scope (.ctor info args)
  | proj (index : Nat) {id : FVarId} (inScope : id.name ∈ scope.vars)
      (stable : id.name ∉ scope.internalResults) :
      ArrayLet program scope (.oproj index id)
  | call {name : Name} {args : Array (LCNF.Arg .impure)}
      (target : CoreCall program name args.size) (operands : CallOperands program scope name args) :
      ArrayLet program scope (.fap name args)

/-- Branch bodies inherit the discriminator's scope. Each alternative extends
that scope only with its own lets. Declaration-wide binder uniqueness is
checked at `CoreDecl`, which also covers distinct names across branches. -/
inductive ArrayCode (program : ImpureProgram) : Scope → LCNF.Code .impure → Prop where
  | ret {scope : Scope} {id : FVarId} (inScope : id.name ∈ scope.vars) :
      ArrayCode program scope (.return id)
  | letBind {scope : Scope} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      (value : ArrayLet program scope decl.value)
      (next : ArrayCode program (scope.bind program decl) tail) :
      ArrayCode program scope (.let decl tail)
  | cases {scope : Scope} {cases : LCNF.Cases .impure}
      (inScope : cases.discr.name ∈ scope.vars) (table : CoreCaseTable cases.alts.toList)
      (branches : ∀ alt ∈ cases.alts.toList, ArrayCode program scope alt.getCode) :
      ArrayCode program scope (.cases cases)

private def checkArrayLet (program : ImpureProgram) (scope : Scope) :
    LCNF.LetValue .impure → Bool
  | .lit (.nat _) => true
  | .ctor info args => decide (ObjectConstructor info args.size ∧ ScopedArgs scope args)
  | .oproj _ id => decide (id.name ∈ scope.vars ∧ id.name ∉ scope.internalResults)
  | .fap name args => decide (CoreCall program name args.size ∧ CallOperands program scope name args)
  | _ => false

private theorem checkArrayLet_iff (program : ImpureProgram) (scope : Scope)
    (value : LCNF.LetValue .impure) :
    checkArrayLet program scope value = true ↔ ArrayLet program scope value := by
  constructor
  · intro accepted
    cases value with
    | lit literal =>
      cases literal <;> first | exact .literal _ | cases accepted
    | ctor info args =>
      have h := of_decide_eq_true accepted
      exact .ctor h.1 h.2
    | oproj index id =>
      have h := of_decide_eq_true accepted
      exact .proj index h.1 h.2
    | fap name args =>
      have h := of_decide_eq_true accepted
      exact .call h.1 h.2
    | _ => cases accepted
  · intro valid
    cases valid with
    | literal n => rfl
    | ctor layout fields => exact decide_eq_true ⟨layout, fields⟩
    | proj _ inScope stable => exact decide_eq_true ⟨inScope, stable⟩
    | call target operands => exact decide_eq_true ⟨target, operands⟩

private theorem caseBodySmaller (cases : LCNF.Cases .impure) (alt : LCNF.Alt .impure)
    (member : alt ∈ cases.alts) : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  cases alt <;> simp_all [LCNF.Cases.alts, LCNF.Alt.getCode] <;> omega

def checkArrayCode (program : ImpureProgram) (scope : Scope) : LCNF.Code .impure → Bool
  | .return id => decide (id.name ∈ scope.vars)
  | .let decl tail =>
      checkArrayLet program scope decl.value && checkArrayCode program (scope.bind program decl) tail
  | .cases cases =>
      decide (cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList) &&
        cases.alts.attach.all (fun alt => checkArrayCode program scope alt.val.getCode)
  | _ => false
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property

private theorem checkArrayCode_sound (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) (accepted : checkArrayCode program scope code = true) :
    ArrayCode program scope code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkArrayCode] at accepted
    exact .ret (of_decide_eq_true accepted)
  case «let» decl tail =>
    rw [checkArrayCode, Bool.and_eq_true] at accepted
    exact .letBind ((checkArrayLet_iff _ _ _).mp accepted.1)
      (checkArrayCode_sound program _ tail accepted.2)
  case cases cases =>
    rw [checkArrayCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at accepted
    refine .cases accepted.1.1 accepted.1.2 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkArrayCode_sound program scope alt.getCode
      (accepted.2 ⟨alt, member'⟩ (by simp))
  all_goals simp [checkArrayCode] at accepted
termination_by sizeOf code
decreasing_by
  · subst code
    simp_wf
    omega
  · rw [equation]
    exact caseBodySmaller _ _ member'

theorem checkArrayCode_iff (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) : checkArrayCode program scope code = true ↔ ArrayCode program scope code := by
  refine ⟨checkArrayCode_sound program scope code, ?_⟩
  intro valid
  induction valid with
  | ret inScope => simp [checkArrayCode, inScope]
  | letBind value _ ih => simp [checkArrayCode, (checkArrayLet_iff _ _ _).mpr value, ih]
  | cases inScope table _ ih =>
    rw [checkArrayCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨⟨inScope, table⟩, fun alt _ => ih alt.val (by simpa using alt.property)⟩

instance (program : ImpureProgram) (scope : Scope) (code : LCNF.Code .impure) :
    Decidable (ArrayCode program scope code) :=
  decidable_of_iff _ (checkArrayCode_iff program scope code)


/-- Array names are reserved for external declarations. Ordinary named calls
continue to include arbitrary saturated local calls, even recursive ones. -/
def ArrayDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => arrayArity? decl.name = none ∧
        ArrayCode program { vars := (paramIds decl.params).map (·.name) } body
    | .extern _ => decl.name = ``Nat.add ∧ decl.params.size = 2 ∨
        arrayArity? decl.name = some decl.params.size

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (ArrayDecl program decl) := by
  unfold ArrayDecl
  split <;> infer_instance

structure ArrayProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, ArrayDecl program decl

/-- A structural check on the stored declaration group and its lexically scoped code. -/
def checkArrayProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (ArrayDecl program decl))

theorem checkArrayProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkArrayProgram program entryName = true ↔ ArrayProgram program entryName := by
  simp only [checkArrayProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩,
      source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (ArrayProgram program entryName) :=
  decidable_of_iff _ (checkArrayProgram_iff program entryName)


def arrayParamTypes : List (LCNF.Param .impure) → Prop
  | [] => False
  | typeArg :: args =>
    typeArg.type = LCNF.ImpureType.erased ∧
      ∀ arg ∈ args, arg.type = LCNF.ImpureType.tobject

private instance (params : List (LCNF.Param .impure)) :
    Decidable (arrayParamTypes params) := by
  cases params <;> unfold arrayParamTypes <;> infer_instance

/-- Code and Nat.add retain the Core annotation profile. For an array
external, its first parameter carries the erased ABI kind. -/
def CanonicalArrayDecl (decl : LCNF.Decl .impure) : Prop :=
  if (arrayArity? decl.name).isSome then
    decl.type = LCNF.ImpureType.tobject ∧ arrayParamTypes decl.params.toList
  else CanonicalCoreDecl decl

instance (decl : LCNF.Decl .impure) : Decidable (CanonicalArrayDecl decl) := by
  unfold CanonicalArrayDecl
  split <;> infer_instance

def CanonicalArrayProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls.toList, CanonicalArrayDecl decl

instance (program : ImpureProgram) : Decidable (CanonicalArrayProgram program) :=
  inferInstanceAs (Decidable (∀ decl ∈ program.decls.toList, CanonicalArrayDecl decl))

end FirBlueprint.Contracts.ArrayFragment
