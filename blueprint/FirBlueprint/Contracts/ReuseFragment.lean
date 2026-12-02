import FirBlueprint.Contracts.CoreFragment
import Batteries.Tactic.OpenPrivate

/-! Source syntax and representation annotations for the object-only reuse fragment. -/

open Lean Lean.Compiler
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (declBinders paramIds)

namespace FirBlueprint.Contracts.ReuseFragment

open CoreFragment (CoreLet CoreCaseTable ObjectConstructor ScopedArgs isCodeDecl)
open private checkCoreLet checkCoreLet_iff caseBodySmaller from FirBlueprint.Contracts.CoreFragment

/-- Tokens occupy their own lexical scope. In particular they cannot be
returned, passed to a named function, or stored in a constructor. -/
structure Scope extends CoreFragment.Scope where
  tokens : List Name := []

/-- A reset consumes the source object local. A reuse consumes its token and
introduces a new ordinary object local. -/
def Scope.bind (scope : Scope) (program : ImpureProgram) (decl : LCNF.LetDecl .impure) : Scope :=
  match decl.value with
  | .reset _ id =>
    { toScope := { vars := scope.vars.erase id.name
                   internalResults := scope.internalResults.erase id.name }
      tokens := decl.fvarId.name :: scope.tokens }
  | .reuse id .. =>
    { toScope := scope.toScope.bind program decl, tokens := scope.tokens.erase id.name }
  | _ => { scope with toScope := scope.toScope.bind program decl }

/-- The ordinary let forms are the CoreFragment forms on the object scope. -/
def ReuseLet (program : ImpureProgram) (scope : Scope) : LCNF.LetValue .impure → Prop
  | .reset _ id => id.name ∈ scope.vars
  | .reuse id info _ args =>
      id.name ∈ scope.tokens ∧ ObjectConstructor info args.size ∧ ScopedArgs scope.toScope args
  | value => CoreLet program scope.toScope value

private def checkReuseLet (program : ImpureProgram) (scope : Scope) :
    LCNF.LetValue .impure → Bool
  | .reset _ id => decide (id.name ∈ scope.vars)
  | .reuse id info _ args =>
      decide (id.name ∈ scope.tokens ∧ ObjectConstructor info args.size ∧ ScopedArgs scope.toScope args)
  | value => checkCoreLet program scope.toScope value

private theorem checkReuseLet_iff (program : ImpureProgram) (scope : Scope)
    (value : LCNF.LetValue .impure) :
    checkReuseLet program scope value = true ↔ ReuseLet program scope value := by
  cases value <;> simp only [checkReuseLet, ReuseLet, decide_eq_true_eq, checkCoreLet_iff]

/-- Checked, nonpersistent decrements without an asserted field-count hint.
Both increment flags are available. -/
inductive ReuseCode (program : ImpureProgram) : Scope → LCNF.Code .impure → Prop where
  | ret {scope id} (inScope : id.name ∈ scope.vars) :
      ReuseCode program scope (.return id)
  | letBind {scope decl tail} (value : ReuseLet program scope decl.value)
      (next : ReuseCode program (scope.bind program decl) tail) :
      ReuseCode program scope (.let decl tail)
  | cases {scope cases} (inScope : cases.discr.name ∈ scope.vars)
      (table : CoreCaseTable cases.alts.toList)
      (branches : ∀ alt ∈ cases.alts.toList, ReuseCode program scope alt.getCode) :
      ReuseCode program scope (.cases cases)
  | inc {scope id amount check persistent tail} (inScope : id.name ∈ scope.vars)
      (next : ReuseCode program scope tail) :
      ReuseCode program scope (.inc id amount check persistent tail)
  | dec {scope id amount tail} (inScope : id.name ∈ scope.vars)
      (next : ReuseCode program scope tail) :
      ReuseCode program scope (.dec id amount true false none tail)

def checkReuseCode (program : ImpureProgram) (scope : Scope) : LCNF.Code .impure → Bool
  | .return id => decide (id.name ∈ scope.vars)
  | .let decl tail =>
      checkReuseLet program scope decl.value && checkReuseCode program (scope.bind program decl) tail
  | .cases cases =>
      decide (cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList) &&
        cases.alts.attach.all (fun alt => checkReuseCode program scope alt.val.getCode)
  | .inc id _ _ _ tail => decide (id.name ∈ scope.vars) && checkReuseCode program scope tail
  | .dec id _ true false none tail =>
      decide (id.name ∈ scope.vars) && checkReuseCode program scope tail
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first | exact caseBodySmaller _ _ alt.property | (simp_wf <;> omega)

private theorem checkReuseCode_sound (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) (accepted : checkReuseCode program scope code = true) :
    ReuseCode program scope code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkReuseCode] at accepted
    exact .ret (of_decide_eq_true accepted)
  case «let» decl tail =>
    rw [checkReuseCode, Bool.and_eq_true] at accepted
    exact .letBind ((checkReuseLet_iff _ _ _).mp accepted.1)
      (checkReuseCode_sound program _ tail accepted.2)
  case cases cases =>
    rw [checkReuseCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at accepted
    refine .cases accepted.1.1 accepted.1.2 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkReuseCode_sound program _ alt.getCode (accepted.2 ⟨alt, member'⟩ (by simp))
  case inc id amount check persistent tail purity =>
    rw [checkReuseCode, Bool.and_eq_true, decide_eq_true_eq] at accepted
    exact .inc accepted.1 (checkReuseCode_sound program _ tail accepted.2)
  case dec id amount check persistent hint tail purity =>
    cases check <;> cases persistent <;> cases hint <;>
      simp [checkReuseCode] at accepted
    exact .dec accepted.1 (checkReuseCode_sound program _ tail accepted.2)
  all_goals simp [checkReuseCode] at accepted
termination_by sizeOf code
decreasing_by
  all_goals first | (rw [equation]; exact caseBodySmaller _ _ member') | (subst code; simp_wf <;> omega)

theorem checkReuseCode_iff (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) : checkReuseCode program scope code = true ↔ ReuseCode program scope code := by
  refine ⟨checkReuseCode_sound program scope code, ?_⟩
  intro valid
  induction valid with
  | ret inScope => simp [checkReuseCode, inScope]
  | letBind value _ ih => simp [checkReuseCode, (checkReuseLet_iff _ _ _).mpr value, ih]
  | cases inScope table _ ih =>
    rw [checkReuseCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨⟨inScope, table⟩, fun alt _ => ih alt.val (by simpa using alt.property)⟩
  | inc inScope _ ih => simp [checkReuseCode, inScope, ih]
  | dec inScope _ ih => simp [checkReuseCode, inScope, ih]

instance (program : ImpureProgram) (scope : Scope) (code : LCNF.Code .impure) :
    Decidable (ReuseCode program scope code) :=
  decidable_of_iff _ (checkReuseCode_iff program scope code)

def ReuseDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => ReuseCode program { vars := (paramIds decl.params).map (·.name) } body
    | .extern _ => decl.name = ``Nat.add ∧ decl.params.size = 2

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (ReuseDecl program decl) := by
  unfold ReuseDecl
  split <;> infer_instance

/-- Source syntax and lexical scope are independent of retained-capacity
provenance at the Wasm admission boundary. -/
structure ReuseProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, ReuseDecl program decl

def checkReuseProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (ReuseDecl program decl))

theorem checkReuseProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkReuseProgram program entryName = true ↔ ReuseProgram program entryName := by
  simp only [checkReuseProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩, source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (ReuseProgram program entryName) :=
  decidable_of_iff _ (checkReuseProgram_iff program entryName)

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.tobject) := by
  cases type with
  | const name levels =>
    cases levels with
    | nil => exact decidable_of_iff (name = `tobj) (by simp [LCNF.ImpureType.tobject])
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)

def checkReuseAnnotations : LCNF.Code .impure → Bool
  | .let decl tail => decide (decl.type = LCNF.ImpureType.tobject) && checkReuseAnnotations tail
  | .cases cases => decide (cases.resultType = LCNF.ImpureType.tobject) &&
      cases.alts.attach.all (fun alt => checkReuseAnnotations alt.val.getCode)
  | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail => checkReuseAnnotations tail
  | _ => true
termination_by code => sizeOf code
decreasing_by
  all_goals first | exact caseBodySmaller _ _ alt.property | (simp_wf <;> omega)

/-- The reset binder retains the source `tobject` annotation. Lowering
selects its separate `reuseToken` ABI lane. -/
def CanonicalReuseDecl (decl : LCNF.Decl .impure) : Prop :=
  decl.type = LCNF.ImpureType.tobject ∧
    (∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) ∧
    match decl.value with
    | .code body => checkReuseAnnotations body = true
    | .extern _ => True

instance (decl : LCNF.Decl .impure) : Decidable (CanonicalReuseDecl decl) := by
  unfold CanonicalReuseDecl
  split <;> infer_instance

def CanonicalReuseProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls.toList, CanonicalReuseDecl decl

instance (program : ImpureProgram) : Decidable (CanonicalReuseProgram program) :=
  inferInstanceAs (Decidable (∀ decl ∈ program.decls.toList, CanonicalReuseDecl decl))

private theorem codeOfCore {program : ImpureProgram} {scope : CoreFragment.Scope}
    {code : LCNF.Code .impure} (source : CoreFragment.CoreCode program scope code) :
    ReuseCode program { toScope := scope } code := by
  induction source with
  | ret inScope => exact .ret inScope
  | @letBind scope decl tail valid _ ih =>
    have step : ReuseLet program { toScope := scope } decl.value ∧
        ReuseCode program (({ toScope := scope } : Scope).bind program decl) tail := by
      cases eq : decl.value <;> rw [eq] at valid
      case reset => cases valid
      case reuse => cases valid
      all_goals exact ⟨by simpa only [eq, ReuseLet] using valid,
        by simpa only [Scope.bind, eq] using ih⟩
    exact .letBind step.1 step.2
  | cases inScope table _ ih => exact .cases inScope table ih

private theorem annotationsOfCore {program : ImpureProgram} {scope : CoreFragment.Scope}
    {code : LCNF.Code .impure} (source : CoreFragment.CoreCode program scope code)
    (typed : CoreFragment.checkCoreAnnotations code = true) :
    checkReuseAnnotations code = true := by
  induction source with
  | ret => simp [checkReuseAnnotations]
  | letBind _ _ ih =>
    obtain ⟨binder, tail⟩ := CoreFragment.coreAnnotations_let typed
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨binder, ih tail⟩
  | cases _ _ _ ih =>
    obtain ⟨result, branches⟩ := CoreFragment.coreAnnotations_cases typed
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    refine ⟨result, fun alt _ => ?_⟩
    have member : alt.val ∈ _ := Array.mem_toList_iff.mpr alt.property
    exact ih alt.val member (branches alt.val member)

/-- Adding reference-count operations and token binders retains every
canonical CoreFragment program. -/
theorem ofCore {program : ImpureProgram} {entryName : Name}
    (source : CoreFragment.CoreProgram program entryName)
    (canonical : CoreFragment.CanonicalCoreProgram program) :
    ReuseProgram program entryName ∧ CanonicalReuseProgram program := by
  refine ⟨⟨source.namesUnique, source.exportsUnique, source.entry, ?_⟩, ?_⟩
  · intro decl member
    obtain ⟨arity, unique, body⟩ := source.declarations decl member
    refine ⟨arity, unique, ?_⟩
    cases eq : decl.value with
    | code code => exact codeOfCore (by simpa only [eq] using body)
    | extern _ => simpa only [eq] using body
  · intro decl member
    obtain ⟨result, params, typed⟩ := canonical decl member
    refine ⟨result, params, ?_⟩
    cases eq : decl.value with
    | code code =>
      have valid := (source.declarations decl member).2.2
      exact annotationsOfCore (by simpa only [eq] using valid) (by simpa only [eq] using typed)
    | extern _ => trivial

end FirBlueprint.Contracts.ReuseFragment
