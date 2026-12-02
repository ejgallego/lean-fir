import FirBlueprint.Contracts.CoreFragment
import Fir.LeanIR.Interpreter

/-! Tier 3 final impure LCNF with lexically scoped join points. -/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.JoinFragment

open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.Impure (JoinEnv findJoinPoint?)
open Fir.LeanIR.ImpureHygiene (declBinders paramIds)
open FirBlueprint.Contracts.CoreFragment

/-- Join parameters are available only in the body after the transfer. -/
def joinBodyScope (scope : Scope) (decl : LCNF.FunDecl .impure) : Scope :=
  { scope with vars := (paramIds decl.params).map (·.name) ++ scope.vars }

/-- A local join is visible in its continuation. Its body can transfer to
enclosing joins that are still active there. -/
inductive JoinCode (program : ImpureProgram) :
    Scope → JoinEnv → LCNF.Code .impure → Prop where
  | ret {scope : Scope} {joins : JoinEnv} {id : FVarId}
      (inScope : id.name ∈ scope.vars) :
      JoinCode program scope joins (.return id)
  | letBind {scope : Scope} {joins : JoinEnv}
      {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      (value : CoreLet program scope decl.value)
      (next : JoinCode program (scope.bind program decl) joins tail) :
      JoinCode program scope joins (.let decl tail)
  | cases {scope : Scope} {joins : JoinEnv} {cases : LCNF.Cases .impure}
      (inScope : cases.discr.name ∈ scope.vars) (table : CoreCaseTable cases.alts.toList)
      (branches : ∀ alt ∈ cases.alts.toList, JoinCode program scope joins alt.getCode) :
      JoinCode program scope joins (.cases cases)
  | join {scope : Scope} {joins : JoinEnv}
      {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
      (body : JoinCode program (joinBodyScope scope decl) joins decl.value)
      (next : JoinCode program scope ((decl.fvarId, decl) :: joins) continuation) :
      JoinCode program scope joins (.jp decl continuation)
  | jump {scope : Scope} {joins : JoinEnv} {id : FVarId}
      {args : Array (LCNF.Arg .impure)} {decl : LCNF.FunDecl .impure}
      (target : findJoinPoint? joins id = some decl) (arity : args.size = decl.params.size)
      (operands : ScopedArgs scope args) :
      JoinCode program scope joins (.jmp id args)

private def checkCoreLet (program : ImpureProgram) (scope : Scope) :
    LCNF.LetValue .impure → Bool
  | .lit (.nat _) => true
  | .ctor info args => decide (ObjectConstructor info args.size ∧ ScopedArgs scope args)
  | .oproj _ id => decide (id.name ∈ scope.vars ∧ id.name ∉ scope.internalResults)
  | .fap name args => decide (CoreCall program name args.size ∧ ScopedArgs scope args)
  | _ => false

private theorem checkCoreLet_iff (program : ImpureProgram) (scope : Scope)
    (value : LCNF.LetValue .impure) :
    checkCoreLet program scope value = true ↔ CoreLet program scope value := by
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

private theorem joinBodySmaller (decl : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf decl.value < sizeOf (.jp decl continuation : LCNF.Code .impure) := by
  cases decl
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

def checkJoinCode (program : ImpureProgram) (scope : Scope) (joins : JoinEnv) :
    LCNF.Code .impure → Bool
  | .return id => decide (id.name ∈ scope.vars)
  | .let decl tail =>
      checkCoreLet program scope decl.value &&
        checkJoinCode program (scope.bind program decl) joins tail
  | .cases cases =>
      decide (cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList) &&
        cases.alts.attach.all (fun alt => checkJoinCode program scope joins alt.val.getCode)
  | .jp decl continuation =>
      checkJoinCode program (joinBodyScope scope decl) joins decl.value &&
        checkJoinCode program scope ((decl.fvarId, decl) :: joins) continuation
  | .jmp id args =>
      match findJoinPoint? joins id with
      | some decl => decide (args.size = decl.params.size ∧ ScopedArgs scope args)
      | none => false
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf; omega

private theorem checkJoinCode_sound (program : ImpureProgram) (scope : Scope) (joins : JoinEnv)
    (code : LCNF.Code .impure) (accepted : checkJoinCode program scope joins code = true) :
    JoinCode program scope joins code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkJoinCode] at accepted
    exact .ret (of_decide_eq_true accepted)
  case «let» decl tail =>
    rw [checkJoinCode, Bool.and_eq_true] at accepted
    exact .letBind ((checkCoreLet_iff _ _ _).mp accepted.1)
      (checkJoinCode_sound program _ joins tail accepted.2)
  case cases cases =>
    rw [checkJoinCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at accepted
    refine .cases accepted.1.1 accepted.1.2 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkJoinCode_sound program scope joins alt.getCode
      (accepted.2 ⟨alt, member'⟩ (by simp))
  case jp decl continuation =>
    rw [checkJoinCode, Bool.and_eq_true] at accepted
    exact .join (checkJoinCode_sound program _ joins decl.value accepted.1)
      (checkJoinCode_sound program scope _ continuation accepted.2)
  case jmp id args =>
    rw [checkJoinCode] at accepted
    cases found : findJoinPoint? joins id with
    | none => simp [found] at accepted
    | some decl =>
      simp only [found, decide_eq_true_eq] at accepted
      exact .jump found accepted.1 accepted.2
  all_goals simp [checkJoinCode] at accepted
termination_by sizeOf code
decreasing_by
  all_goals rw [equation]
  all_goals first
    | exact caseBodySmaller _ _ member'
    | exact joinBodySmaller _ _
    | simp_wf; omega

theorem checkJoinCode_iff (program : ImpureProgram) (scope : Scope) (joins : JoinEnv)
    (code : LCNF.Code .impure) :
    checkJoinCode program scope joins code = true ↔ JoinCode program scope joins code := by
  refine ⟨checkJoinCode_sound program scope joins code, ?_⟩
  intro valid
  induction valid with
  | ret inScope => simp [checkJoinCode, inScope]
  | letBind value _ ih => simp [checkJoinCode, (checkCoreLet_iff _ _ _).mpr value, ih]
  | cases inScope table _ ih =>
    rw [checkJoinCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨⟨inScope, table⟩, fun alt _ => ih alt.val (by simpa using alt.property)⟩
  | join _ _ body next => simp [checkJoinCode, body, next]
  | jump found arity operands => simp [checkJoinCode, found, arity, operands]

instance (program : ImpureProgram) (scope : Scope) (joins : JoinEnv) (code : LCNF.Code .impure) :
    Decidable (JoinCode program scope joins code) :=
  decidable_of_iff _ (checkJoinCode_iff program scope joins code)

theorem CoreCode.toJoinCode {program : ImpureProgram} {scope : Scope}
    {code : LCNF.Code .impure} (valid : CoreCode program scope code) (joins : JoinEnv) :
    JoinCode program scope joins code := by
  induction valid with
  | ret inScope => exact .ret inScope
  | letBind value _ next => exact .letBind value next
  | cases inScope table _ branches => exact .cases inScope table branches

/-- The parameter list is nonempty for both code and extern declarations.
The only allowed external symbol is the binary `Nat.add`. -/
def JoinDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => JoinCode program { vars := (paramIds decl.params).map (·.name) } [] body
    | .extern _ => decl.name = ``Nat.add ∧ decl.params.size = 2

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (JoinDecl program decl) := by
  unfold JoinDecl
  split <;> infer_instance

/-- Talos exports use rendered names, so their strings must be distinct as
well as the underlying Lean declaration names. -/
structure JoinProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, JoinDecl program decl

/-- A structural check on the stored declaration group and its lexically scoped code. -/
def checkJoinProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (JoinDecl program decl))

theorem checkJoinProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkJoinProgram program entryName = true ↔ JoinProgram program entryName := by
  simp only [checkJoinProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩,
      source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (JoinProgram program entryName) :=
  decidable_of_iff _ (checkJoinProgram_iff program entryName)

theorem CoreProgram.toJoinProgram {program : ImpureProgram} {entryName : Name}
    (source : CoreProgram program entryName) : JoinProgram program entryName := by
  refine ⟨source.namesUnique, source.exportsUnique, source.entry, ?_⟩
  intro decl member
  obtain ⟨positive, unique, valid⟩ := source.declarations decl member
  refine ⟨positive, unique, ?_⟩
  cases value : decl.value with
  | extern _ => simpa only [value] using valid
  | code code =>
    rw [value] at valid
    exact CoreCode.toJoinCode valid []

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.tobject) := by
  cases type with
  | const name levels =>
    cases levels with
    | nil => exact decidable_of_iff (name = `tobj) (by simp [LCNF.ImpureType.tobject])
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)

/-- The uniform representation annotation on every let and case result. -/
def checkJoinAnnotations : LCNF.Code .impure → Bool
  | .let decl tail => decide (decl.type = LCNF.ImpureType.tobject) && checkJoinAnnotations tail
  | .cases cases => decide (cases.resultType = LCNF.ImpureType.tobject) &&
      cases.alts.attach.all (fun alt => checkJoinAnnotations alt.val.getCode)
  | .jp decl continuation =>
      decide (decl.type = LCNF.ImpureType.tobject ∧
        ∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) &&
        checkJoinAnnotations decl.value && checkJoinAnnotations continuation
  | _ => true
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property
  · exact joinBodySmaller _ _
  · simp_wf
    omega

/-- The annotation profile is independent of syntax, scope, and call closure. -/
def CanonicalJoinDecl (decl : LCNF.Decl .impure) : Prop :=
  decl.type = LCNF.ImpureType.tobject ∧
    (∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) ∧
    match decl.value with
    | .code body => checkJoinAnnotations body = true
    | .extern _ => True

instance (decl : LCNF.Decl .impure) : Decidable (CanonicalJoinDecl decl) := by
  unfold CanonicalJoinDecl
  split <;> infer_instance

def CanonicalJoinProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls.toList, CanonicalJoinDecl decl

instance (program : ImpureProgram) : Decidable (CanonicalJoinProgram program) :=
  inferInstanceAs (Decidable (∀ decl ∈ program.decls.toList, CanonicalJoinDecl decl))

theorem joinAnnotations_let {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (typed : checkJoinAnnotations (.let decl tail) = true) :
    decl.type = LCNF.ImpureType.tobject ∧ checkJoinAnnotations tail = true := by
  simpa only [checkJoinAnnotations, Bool.and_eq_true, decide_eq_true_eq] using typed

theorem joinAnnotations_cases {cases : LCNF.Cases .impure}
    (typed : checkJoinAnnotations (.cases cases) = true) :
    cases.resultType = LCNF.ImpureType.tobject ∧
      ∀ alt ∈ cases.alts.toList, checkJoinAnnotations alt.getCode = true := by
  rw [checkJoinAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at typed
  exact ⟨typed.1, fun alt member => typed.2 ⟨alt, by simpa using member⟩ (by simp)⟩

theorem joinAnnotations_join {decl : LCNF.FunDecl .impure} {continuation : LCNF.Code .impure}
    (typed : checkJoinAnnotations (.jp decl continuation) = true) :
    decl.type = LCNF.ImpureType.tobject ∧
      (∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) ∧
      checkJoinAnnotations decl.value = true ∧ checkJoinAnnotations continuation = true := by
  simp only [checkJoinAnnotations, Bool.and_eq_true, decide_eq_true_eq] at typed
  exact ⟨typed.1.1.1, typed.1.1.2, typed.1.2, typed.2⟩

private theorem coreAnnotations_toJoin {program : ImpureProgram} {scope : Scope}
    {code : LCNF.Code .impure} (valid : CoreCode program scope code)
    (typed : checkCoreAnnotations code = true) : checkJoinAnnotations code = true := by
  induction valid with
  | ret => simp [checkJoinAnnotations]
  | letBind _ _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
    simp [checkJoinAnnotations, annotation, ih next]
  | cases _ _ _ ih =>
    obtain ⟨annotation, branches⟩ := coreAnnotations_cases typed
    rw [checkJoinAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨annotation, fun alt _ => ih alt.val (by simpa using alt.property)
      (branches alt.val (by simpa using alt.property))⟩

theorem CanonicalCoreProgram.toCanonicalJoinProgram {program : ImpureProgram} {entryName : Name}
    (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
    CanonicalJoinProgram program := by
  intro decl member
  obtain ⟨result, params, typed⟩ := canonical decl member
  refine ⟨result, params, ?_⟩
  cases value : decl.value with
  | extern _ => trivial
  | code code =>
    have valid := (source.declarations decl member).2.2
    rw [value] at valid typed
    exact coreAnnotations_toJoin valid typed

end FirBlueprint.Contracts.JoinFragment
