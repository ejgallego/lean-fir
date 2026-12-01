import Fir.LeanIR.Phase

/-! The Tier 2 source fragment on final impure LCNF. -/

open Lean Lean.Compiler

namespace FirBlueprint.Contracts.CoreFragment

open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (declBinders paramIds)

structure Scope where
  vars : List Name
  /-- The compiler's result selector can refine internal calls within the
  object family. Projection needs a stable `tobject` operand because the
  support check rejects the `tagged` lane. -/
  internalResults : List Name := []

def Scope.bind (scope : Scope) (program : ImpureProgram) (decl : LCNF.LetDecl .impure) : Scope :=
  let internal : Bool := match decl.value with
    | .fap name _ => (program.findDecl? name).any fun target =>
        match target.value with
        | .code _ => true
        | .extern _ => false
    | _ => false
  { vars := decl.fvarId.name :: scope.vars
    internalResults := if internal then decl.fvarId.name :: scope.internalResults
      else scope.internalResults }

/-- Every Tier 2 operand is a variable in the current lexical scope. -/
def ScopedArg (scope : Scope) : LCNF.Arg .impure → Prop
  | .fvar id => id.name ∈ scope.vars
  | .erased => False
  | .type _ impossible => nomatch impossible

instance (scope : Scope) (arg : LCNF.Arg .impure) : Decidable (ScopedArg scope arg) := by
  cases arg with
  | fvar id => exact inferInstanceAs (Decidable (id.name ∈ scope.vars))
  | erased => exact inferInstanceAs (Decidable False)
  | type _ impossible => nomatch impossible

def ScopedArgs (scope : Scope) (args : Array (LCNF.Arg .impure)) : Prop :=
  ∀ arg ∈ args.toList, ScopedArg scope arg

instance (scope : Scope) (args : Array (LCNF.Arg .impure)) : Decidable (ScopedArgs scope args) :=
  inferInstanceAs (Decidable (∀ arg ∈ args.toList, ScopedArg scope arg))

/-- Ordinary constructor headers and object fields, including nullary tags. -/
def ObjectConstructor (info : LCNF.CtorInfo) (arity : Nat) : Prop :=
  info.cidx < 244 ∧ info.size = arity ∧ info.usize = 0 ∧ info.ssize = 0

instance (info : LCNF.CtorInfo) (arity : Nat) : Decidable (ObjectConstructor info arity) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Named calls are saturated and non-nullary. Lookup includes the current
and all other declarations, independently of declaration order. -/
def CoreCall (program : ImpureProgram) (name : Name) (arity : Nat) : Prop :=
  match program.findDecl? name with
  | some target => 0 < arity ∧ arity = target.params.size
  | none => False

instance (program : ImpureProgram) (name : Name) (arity : Nat) :
    Decidable (CoreCall program name arity) := by
  unfold CoreCall
  split <;> infer_instance

/-- Final impure object projection uses `oproj`. The stable-lane premise
allows parameters, ordinary let results, and `Nat.add` results. Internal
call results can still be returned, tested, passed, or stored in fields. -/
inductive CoreLet (program : ImpureProgram) (scope : Scope) : LCNF.LetValue .impure → Prop where
  | literal (n : Nat) : CoreLet program scope (.lit (.nat n))
  | ctor {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
      (layout : ObjectConstructor info args.size) (fields : ScopedArgs scope args) :
      CoreLet program scope (.ctor info args)
  | proj (index : Nat) {id : FVarId} (inScope : id.name ∈ scope.vars)
      (stable : id.name ∉ scope.internalResults) :
      CoreLet program scope (.oproj index id)
  | call {name : Name} {args : Array (LCNF.Arg .impure)}
      (target : CoreCall program name args.size) (operands : ScopedArgs scope args) :
      CoreLet program scope (.fap name args)

/-- Constructor alternatives are tested in source order. The optional default
must be last. Object tag tests use the full unsigned 64-bit discriminator. -/
def CoreCaseTable : List (LCNF.Alt .impure) → Prop
  | [] => True
  | .ctorAlt info _ :: rest => info.cidx < UInt64.size ∧ CoreCaseTable rest
  | .default _ :: rest => rest = []
  | .alt _ _ _ impossible :: _ => nomatch impossible

instance decidableCoreCaseTable (alts : List (LCNF.Alt .impure)) :
    Decidable (CoreCaseTable alts) :=
  match alts with
  | [] => isTrue True.intro
  | .ctorAlt _ _ :: rest => by
    rw [CoreCaseTable]
    letI := decidableCoreCaseTable rest
    infer_instance
  | .default _ :: [] => isTrue rfl
  | .default _ :: _ :: _ => isFalse (by
    rw [CoreCaseTable]
    exact List.cons_ne_nil _ _)
  | .alt _ _ _ impossible :: _ => nomatch impossible

/-- Branch bodies inherit the discriminator's scope. Each alternative extends
that scope only with its own lets. Declaration-wide binder uniqueness is
checked at `CoreDecl`, which also covers distinct names across branches. -/
inductive CoreCode (program : ImpureProgram) : Scope → LCNF.Code .impure → Prop where
  | ret {scope : Scope} {id : FVarId} (inScope : id.name ∈ scope.vars) :
      CoreCode program scope (.return id)
  | letBind {scope : Scope} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      (value : CoreLet program scope decl.value)
      (next : CoreCode program (scope.bind program decl) tail) :
      CoreCode program scope (.let decl tail)
  | cases {scope : Scope} {cases : LCNF.Cases .impure}
      (inScope : cases.discr.name ∈ scope.vars) (table : CoreCaseTable cases.alts.toList)
      (branches : ∀ alt ∈ cases.alts.toList, CoreCode program scope alt.getCode) :
      CoreCode program scope (.cases cases)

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

def checkCoreCode (program : ImpureProgram) (scope : Scope) : LCNF.Code .impure → Bool
  | .return id => decide (id.name ∈ scope.vars)
  | .let decl tail =>
      checkCoreLet program scope decl.value && checkCoreCode program (scope.bind program decl) tail
  | .cases cases =>
      decide (cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList) &&
        cases.alts.attach.all (fun alt => checkCoreCode program scope alt.val.getCode)
  | _ => false
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property

private theorem checkCoreCode_sound (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) (accepted : checkCoreCode program scope code = true) :
    CoreCode program scope code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkCoreCode] at accepted
    exact .ret (of_decide_eq_true accepted)
  case «let» decl tail =>
    rw [checkCoreCode, Bool.and_eq_true] at accepted
    exact .letBind ((checkCoreLet_iff _ _ _).mp accepted.1)
      (checkCoreCode_sound program _ tail accepted.2)
  case cases cases =>
    rw [checkCoreCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at accepted
    refine .cases accepted.1.1 accepted.1.2 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkCoreCode_sound program scope alt.getCode
      (accepted.2 ⟨alt, member'⟩ (by simp))
  all_goals simp [checkCoreCode] at accepted
termination_by sizeOf code
decreasing_by
  · subst code
    simp_wf
    omega
  · rw [equation]
    exact caseBodySmaller _ _ member'

theorem checkCoreCode_iff (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) : checkCoreCode program scope code = true ↔ CoreCode program scope code := by
  refine ⟨checkCoreCode_sound program scope code, ?_⟩
  intro valid
  induction valid with
  | ret inScope => simp [checkCoreCode, inScope]
  | letBind value _ ih => simp [checkCoreCode, (checkCoreLet_iff _ _ _).mpr value, ih]
  | cases inScope table _ ih =>
    rw [checkCoreCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨⟨inScope, table⟩, fun alt _ => ih alt.val (by simpa using alt.property)⟩

instance (program : ImpureProgram) (scope : Scope) (code : LCNF.Code .impure) :
    Decidable (CoreCode program scope code) :=
  decidable_of_iff _ (checkCoreCode_iff program scope code)

/-- The parameter list is nonempty for both code and extern declarations.
The only allowed external symbol is the binary `Nat.add`. -/
def CoreDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => CoreCode program { vars := (paramIds decl.params).map (·.name) } body
    | .extern _ => decl.name = ``Nat.add ∧ decl.params.size = 2

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (CoreDecl program decl) := by
  unfold CoreDecl
  split <;> infer_instance

def isCodeDecl (decl : LCNF.Decl .impure) : Bool :=
  match decl.value with
  | .code _ => true
  | .extern _ => false

/-- Talos exports use rendered names, so their strings must be distinct as
well as the underlying Lean declaration names. -/
structure CoreProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, CoreDecl program decl

/-- A structural check on the stored declaration group and its lexically scoped code. -/
def checkCoreProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (CoreDecl program decl))

theorem checkCoreProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkCoreProgram program entryName = true ↔ CoreProgram program entryName := by
  simp only [checkCoreProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩,
      source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (CoreProgram program entryName) :=
  decidable_of_iff _ (checkCoreProgram_iff program entryName)

private instance (type : Expr) : Decidable (type = LCNF.ImpureType.tobject) := by
  cases type with
  | const name levels =>
    cases levels with
    | nil => exact decidable_of_iff (name = `tobj) (by simp [LCNF.ImpureType.tobject])
    | cons _ _ => exact isFalse (by intro equal; cases equal)
  | _ => exact isFalse (by intro equal; cases equal)

/-- The uniform representation annotation on every let and case result. -/
def checkCoreAnnotations : LCNF.Code .impure → Bool
  | .let decl tail => decide (decl.type = LCNF.ImpureType.tobject) && checkCoreAnnotations tail
  | .cases cases => decide (cases.resultType = LCNF.ImpureType.tobject) &&
      cases.alts.attach.all (fun alt => checkCoreAnnotations alt.val.getCode)
  | _ => true
termination_by code => sizeOf code
decreasing_by
  · simp_wf
    omega
  · exact caseBodySmaller _ _ alt.property

/-- The annotation profile is independent of syntax, scope, and call closure. -/
def CanonicalCoreDecl (decl : LCNF.Decl .impure) : Prop :=
  decl.type = LCNF.ImpureType.tobject ∧
    (∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) ∧
    match decl.value with
    | .code body => checkCoreAnnotations body = true
    | .extern _ => True

instance (decl : LCNF.Decl .impure) : Decidable (CanonicalCoreDecl decl) := by
  unfold CanonicalCoreDecl
  split <;> infer_instance

def CanonicalCoreProgram (program : ImpureProgram) : Prop :=
  ∀ decl ∈ program.decls.toList, CanonicalCoreDecl decl

instance (program : ImpureProgram) : Decidable (CanonicalCoreProgram program) :=
  inferInstanceAs (Decidable (∀ decl ∈ program.decls.toList, CanonicalCoreDecl decl))

theorem coreAnnotations_let {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (typed : checkCoreAnnotations (.let decl tail) = true) :
    decl.type = LCNF.ImpureType.tobject ∧ checkCoreAnnotations tail = true := by
  simpa only [checkCoreAnnotations, Bool.and_eq_true, decide_eq_true_eq] using typed

theorem coreAnnotations_cases {cases : LCNF.Cases .impure}
    (typed : checkCoreAnnotations (.cases cases) = true) :
    cases.resultType = LCNF.ImpureType.tobject ∧
      ∀ alt ∈ cases.alts.toList, checkCoreAnnotations alt.getCode = true := by
  rw [checkCoreAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at typed
  exact ⟨typed.1, fun alt member => typed.2 ⟨alt, by simpa using member⟩ (by simp)⟩

end FirBlueprint.Contracts.CoreFragment
