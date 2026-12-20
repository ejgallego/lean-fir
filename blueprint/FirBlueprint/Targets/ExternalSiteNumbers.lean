import FirBlueprint.Targets.ExternalSiteShape
import FirBlueprint.Targets.RootedNumbers

/-! For Nat.add exact static alignment and two advancing source steps are necessary and sufficient. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

def Admitted (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (tail : LCNF.Code .impure) (impl : ExternalImpl) (s : MachineState) : Prop :=
  ∃ after v cost, PureExternalSupported ctx impl s.runtime s.env decl tail after v cost

def exactObject (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) :=
  (profile? ctx decl).any Profile.exactObject

def directionalObject (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) :=
  (profile? ctx decl).any fun p => p.directional && p.result == .tobject

def Numeric (name : Name) : Prop := name = ``Nat.add ∨ ∃ op : Signed.Op, name = op.name

theorem scalar {k : BoxedScalarKind} (h : PureScalarExternalName name k) :
    name ≠ ``Nat.add ∧ Signed.lookup? name = none := by
  cases h <;> exact ⟨by decide,rfl⟩

theorem Numeric.result (number : Numeric name) (fap : decl.value = .fap name xs)
    {rt after : RuntimeState} {env : Env} {val : Value} {cost : Nat}
    (supported : PureExternalSupported ctx impl rt env decl tail after val cost) :
    letValueKind decl = .ok .tobject := by
  rcases supported with integer | natural | scalar
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,kind,_⟩ := integer
    exact kind
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,kind,_⟩ := natural
    exact kind
  · obtain ⟨other,_,_,_,_,_,_,_,eq,allowed,_⟩ := scalar
    have same := (LCNF.LetValue.fap.inj (eq.symm.trans fap)).1
    rcases number with rfl | ⟨op,rfl⟩
    · exact ((ExternalSite.scalar allowed).1 same).elim
    · have none := (ExternalSite.scalar allowed).2
      rw [Signed.lookup_iff.mpr same] at none
      contradiction

theorem Rows.necessary (r : Rows ctx decl name xs callee)
    (number : Numeric name) (p : s.program = ctx.program)
    (control : s.control = .code (.let decl tail)) (nonempty : xs.isEmpty = false)
    (admit : Admitted ctx decl tail impl s) :
    Advances impl s ∧ exactObject ctx decl = true := by
  obtain ⟨after,v,cost,proof⟩ := admit
  obtain ⟨call⟩ := proof.callShapeExists
  have shape := call.toExternalCallShape
  obtain ⟨steps,dir⟩ := (r.shape_iff (impl := impl) p control nonempty).mp ⟨_,_,⟨shape⟩⟩
  have exactRow := Rooted.rows shape proof
  obtain ⟨_,_,_,raw,_,params,ann,result⟩ := r.unique shape
  have ty := Except.ok.inj (r.annotation.symm.trans (number.result r.fap proof))
  have equal := params.trans (exactRow.trans raw.symm)
  have out := result.trans (ann.symm.trans ty)
  exact ⟨steps,by simp [exactObject,r.computed,Profile.exactObject,dir,
    show r.profile.params = r.profile.raw from equal,
    show r.profile.result = .tobject from out]⟩

theorem Rows.natAdd_iff (r : Rows ctx decl ``Nat.add xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) :
    Admitted ctx decl tail validationExternals s ↔
      Advances validationExternals s ∧ exactObject ctx decl = true := by
  refine ⟨r.necessary (.inl rfl) p control nonempty,?_⟩
  rintro ⟨steps,ok⟩
  simp only [exactObject,r.computed,Option.any_some,Profile.exactObject,
    Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨dir,eq⟩,ty⟩ := ok
  obtain ⟨_,_,⟨call⟩⟩ := (r.shape_iff p control nonempty).mpr ⟨steps,dir⟩
  obtain ⟨named,_,_,raw,_,params,_,result⟩ := r.unique call
  obtain ⟨_,admit⟩ := (Rooted.natAdd_iff call named (result.symm.trans ty) tail).mpr
    (params.symm.trans (eq.trans raw))
  exact ⟨_,_,_,admit⟩

end FirBlueprint.Targets.ExternalSite

/-! The actual source request fixes the runtime and value indices of every admissible response. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

variable {vs : Array Value} {res : ExternalResponse}

def next (s : MachineState) (callee : LCNF.Decl .impure) (vs : Array Value)
    (res : ExternalResponse) := semanticExternalRuntimeAfter (declarationExternalRequest callee vs) s.runtime res

theorem Rows.named (r : Rows ctx decl name xs callee) : callee.name = name := by
  simpa [Fir.LeanIR.Program.findDecl?] using
    (Array.find?_eq_some_iff_getElem.mp r.found).1

theorem Rows.fixed (r : Rows ctx decl name xs callee)
    (read : evalArgs s.env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) s.runtime = .ok res)
    {after : RuntimeState} {val : Value}
    (call : ExternalCallShape ctx impl s.runtime s.env decl after val) :
    call.response = res ∧ after = next s callee vs res ∧ val = res.value := by
  obtain ⟨_,args,foreign,_⟩ := r.unique call
  have values := call.argumentsEvaluated
  rw [args] at values
  have same := Except.ok.inj (values.symm.trans read)
  have response := call.semanticCalled
  rw [same,foreign] at response
  have eq := Except.ok.inj (response.symm.trans called)
  exact ⟨eq,by rw [call.nextRuntimeEq,foreign,same,eq]; rfl,by rw [call.sourceValueEq,eq]⟩

theorem Rows.bind (r : Rows ctx decl name xs callee)
    (nonempty : xs.isEmpty = false)
    (read : evalArgs s.env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) s.runtime = .ok res)
    (ok : directionalObject ctx decl = true) :
    ∃ call : ExternalCallShape ctx impl s.runtime s.env decl (next s callee vs res) res.value,
      call.name = name ∧ call.resultKind = .tobject ∧ call.response = res ∧
      (call.parameterKinds = call.argumentKinds ↔ exactObject ctx decl = true) := by
  simp only [directionalObject,r.computed,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨after,v,⟨call⟩⟩ := r.shape nonempty (s := s) (impl := impl) ⟨_,_,read,called⟩ ok.1
  obtain ⟨resp,rfl,rfl⟩ := r.fixed read called call
  obtain ⟨named,_,_,raw,_,params,_,result⟩ := r.unique call
  refine ⟨call,named,result.symm.trans ok.2,resp,?_⟩
  simp only [exactObject,r.computed,Option.any_some,Profile.exactObject,ok.1,ok.2,
    Bool.true_and,beq_self_eq_true,Bool.and_true,beq_iff_eq]
  exact by rw [← raw,← params]; rfl

theorem directional_of_exact (ok : exactObject ctx decl = true) :
    directionalObject ctx decl = true := by
  unfold exactObject at ok
  unfold directionalObject
  cases h : profile? ctx decl <;> simp [h,Profile.exactObject] at ok ⊢
  exact ⟨ok.1.1,ok.2⟩

theorem Rows.admission_iff (r : Rows ctx decl name xs callee)
    (read : evalArgs s.env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) s.runtime = .ok res) :
    Admitted ctx decl tail impl s ↔
      ∃ cost, PureExternalSupported ctx impl s.runtime s.env decl tail
        (next s callee vs res) res.value cost := by
  constructor
  · rintro ⟨_,_,cost,h⟩
    obtain ⟨call⟩ := h.callShapeExists
    obtain ⟨_,rfl,rfl⟩ := r.fixed read called call.toExternalCallShape
    exact ⟨cost,h⟩
  · rintro ⟨cost,h⟩
    exact ⟨_,_,cost,h⟩

end FirBlueprint.Targets.ExternalSite

/-! Reconstruct the numerical inputs and exact admission prices from the successful suffix. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

def NaturalSite (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) (tail : LCNF.Code .impure)
    (xs : Array (LCNF.Arg .impure)) (callee : LCNF.Decl .impure) (s : MachineState) : Prop :=
  ∃ vs a b,
    let sum := semanticNaturalExternalResponse s.runtime (a+b)
    evalArgs s.env xs = .ok vs ∧ NatAddInputs (declarationExternalRequest callee vs) s.runtime a b ∧
    validationExternals.call (declarationExternalRequest callee vs) s.runtime = .ok sum ∧
    (Admitted ctx decl tail validationExternals s ↔ exactObject ctx decl = true) ∧
    (exactObject ctx decl = true →
      PureNaturalExternalSupported ctx validationExternals s.runtime s.env decl tail
        (next s callee vs sum) sum.value (naturalAllocationBytes (a+b)))

theorem Rows.natural (r : Rows ctx decl ``Nat.add xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) (advanced : Advances validationExternals s) :
    NaturalSite ctx decl tail xs callee s := by
  obtain ⟨vs,res,read,called⟩ := (r.advances_iff p control nonempty).mp advanced
  have named : (declarationExternalRequest callee vs).name = ``Nat.add := r.named
  obtain ⟨a,b,inputs,eq⟩ := (validation_natAdd_iff named).mp called
  have result := (validation_natAdd inputs).1
  refine ⟨vs,a,b,read,inputs,result,(r.natAdd_iff p control nonempty).trans (and_iff_right advanced),?_⟩
  intro exactRow
  obtain ⟨call,_,kind,_,aligned⟩ := r.bind nonempty read result (directional_of_exact exactRow)
  obtain ⟨_,args,foreign,_⟩ := r.unique call
  have ev := call.argumentsEvaluated
  rw [args] at ev
  exact natAdd_admission NatFragment.Source.provides call (by
    rw [foreign,Except.ok.inj (ev.symm.trans read)]
    exact inputs) kind (aligned.mpr exactRow)

def SignedSite (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) (tail : LCNF.Code .impure)
    (xs : Array (LCNF.Arg .impure)) (callee : LCNF.Decl .impure) (s : MachineState)
    (op : Signed.Op) : Prop :=
  ∃ vs z,
    let res := Signed.response s.runtime z
    evalArgs s.env xs = .ok vs ∧ Signed.Inputs s.runtime op vs.toList z ∧
    validationExternals.call (declarationExternalRequest callee vs) s.runtime = .ok res ∧
    (Admitted ctx decl tail validationExternals s ↔ exactObject ctx decl = true ∧ ¬ Signed.small z) ∧
    (exactObject ctx decl = true → ¬ Signed.small z →
      PureIntegerExternalSupported ctx validationExternals s.runtime s.env decl tail
        (next s callee vs res) res.value (Signed.bytes z))

theorem Rows.signed {op : Signed.Op} (r : Rows ctx decl op.name xs callee)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) (advanced : Advances validationExternals s) :
    SignedSite ctx decl tail xs callee s op := by
  obtain ⟨vs,res,read,called⟩ := (r.advances_iff p control nonempty).mp advanced
  have named : (declarationExternalRequest callee vs).name = op.name := r.named
  obtain ⟨z,inputs,rfl⟩ := (Signed.validation_iff named).mp called
  refine ⟨vs,z,read,inputs,called,?_⟩
  by_cases eq : exactObject ctx decl = true
  · obtain ⟨call,opEq,kind,resp,aligned⟩ := r.bind nonempty read called (directional_of_exact eq)
    have iffBig := Rooted.signed_iff call opEq kind tail
    rw [resp, Signed.matches_iff, and_iff_right (aligned.mpr eq)] at iffBig
    refine ⟨(r.admission_iff read called).trans (iffBig.trans (and_iff_right eq).symm),?_⟩
    intro _ big
    obtain ⟨y,_,other,_,admit⟩ := Signed.admission call opEq kind (aligned.mpr eq) tail
    have same := resp.symm.trans other
    have big' : ¬Signed.small y := (Signed.matches_iff _ _).mp
      ⟨z,by rw [← same,Signed.response,Signed.none_iff.mpr big]⟩
    simp [Signed.response,Signed.none_iff.mpr big,Signed.none_iff.mpr big',
      semanticIntegerExternalResponse,semanticIntegerResult,semanticIntegerCell] at same
    subst y
    exact admit big
  · have no : ¬Admitted ctx decl tail validationExternals s :=
      fun h => eq (r.necessary (.inr ⟨op,rfl⟩) p control nonempty h).2
    exact ⟨iff_of_false no (fun h => eq h.1),fun h => (eq h).elim⟩

end FirBlueprint.Targets.ExternalSite
