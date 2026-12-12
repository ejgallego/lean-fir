import FirBlueprint.Targets.ExternalSiteCost
import FirBlueprint.Targets.UnifiedExternalMeter

/-! A source-only calculation of the response shape, independent of concrete memory and of dispatcher success. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF
open private naturalValue? naturalValue?_iff from FirBlueprint.Targets.UnifiedExternalMeter

inductive Answer
  | natural (n : Nat)
  | integer (z : Int)

def Answer.shape : Answer → PureExternalResultShape
  | .natural n => .natural n
  | .integer z => Rooted.signedShape z

def Answer.allowed : Answer → Bool
  | .natural _ => true
  | .integer z => (Signed.tag? z).isNone

def compute? (rt : RuntimeState) (req : ExternalRequest) : Option Answer := do
  if req.name == ``Nat.add then
    let [u,v] := req.args.toList | none
    let a ← naturalValue? rt req.name u
    let b ← naturalValue? rt req.name v
    return .natural (a+b)
  else
    let op ← Signed.lookup? req.name
    let z ← (op.eval req rt).toOption
    return .integer z

def measure? (s : MachineState) (decl : LCNF.LetDecl .impure) : Option Answer := do
  let .fap name xs := decl.value | none
  let callee ← s.program.findDecl? name
  let vs ← (evalArgs s.env xs).toOption
  compute? s.runtime (declarationExternalRequest callee vs)

def admission? (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) (s : MachineState) :
    Option Nat := do
  let answer ← measure? s decl
  if exactObject ctx decl && answer.allowed then some answer.shape.cost else none

def paid? (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) (s : MachineState) :
    Option Nat := do
  let answer ← measure? s decl
  if directionalObject ctx decl then some answer.shape.cost else none

variable {rt : RuntimeState} {req : ExternalRequest} {answer : Answer}

theorem computed (eq : compute? rt req = some answer) :
    validationExternals.call req rt = .ok (answer.shape.response rt) := by
  unfold compute? at eq
  split at eq
  · rename_i h
    have name := eq_of_beq h
    split at eq
    · rename_i u v read
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
      obtain ⟨a,left,b,right,rfl⟩ := eq
      have args : req.args = #[u,v] := by simpa using congrArg List.toArray read
      exact (validation_natAdd (show NatAddInputs req rt a b from
        ⟨name,_,_,args,naturalValue?_iff.mp left,naturalValue?_iff.mp right⟩)).1
    · contradiction
  · cases opEq : Signed.lookup? req.name with
    | none => simp [opEq] at eq
    | some op =>
      cases ev : op.eval req rt with
      | error => simp [opEq,ev,Except.toOption] at eq
      | ok z =>
        simp [opEq,ev,Except.toOption] at eq
        subst answer
        exact (Signed.validation_iff (Signed.lookup_iff.mp opEq)).mpr
          ⟨z,Signed.eval_iff.mp ev,(Rooted.signedShape_eq z rt).2.1.symm⟩

theorem add {a b : Nat} (input : NatAddInputs req rt a b) :
    compute? rt req = some (.natural (a+b)) := by
  obtain ⟨name,u,v,eq,left,right⟩ := input
  simp [compute?,name,eq,naturalValue?_iff.mpr left,naturalValue?_iff.mpr right]

theorem signed {op : Signed.Op} {z : Int} (name : req.name = op.name)
    (input : Signed.Inputs rt op req.args.toList z) :
    compute? rt req = some (.integer z) := by
  have ne : req.name ≠ ``Nat.add := by rw [name]; cases op <;> decide
  have h : op.eval req rt = .ok z := Signed.eval_iff.mpr input
  simp [compute?,ne,Signed.lookup_iff.mpr name,h,Except.toOption]

end FirBlueprint.Targets.ExternalSite

/-! The check decides both production judgments even on nonreturning states. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

variable {vs : Array Value} {answer : Answer}

theorem Rows.measure (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (read : evalArgs s.env xs = .ok vs)
    (h : compute? s.runtime (declarationExternalRequest callee vs) = some answer) :
    measure? s decl = some answer := by
  simp [measure?,r.fap,p,r.found,read,Except.toOption,h]

theorem Rows.response (r : Rows ctx decl name xs callee)
    (p : s.program = ctx.program) (h : measure? s decl = some answer) :
    ∃ vs, evalArgs s.env xs = .ok vs ∧
      validationExternals.call (declarationExternalRequest callee vs) s.runtime =
        .ok (answer.shape.response s.runtime) := by
  cases read : evalArgs s.env xs with
  | error => simp [measure?,r.fap,p,r.found,read,Except.toOption] at h
  | ok vs =>
    refine ⟨vs,rfl,ExternalSite.computed ?_⟩
    simpa [measure?,r.fap,p,r.found,read,Except.toOption] using h

theorem Rows.checked (r : Rows ctx decl name xs callee) (number : Numeric name)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) :
    (Advances validationExternals s ↔ (measure? s decl).isSome) ∧
    Decision ctx decl tail s (admission? ctx decl s) := by
  by_cases advanced : Advances validationExternals s
  · rcases number with rfl | ⟨op,rfl⟩
    · obtain ⟨vs,a,b,read,input,_,ok,price⟩ := r.natural p control nonempty advanced
      have h := r.measure p read (add input)
      rw [admission?,h]
      refine ⟨iff_of_true advanced rfl,?_⟩
      simp only [Option.bind_eq_bind,Option.bind,Answer.allowed,Bool.and_true]
      exact r.decide nonempty ok (fun e => ⟨_,_,.inr (.inl (price e))⟩)
    · obtain ⟨vs,z,read,input,_,ok,price⟩ := r.signed p control nonempty advanced
      have named : (declarationExternalRequest callee vs).name = op.name := r.named
      have h := r.measure p read (ExternalSite.signed named input)
      rw [admission?,h]
      refine ⟨iff_of_true advanced rfl,?_⟩
      have test : (exactObject ctx decl && (Signed.tag? z).isNone) = true ↔
          exactObject ctx decl = true ∧ ¬ Signed.small z := by simp [Signed.none_iff]
      simp only [Option.bind_eq_bind,Option.bind,Answer.allowed,Answer.shape,
        (Rooted.signedShape_eq z s.runtime).2.2]
      exact r.decide nonempty (ok.trans test.symm) fun e =>
        ⟨_,_,.inl (price (test.mp e).1 (test.mp e).2)⟩
  · have no := mt (r.advances_iff (impl := validationExternals) p control nonempty).mpr advanced
    cases h : measure? s decl with
    | none =>
      rw [admission?,h]
      exact ⟨iff_of_false advanced (by decide),r.reject nonempty number p control no⟩
    | some ans =>
      obtain ⟨vs,read,called⟩ := r.response p h
      exact (no ⟨_,_,read,called⟩).elim

end FirBlueprint.Targets.ExternalSite

/-! A separate test computes the price for response-based execution under directional refinement. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

def Priced (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) (impl : ExternalImpl)
    (s : MachineState) (cost : Nat) : Prop :=
  ∃ after v, ∃ call : ExternalCallShape ctx impl s.runtime s.env decl after v,
    ∃ shape : PureExternalResultShape, call.resultKind = .tobject ∧
      call.resultKind = shape.resultKind ∧ call.response = shape.response s.runtime ∧
      cost = shape.cost

theorem Answer.kind (a : Answer) : a.shape.resultKind = .tobject := by
  cases a with
  | natural => rfl
  | integer z => exact (Rooted.signedShape_eq z {}).1

theorem Rows.paid_iff (r : Rows ctx decl name xs callee) (number : Numeric name)
    (p : s.program = ctx.program) (control : s.control = .code (.let decl tail))
    (nonempty : xs.isEmpty = false) (cost : Nat) :
    paid? ctx decl s = some cost ↔ Priced ctx decl validationExternals s cost := by
  constructor
  · intro h
    cases measured : measure? s decl with
    | none => simp [paid?,measured] at h
    | some ans =>
      simp only [paid?,measured,Option.bind_eq_bind,Option.bind] at h
      split at h
      · rename_i ok
        obtain ⟨_,read,called⟩ := r.response p measured
        obtain ⟨call,_,kind,response,_⟩ := r.bind nonempty read called ok
        exact ⟨_,_,call,ans.shape,kind,kind.trans ans.kind.symm,response,(Option.some.inj h).symm⟩
      · contradiction
  · rintro ⟨_,_,call,shape,kind,result,resp,rfl⟩
    obtain ⟨steps,dir⟩ := (r.shape_iff (impl := validationExternals) p control nonempty).mp
      ⟨_,_,⟨call⟩⟩
    obtain ⟨ans,measured⟩ := Option.isSome_iff_exists.mp ((r.checked number p control nonempty).1.mp steps)
    obtain ⟨_,read,called⟩ := r.response p measured
    have same := (r.fixed read called call).1
    have price := price_eq s.runtime (same.symm.trans resp) (ans.kind.trans (kind.symm.trans result))
    have out : r.profile.result = .tobject := (r.unique call).2.2.2.2.2.2.2.trans kind
    simp [paid?,measured,directionalObject,r.computed,dir,out,price]

theorem paid_of_admitted (cost : Nat) (ok : admission? ctx decl s = some cost) :
    paid? ctx decl s = some cost := by
  cases h : measure? s decl with
  | none => simp [admission?,h] at ok
  | some ans =>
    simp only [admission?,h,Option.bind_eq_bind,Option.bind] at ok
    split at ok
    · rename_i test
      have dir := directional_of_exact (Bool.and_eq_true_iff.mp test).1
      simpa only [paid?,h,Option.bind_eq_bind,Option.bind,dir,↓reduceIte] using ok
    · contradiction

end FirBlueprint.Targets.ExternalSite
