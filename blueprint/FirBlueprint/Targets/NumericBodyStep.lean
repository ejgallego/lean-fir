import FirBlueprint.Targets.NumericBody

/-! A successful calculation replays all three source advances and restores the caller's environment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

theorem three (r : Rows ctx decl name xs callee) (nonempty : xs.isEmpty = false)
    {vs : Array Value} {res : ExternalResponse}
    (read : evalArgs env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) rt = .ok res) (tail : LCNF.Code .impure) :
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail))
      (sourceCodeState ctx
        (semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt res)
        (bind env decl.fvarId res.value) tail) := by
  let s := sourceCodeState ctx rt env (.let decl tail)
  let mid := staged s decl tail name vs
  have arity := (evalArgs_size_of_ok read).trans r.arity
  have full : vs.isEmpty = false := by simpa [Array.isEmpty,evalArgs_size_of_ok read] using nonempty
  obtain ⟨bound,ok⟩ := bindParams_exists_of_size_eq _ _ arity.symm
  let waiting := {mid with env := bound, joins := []}
  obtain ⟨_,ext⟩ := r.ext
  have request : coreStep mid = .external (declarationExternalRequest callee vs) waiting := by
    have lookup : mid.program.findDecl? name = some callee := r.found
    have control : mid.control = .invokeName name vs := rfl
    simp [coreStep,control,full,invokeDecl,lookup,← arity,ok,ext,declarationExternalRequest,
      r.named,waiting]
  have first : executeStep impl s = .next mid := stage (s := s) rfl r.fap read
  have second : executeStep impl mid =
      .next (resumeExternal (declarationExternalRequest callee vs) waiting res) := by
    simp [executeStep,request,show waiting.runtime = rt from rfl,called]
  exact .step first (.step second (.step rfl (.refl _)))

def Valid (ctx : Fir.Wasm.Context) (code : LCNF.Code .impure) :=
  ConcreteStructuredAlignedValidationState ctx.program ctx .tobject code

def Ready (ctx : Fir.Wasm.Context) (impl : ExternalImpl) (rt : RuntimeState)
    (env : Env) (decl : LCNF.LetDecl .impure) (tail : LCNF.Code .impure) (first : Result) : Prop :=
  let next := bind env decl.fvarId first.value
  let code := LCNF.Code.let decl tail
  Valid ctx tail ∧
  (Typed ctx env → Typed ctx next) ∧
  (∃ count, NatFragment.advances code = NatFragment.advances tail + count ∧
    ExecSteps impl count (sourceCodeState ctx rt env code)
      (sourceCodeState ctx first.runtime next tail)) ∧
  ∀ after value cost, Rooted.PaidBody ctx impl .tobject first.runtime next tail
    after value (NatFragment.advances tail) cost →
    Rooted.PaidBody ctx impl .tobject rt env code after value (NatFragment.advances code)
      (first.bytes + cost)

end FirBlueprint.Targets.NumericBody

/-! Literal and external lets preserve the same residual validator and binding invariant. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

open private executeStep_source_let from FirTalos.Correctness.Program

theorem literalReady (op : decl.value = .lit (.nat n)) (kind : letValueKind decl = .ok .tobject)
    (valid : Valid ctx (.let decl tail)) :
    Ready ctx impl rt env decl tail
      ⟨(literal rt (.nat n)).1,(literal rt (.nat n)).2,naturalAllocationBytes n⟩ := by
  have validation := valid
  obtain ⟨_,_,_,_,focus,_,align⟩ := validation
  obtain ⟨k,known,_⟩ := focus.let_eq
  have effective := supportedLetDeclKind?_effectiveLetValueKind known
  have written := align.letHead effective
  simp [effectiveLetValueKind,kind,op,Bind.bind,Except.bind,Pure.pure,Except.pure] at effective
  subst k
  have result : SourceLetResult ctx rt env decl (literal rt (.nat n)).1 (literal rt (.nat n)).2 := by
    simp [SourceLetResult,evalLetValue,op,Pure.pure,Except.pure]
  have ty : SemanticValueAtAbi .tobject (literal rt (.nat n)).2 := Rooted.object (shape := .natural n) rt rfl
  have ok : ∀ facts, ReuseBudgetedDirectSupported ctx facts decl :=
    fun _ => .inr (.inl (.intro n op kind written))
  have later : Valid ctx tail := by
    obtain ⟨_,_,_,_,h⟩ := ConcreteStructuredAlignedValidationState.letContinuation valid (by
      intro loc k accepted
      have eq := supportedLetDeclKind?_effectiveLetValueKind accepted
      simp [effectiveLetValueKind,kind,op,Bind.bind,Except.bind,Pure.pure,Except.pure] at eq
      subst k
      exact written)
    exact h
  refine ⟨later,fun h => h.extend written ty,
    ⟨1,by simp [NatFragment.advances,op],.step (executeStep_source_let impl ctx _ _ _ _ _ _ result) (.refl _)⟩,?_⟩
  intro after val cost suffix
  have paid := Rooted.PaidBody.direct ok result suffix
  simpa only [NatFragment.advances,op,directLetAllocationCost] using paid

end FirBlueprint.Targets.NumericBody

/-! The directional profile constructs each call without an exact-row or heap-result hypothesis. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.ExternalSite
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NumericBody

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {code tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}
  {rt : RuntimeState} {env : Env} {id : FVarId} {n : Nat}

open private externalNamedResultCompiledForValidation from FirTalos.ConcreteStructuredValidation

theorem callReady (valid : Valid ctx (.let decl tail))
    (r : Rows ctx decl name xs callee) (num : Numeric name)
    (nonempty : xs.isEmpty = false)
    (dir : r.profile.directional = true) (kind : r.result = .tobject)
    (agrees : Agrees impl)
    {vs : Array Value} {a : Answer}
    (read : evalArgs env xs = .ok vs)
    (computed : compute? rt (declarationExternalRequest callee vs) = some a) :
    let res := a.shape.response rt
    Ready ctx impl rt env decl tail
      ⟨semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt res,
        res.value,a.shape.cost⟩ := by
  let s := sourceCodeState ctx rt env (.let decl tail)
  have out : r.profile.result = .tobject := kind
  have ok : directionalObject ctx decl = true := by
    simp [directionalObject,r.computed,dir,out]
  have named : Numeric (declarationExternalRequest callee vs).name := by
    change Numeric callee.name
    rw [r.named]
    exact num
  have called : impl.call (declarationExternalRequest callee vs) rt = .ok (a.shape.response rt) := by
    rw [agrees _ _ named]
    exact ExternalSite.computed computed
  obtain ⟨call,_,ty,resp,_⟩ := r.bind (s := s) nonempty read called ok
  have write := call.resultCompiled
  rw [ty] at write
  have compiled : ∀ {locals kind}, supportedLetDeclKind? ctx.program locals decl = some kind →
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId,kind) :=
    externalNamedResultCompiledForValidation call.valueEq call.declarationFound
    call.declarationExternal call.valueKind call.parameterSignature call.resultCompiled
  obtain ⟨_,_,_,_,later⟩ := ConcreteStructuredAlignedValidationState.letContinuation valid compiled
  refine ⟨later,fun h => h.extend write (Rooted.object rt a.kind),
    ⟨3,by simp [NatFragment.advances,r.fap],three r nonempty read called tail⟩,?_⟩
  intro after val cost suffix
  have paid := Rooted.PaidBody.call call a.shape (ty.trans a.kind.symm) resp suffix
  simpa only [NatFragment.advances,r.fap,s,sourceCodeState] using paid

theorem Producer.ready (valid : Valid ctx (.let decl tail))
    (head : Producer ctx.program decl) (h : Agrees impl) {first : Result}
    (one : one? ctx.program rt env decl = some first) :
    Ready ctx impl rt env decl tail first := by
  cases head with
  | lit op kind =>
    simp [one?,op] at one
    subst first
    exact literalReady op kind valid
  | @call name xs callee params op num nonempty found ext sig kinds =>
    obtain ⟨r⟩ := reconstruct valid op found ext (by simp [nonempty])
    obtain ⟨_,kind,dir⟩ := r.canonical sig kinds
    simp only [one?,op,found,Option.bind_eq_bind,Option.bind,Option.pure_def] at one
    cases read : evalArgs env xs with
    | error => simp [read,Except.toOption] at one
    | ok vs =>
      simp only [read,Except.toOption] at one
      cases a : compute? rt (declarationExternalRequest callee vs) with
      | none => simp [a] at one
      | some answer =>
        simp [a] at one
        subst first
        exact callReady valid r num nonempty dir kind h read a

end FirBlueprint.Targets.NumericBody
