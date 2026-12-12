import FirBlueprint.Targets.ExternalSiteCurrent

/-! A single implementation for the mixed numeric fragment, including promoted tags. -/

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

def source : ExternalImpl where
  call req state := if req.name = ``Nat.add then NatFragment.Provider.addOnly.call req state
    else Signed.source.call req state

def provider : ConcreteExternalImpl where
  call req state := if req.name = ``Nat.add then NatFragment.Provider.handler.call req state
    else Signed.provider.call req state

def Agrees (impl : ExternalImpl) : Prop :=
  ∀ req rt, Numeric req.name → impl.call req rt = validationExternals.call req rt

theorem agrees : Agrees source := by
  intro req rt h
  rcases h with name | ⟨op,name⟩
  · simp [source,NatFragment.Provider.addOnly,name]
  · have ne : req.name ≠ ``Nat.add := by rw [name]; cases op <;> decide
    simp [source,ne,Signed.source,Signed.lookup_iff.mpr name]

theorem included : ExternalReplay.Included source validationExternals := by
  intro req rt response ok
  have num : Numeric req.name := by
    by_cases name : req.name = ``Nat.add
    · exact .inl name
    · simp [source,name] at ok
      obtain ⟨op,h,_⟩ := Signed.source_iff.mp ok
      exact .inr ⟨_,h⟩
  rw [← agrees req rt num]
  exact ok

theorem integer : provider.IntegerResultRefines source := by
  intro before w rt req src z heap word rel matchReq called paid
  by_cases name : src.name = ``Nat.add
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact NatFragment.Provider.integer rel matchReq called paid
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact Signed.integer rel matchReq called paid

theorem natural : FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines provider source := by
  intro before w rt req src n heap word rel matchReq called paid
  by_cases name : src.name = ``Nat.add
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact NatFragment.Provider.natural rel matchReq called paid
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact Signed.natural rel matchReq called paid

theorem scalar : FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines provider source := by
  intro before w rt req src b rel matchReq called
  by_cases name : src.name = ``Nat.add
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact NatFragment.Provider.scalar rel matchReq called
  · simp only [source,name,↓reduceIte] at called
    simp only [provider,matchReq.name,name,↓reduceIte]
    exact Signed.scalar rel matchReq called

end FirBlueprint.Targets.NumericBody

/-! A straight-line sequence of numeric calls, natural literals and a return. No entry arity or operand values are fixed. -/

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

inductive Producer (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.LetDecl .impure) : Prop
  | lit {n : Nat} (op : decl.value = .lit (.nat n)) (kind : letValueKind decl = .ok .tobject)
  | call {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
      {params : Array AbiKind} (op : decl.value = .fap name xs)
      (numeric : Numeric name) (nonempty : xs.isEmpty = false)
      (found : program.findDecl? name = some callee)
      (external : ∃ metadata, callee.value = .extern metadata)
      (sig : ExternalTypes.signature {params := callee.params.map (·.type), result := callee.type} =
        .ok {params, results := #[.tobject]})
      (kinds : params.toList.all wide = true)

inductive Body (program : Fir.LeanIR.ImpureProgram) : LCNF.Code .impure → Prop
  | ret {id : FVarId} : Body program (.return id)
  | cons {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure} (head : Producer program decl) (rest : Body program tail) :
      Body program (.let decl tail)

structure Result where
  runtime : RuntimeState
  value : Value
  bytes : Nat

def Result.pay (bytes : Nat) (r : Result) := {r with bytes := bytes + r.bytes}

def one? (program : Fir.LeanIR.ImpureProgram) (rt : RuntimeState) (env : Env)
    (decl : LCNF.LetDecl .impure) : Option Result := do
  match decl.value with
  | .lit (.nat n) =>
    let (rt',v) := literal rt (.nat n)
    return ⟨rt',v,naturalAllocationBytes n⟩
  | .fap name xs =>
    let callee ← program.findDecl? name
    let values ← (evalArgs env xs).toOption
    let req := declarationExternalRequest callee values
    let answer ← compute? rt req
    let response := answer.shape.response rt
    return ⟨semanticExternalRuntimeAfter req rt response,response.value,answer.shape.cost⟩
  | _ => none

def predict? (program : Fir.LeanIR.ImpureProgram) (rt : RuntimeState) (env : Env) :
    LCNF.Code .impure → Option Result
  | .return id => (lookup env id).map (fun v => ⟨rt,v,0⟩)
  | .let decl tail => do
    let first ← one? program rt env decl
    let rest ← predict? program first.runtime (bind env decl.fvarId first.value) tail
    return rest.pay first.bytes
  | _ => none

def Typed (ctx : Fir.Wasm.Context) (env : Env) :=
  ∀ ⦃id kind⦄, getLocal ctx id = .ok (.localGet id,kind) → SemanticBindingAtAbi env id kind

theorem Typed.extend (old : Typed ctx env) (written : getLocal ctx id = .ok (.localGet id,.tobject))
    (ok : SemanticValueAtAbi .tobject v) : Typed ctx (bind env id v) := by
  intro query kind found
  by_cases same : id.name = query.name
  · have eq : id = query := by cases id; cases query; simp_all
    subst query
    have ty := congrArg Prod.snd (Except.ok.inj (found.symm.trans written))
    change kind = .tobject at ty
    subst kind
    exact SemanticBindingAtAbi.of_lookup (by simp [lookup,Fir.LeanIR.Impure.bind]) ok
  · intro read
    apply old found
    simpa [lookup,Fir.LeanIR.Impure.bind,same] using read

end FirBlueprint.Targets.NumericBody
