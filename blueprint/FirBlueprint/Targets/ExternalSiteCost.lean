import FirBlueprint.Targets.ExternalSiteNumbers
import FirBlueprint.Targets.NatFragmentExecution

/-! Invert both production admission judgments at an ordinary external call. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

variable {facts : ReuseCapacityFacts} {sym : Fir.Wasm.Module}

theorem notDirect (op : decl.value = .fap name xs) :
    ¬ ReuseBudgetedDirectSupported ctx facts decl := by
  simp only [ReuseBudgetedDirectSupported, ReuseConstructorBoxSupported,
    ReuseReadOnlyConstructorSupported, ReuseReadOnlySupported, ReuseAliasSupported]
  rintro ((((((h | h) | h | h | h | h) | h | h) | h) | h) | h | h)
  all_goals cases h; simp_all

theorem notInternal (r : Rows ctx decl name xs callee) {env : Env}
    (site : DirectInternalCallSite ctx decl env) : False := by
  have eq := (LCNF.LetValue.fap.inj (site.valueEq.symm.trans r.fap)).1
  have found := site.declarationFound
  rw [eq,r.found] at found
  obtain ⟨_,ext⟩ := r.ext
  rw [Option.some.inj found,site.bodyEq] at ext
  contradiction

theorem notLazy (op : decl.value = .fap name xs) (nonempty : xs.isEmpty = false)
    {f callee k} (call : LazyCacheCallSupported ctx decl f callee k) : False := by
  cases call with
  | intro eq =>
    rw [(LCNF.LetValue.fap.inj (op.symm.trans eq)).2] at nonempty
    contradiction

theorem Rows.source_iff (r : Rows ctx decl name xs callee)
    (nonempty : xs.isEmpty = false) :
    ConcreteStructuredSourceAdmissionSafeAt ctx sym impl root facts s.runtime s.env s
      (.let decl tail) ↔ Admitted ctx decl tail impl s := by
  refine ⟨?_,by rintro ⟨_,_,_,h⟩; exact .pureExternal h⟩
  intro step
  cases step with
  | directLet h => exact (notDirect r.fap h).elim
  | pureExternal h => exact ⟨_,_,_,h⟩
  | directCall site => exact (notInternal r site).elim
  | saturatedCall site => cases r.fap.symm.trans site.valueEq
  | lazy call => exact (notLazy r.fap nonempty call).elim

theorem Rows.central_iff {cost : Nat} (r : Rows ctx decl name xs callee)
    (nonempty : xs.isEmpty = false) :
    ConcreteStructuredCodeStepAdmission ctx sym impl root facts s.runtime s.env cost
      (.let decl tail) ↔
      ∃ after v, PureExternalSupported ctx impl s.runtime s.env decl tail after v cost := by
  refine ⟨?_,by rintro ⟨_,_,h⟩; exact .pureExternal h⟩
  intro step
  cases step with
  | directLet h => exact (notDirect r.fap h).elim
  | pureExternal h => exact ⟨_,_,h⟩
  | directCall site => exact (notInternal r site).elim
  | saturatedCall site => cases r.fap.symm.trans site.valueEq
  | lazyHit call => exact (notLazy r.fap nonempty call).elim
  | lazyMiss call =>
    cases call with
    | intro call _ => exact (notLazy r.fap nonempty call).elim
  | _ => rename_i h; cases h

end FirBlueprint.Targets.ExternalSite

/-! The admission price is unique even if the proofs choose different call witnesses. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private FirBlueprint.Targets.NatArgument.decode from FirBlueprint.Targets.NatAdd

theorem price_eq {sh sh' : PureExternalResultShape} (rt : RuntimeState)
    (same : sh.response rt = sh'.response rt) (kind : sh.resultKind = sh'.resultKind) :
    sh.cost = sh'.cost := by
  have separate (i : Int) (n : Nat) :
      semanticIntegerExternalResponse rt i ≠ semanticNaturalExternalResponse rt n := by
    simp [semanticIntegerExternalResponse, semanticNaturalExternalResponse,
      semanticIntegerResult,semanticIntegerCell,literal]
    split <;> simp [alloc]
  cases sh with
  | scalar b =>
    cases sh' with
    | scalar _ => rfl
    | _ => cases b <;> cases kind
  | integer i =>
    cases sh' with
    | scalar b => cases b <;> cases kind
    | integer j =>
      simp [PureExternalResultShape.response, semanticIntegerExternalResponse,
        semanticIntegerResult, semanticIntegerCell] at same
      subst j
      rfl
    | natural n => exact (separate i n same).elim
  | natural a =>
    cases sh' with
    | scalar b => cases b <;> cases kind
    | integer j => exact (separate j a same.symm).elim
    | natural b =>
      let req := NatFragment.additionRequest .erased .erased
      have ha := NatFragment.literalNatArgument rt a
      have hb := NatFragment.literalNatArgument rt b
      have eq : (literal rt (.nat a)).2 = (literal rt (.nat b)).2 :=
        congrArg ExternalResponse.value same
      rw [eq] at ha
      have heaps : (literal rt (.nat b)).1.heap = (literal rt (.nat a)).1.heap :=
        congrArg ExternalResponse.heap same.symm
      have e := Except.ok.inj ((FirBlueprint.Targets.NatArgument.decode req
        (NatFragment.NatArgument.transportHeap ha heaps)).symm.trans (FirBlueprint.Targets.NatArgument.decode req hb))
      rw [e]

variable {rt after : RuntimeState} {env : Env} {val : Value}
  {cost : Nat} {shape : PureExternalResultShape}

theorem Rows.price (r : Rows ctx decl name xs callee)
    (call : ExternalCallShape ctx impl rt env decl after val)
    (result : call.resultKind = shape.resultKind)
    (resp : call.response = shape.response rt)
    {other : RuntimeState} {value : Value}
    (supported : PureExternalSupported ctx impl rt env decl tail other value cost) :
    cost = shape.cost := by
  obtain ⟨alt⟩ := supported.callShapeExists
  obtain ⟨_,args,foreign,_,_,_,_,out⟩ := r.unique call
  obtain ⟨_,args',foreign',_,_,_,_,out'⟩ := r.unique alt.toExternalCallShape
  have h := call.argumentsEvaluated
  have k := alt.toExternalCallShape.argumentsEvaluated
  rw [args] at h
  rw [args'] at k
  have vs := Except.ok.inj (k.symm.trans h)
  have p := alt.toExternalCallShape.semanticCalled
  rw [vs,foreign',← foreign] at p
  have eq := Except.ok.inj (p.symm.trans call.semanticCalled)
  rw [alt.stepCostEq]
  exact price_eq rt (alt.responseEq.symm.trans (eq.trans resp))
    (alt.resultKindEq.symm.trans (out'.symm.trans (out.trans result)))

end FirBlueprint.Targets.ExternalSite

/-! A decision about a source response must classify the entire dispatcher and its exact price. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ExternalSite

variable {ctx : Fir.Wasm.Context} {program : Fir.LeanIR.ImpureProgram}
  {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
  {decl : LCNF.LetDecl .impure} {root : AbiKind} {tail : LCNF.Code .impure}
  {s t : MachineState} {impl : ExternalImpl} {obs : Observation} {v : Value}

open private validationExternals from Fir.Validation.LCNF

def Decision (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (tail : LCNF.Code .impure) (s : MachineState) (price : Option Nat) : Prop :=
  ∀ sym root facts,
    (ConcreteStructuredSourceAdmissionSafeAt ctx sym validationExternals root facts
      s.runtime s.env s (.let decl tail) ↔ price.isSome) ∧
    ∀ cost, ConcreteStructuredCodeStepAdmission ctx sym validationExternals root facts
      s.runtime s.env cost (.let decl tail) ↔ price = some cost

theorem Rows.decide (r : Rows ctx decl name xs callee) (nonempty : xs.isEmpty = false)
    {ok : Prop} [Decidable ok] {price : Nat}
    (iffOk : Admitted ctx decl tail validationExternals s ↔ ok)
    (priced : ok → ∃ after v,
      PureExternalSupported ctx validationExternals s.runtime s.env decl tail after v price) :
    Decision ctx decl tail s (if ok then some price else none) := by
  intro sym root facts
  rw [r.source_iff nonempty,iffOk]
  refine ⟨by split <;> simp_all,?_⟩
  intro cost
  rw [r.central_iff nonempty]
  split
  · rename_i h
    obtain ⟨_,_,accepted⟩ := priced h
    obtain ⟨call⟩ := accepted.callShapeExists
    constructor
    · rintro ⟨_,_,other⟩
      have same := r.price call.toExternalCallShape call.resultKindEq call.responseEq other
      exact congrArg some (call.stepCostEq.trans same.symm)
    · intro eq
      cases Option.some.inj eq
      exact ⟨_,_,accepted⟩
  · rename_i h
    exact iff_of_false (by rintro ⟨_,_,k⟩; exact h (iffOk.mp ⟨_,_,_,k⟩)) (by simp)

theorem Rows.reject (r : Rows ctx decl name xs callee) (nonempty : xs.isEmpty = false)
    (number : Numeric name) (p : s.program = ctx.program)
    (control : s.control = .code (.let decl tail))
    (no : ¬ Responds validationExternals s xs callee) :
    Decision ctx decl tail s none := by
  have empty : ¬ Admitted ctx decl tail validationExternals s :=
    fun h => no ((r.advances_iff p control nonempty).mp (r.necessary number p control nonempty h).1)
  exact r.decide (price := 0) nonempty (iff_of_false empty id) False.elim

end FirBlueprint.Targets.ExternalSite
