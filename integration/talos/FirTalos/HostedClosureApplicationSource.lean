import FirTalos.HostedClosureUnary
import Fir.LeanIR.Spec.Execution
import Fir.LeanIR.Spec.OwnershipParams
import Fir.LeanIR.Spec.Preservation

/-! The source machine executes this partial-application/application shape even
though the Tier 1 ownership checker currently declines `.pap` and `.fvar`. -/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR
open Lean.Compiler.LCNF.ImpureType (object tobject)
open scoped Fir.LeanIR.Spec.RC

private theorem object_type : ImpureType.ofExpr? object = some .object := rfl
private theorem tobject_type : ImpureType.ofExpr? tobject = some .tobject := rfl

def closureSourceParam (id : FVarId) (ty : Expr) (borrow : Bool := false) : Spec.Param :=
  ⟨id, id.name, ty, borrow⟩

def closureApplicationBody (f : Name) (x k z : FVarId) : Spec.Code :=
  .let ⟨k, k.name, object, .pap f #[]⟩
    (.let ⟨z, z.name, tobject, .fvar k #[.fvar x]⟩ (.return z))

def closureSourcePapHeap (h : Spec.Heap .bits32) (f : Name) (arity : Nat) :
    Spec.Heap .bits32 := (Spec.alloc h (.closure f arity #[])).1

private def applicationEntryScope (x : FVarId) (value : Spec.Value .bits32) : Spec.Scope .bits32 :=
  ⟨[(x, value)], [], some .tobject⟩

private def papScope (h : Spec.Heap .bits32) (x k : FVarId)
    (value : Spec.Value .bits32) : Spec.Scope .bits32 :=
  ⟨(k, .object (.heap h.size)) :: (x, value) :: [], [], some .tobject⟩

private def resultFrame (h : Spec.Heap .bits32) (x k z : FVarId)
    (value : Spec.Value .bits32) : Spec.Frame .bits32 :=
  .bind (papScope h x k value) z .tobject (.return z)

private theorem advance_atTime
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {start : Spec.State .bits32}
    {n : Nat} {before after : Spec.State .bits32}
    (reached : Spec.atTime m policy oracle start n = .inr before)
    (step : Spec.step m policy oracle before = .inr after) :
    Spec.atTime m policy oracle start (n + 1) = .inr after := by
  simp [Spec.atTime, reached, step]

private theorem bind_one_tobject
    {id : FVarId} {value : Spec.Value .bits32}
    (valueType : value.matchesType .tobject = true) :
    Spec.bindParams [] #[closureSourceParam id tobject] #[value] = .ok [(id, value)] := by
  have inputs : Spec.RC.Inputs [closureSourceParam id tobject] [value] := by
    refine .cons (t := .tobject) ?_ ?_ .nil
    · exact tobject_type
    · change Spec.checkedValue value .tobject = .ok value
      have erasedNe : (ImpureType.tobject == ImpureType.erased) = false := by decide
      have voidNe : (ImpureType.tobject == ImpureType.void) = false := by decide
      simp [Spec.checkedValue, Spec.ensure, erasedNe, voidNe, valueType]
  simpa [Spec.RC.pairs, closureSourceParam] using inputs.bind

private theorem applyFresh_step
    {m : Spec.Module} {f : Name} {fDecl : Spec.Decl} {p0 : FVarId}
    {arity : Nat} {value : Spec.Value .bits32} {rt : Spec.Runtime .bits32}
    {frames : List (Spec.Frame .bits32)} {oracle : Spec.ExternalOracle .bits32}
    (valueType : value.matchesType .tobject = true)
    (fFound : m.program.findDecl? f = some fDecl)
    (fMeta : (m.metaOf f).boxedABI = true)
    (fAbi : Spec.boxedABI fDecl = true)
    (fParams : fDecl.params[0]? = some (closureSourceParam p0 tobject))
    (arityEq : fDecl.params.size = arity) :
    Spec.step m (Spec.stickyRcPolicy .bits32) oracle
      ⟨.apply (.object (.heap rt.heap.size)) #[value], frames,
        {rt with heap := closureSourcePapHeap rt.heap f arity}⟩ =
      .inr (if 1 < arity then
        ⟨.ret (.object (.heap (rt.heap.size + 1))), frames,
          {rt with heap := (Spec.alloc (retireFresh rt.heap f arity #[])
            (.closure f arity #[value])).1}⟩
        else ⟨.call f #[value], frames, {rt with heap := retireFresh rt.heap f arity #[]}⟩) := by
  have size : 0 < fDecl.params.size := (Array.getElem?_eq_some_iff.mp fParams).1
  have pos : 0 < arity := by omega
  have params : fDecl.params.extract 0 1 = #[closureSourceParam p0 tobject] := by
    apply Array.ext
    · simp; omega
    · intro i _ hi
      have zi : i = 0 := by simp at hi; omega
      subst i
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_singleton]
      exact (Array.getElem?_eq_some_iff.mp fParams).choose_spec
  have all : (#[value]).extract 0 arity = #[value] := by
    rcases Nat.lt_or_eq_of_le (show (#[value]).size ≤ arity from pos) with lt | eq
    · rw [Array.extract_of_size_lt lt, Array.extract_size]
    · rw [← eq, Array.extract_size]
  let cell : Spec.HeapCell .bits32 := { object := .closure f arity #[] }
  have live : Spec.live (closureSourcePapHeap rt.heap f arity) rt.heap.size = .ok cell := by
    change Spec.live (rt.heap.push cell) _ = .ok cell
    unfold Spec.live
    rw [Array.getElem?_push_size]
    rfl
  have one := bind_one_tobject (id := p0) valueType
  have exclusive : cell.exclusive = true := rfl
  have object : cell.object = .closure f arity #[] := rfl
  have loc : (Spec.Value.object (a := .bits32) (.heap rt.heap.size)).loc? = some rt.heap.size := rfl
  simp only [Spec.step, Spec.advance, Spec.applyClosure, loc, Spec.need, live, object,
    fFound, fMeta, fAbi, arityEq, Array.size_empty, Array.empty_append,
    Array.size_singleton, params, all, one, exclusive, Spec.ensure, bind,
    Except.bind, pure, Except.pure, beq_self_eq_true, decide_eq_true pos,
    ↓reduceIte]
  have small : ¬ arity < 1 := by omega
  by_cases lt : 1 < arity <;> simp [lt, small, Spec.alloc, retireFresh,
    closureSourcePapHeap, Array.setIfInBounds, Array.set_push] <;> rfl

private theorem closureApplicationSource_prefix
    {m : Spec.Module} {entry f : Name} {entryDecl fDecl : Spec.Decl}
    {x k z : FVarId} {arity : Nat} {rt : Spec.Runtime .bits32}
    {value : Spec.Value .bits32} (oracle : Spec.ExternalOracle .bits32)
    (noInit : m.initOrder = []) (freshBinder : k ≠ x)
    (arityEq : fDecl.params.size = arity) (fNonempty : 0 < fDecl.params.size)
    (entryFound : m.program.findDecl? entry = some entryDecl)
    (entryRegular : (m.metaOf entry).initClass = .regular)
    (entryParams : entryDecl.params = #[closureSourceParam x tobject])
    (entryType : entryDecl.type = tobject)
    (entryBody : entryDecl.value = .code (closureApplicationBody f x k z))
    (valueType : value.matchesType .tobject = true)
    (fFound : m.program.findDecl? f = some fDecl)
    (fMeta : (m.metaOf f).boxedABI = true)
    (fAbi : Spec.boxedABI fDecl = true) :
    Spec.atTime m (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start m entry #[value] rt) 4 =
      .inr ⟨.apply (.object (.heap rt.heap.size)) #[value],
        [resultFrame rt.heap x k z value],
        {rt with heap := closureSourcePapHeap rt.heap f arity}⟩ := by
  let scope : Spec.Scope .bits32 := applicationEntryScope x value
  let pap : Spec.Value .bits32 := .object (.heap rt.heap.size)
  let afterPap : Spec.Scope .bits32 := papScope rt.heap x k value
  have boundEntry : Spec.bindParams [] entryDecl.params #[value] = .ok [(x, value)] := by
    rw [entryParams]
    exact bind_one_tobject valueType
  have entryTypeChecked : ImpureType.ofExpr? entryDecl.type = some .tobject := by
    rw [entryType]
    exact tobject_type
  have invokeEntry :
      Spec.invoke m oracle ⟨.call entry #[value], [], rt⟩ entry #[value] =
        .ok ⟨.code scope (closureApplicationBody f x k z), [], rt⟩ := by
    unfold Spec.invoke
    simp only [entryFound, Spec.need, bind, Except.bind]
    rw [boundEntry]
    simp [Spec.ensure, entryRegular, entryTypeChecked, entryBody,
      scope, applicationEntryScope]
    rfl
  have stepInit :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle (Spec.start m entry #[value] rt) =
        .inr ⟨.call entry #[value], [], rt⟩ := by
    simp [Spec.step, Spec.advance, Spec.start, Spec.initNext, noInit]
    rfl
  have t1 : Spec.atTime m (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start m entry #[value] rt) 1 = .inr ⟨.call entry #[value], [], rt⟩ := by
    simpa using advance_atTime (n := 0) (by rfl) stepInit
  have stepEntry :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle ⟨.call entry #[value], [], rt⟩ =
        .inr ⟨.code scope (closureApplicationBody f x k z), [], rt⟩ := by
    simp [Spec.step, Spec.advance, invokeEntry, Except.bind, Bind.bind]
    rfl
  have t2 := advance_atTime t1 stepEntry
  have stepPap :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code scope (closureApplicationBody f x k z), [], rt⟩ =
      .inr ⟨.code afterPap
        (.let ⟨z, z.name, tobject, .fvar k #[.fvar x]⟩ (.return z)), [],
        {rt with heap := closureSourcePapHeap rt.heap f arity}⟩ := by
    have papArgs : (#[] : Array Spec.Arg).mapM scope.arg = .ok #[] := by
      simp [Array.mapM_eq_mapM_toList]
      rfl
    have papBound : Spec.bindParams [] (fDecl.params.extract 0 0) #[] =
        .ok ([] : Spec.Env .bits32) := by
      rw [show fDecl.params.extract 0 0 = #[] by simp]
      simp [Spec.bindParams,Spec.ensure]
    have pos : 0 < arity := by omega
    simp only [Spec.step,Spec.advance,Spec.runCode,closureApplicationBody,Spec.evalLet,object_type,
      Spec.need,bind,Except.bind,fFound,fMeta,fAbi,Array.size_empty,Spec.ensure,
      decide_eq_true pos,Bool.and_self,↓reduceIte,papArgs,papBound,arityEq]
    rfl
  have t3 := advance_atTime t2 stepPap
  have lookupK : afterPap.env.lookup k = some pap := by
    simp [afterPap, papScope, pap]
  have lookupX : afterPap.env.lookup x = some value := by
    have xLookup : (x == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm freshBinder)
    simp [afterPap, papScope, xLookup, List.lookup]
  have applyArgs : (#[ (LCNF.Arg.fvar x : Spec.Arg) ] : Array Spec.Arg).mapM afterPap.arg =
      .ok #[value] := by
    simp [Spec.Scope.arg, Spec.Scope.get, lookupX, Spec.need]
  have stepApply :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code afterPap
          (.let ⟨z, z.name, tobject, .fvar k #[.fvar x]⟩ (.return z)), [],
          {rt with heap := closureSourcePapHeap rt.heap f arity}⟩ =
      .inr ⟨.apply pap #[value], [resultFrame rt.heap x k z value],
        {rt with heap := closureSourcePapHeap rt.heap f arity}⟩ := by
    simp only [Spec.step,Spec.advance,Spec.runCode,Spec.evalLet,tobject_type,
      Spec.Scope.get,lookupK,applyArgs,Spec.need,bind,Except.bind]
    rfl
  have t4 := advance_atTime t3 stepApply
  simpa [pap, resultFrame, papScope, closureSourcePapHeap] using t4

/-- Exact small-step run through binding the result in the caller. The
saturated case takes two extra steps to enter and return from the callee. -/
theorem closureApplicationSource_run
    {m : Spec.Module} {entry f : Name} {entryDecl fDecl : Spec.Decl}
    {x k z p0 : FVarId} {arity : Nat} {rt : Spec.Runtime .bits32}
    {value : Spec.Value .bits32} (oracle : Spec.ExternalOracle .bits32)
    (noInit : m.initOrder = []) (freshBinder : k ≠ x)
    (entryFound : m.program.findDecl? entry = some entryDecl)
    (entryRegular : (m.metaOf entry).initClass = .regular)
    (entryParams : entryDecl.params = #[closureSourceParam x tobject])
    (entryType : entryDecl.type = tobject)
    (entryBody : entryDecl.value = .code (closureApplicationBody f x k z))
    (valueType : value.matchesType .tobject = true)
    (fFound : m.program.findDecl? f = some fDecl)
    (fRegular : (m.metaOf f).initClass = .regular)
    (fMeta : (m.metaOf f).boxedABI = true)
    (fAbi : Spec.boxedABI fDecl = true)
    (fParams : fDecl.params[0]? = some (closureSourceParam p0 tobject))
    (arityEq : fDecl.params.size = arity)
    (calleeCase : 1 < arity ∨
      (arity = 1 ∧ fDecl.value = .code (.return p0) ∧ fDecl.type = tobject)) :
    let output := UnaryClosure.result rt.heap f arity value
    Spec.atTime m (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start m entry #[value] rt) (if 1 < arity then 7 else 9) =
      .inr ⟨.ret output.2, [], {rt with heap := output.1}⟩ := by
  have arityPositive : 0 < arity := by
    rcases calleeCase with underCase | ⟨arityOne, _, _⟩ <;> omega
  have fNonempty : 0 < fDecl.params.size := by omega
  have atApply := closureApplicationSource_prefix (arity := arity) (rt := rt)
    oracle noInit freshBinder arityEq fNonempty
      entryFound entryRegular entryParams entryType entryBody valueType fFound fMeta fAbi
  by_cases under : 1 < arity
  · have applyStep := applyFresh_step (oracle := oracle) (rt := rt)
      (frames := [resultFrame rt.heap x k z value]) valueType
      fFound fMeta fAbi fParams arityEq
    rw [ite_eq_left under] at applyStep
    have t5 := advance_atTime atApply applyStep
    have continueStep :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle
        ⟨.ret (.object (.heap (rt.heap.size + 1))),
          [resultFrame rt.heap x k z value],
          {rt with heap := (Spec.alloc (retireFresh rt.heap f arity #[])
            (.closure f arity #[value])).1}⟩ =
        .inr ⟨.code
          ⟨(z, .object (.heap (rt.heap.size + 1))) ::
            (k, .object (.heap rt.heap.size)) :: (x, value) :: [],
            [], some .tobject⟩ (.return z), [],
          {rt with heap := (Spec.alloc (retireFresh rt.heap f arity #[])
            (.closure f arity #[value])).1}⟩ := by
      rfl
    have t6 := advance_atTime t5 continueStep
    have returnStep :
      Spec.step m (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code ⟨(z, .object (.heap (rt.heap.size + 1))) ::
            (k, .object (.heap rt.heap.size)) :: (x, value) :: [],
            [], some .tobject⟩ (.return z), [],
          {rt with heap := (Spec.alloc (retireFresh rt.heap f arity #[])
            (.closure f arity #[value])).1}⟩ =
        .inr ⟨.ret (.object (.heap (rt.heap.size + 1))), [],
          {rt with heap := (Spec.alloc (retireFresh rt.heap f arity #[])
            (.closure f arity #[value])).1}⟩ := by
      simp only [Spec.step,Spec.advance,Spec.runCode,Spec.Scope.get,List.lookup_cons_self]
      rfl
    have t7 := advance_atTime t6 returnStep
    simpa [UnaryClosure.result, under, Spec.alloc, retireFresh,
      closureSourcePapHeap] using t7
  · rcases calleeCase with underCase | ⟨arityOne, body, resultType⟩
    · exact (by omega : False).elim
    rw [arityOne] at arityEq atApply ⊢
    have notUnder : ¬ 1 < 1 := by decide
    have applyStep := applyFresh_step (oracle := oracle) (rt := rt)
      (frames := [resultFrame rt.heap x k z value]) valueType
      fFound fMeta fAbi fParams arityEq
    rw [ite_eq_right notUnder] at applyStep
    have t5 := advance_atTime atApply applyStep
    let calleeScope : Spec.Scope .bits32 := ⟨[(p0, value)], [], some .tobject⟩
    have callStep :
        Spec.step m (Spec.stickyRcPolicy .bits32) oracle
          ⟨.call f #[value], [resultFrame rt.heap x k z value],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ =
          .inr ⟨.code calleeScope (.return p0),
            [resultFrame rt.heap x k z value],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ := by
      have pars : fDecl.params = #[closureSourceParam p0 tobject] := by
        apply Array.ext arityEq
        intro i hi _
        have zero : i = 0 := by omega
        subst i
        exact (Array.getElem?_eq_some_iff.mp fParams).choose_spec
      have bindArg := bind_one_tobject (id := p0) valueType
      simp only [Spec.step,Spec.advance,Spec.invoke,Spec.need,bind,Except.bind,fFound,
        fRegular,pars,bindArg,body,resultType,tobject_type]
      rfl
    have t6 := advance_atTime t5 callStep
    have checked : Spec.checkedValue value .tobject = .ok value := by
      have erasedNe : (ImpureType.tobject == ImpureType.erased) = false := by decide
      have voidNe : (ImpureType.tobject == ImpureType.void) = false := by decide
      simp [Spec.checkedValue,Spec.ensure,erasedNe,voidNe,valueType]
    have calleeReturn :
        Spec.step m (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code calleeScope (.return p0),
            [resultFrame rt.heap x k z value],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ =
          .inr ⟨.ret value, [resultFrame rt.heap x k z value],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ := by
      simp only [Spec.step,Spec.advance,Spec.runCode,Spec.Scope.get,List.lookup_cons_self,
        calleeScope,Spec.need,bind,Except.bind,checked]
      rfl
    have t7 := advance_atTime t6 calleeReturn
    have continueStep :
        Spec.step m (Spec.stickyRcPolicy .bits32) oracle
          ⟨.ret value, [resultFrame rt.heap x k z value],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ =
          .inr ⟨.code
            ⟨(z, value) :: (k, .object (.heap rt.heap.size)) :: (x, value) :: [],
              [], some .tobject⟩ (.return z), [],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ := by
      simp only [Spec.step,Spec.advance,Spec.continueLet,resultFrame,checked]
      rfl
    have t8 := advance_atTime t7 continueStep
    have finalReturn :
        Spec.step m (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code ⟨(z, value) :: (k, .object (.heap rt.heap.size)) ::
              (x, value) :: [], [], some .tobject⟩ (.return z), [],
            {rt with heap := retireFresh rt.heap f 1 #[]}⟩ =
          .inr ⟨.ret value, [], {rt with heap := retireFresh rt.heap f 1 #[]}⟩ := by
      simp only [Spec.step,Spec.advance,Spec.runCode,Spec.Scope.get,List.lookup_cons_self,
        Spec.need,bind,Except.bind,checked]
      rfl
    have t9 := advance_atTime t8 finalReturn
    simpa [UnaryClosure.result, retireFresh] using t9

end FirTalos.HostedSteps
