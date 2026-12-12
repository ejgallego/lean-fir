import FirBlueprint.Targets.UnpaidKernel

/-! Exactly which additional condition on one request extends preservation to exhausted stores? -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.TaggedCalls

namespace FirBlueprint.Targets.Unpaid

variable {test : Test} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {rt : RuntimeState} {a b : Nat}
  {w : RefinementWitness} {st : Wasm.Store Host} {l r : Word32}

def Laws (table : ConcreteExternalImpl) (impl : ExternalImpl) : Prop :=
  table.IntegerResultRefines impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines table impl ∧
  FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines table impl

theorem request (test : Test) (rt : RuntimeState) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    NumericBody.source.call (TaggedCalls.request test a b) rt =
      .ok ((result test a b).response rt) := by
  have num : ExternalSite.Numeric (TaggedCalls.request test a b).name := ExternalSite.numeric test
  rw [NumericBody.agrees _ _ num]
  exact (response test rt ha hb).2.2

theorem denied (test : Test) (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (rejects : NumericFault.Rejects st.host.externals)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (short : wordModulus < st.host.runtime.heap.heapCursor + price (answer test a b)) :
    st.host.externals.call (actual test l r) st.host.runtime =
      .error (.target (.addressSpaceExhausted
        (st.host.runtime.heap.heapCursor + price (answer test a b)))) := by
  have small : price (answer test a b) ≤ wordModulus := by unfold price; split <;> decide
  have no : ¬st.host.runtime.heap.AddressSpaceBudget (result test a b).cost := by
    rw [charge test ha hb]
    exact fun h => Nat.not_le_of_lt short h.2
  have err := rejects rel (related test left right) (request test rt ha hb) valid no
  rw [charge test ha hb,NumericFault.small _ _ small] at err
  exact err

theorem paid (test : Test) (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (laws : Laws st.host.externals NumericBody.source)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    {heap : MemoryState} {word : Word32}
    (made : allocate test st.host.runtime.heap a b = .ok (heap,word)) :
    st.host.externals.call (actual test l r) st.host.runtime =
      .ok (concreteIntegerExternalResponse st.host.runtime heap word) := by
  have req := related test left right
  have called := request test rt ha hb
  rw [allocation_iff] at made
  generalize result test a b = shape at made called
  cases shape with
  | natural n => exact laws.2.1 (value := n) rel req called made
  | integer i => exact laws.1 (value := i) rel req called made
  | scalar b => contradiction

def Exact (test : Test) (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts)
    (a b : Nat) (rt : RuntimeState) (st : Wasm.Store Host) (l r : Word32) : Prop :=
  let limit := st.host.runtime.heap.heapCursor + price (answer test a b)
  ∀ gas tail,
    let run := Wasm.run (gas+1) target.wasmModule 1 st (params l r ++ tail) hosts.env
    if limit ≤ wordModulus then
      ∃ vs last, run = .Success vs last ∧ Success test a b rt st l r tail last vs
    else run = failure st (.target (.addressSpaceExhausted limit))

theorem exact_iff (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (laws : Laws st.host.externals NumericBody.source)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    let limit := st.host.runtime.heap.heapCursor + price (answer test a b)
    Exact test target hosts a b rt st l r ↔
      (wordModulus < limit → st.host.externals.call (actual test l r) st.host.runtime =
        .error (.target (.addressSpaceExhausted limit))) := by
  simp only [Exact]
  constructor
  · intro correct short
    have ran := correct 0 []
    rw [ite_eq_right (Nat.not_le_of_lt short)] at ran
    apply (error_iff low ad res st l r 0 [] _).mp
    rw [ran]
    rfl
  · intro reject gas tail
    rw [raw low ad res]
    split
    · rename_i fits
      obtain ⟨heap,word,made,cursor⟩ := (space test ha hb rel.heap.frontier valid).1 fits
      rw [paid test rel laws left right ha hb made]
      refine ⟨physicalOfLane (.word32 word) :: tail,finish test st l r heap word,rfl,?_⟩
      obtain ⟨⟨next,v,runtime,clear,repr,eq⟩,read⟩ := post test rel left right ha hb made
      cases List.cons.inj eq |>.1
      refine ⟨⟨next,_,runtime,clear,repr,rfl⟩,cursor,read,?_,word,rfl,rfl⟩
      have trace : (finish test st l r heap word).host.runtime.trace =
          st.host.runtime.trace.push ((actual test l r).event (.word32 word)) := rfl
      simp only [last?,trace,Array.back?_push,Option.bind_eq_bind,Option.bind]
      exact read
    · rw [reject (by omega)]
      rfl

end FirBlueprint.Targets.Unpaid
