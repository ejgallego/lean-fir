import FirBlueprint.Targets.TaggedCallsKernel

/-! For these operand widths the sole failing request is an address-space fault. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}

variable {heap : MemoryState}

theorem space (test : Test) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (frontier : heap.FrontierInvariant) (valid : heap.AddressSpaceBudget 0) :
    let cost := price (answer test a b)
    (heap.heapCursor + cost ≤ wordModulus →
      ∃ next word, allocate test heap a b = .ok (next,word) ∧
        next.heapCursor = heap.heapCursor + cost) ∧
    (wordModulus < heap.heapCursor + cost →
      allocate test heap a b = .error (.target (.addressSpaceExhausted (heap.heapCursor + cost)))) := by
  dsimp only
  by_cases plus : test = .plus
  · subst test
    rw [← charge .plus ha hb]
    change (heap.heapCursor + naturalAllocationBytes (a+b) ≤ wordModulus → _) ∧
      (wordModulus < heap.heapCursor + naturalAllocationBytes (a+b) → _)
    constructor
    · intro fits
      obtain ⟨next, word, made, _⟩ := frontier.allocateNatural_eq_ok_of_budget (a+b)
        (remainingBytes := naturalAllocationBytes (a+b)) ⟨valid.1,fits⟩ le_rfl
      exact ⟨_,_,made,NatAddRun.cursor frontier made⟩
    · intro short
      have fail := NatAddRun.exhausted (n := a+b) frontier valid (fun h => Nat.not_lt_of_ge h.2 short)
      have small : a + b ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
      rw [NatAddRun.failedRequest, ite_eq_left (Or.inl small)] at fail
      exact fail
  have eq : allocate test heap a b = Signed.allocate heap (answer test a b) := by
    cases test <;> first | rfl | contradiction
  have cost : Signed.bytes (answer test a b) = price (answer test a b) := by
    rw [Signed.price, oneLimb test ha hb, price, ite_self]
  rw [eq, ← cost]
  constructor
  · intro fits
    have budget : heap.AddressSpaceBudget (Signed.bytes (answer test a b)) := ⟨valid.1,fits⟩
    suffices ∃ next word, Signed.allocate heap (answer test a b) = .ok (next,word) by
      obtain ⟨_,_,made⟩ := this
      exact ⟨_,_,made,Signed.cursor frontier made⟩
    unfold Signed.allocate
    unfold Signed.bytes at budget
    cases h : Signed.tag? (answer test a b) with
    | none =>
      rw [h] at budget
      obtain ⟨_,_,ok,_⟩ := frontier.allocateInteger_eq_ok_of_budget (answer test a b) budget le_rfl
      exact ⟨_,_,ok⟩
    | some n =>
      rw [h] at budget
      obtain ⟨_,_,ok,_⟩ := frontier.allocateNatural_eq_ok_of_budget n budget le_rfl
      exact ⟨_,_,ok⟩
  · intro short
    rw [Signed.exhausted frontier valid (fun h => Nat.not_lt_of_ge h.2 short)]
    unfold Signed.failed Signed.bytes
    cases h : Signed.tag? (answer test a b) with
    | none =>
      have one := oneLimb test ha hb
      change align8 (32 + 8 * (naturalLimbs (integerMagnitude (answer test a b))).length) = 40 at one
      have size : (naturalLimbs (integerMagnitude (answer test a b))).length < UInt32.size := by
        unfold align8 at one
        unfold UInt32.size
        omega
      simp only [size, ↓reduceIte]
    | some n =>
      have small := (Signed.payloadBound h).1
      simp only [NatAddRun.failedRequest, small, true_or, ↓reduceIte]

/-! Read the answer at the same physical lane recorded in the import event. -/

variable {w : RefinementWitness} {st : Wasm.Store Host} {l r : Word32}

def Allocated (heap next : MemoryState) (word : Word32) : PureExternalResultShape → Prop
  | .natural n => allocateNatural heap n = .ok (next,word)
  | .integer i => allocateInteger heap i = .ok (next,word)
  | .scalar _ => False

theorem allocation_iff (test : Test) (heap next : MemoryState) (word : Word32) (a b : Nat) :
    allocate test heap a b = .ok (next,word) ↔ Allocated heap next word (result test a b) := by
  have signed (z : Int) : Signed.allocate heap z = .ok (next,word) ↔
      Allocated heap next word (Rooted.signedShape z) := by
    unfold Signed.allocate Rooted.signedShape
    cases Signed.tag? z <;> rfl
  cases test with
  | plus => rfl
  | _ => exact signed _

theorem post {heap : MemoryState} {word : Word32} (test : Test)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (made : allocate test st.host.runtime.heap a b = .ok (heap,word)) :
    let last := finish test st l r heap word
    let values := [physicalOfLane (.word32 word)]
    RefinedReturnPost (final test a b rt) (output test a b rt) .tobject [] last values ∧
    read? test last values = some (answer test a b) := by
  have physicalCall := provider test rel left right ha hb
  rw [made] at physicalCall
  have con : (handler test).call (actual test l r) st.host.runtime =
      .ok (concreteIntegerExternalResponse st.host.runtime heap word) := physicalCall
  have req := related test left right
  obtain ⟨kind,called,_⟩ := response test rt ha hb
  suffices ∃ next, ConcretePureExternalPost st.host.runtime w next rt
      (actual test l r) (request test a b) (concreteIntegerExternalResponse st.host.runtime heap word)
      ((result test a b).response rt) by
    obtain ⟨next,h⟩ := this
    have ret : RefinedReturnPost (final test a b rt) (output test a b rt) .tobject []
        (finish test st l r heap word) [physicalOfLane (.word32 word)] :=
      ⟨next,_,h.runtime,rfl,physicalOfLane_related h.value,rfl⟩
    exact ⟨ret,decoded ret⟩
  rw [allocation_iff] at made
  generalize result test a b = shape at made kind called ⊢
  cases shape with
  | scalar b => cases b <;> cases kind
  | natural n =>
    obtain ⟨next,_,_,proof,_⟩ :=
      FirTalos.Concrete.ConcreteExternalImpl.invoke_pure_natural_result_refines
        (value := n) rel req rfl made con called
    exact ⟨_,proof⟩
  | integer i =>
    obtain ⟨_,_,proof⟩ := Fir.Wasm.Concrete.ConcreteExternalImpl.invoke_pure_integer_result_refines
      (value := i) rel req rfl made con called
    exact ⟨_,proof⟩

/-! An exact criterion on a live store, including trace readback and failed allocations. -/

def last? (test : Test) (st : Wasm.Store Host) := do
  let event ← st.host.runtime.trace.back?
  read? test st [physicalOfLane event.result]

def Success (test : Test) (a b : Nat) (rt : RuntimeState) (st : Wasm.Store Host)
    (l r : Word32) (tail : List Wasm.Value) (last : Wasm.Store Host) (vs : List Wasm.Value) : Prop :=
  RefinedReturnPost (final test a b rt) (output test a b rt) .tobject tail last vs ∧
  last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + price (answer test a b) ∧
  read? test last (vs.take 1) = some (answer test a b) ∧
  last? test last = some (answer test a b) ∧
  ∃ word, vs = physicalOfLane (.word32 word) :: tail ∧
    last.host.runtime.trace = st.host.runtime.trace.push ((actual test l r).event (.word32 word))

theorem boundary (low : lowerSupported (program test) = .ok sym)
    (ad : FirTalos.adapt sym = .ok target) (res : resolveHosts sym = .ok hosts)
    (rel : ConcreteRuntimeRel st.host.runtime w rt)
    (impl : st.host.externals = handler test)
    (left : ValueRel w .tobject (.word32 l) (input a))
    (right : ValueRel w .tobject (.word32 r) (input b))
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0)
    (gas : Nat) (tail : List Wasm.Value) :
    let limit := st.host.runtime.heap.heapCursor + price (answer test a b)
    let run := Wasm.run gas target.wasmModule 1 st (params l r ++ tail) hosts.env
    (gas = 0 → run = .OutOfFuel) ∧
    (0 < gas → wordModulus < limit → run = failure st (.target (.addressSpaceExhausted limit))) ∧
    ((∃ vs last, run = .Success vs last) ↔ 0 < gas ∧ limit ≤ wordModulus) ∧
    ∀ vs last, run = .Success vs last → Success test a b rt st l r tail last vs := by
  dsimp only
  rw [kernel low ad res rel impl left right ha hb]
  obtain ⟨ok,fail⟩ := space test ha hb rel.heap.frontier valid
  by_cases zero : gas = 0
  · simp [zero]
  rw [ite_eq_right zero]
  by_cases fits : st.host.runtime.heap.heapCursor + price (answer test a b) ≤ wordModulus
  · obtain ⟨heap,word,made,cursor⟩ := ok fits
    rw [made]
    refine ⟨fun h => (zero h).elim, fun _ h => (Nat.not_lt_of_ge fits h).elim,
      ⟨fun _ => ⟨by omega,fits⟩,fun _ => ⟨_,_,rfl⟩⟩,?_⟩
    intro vs last ran
    injection ran with h k
    subst vs last
    obtain ⟨⟨next,v,runtime,clear,repr,eq⟩,read⟩ := post test rel left right ha hb made
    cases List.cons.inj eq |>.1
    refine ⟨⟨next,_,runtime,clear,repr,rfl⟩,cursor,read,?_,word,rfl,rfl⟩
    have trace : (finish test st l r heap word).host.runtime.trace =
        st.host.runtime.trace.push ((actual test l r).event (.word32 word)) := rfl
    simp only [last?,trace,Array.back?_push,Option.bind_eq_bind,Option.bind]
    exact read
  · rw [fail (by omega)]
    simp [failure, fits, zero]

end FirBlueprint.Targets.TaggedCalls
