import FirBlueprint.Targets.TaggedCallsSource

/-! Build the actual entry, including persistence for promoted
inputs and all implementation laws required by the frame. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.TaggedCalls

variable {test : Test} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {fn : Fir.Wasm.Function}
  {rt : RuntimeState} {env : Env} {impl : ExternalImpl} {a b : Nat}

abbrev params (l r : Word32) := [physicalOfLane (.word32 r), physicalOfLane (.word32 l)]

theorem tag {w : RefinementWitness} {l : Word32}
    (h : ValueRel w .tobject (.word32 l) (input a)) :
    ValueRel w .tagged (.word32 l) (input a) := by
  cases h with
  | tobject obj => cases obj with | tagged t => exact .tagged t

theorem providerLaws (test : Test) :
    (handler test).IntegerResultRefines (implementation test) ∧
    FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines (handler test) (implementation test) ∧
    FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines (handler test) (implementation test) := by
  cases test with
  | plus => exact ⟨NatFragment.Provider.integer, NatFragment.Provider.natural, NatFragment.Provider.scalar⟩
  | _ => exact ⟨Signed.integer, Signed.natural, Signed.scalar⟩

theorem preparePair {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure} {label : String} {provider : ConcreteExternalImpl} {cost : Nat}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (spec : ConcreteSupportedExport p ctx body sym fn target hosts label)
    (same : spec.targetFunction = row.targetFunction)
    (kinds : declarationParameterKinds? p d = some #[.tagged,.tagged])
    (bound : bindParams d.params #[input a, input b] = .ok (inputs a b))
    (noCache : sym.initializers = #[] ∧ LazyCacheValidationFacts sym)
    (laws : provider.IntegerResultRefines impl ∧
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines provider impl ∧
      FirTalos.Concrete.ConcreteExternalImpl.ScalarResultRefines provider impl)
    (space : heapBase + (naturalAllocationBytes a + naturalAllocationBytes b + cost) ≤ wordModulus)
    (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let start := initialStore sym target.wasmModule provider
    ∃ middle heap l r w,
      allocateNatural start.host.runtime.heap a = .ok (middle,l) ∧
      allocateNatural middle b = .ok (heap,r) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel w .tobject (.word32 l) (input a) ∧ ValueRel w .tobject (.word32 r) (input b) ∧
      LCNFEntryCondition spec impl [] cost {}
        (inputs a b) (replaceHeap start heap) w (params l r) := by
  let start := initialStore sym target.wasmModule provider
  let wit := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have old : ConcreteRuntimeRel start.host.runtime wit {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have room : start.host.runtime.heap.AddressSpaceBudget
      (naturalAllocationBytes a + naturalAllocationBytes b + cost) :=
    ⟨show 0 < heapBase by decide, space⟩
  obtain ⟨middle, l, made, rest⟩ := old.heap.frontier.allocateNatural_eq_ok_of_budget a room (by omega)
  obtain ⟨w, ext, keep, rel, first⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural old made
  have small : a ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
  simp only [literal, small, ↓reduceIte] at rel first
  have room' : middle.AddressSpaceBudget (naturalAllocationBytes b + cost) := by
    simpa [Nat.add_assoc] using rest
  obtain ⟨heap, r, made', left⟩ := rel.heap.frontier.allocateNatural_eq_ok_of_budget b room'
    (Nat.le_add_right _ _)
  obtain ⟨next, grow, more, last, second⟩ := FirTalos.Concrete.ConcreteRuntimeRel.allocateNatural rel made'
  have small' : b ≤ maxTaggedPayload := by unfold maxTaggedPayload; omega
  simp only [literal, small', ↓reduceIte] at last second
  have cur := NatAddRun.cursor old.heap.frontier made
  have cur' := NatAddRun.cursor rel.heap.frontier made'
  refine ⟨middle,heap,l,r,next,made,made',?_,first.witnessExtension grow,second,?_⟩
  · rw [cur']
    change middle.heapCursor + _ = _
    rw [cur]
    rfl
  let st := replaceHeap start heap
  have tables : ClosureTablesAgree st next :=
    ⟨grow.closureDispatch.trans ext.closureDispatch,
     (grow.closureDescriptors.trans ext.closureDescriptors).symm⟩
  have repr : ConstructorArgumentsRelated next [.tagged,.tagged] (params l r).reverse
      [input a,input b] :=
    .cons (.word32 (tag (first.witnessExtension grow))) (.cons (.word32 (tag second)) .nil)
  obtain ⟨ready, count⟩ := generatedEntryFrame row kinds bound repr
  have state : StateRelated fn {} (inputs a b) st (row.targetFunction.toLocals (params l r).reverse)
      next := ⟨last,rfl,ready.related⟩
  have cache : LazyCacheGlobalsRel next sym {} st := by
    obtain ⟨none, checked⟩ := noCache
    refine LazyCacheGlobalsRel.empty checked rfl (ConcreteGlobals.staticLayout_declare _) ?_ ?_ <;>
      simp [none]
  unfold LCNFEntryCondition
  rw [same]
  refine ⟨count.symm, ⟨⟨⟨⟨state.withEmptyReuseCapacity, ?_, ?_, ?_⟩, laws⟩,
    tables.descriptors⟩, cache, tables⟩, ClosureAllocationsAbiAligned.ofPersistent
    (ClosureAllocationsAbiAligned.initial ctx.program _ _) (ClosureAllocationsPersistent.trans keep more)⟩
  · intro _ _ _ _ h
    cases h
  · obtain ⟨params, locals, _⟩ := function_preserves_signature row.functionAdapted
    simp [Wasm.Function.numParams, params] at count
    simp [ConcreteLocalFrameAligned, Wasm.Function.toLocals, locals, count]
  · simpa [st, replaceHeap, clearFailure] using left

theorem prepare (row : Row test ctx sym fn target)
    (spec : Export test ctx sym fn target hosts)
    (same : spec.targetFunction = row.targetFunction) (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    let start := initialStore sym target.wasmModule (handler test)
    ∃ middle heap l r w,
      allocateNatural start.host.runtime.heap a = .ok (middle,l) ∧
      allocateNatural middle b = .ok (heap,r) ∧
      heap.heapCursor = heapBase + naturalAllocationBytes a + naturalAllocationBytes b ∧
      ValueRel w .tobject (.word32 l) (input a) ∧ ValueRel w .tobject (.word32 r) (input b) ∧
      LCNFEntryCondition spec (implementation test) [] (price (answer test a b)) {}
        (inputs a b) (replaceHeap start heap) w (params l r) :=
  preparePair row spec same (signature test).2.1 rfl (empty spec.lowered) (providerLaws test)
    (enough test ha hb) ha hb

/-! Decode the returned Wasm list at their actual arithmetic type. -/

def read? (test : Test) (st : Wasm.Store Host) (vs : List Wasm.Value) : Option Int :=
  match vs with
  | [.i32 bits] =>
    let lane := LaneValue.word32 (Word32.ofUInt32 bits)
    match test with
    | .plus => (decodeNaturalLane st.host.runtime.heap lane).toOption.map Int.ofNat
    | _ => (Signed.read st.host.runtime.heap lane).toOption
  | _ => none

theorem decoded {st : Wasm.Store Host} {vs : List Wasm.Value}
    (post : RefinedReturnPost (final test a b rt) ((result test a b).response rt).value
      .tobject [] st vs) :
    read? test st vs = some (answer test a b) := by
  obtain ⟨w, value, rel, _, repr, rfl⟩ := post
  cases repr with
  | word32 repr =>
    by_cases plus : test = .plus
    · subst test
      have arg : NatArgument (final .plus a b rt) ((result .plus a b).response rt).value (a+b) :=
        NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument rt (a+b)) rfl
      have ok := decodeNaturalLane_refines rel.heap repr arg
      simp only [read?, Word32.ofUInt32_ofNat_value, ok]
      rfl
    · have eq : result test a b = Rooted.signedShape (answer test a b) := by
        cases test <;> first | rfl | contradiction
      have arg : Signed.Argument (final test a b rt) ((result test a b).response rt).value
          (answer test a b) := by
        rw [final, eq, (Rooted.signedShape_eq _ _).2.1]
        exact Signed.reusable _ _ _
      have ok := Signed.read_refines rel.heap repr arg
      cases test <;> first | contradiction | simp only [read?, Word32.ofUInt32_ofNat_value, ok]; rfl
  | word64 repr | float32Bits repr | float64Bits repr => cases repr

end FirBlueprint.Targets.TaggedCalls
