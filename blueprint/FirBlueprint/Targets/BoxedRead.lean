import Fir.Wasm.Concrete.BoxingCorrectness

open Fir.Wasm.Concrete Fir.LeanIR.Impure
namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem scalar_identified {x y : BoxedScalar}
    (same : x.semanticValue = y.semanticValue) : x = y := by
  cases x <;> cases y <;> simp_all [BoxedScalar.semanticValue]

/-- A live source box and its mapped address determine the decoded
payload, descriptor and header. The reference count can be arbitrary. -/
theorem liveBoxRead
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {addr : Word32} {scalar : BoxedScalar} {n : Nat} {persistent : Bool}
    (related : LiveHeapRel state w rt)
    (mapped : w.locations.lookup? loc = some addr)
    (found : findCell? rt.heap loc =
      some {semanticBoxCell scalar with rc := n, persistent := persistent}) :
    w.descriptors.lookup? addr = some (.boxed scalar.kind) ∧
    addr.classify = .heap ∧ readBoxedScalar state scalar.kind addr = .ok scalar ∧
    ∃ hdr : Header, state.readLiveHeader addr = .ok hdr ∧ hdr.kind = .boxed ∧
      hdr.live = true ∧ hdr.persistent = persistent ∧ hdr.refCount.toNat = n := by
  obtain ⟨cell, entry, related⟩ := related.concreteToSemantic loc addr mapped
  rw [found] at entry
  cases Option.some.inj entry
  cases related.live_of_eq_true rfl with
  | constructor _ objEq | natural _ objEq | integer _ objEq | string _ objEq | array _ objEq =>
    cases objEq
  | closure cRel =>
    cases cRel with
    | closure objEq => cases objEq
  | boxed desc objEq relation count pers _ =>
    cases scalar_identified (HeapObject.boxed.inj objEq).2
    cases relation.scalarKind
    have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ relation.headerRead
    exact ⟨desc, facts.1, relation.decoded, _, relation.headerRead,
      relation.headerKind, facts.2.2.1, pers, count⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
