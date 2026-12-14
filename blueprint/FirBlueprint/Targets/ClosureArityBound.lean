import Fir.Wasm.Concrete.GlobalCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem readClosureMetadata_arity_lt
    {state : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {address : Word32}
    {metadata : ClosureMetadata}
    (metadataRead :
      readClosureMetadata state dispatch descriptors address = .ok metadata) :
    metadata.arity < UInt32.size := by
  unfold readClosureMetadata at metadataRead
  cases operation : readClosureHeader state address with
  | error _ =>
    rw [operation] at metadataRead
    contradiction
  | ok decodedHeader =>
    rw [operation] at metadataRead
    simp only [Bind.bind, Except.bind] at metadataRead
    split at metadataRead <;> try contradiction
    split at metadataRead <;> try contradiction
    split at metadataRead <;> try contradiction
    have metadataEq := Except.ok.inj metadataRead
    subst metadata
    exact decodedHeader.aux1.toBitVec.isLt

/-- Any live semantic closure refined by a concrete runtime has arity fitting
in `UInt32`, recovered by inverting `readClosureMetadata`. -/
theorem closureArity_fits
    {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {location : Location} {address : Word32}
    {cell : HeapCell} {function : Name} {arity : Nat} {captures : Array Value}
    (related : ConcreteRuntimeRel concrete witness runtime)
    (mapped : witness.locations.lookup? location = some address)
    (found : findCell? runtime.heap location = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure function arity captures) :
    arity < UInt32.size := by
  obtain ⟨mappedCell, mappedFound, cellRel⟩ :=
    related.heap.concreteToSemantic location address mapped
  rw [found] at mappedFound
  cases Option.some.inj mappedFound
  have liveRel := cellRel.live_of_eq_true live
  cases liveRel with
  | constructor _ storedObjectEq _ _ _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | boxed _ storedObjectEq _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | natural _ storedObjectEq _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | integer _ storedObjectEq _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | string _ storedObjectEq _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | array _ storedObjectEq _ _ _ _ =>
    rw [objectEq] at storedObjectEq
    contradiction
  | closure closureRel =>
    cases closureRel with
    | closure storedObjectEq objectRel _ _ _ _ _ _ _ _ =>
      rw [objectEq] at storedObjectEq
      cases storedObjectEq
      obtain ⟨metadata, metadataRead, _, metadataArity, _, _⟩ := objectRel.metadata
      rw [← metadataArity]
      exact readClosureMetadata_arity_lt metadataRead

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
