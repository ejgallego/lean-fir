import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Generic `rejectExternals` ownership and cache-ABI frame constructors
without a generated-row premise, together with operand-stack tail replacement
on `Wasm.Locals`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Generic `rejectExternals` ownership-frame construction without a
generated-row premise. -/
theorem rejectExternalsOwnershipFrame
    {fn : Fir.Wasm.Function} {reserve : Nat} {rt : RuntimeState} {env : Env}
    {st : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness}
    (rel : FirTalos.Concrete.StateRelated fn rt env st locals w)
    (aligned : ConcreteLocalFrameAligned fn rt env st locals w)
    (tables : ClosureTablesAgree st w)
    (space : st.host.runtime.heap.AddressSpaceBudget reserve) :
    ConcreteReuseCapacityPureExternalOwnershipFrame fn rejectExternals [] reserve
      rt env st locals w := by
  refine ⟨⟨⟨rel.withEmptyReuseCapacity, ?_, aligned, space⟩, ?_, ?_, ?_⟩, tables.descriptors⟩
  · intro _ _ _ _ h
    cases h
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ _ _ h
    contradiction
  · intro _ _ _ _ _ _ _ _ h
    contradiction

/-- Combine `rejectExternalsOwnershipFrame` with lazy-cache global refinement
and program-indexed closure ABI alignment into the full cache-ABI frame. -/
theorem rejectExternalsCacheAbiFrame
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {reserve : Nat} {rt : RuntimeState} {env : Env}
    {st : Wasm.Store Host} {locals : Wasm.Locals} {w : RefinementWitness}
    (rel : FirTalos.Concrete.StateRelated fn rt env st locals w)
    (aligned : ConcreteLocalFrameAligned fn rt env st locals w)
    (tables : ClosureTablesAgree st w)
    (space : st.host.runtime.heap.AddressSpaceBudget reserve)
    (cache : LazyCacheGlobalsRel w sym rt st)
    (abi : ClosureAllocationsAbiAligned ctx.program w) :
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn rejectExternals [] reserve
      rt env st locals w :=
  ⟨⟨rejectExternalsOwnershipFrame rel aligned tables space, cache, tables⟩, abi⟩

/-- Replacing the operand-stack tail `locals.values` preserves the ownership
frame, since `StateRelated`, `ReuseCapacityFactsRel`, and
`ConcreteLocalFrameAligned` depend only on `locals.params` and
`locals.locals`. -/
theorem ownershipFrame_withValues
    {fn : Fir.Wasm.Function} {externals : ExternalImpl}
    {facts : ReuseCapacityFacts} {reserve : Nat}
    {rt : RuntimeState} {env : Env} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {w : RefinementWitness}
    (frame : ConcreteReuseCapacityPureExternalOwnershipFrame fn externals facts
      reserve rt env st locals w)
    (tail : List Wasm.Value) :
    ConcreteReuseCapacityPureExternalOwnershipFrame fn externals facts
      reserve rt env st { locals with values := tail } w := by
  rcases frame with
    ⟨⟨⟨⟨⟨runtimeRel, clear, envRel⟩, factsRel⟩, ordinary, aligned, space⟩,
      integer, natural, scalar⟩, descriptors⟩
  refine ⟨⟨⟨⟨⟨runtimeRel, clear, ?_⟩, ?_⟩, ordinary, aligned, space⟩,
    integer, natural, scalar⟩, descriptors⟩
  · intro fvar value hLookup
    simpa [Wasm.Locals.get] using envRel hLookup
  · intro fvar evidence hFound
    simpa [Wasm.Locals.get] using factsRel fvar evidence hFound

/-- Replacing the operand-stack tail `locals.values` preserves the complete
cache-ABI frame. -/
theorem cacheAbiFrame_withValues
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {externals : ExternalImpl} {facts : ReuseCapacityFacts} {reserve : Nat}
    {rt : RuntimeState} {env : Env} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {w : RefinementWitness}
    (frame : ConcreteReuseCapacityCacheAbiFrame ctx sym fn externals facts
      reserve rt env st locals w)
    (tail : List Wasm.Value) :
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn externals facts
      reserve rt env st { locals with values := tail } w :=
  ⟨⟨ownershipFrame_withValues frame.1.1 tail, frame.1.2.1, frame.1.2.2⟩, frame.2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
