import FirBlueprint.Targets.NamedActuals
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! General current-state entry frame construction for any generated internal
declaration with represented parameters and arbitrary pure-external
implementations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Build the full `ConcreteReuseCapacityCacheAbiFrame` at an arbitrary current
state `(rt, st, w)` and external implementation `impl` for any generated
internal declaration with represented parameters, together with the target
parameter arity. -/
theorem entryFrame
    {p : Fir.LeanIR.ImpureProgram}
    {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context}
    {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {kinds : Array AbiKind}
    {args : Array Value}
    {env : Env}
    {inputs : List Wasm.Value}
    {rt : RuntimeState}
    {st : Wasm.Store Host}
    {w : RefinementWitness}
    {impl : ExternalImpl}
    {reserve : Nat}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env)
    (represented : ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList)
    (runtime : ConcreteRuntimeRel st.host.runtime w rt)
    (clear : st.host.failure? = none)
    (tables : ClosureTablesAgree st w)
    (space : st.host.runtime.heap.AddressSpaceBudget reserve)
    (cache : LazyCacheGlobalsRel w sym rt st)
    (abi : ClosureAllocationsAbiAligned p w)
    (integer : st.host.externals.IntegerResultRefines impl)
    (natural : ConcreteExternalImpl.NaturalResultRefines st.host.externals impl)
    (scalar : ConcreteExternalImpl.ScalarResultRefines st.host.externals impl) :
    ConcreteReuseCapacityCacheAbiFrame ctx sym fn impl [] reserve rt env st
      (row.targetFunction.toLocals inputs.reverse) w ∧
    inputs.length = row.targetFunction.numParams := by
  have rel : StateRelated fn rt env st (row.targetFunction.toLocals inputs.reverse) w :=
    ⟨runtime, clear, row.entryEnvLocalsRelatedOfBoundParameters known bound represented⟩
  have ordinary : ReuseTokenOrdinaryRel [] rt env := by
    intro _ _ _ _ h
    cases h
  have aligned := localFrameAligned row known represented rt env st
  have ownership :
      ConcreteReuseCapacityPureExternalOwnershipFrame fn impl [] reserve rt env st
        (row.targetFunction.toLocals inputs.reverse) w :=
    ⟨⟨⟨rel.withEmptyReuseCapacity, ordinary, aligned, space⟩, integer, natural, scalar⟩,
      tables.descriptors⟩
  have ctxAbi : ClosureAllocationsAbiAligned ctx.program w := by
    rw [row.contextProgram]
    exact abi
  exact ⟨⟨⟨ownership, cache, tables⟩, ctxAbi⟩, (arity row known represented).2.2⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
