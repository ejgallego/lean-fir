import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairEntryBudget
import FirBlueprint.Targets.PairCallContext
import FirTalos.ConcreteReuseCapacityCacheCorrectness

/-! Lazy-cache global relations for `PairProgram` post-capture states. Because
`PairProgram` has no nullary cached declarations, `sym.initializers` is empty
and `LazyCacheGlobalsRel` holds for every witness and store whose host global
layout matches the module's initial store, without assumptions on physical Wasm
globals. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Empty runtime globals, an empty initializer table, and the module's host
static layout establish `LazyCacheGlobalsRel` for any witness and store, with
no assumptions on physical Wasm globals. -/
theorem lazyCacheGlobalsRel_of_empty
    {w : RefinementWitness} {sym : Fir.Wasm.Module}
    {rt : RuntimeState} {st : Wasm.Store Host}
    (checked : LazyCacheValidationFacts sym)
    (initializersEmpty : sym.initializers = #[])
    (runtimeGlobalsEmpty : rt.globals = [])
    (hostLayout : st.host.runtime.globals.staticLayout = cacheDeclarations sym) :
    LazyCacheGlobalsRel w sym rt st := by
  refine LazyCacheGlobalsRel.empty checked runtimeGlobalsEmpty hostLayout ?_ ?_
  · intro _ _ h
    simp [initializersEmpty] at h
  · intro _ _ h
    simp [initializersEmpty] at h

variable (q : Invocation)

/-- Any live-heap state of `q` satisfies `LazyCacheGlobalsRel` for an arbitrary
witness and store whose host runtime globals match `initialStore sym wasm`,
with no assumptions on Wasm globals. -/
theorem liveHeap_cacheGlobalsRel
    {sym : Fir.Wasm.Module} {wasm : Wasm.Module}
    {st : Wasm.Store Host} {w : RefinementWitness} {n : Nat}
    (lowered : lowerSupported q.source = .ok sym)
    (globalsEq :
      st.host.runtime.globals = (initialStore sym wasm).host.runtime.globals) :
    LazyCacheGlobalsRel w sym (q.liveHeap n) st := by
  have initializersEmpty : sym.initializers = #[] :=
    (LazyCacheGeneratedEnvironment.initializers_of_lower
      (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)).trans
      q.cachedDeclarationNames_source
  have hostLayout :
      st.host.runtime.globals.staticLayout = cacheDeclarations sym := by
    rw [globalsEq]
    simp [initialStore, initialHost]
  exact lazyCacheGlobalsRel_of_empty (q.cache lowered) initializersEmpty rfl hostLayout

/-- The post-transfer `q.consumed` runtime state satisfies `LazyCacheGlobalsRel`
for an arbitrary witness and store whose host runtime globals match
`initialStore sym wasm`, with no assumptions on Wasm globals. -/
theorem consumed_cacheGlobalsRel
    {sym : Fir.Wasm.Module} {wasm : Wasm.Module}
    {st : Wasm.Store Host} {w : RefinementWitness}
    (lowered : lowerSupported q.source = .ok sym)
    (globalsEq :
      st.host.runtime.globals = (initialStore sym wasm).host.runtime.globals) :
    LazyCacheGlobalsRel w sym q.consumed st := by
  have initializersEmpty : sym.initializers = #[] :=
    (LazyCacheGeneratedEnvironment.initializers_of_lower
      (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)).trans
      q.cachedDeclarationNames_source
  have hostLayout :
      st.host.runtime.globals.staticLayout = cacheDeclarations sym := by
    rw [globalsEq]
    simp [initialStore, initialHost]
  exact lazyCacheGlobalsRel_of_empty (q.cache lowered) initializersEmpty rfl hostLayout

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
