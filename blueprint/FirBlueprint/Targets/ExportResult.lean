import FirTalos.ConcreteObservationSensitivity

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- With an exact export execution, proving any postcondition amounts
to checking it at the returned store and the entire result stack. -/
theorem exact_export_post_iff
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {name : String}
    {initial next : Wasm.Store Host} {args tail : List Wasm.Value} {physical : Wasm.Value}
    (done : ConcreteExportTerminatesWith env m name initial args
      (ExactReturnPost next physical tail))
    {post : Wasm.Store Host → List Wasm.Value → Prop} :
    ConcreteExportTerminatesWith env m name initial args post ↔ post next (physical :: tail) := by
  constructor
  · intro other
    obtain ⟨_, _, ⟨rfl, rfl⟩, answer⟩ := done.postconditions_overlap other
    exact answer
  · intro answer
    obtain ⟨idx, found, threshold, runs⟩ := done
    refine ⟨idx, found, threshold, fun fuel enough => ?_⟩
    obtain ⟨_, _, ran, rfl, rfl⟩ := runs fuel enough
    exact ⟨_, _, ran, answer⟩

/-- A represented physical result satisfies the public return relation at
an expected ABI kind exactly when the source value has that kind. -/
theorem represented_return_iff
    {rt : RuntimeState} {value : Value} {store : Wasm.Store Host}
    {w : RefinementWitness} {actual expected : AbiKind} {word : Wasm.Value} {tail : List Wasm.Value}
    (related : ConcreteRuntimeRel store.host.runtime w rt)
    (clear : store.host.failure? = none)
    (represented : PhysicalValueRel w actual word value) :
    RefinedReturnPost rt value expected tail store (word :: tail) ↔ SemanticValueAtAbi expected value := by
  constructor
  · rintro ⟨_, _, _, _, repr, _⟩
    exact repr.semanticValueAtAbi
  · intro sem
    exact ⟨w, word, related, clear, represented.ofSemanticValueAtAbi sem, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
