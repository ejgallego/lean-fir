import FirBlueprint.Targets.InputEncode
import FirBlueprint.Targets.InputNecessity
import FirBlueprint.Targets.InputInverse
import FirBlueprint.Targets.NamedFrame

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

variable {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure} {ctx : Fir.Wasm.Context}
  {body : LCNF.Code .impure} {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {label : String}
  {impl : ExternalImpl} {args : Array Value} {rt : RuntimeState} {env : Env}
  {st : Wasm.Store Host} {inputs : List Wasm.Value} {w : RefinementWitness}
  {kinds : Array AbiKind} {reserve : Nat}
  (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
  (spec : ConcreteSupportedExport p ctx body sym fn target hosts label)
  (same : spec.targetFunction = row.targetFunction)
  (known : declarationParameterKinds? p d = some kinds)
  (bound : bindParams d.params args = .ok env)

include same known bound

/-- Exact characterization of a bound entry with an empty list of reuse
facts. This uses the current store and represented inputs, independently
of every future source or target transition. -/
theorem entry_iff :
    LCNFEntryCondition spec impl [] reserve rt env st w inputs ↔
      ConstructorArgumentsRelated w kinds.toList inputs.reverse args.toList ∧
      ConcreteRuntimeRel st.host.runtime w rt ∧ st.host.failure? = none ∧
      ClosureTablesAgree st w ∧ st.host.runtime.heap.AddressSpaceBudget reserve ∧
      LazyCacheGlobalsRel w sym rt st ∧ ClosureAllocationsAbiAligned p w ∧
      st.host.externals.IntegerResultRefines impl ∧
      ConcreteExternalImpl.NaturalResultRefines st.host.externals impl ∧
      ConcreteExternalImpl.ScalarResultRefines st.host.externals impl := by
  constructor
  · intro entry
    obtain ⟨len, rel, clear, tables, space, cache, abi, int, nat, scalar, locals⟩ :=
      lcnfEntry_necessity entry
    rw [same] at len locals
    exact ⟨constructorArgumentsRelated_of_entryEnvLocalsRelated row known bound len locals,
      rel, clear, tables, space, cache, abi, int, nat, scalar⟩
  · rintro ⟨repr, rel, clear, tables, space, cache, abi, int, nat, scalar⟩
    obtain ⟨frame, len⟩ :=
      entryFrame row known bound repr rel clear tables space cache abi int nat scalar
    unfold LCNFEntryCondition
    rw [same]
    exact ⟨len, frame⟩

/-- If any stack admits this invocation, the stack selected by the
executable encoder admits it too. We need no uniqueness of promoted
addresses and make no claim that different stacks execute identically. -/
theorem encode_entry_iff :
    (∃ inputs, LCNFEntryCondition spec impl [] reserve rt env st w inputs) ↔
    ∃ inputs, encodeStack? (encodeInput? w) kinds.toList args.toList = some inputs ∧
      LCNFEntryCondition spec impl [] reserve rt env st w inputs := by
  constructor
  · rintro ⟨inputs, entry⟩
    obtain ⟨repr, facts⟩ := (entry_iff row spec same known bound).mp entry
    obtain ⟨chosen, eq⟩ := inputs_exist_iff.mpr ⟨inputs, repr⟩
    refine ⟨chosen, eq, (entry_iff row spec same known bound).mpr ⟨?_, facts⟩⟩
    exact (encodeStack?_sound (fun _ _ _ => encodeInput?_sound) eq).1
  · rintro ⟨inputs, _, entry⟩
    exact ⟨inputs, entry⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
