import FirBlueprint.Targets.EmbedReturn
import FirBlueprint.Targets.EmbedRows
import FirBlueprint.Targets.EmbedExtent
import FirBlueprint.Targets.InputCanonical
import FirBlueprint.Targets.WarmCache
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open private freshCacheRel from FirBlueprint.Targets.InputInstall

/-- The selected positive-arity export has a prepared entry precisely for
portable arguments at its ABI, enough space for their representation and
the requested reserve, and the three result laws at the installed provider.
The same entry transports any verified body result to arbitrary caller
suffixes. This last conclusion still requires a proof of the body. -/
theorem checked_embedding_iff {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {compiled : UnifiedCompilation} {name : Name} {body : LCNF.Code .impure}
    (flow : closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) (code : d.value = .code body)
    (positive : 0 < d.params.size) (result : effectiveDeclarationResultKind? d ≠ none) :
    let sym := compiled.symbolic
    let m := compiled.target.wasmModule
    ∃ kinds ctx fn, ∃ spec : ConcreteSupportedExport p ctx body sym fn compiled.target
        compiled.hosts name.toString,
      declarationParameterKinds? p d = some kinds ∧ spec.sourceDeclaration = d ∧
      d.name = name ∧ effectiveDeclarationResultKind? d = some spec.sourceResultKind ∧
      ∀ (args : Array Value) (provider : ConcreteExternalImpl) (impl : ExternalImpl) (reserve : Nat),
      let start := initialStore sym m provider
      (∃ heap inputs w env,
        embedInputs? p d args start.host.runtime.heap = some (heap, inputs) ∧
        bindParams d.params args = .ok env ∧
        coreStep (initialState p name args) = .next (sourceCodeState ctx {} env body) ∧
        LCNFEntryCondition spec impl [] reserve {} env (replaceHeap start heap) w inputs ∧
        ∀ {fuel : Nat} {obs : Observation} {v : Value},
          (∀ n last, ExecSteps impl n (sourceCodeState ctx {} env body) last →
            executeStep impl last = .done obs → obs.outcome = .returned v →
            ConcreteExportTerminatesWith compiled.hosts.env m
              name.toString (replaceHeap start heap) inputs (RefinedReturnPost last.runtime v spec.sourceResultKind [])) →
          runProgram fuel impl p name args {} = .done obs →
          obs.outcome = .returned v →
          ∃ n last,
            ExecSteps impl n (sourceCodeState ctx {} env body) last ∧
            ExecSteps impl (n + 1) (initialState p name args {}) last ∧
            executeStep impl last = .done obs ∧
            last.control = .yielded v ∧ last.frames = [] ∧
            obs = ReturnedObservation last.runtime v ∧
            (∀ f, runProgram f impl p name args {} = .done obs ↔ n + 2 ≤ f) ∧
            ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env m
              name.toString (replaceHeap start heap) (inputs ++ tail)
              (RefinedReturnPost last.runtime v spec.sourceResultKind tail)) ↔
      SemanticValuesAtAbi kinds.toList args.toList ∧
      (∀ v ∈ args.toList, Portable v) ∧
      heapBase + (rowBytes args.toList + reserve) ≤ wordModulus ∧
      provider.IntegerResultRefines impl ∧
      ConcreteExternalImpl.NaturalResultRefines provider impl ∧
      ConcreteExternalImpl.ScalarResultRefines provider impl := by
  obtain ⟨declared, classified⟩ := (effectiveResult_ne_none_iff_abiKind?_some d).mp result
  obtain ⟨ks, known, _⟩ := declarationParameterKinds_of_checked flow checked found
  obtain ⟨ctx, fn, spec, decl, named, kind, _, _, _, enter⟩ :=
    checked_embed_return_transport flow checked found code positive classified known
  refine ⟨ks, ctx, fn, spec, known, decl, named, kind, ?_⟩
  intro args provider impl reserve
  let sym := compiled.symbolic
  let m := compiled.target.wasmModule
  let start := initialStore sym m provider
  constructor
  · rintro ⟨heap, inputs, w, env, encoded, _, _, entry, _⟩
    simp only [embedInputs?, known, Bind.bind, Option.bind] at encoded
    obtain ⟨typed, portable⟩ := embedRow?_typed encoded
    obtain ⟨_, _, _, _, space, _, _, int, nat, scalar, _⟩ := lcnfEntry_necessity entry
    have h := (papInitial_state sym m p provider 0 (by decide)).1
    have extent := embedRow?_extent h.related.heap.frontier h.budget encoded
    have endBound : heap.heapCursor + reserve ≤ wordModulus := space.endWithinAddressSpace
    rw [extent.1, Nat.add_assoc] at endBound
    exact ⟨typed, portable, endBound, int, nat, scalar⟩
  · rintro ⟨typed, portable, fit, int, nat, scalar⟩
    obtain ⟨initial, aligned⟩ := papInitial_state sym m p provider _ fit
    obtain ⟨heap, inputs, w, ran, _, ext, keep, ready, repr⟩ :=
      embedRow?_of_typed typed portable initial
    obtain ⟨cache, abi⟩ := ObjectBoundary.Shape.warm_cache (heap := heap)
      (freshCacheRel spec provider) aligned keep ext
    obtain ⟨env, bound, _, step, entry, lift⟩ :=
      enter (args := args) (inputs := inputs) (st := replaceHeap start heap) repr
        ready cache abi int nat scalar
    refine ⟨heap, inputs, w, env, ?_, bound, step, entry, lift⟩
    simpa [embedInputs?, known] using ran

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
