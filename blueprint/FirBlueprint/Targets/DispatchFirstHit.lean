import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Given a resolved saturated closure call, its compiler-generated candidate
list, concrete runtime refinement, matching dispatch/descriptor tables, and
mapped closure location, the candidate list splits at a canonical first matching
entry whose guard evaluates to `1` and whose metadata match the resolved
closure's function, arity, and capture count. -/
theorem saturated_first_match
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : FirTalos.LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {witness : RefinementWitness}
    {closureIndex : Nat}
    {address : Word32}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (resolution : SaturatedClosureCallResolution context sourceRuntime site)
    (candidates : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial site.closureId closureIndex address))
    (candidatesEq :
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun target =>
        Fir.Wasm.compileClosureCandidatesForTarget context.program decl.fvarId
          site.closureId site.resultKind site.argumentCode site.argumentKinds target) =
        candidates.map (·.source))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? resolution.location = some address) :
    ∃ (before : List
          (ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial site.closureId closureIndex address))
        (selected :
          ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial site.closureId closureIndex address)
        (suffix : List
          (ClosureCandidateCase sourceModule sourceFunction labels module spec
            initial site.closureId closureIndex address)),
      candidates = before ++ selected :: suffix ∧
        (∀ candidate, candidate ∈ before → candidate.matched = (0 : UInt32)) ∧
        selected.matched = (1 : UInt32) ∧
        (resolution.function == selected.function &&
          resolution.arity == selected.arity &&
          resolution.captures.size == selected.fixed) = true := by
  have containsMatch :=
    resolution.containsCandidateIdentity site candidates candidatesEq
  obtain ⟨before, selected, suffix, candidatesSplit, beforeZero, selectedNonzero⟩ :=
    closureCandidates_exists_first_match_of_refines candidates runtimeRelated dispatchEq
      descriptorsEq mapped resolution.cellFound resolution.cellLive resolution.cellObjectEq
      containsMatch
  have classified :=
    selected.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq mapped
      resolution.cellFound resolution.cellLive resolution.cellObjectEq
  have selectedCond :
      (resolution.function == selected.function &&
        resolution.arity == selected.arity &&
        resolution.captures.size == selected.fixed) = true := by
    rw [classified] at selectedNonzero
    cases hCond :
        (resolution.function == selected.function &&
          resolution.arity == selected.arity &&
          resolution.captures.size == selected.fixed) with
    | false => simp [hCond] at selectedNonzero
    | true => rfl
  have selectedMatched : selected.matched = (1 : UInt32) := by
    rw [classified, selectedCond]
    rfl
  exact ⟨before, selected, suffix, candidatesSplit, beforeZero, selectedMatched, selectedCond⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
