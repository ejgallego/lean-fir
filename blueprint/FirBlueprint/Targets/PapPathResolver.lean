import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirTalos.ConcreteRuntimeAlignment
import FirTalos.ConcreteSupportedExportCorrectness
import Batteries.Tactic.OpenPrivate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

/-- Static closure-matcher contract alignment derived solely from successful
module adaptation and concrete host resolution. -/
theorem closureMatchesCall_of_pipeline
    {sourceModule : Fir.Wasm.Module}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    {function : Lean.Name} {arity fixed id : Nat}
    (found :
      callIndex? sourceModule
        (.runtime (.closureMatches function arity fixed)) = some id) :
    ∃ imp,
      target.wasmModule.imports[id]? = some imp ∧
        id < target.wasmModule.imports.length ∧
        hosts.spec.contracts[id]? =
          some (closureMatchesContract function arity fixed) ∧
        imp.params.length = 1 ∧
        imp.results.length = 1 := by
  obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
    concreteRuntimeCallsAligned_ofPipeline adapted resolved found
  refine ⟨imp, imported, inBounds, ?_, ?_, ?_⟩
  · change
      hosts.spec.contracts[id]? =
        some (fun initial args result =>
          result = closureMatchesStep function arity fixed initial args)
    simpa only [resolvedContract?, hostFn?, Option.map_some,
      closureMatchesFn] using contracted
  · change imp.params.length = 1 at params
    exact params
  · change imp.results.length = 1 at results
    exact results

private theorem closureCandidateAdapters_of_adaptedChain_pipeline
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    {candidateLabels actualLabels : LabelContext}
    {closureId : FVarId}
    (sources : List
      (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction))
    (matcher : ∀ source ∈ sources,
      ∃ function arity fixed,
        source.1 = [
          .localGet closureId,
          .call (.runtime (.closureMatches function arity fixed))] ∧
        programLabelIndependent source.2 = true)
    {targetChain : Wasm.Program}
    (chainAdapted :
      instructions sourceModule sourceFunction actualLabels
        (compileClosureCandidateChain sources) = .ok targetChain) :
    ∃ candidates : List
        (ClosureCandidateAdapterCase sourceModule sourceFunction candidateLabels
          target.wasmModule hosts.spec closureId),
      sources = candidates.map (·.source) := by
  induction sources generalizing actualLabels targetChain with
  | nil => exact ⟨[], rfl⟩
  | cons source sources ih =>
      obtain ⟨function, arity, fixed, sourceMatcher, sourceIndependent⟩ :=
        matcher source (by simp)
      have chainEq :
          compileClosureCandidateChain (source :: sources) =
            source.1 ++ [
              .ifElse source.2 (compileClosureCandidateChain sources)] := rfl
      rw [chainEq] at chainAdapted
      obtain ⟨targetMatcher, targetIf, matcherAdapted, ifAdapted,
          _targetChainEq⟩ := instructions_append_eq_ok chainAdapted
      cases bodyAdapted :
          instructions sourceModule sourceFunction (none :: actualLabels)
            source.2 with
      | error error =>
          simp [instructions, instruction, bodyAdapted, Bind.bind,
            Except.bind] at ifAdapted
      | ok targetBody =>
          cases restAdapted :
              instructions sourceModule sourceFunction (none :: actualLabels)
                (compileClosureCandidateChain sources) with
          | error error =>
              simp [instructions, instruction, bodyAdapted, restAdapted,
                Bind.bind, Except.bind] at ifAdapted
          | ok targetRest =>
              rw [sourceMatcher] at matcherAdapted
              have matcherAdapted' :
                  instructions sourceModule sourceFunction actualLabels
                      ([.localGet closureId] ++ [
                        .call (.runtime
                          (.closureMatches function arity fixed))]) =
                    .ok targetMatcher := by
                simpa using matcherAdapted
              obtain ⟨_targetLocal, matcherIndex, _localAdapted, matcherFound,
                  _targetMatcherEq⟩ :=
                instructions_append_call_eq matcherAdapted'
              obtain ⟨imp, importFound, importInBounds, contractFound,
                  parameterCount, resultCount⟩ :=
                closureMatchesCall_of_pipeline adapted resolved matcherFound
              obtain ⟨candidates, sourcesEq⟩ := ih
                (fun candidate member =>
                  matcher candidate (by simp [member])) restAdapted
              have bodyAdaptedAtCandidate :
                  instructions sourceModule sourceFunction candidateLabels
                      source.2 =
                    .ok targetBody := by
                rw [instructions_eq_of_labelIndependent sourceIndependent
                  candidateLabels (none :: actualLabels)]
                exact bodyAdapted
              let candidate :
                  ClosureCandidateAdapterCase sourceModule sourceFunction
                    candidateLabels target.wasmModule hosts.spec closureId := {
                source
                targetBody
                function
                arity
                fixed
                matcherIndex
                imp
                sourceMatcher
                bodyAdapted := bodyAdaptedAtCandidate
                bodyLabelIndependent := sourceIndependent
                matcherFound
                importFound
                importInBounds
                contractFound
                parameterCount
                resultCount }
              refine ⟨candidate :: candidates, ?_⟩
              simp only [List.map_cons, candidate]
              rw [← sourcesEq]

section
open private
  ConstructorArgsCompiled.programLabelIndependent
  compilerClosureCandidate_static
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Derive the complete static closure-candidate adapter resolver solely from
successful module adaptation and concrete host resolution, for arbitrary
compiler context, source module, caller function, and label context. -/
theorem saturatedClosureCandidateAdapterResolver_of_pipeline
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt sourceModule = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts) :
    SaturatedClosureCandidateAdapterResolver context sourceModule
      sourceFunction labels target hosts := by
  intro decl sourceEnv site targetDispatch dispatchAdapted
  let sources :=
    (context.closureCandidates?.getD context.program.decls).toList.flatMap
      (fun target =>
        compileClosureCandidatesForTarget context.program decl.fvarId
          site.closureId site.resultKind site.argumentCode site.argumentKinds
          target)
  have dispatchEq :
      compileClosureDispatch context decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds =
        compileClosureCandidateChain sources ++ [.localGet decl.fvarId] := by
    unfold compileClosureDispatch
    cases selected : context.closureCandidates? <;>
      simp [sources, selected, Option.getD]
  rw [dispatchEq] at dispatchAdapted
  obtain ⟨targetChain, _targetResult, chainAdapted, _resultAdapted,
      _targetDispatchEq⟩ := instructions_append_eq_ok dispatchAdapted
  have argumentsIndependent :
      programLabelIndependent site.argumentCode = true :=
    (ConstructorArgsCompiled.programLabelIndependent
      (ConstructorArgsCompiled.ofCompileArgs site.argumentsCompiled))
  obtain ⟨candidates, sourcesEq⟩ :=
    closureCandidateAdapters_of_adaptedChain_pipeline adapted resolved sources
      (fun candidate member =>
        compilerClosureCandidate_static argumentsIndependent member)
      chainAdapted
  exact ⟨candidates, sourcesEq⟩

end

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
