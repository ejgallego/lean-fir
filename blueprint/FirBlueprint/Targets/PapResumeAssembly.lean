import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirTalos.ConcreteStructuredSimulation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

/--
Structured-machine argument-assembly path for a selected saturated-closure
candidate body beneath arbitrary surrounding frames.

Under the exact hypotheses of
`SaturatedClosureCallResolution.candidateArguments_of_identity`, production
candidate-body inversion (`candidateBody_of_identity`) and structured argument
lowering (`argumentsStructuredFinitePath`) recover the numeric declaration call
index, the exact candidate body split, the ABI-related physical callee
arguments, and the exact multi-step `StructuredWasmStep` path executing the
capture/argument prefix up to `[.call ix, .localSet resultIndex]`, with no
separate `StructuredWasmFlatProgram` premise.
-/
theorem papResumeAssembly_withFrames
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime callRuntime : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (resolution : SaturatedClosureCallResolution context sourceRuntime site)
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sourceModule
      sourceFunction targetModule hosts)
    {labels : LabelContext}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    {application : ClosureApplication}
    {closureIndex resultIndex : Nat}
    {address : Word32}
    {captureKinds : Array AbiKind}
    {candidate : ClosureCandidateCase sourceModule sourceFunction labels
      targetModule.wasmModule hosts.spec initial site.closureId closureIndex
      address}
    {candidates : List
      (ClosureCandidateCase sourceModule sourceFunction labels
        targetModule.wasmModule hosts.spec initial site.closureId closureIndex
        address)}
    {frames : List StructuredWasmFrame}
    (aligned : ClosureAllocationsAbiAligned context.program witness)
    (closureFound :
      findFVar? (functionBindings sourceFunction) site.closureId =
        some closureIndex)
    (closureLocal :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (candidatesEq :
      (context.closureCandidates?.getD context.program.decls).toList.flatMap
          (fun target =>
            Fir.Wasm.compileClosureCandidatesForTarget context.program
              decl.fvarId site.closureId site.resultKind site.argumentCode
              site.argumentKinds target) =
        candidates.map (·.source))
    (candidateMem : candidate ∈ candidates)
    (identity :
      (resolution.function == candidate.function &&
        resolution.arity == candidate.arity &&
        resolution.captures.size == candidate.fixed) = true)
    (resultFound :
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex)
    (applicationFound :
      candidate.nextStore.host.closureApplication? = some application)
    (applicationRelated : ClosureApplicationRel witness application address
      resolution.function resolution.arity captureKinds resolution.captures)
    (stateRelated :
      StateRelated sourceFunction callRuntime sourceEnv candidate.nextStore
        locals witness)
    (failureClear : clearFailure candidate.nextStore = candidate.nextStore) :
    ∃ (ix : Nat) (argCode : Wasm.Program) (args : List Wasm.Value),
      FirTalos.callIndex? sourceModule (.declaration resolution.function) =
          some ix ∧
        candidate.targetBody = argCode ++ [.call ix, .localSet resultIndex] ∧
        ConstructorArgumentsRelated witness resolution.parameterKinds.toList
          args (resolution.captures ++ site.semanticArgs).toList ∧
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          argCode.length
          ⟨candidate.nextStore, .running locals candidate.targetBody, frames⟩
          ⟨candidate.nextStore,
            .running { locals with values := args.reverse ++ locals.values }
              [.call ix, .localSet resultIndex],
            frames⟩ := by
  obtain ⟨ix, argCode, callFound, argumentAdapted, bodyEq⟩ :=
    resolution.candidateBody_of_identity site spec candidatesEq candidateMem
      identity resultFound
  obtain ⟨args, argumentsRelated, argPath⟩ :=
    resolution.argumentsStructuredFinitePath spec aligned closureFound
      closureLocal argumentAdapted applicationFound applicationRelated
      stateRelated failureClear
      (rest := [.call ix, .localSet resultIndex])
      (tail := locals.values)
      (frames := frames)
  have localsEta : { locals with values := locals.values } = locals := by
    cases locals
    rfl
  rw [localsEta, ← bodyEq] at argPath
  exact ⟨ix, argCode, args, callFound, bodyEq, argumentsRelated, argPath⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
