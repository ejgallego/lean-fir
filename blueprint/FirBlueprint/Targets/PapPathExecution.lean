import FirBlueprint.Targets.DispatchEnumeration
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Derive the complete list of executable `ClosureCandidateCase` entries and
the exact adapted numeric dispatch program for an adapted closure dispatch site,
assuming only `SaturatedClosureCallSite`, a static
`SaturatedClosureCandidateAdapterResolver`, the runtime/closure refinement
hypotheses of `ClosureCandidateAdapterCase.executeAll_of_refines`, and local
bindings for the closure and result slots.

Neither `ConcreteSupportedFunction` nor `SaturatedClosureCallResolution` is
assumed, so the construction applies uniformly to both saturated and
underapplied (PAP) closure applications. -/
theorem closureDispatch_executableCandidates_of_adaptedDispatch
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite ctx decl sourceEnv)
    (resolver :
      SaturatedClosureCandidateAdapterResolver ctx sm sf labels target hosts)
    {code : Wasm.Program}
    (dispatchAdapted :
      FirTalos.instructions sm sf labels
          (compileClosureDispatch ctx decl.fvarId site.closureId site.resultKind
            site.argumentCode site.argumentKinds) =
        .ok code)
    {initial : Wasm.Store Host} {witness : RefinementWitness}
    {sourceRuntime nextRuntime : RuntimeState}
    {location : Location} {addr : Word32} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    {closureIndex resultIndex : Nat}
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq :
      witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some addr)
    (cellFound : findCell? sourceRuntime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure function arity captures)
    (sharedCapacity : ∀ parentRuntime,
      setCell sourceRuntime location { cell with rc := cell.rc - 1 } =
          .ok parentRuntime →
        ClosureRetainCapacity parentRuntime captures.toList)
    (application :
      Fir.LeanIR.Impure.takeClosureApplication sourceRuntime location =
        .ok (nextRuntime, function, arity, captures))
    (closureFound :
      findFVar? (functionBindings sf) site.closureId = some closureIndex)
    (resultFound :
      findFVar? (functionBindings sf) decl.fvarId = some resultIndex) :
    ∃ cs : List
        (ClosureCandidateCase sm sf labels target.wasmModule hosts.spec initial
          site.closureId closureIndex addr),
      cs.map (·.source) =
          (ctx.closureCandidates?.getD ctx.program.decls).toList.flatMap
            (compileClosureCandidatesForTarget ctx.program decl.fvarId
              site.closureId site.resultKind site.argumentCode
              site.argumentKinds) ∧
        FirTalos.instructions sm sf labels
            (compileClosureDispatch ctx decl.fvarId site.closureId
              site.resultKind site.argumentCode site.argumentKinds) =
          .ok (resolvedClosureCandidateChain cs ++ [.localGet resultIndex]) := by
  obtain ⟨adapterCases, adapterEq⟩ := resolver site dispatchAdapted
  obtain ⟨cs, executed⟩ :=
    ClosureCandidateAdapterCase.executeAll_of_refines
      (closureIndex := closureIndex) adapterCases runtimeRelated dispatchEq
      descriptorsEq mapped cellFound cellLive cellObjectEq sharedCapacity
      application
  have hRows :
      (ctx.closureCandidates?.getD ctx.program.decls).toList.flatMap
          (fun callee =>
            compileClosureCandidatesForTarget ctx.program decl.fvarId
              site.closureId site.resultKind site.argumentCode
              site.argumentKinds callee) =
        cs.map (·.source) :=
    adapterEq.trans executed
  exact ⟨cs, hRows.symm,
    instructions_compileClosureDispatch cs hRows closureFound resultFound⟩

/-- Derive the complete list of executable `ClosureCandidateCase` entries and
exact adapted numeric code for a compiled and adapted closure call site
(`compileLetValue` + `FirTalos.instructions`), using `closure_site_compiledCode`,
the static `SaturatedClosureCandidateAdapterResolver`,
`ClosureCandidateAdapterCase.executeAll_of_refines`, and
`instructions_compileClosureDispatch`.

Neither `ConcreteSupportedFunction` nor `SaturatedClosureCallResolution` is
assumed. -/
theorem closureDispatch_executableCandidates_of_compiled
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {labels : LabelContext} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    (site : SaturatedClosureCallSite ctx decl sourceEnv)
    (resolver :
      SaturatedClosureCandidateAdapterResolver ctx sm sf labels target hosts)
    {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue ctx decl = .ok source)
    (adapted : FirTalos.instructions sm sf labels source = .ok code)
    {initial : Wasm.Store Host} {witness : RefinementWitness}
    {sourceRuntime nextRuntime : RuntimeState}
    {location : Location} {addr : Word32} {cell : HeapCell}
    {function : Name} {arity : Nat} {captures : Array Value}
    {closureIndex resultIndex : Nat}
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq :
      witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some addr)
    (cellFound : findCell? sourceRuntime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure function arity captures)
    (sharedCapacity : ∀ parentRuntime,
      setCell sourceRuntime location { cell with rc := cell.rc - 1 } =
          .ok parentRuntime →
        ClosureRetainCapacity parentRuntime captures.toList)
    (application :
      Fir.LeanIR.Impure.takeClosureApplication sourceRuntime location =
        .ok (nextRuntime, function, arity, captures))
    (closureFound :
      findFVar? (functionBindings sf) site.closureId = some closureIndex)
    (resultFound :
      findFVar? (functionBindings sf) decl.fvarId = some resultIndex) :
    ∃ cs : List
        (ClosureCandidateCase sm sf labels target.wasmModule hosts.spec initial
          site.closureId closureIndex addr),
      cs.map (·.source) =
          (ctx.closureCandidates?.getD ctx.program.decls).toList.flatMap
            (compileClosureCandidatesForTarget ctx.program decl.fvarId
              site.closureId site.resultKind site.argumentCode
              site.argumentKinds) ∧
        FirTalos.instructions sm sf labels
            (compileClosureDispatch ctx decl.fvarId site.closureId
              site.resultKind site.argumentCode site.argumentKinds) =
          .ok (resolvedClosureCandidateChain cs ++ [.localGet resultIndex]) ∧
        code = resolvedClosureCandidateChain cs ++ [.localGet resultIndex] := by
  have sourceEq := closure_site_compiledCode site compiled
  rw [sourceEq] at adapted
  obtain ⟨cs, hRows, hDispatch⟩ :=
    closureDispatch_executableCandidates_of_adaptedDispatch site resolver
      adapted runtimeRelated dispatchEq descriptorsEq mapped cellFound cellLive
      cellObjectEq sharedCapacity application closureFound resultFound
  exact ⟨cs, hRows, hDispatch, Except.ok.inj (adapted.symm.trans hDispatch)⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
