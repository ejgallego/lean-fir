import FirBlueprint.Targets.CallSiteUnique
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Construct the complete list of executable `ClosureCandidateCase` entries for
a compiled and adapted saturated closure call site without assuming a candidate
enumeration externally.

`closure_site_compiledCode` identifies the compiled `let` value as the exact
`compileClosureDispatch` sequence for `site`, `spec.saturatedClosureCandidateAdapterResolver`
recovers the static adapter rows from its adaptation equation, and
`ClosureCandidateAdapterCase.executeAll_of_refines` executes every row against
the live mapped closure cell identified by `r`. -/
theorem saturated_enumeration
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf target hosts)
    {labels : LabelContext} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {sourceRuntime nextRuntime : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    {source : List Fir.Wasm.Instruction} {code : Wasm.Program}
    (compiled : compileLetValue context decl = .ok source)
    (adapted : instructions sm sf labels source = .ok code)
    {initial : Wasm.Store Host} {witness : RefinementWitness} {address : Word32}
    {closureIndex : Nat}
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness sourceRuntime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? r.location = some address)
    (sharedCapacity : ∀ parentRuntime,
      setCell sourceRuntime r.location { r.cell with rc := r.cell.rc - 1 } = .ok parentRuntime →
        ClosureRetainCapacity parentRuntime r.captures.toList)
    (application :
      Fir.LeanIR.Impure.takeClosureApplication sourceRuntime r.location =
        .ok (nextRuntime, r.function, r.arity, r.captures)) :
    ∃ candidates : List
        (ClosureCandidateCase sm sf labels target.wasmModule hosts.spec initial
          site.closureId closureIndex address),
      (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
        compileClosureCandidatesForTarget context.program decl.fvarId site.closureId
          site.resultKind site.argumentCode site.argumentKinds callee) =
        candidates.map (·.source) := by
  have sourceEq := closure_site_compiledCode site compiled
  rw [sourceEq] at adapted
  obtain ⟨adapterCases, adapterEq⟩ := spec.saturatedClosureCandidateAdapterResolver site adapted
  obtain ⟨candidates, executed⟩ :=
    ClosureCandidateAdapterCase.executeAll_of_refines (closureIndex := closureIndex)
      adapterCases runtimeRelated dispatchEq descriptorsEq mapped
      r.cellFound r.cellLive r.cellObjectEq sharedCapacity application
  exact ⟨candidates, adapterEq.trans executed⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
