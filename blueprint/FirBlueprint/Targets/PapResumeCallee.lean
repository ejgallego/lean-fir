import FirBlueprint.Targets.DispatchSaturated
import FirTalos.ConcreteStructuredSimulation

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


/-- The induction hypothesis for the callee alone, after a successful
matcher has consumed the closure. It uses the callee's own frame-free
entry and a single run to a halted stack. The caller supplies its
return frame and handles both ways the callee may finish. -/
def StructuredCallee
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env} {rt : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl env} (r : SaturatedClosureCallResolution ctx rt site)
    (sm : Fir.Wasm.Module) (m : Wasm.Module) (host : Wasm.HostEnv Host)
    (impl : ExternalImpl) (provider : ConcreteExternalImpl) (consumed : RuntimeState)
    (w : RefinementWitness) (reserve : Nat)
    (post : RuntimeState → Value → Wasm.Store Host → RefinementWitness → Prop) : Prop :=
  ∀ (start : Wasm.Store Host) (ix : Nat) (fn : Wasm.Function) (args : List Wasm.Value),
    callIndex? sm (.declaration r.function) = some ix →
    m.funcs[ix - m.imports.length]? = some fn →
    ExecutionState provider consumed start w reserve →
    ConstructorArgumentsRelated w r.parameterKinds.toList args
      (r.captures ++ site.semanticArgs).toList →
    SemanticEnvAtLocalKinds (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) r.calleeEnv →
    args.length = r.parameterKinds.size →
    fn.numParams = r.parameterKinds.size →
    ∃ next value after w' physical tail steps,
      post next value after w' ∧
      SourceCodeResult ctx impl consumed r.calleeEnv r.calleeCode next value ∧
      WitnessTransport w w' ∧ ConcreteRuntimeRel after.host.runtime w' next ∧
      after.host.failure? = none ∧ PhysicalValueRel w' site.resultKind physical value ∧
      FinitePath (StructuredWasmStep m host) steps
        (StructuredWasmState.functionEntry fn start args.reverse)
        ⟨after, .halted (physical :: tail), []⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
