import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! Generic validated restart at an arbitrary residual code node with empty
caller stacks.  Unlike `ConcreteSupportedExport.validatedCodeRoot`, the current
`code` node may be a strict residual of `functionCode`, and the current runtime,
store, and witness serve directly as the fresh entry anchor with no relation to
any prior root. -/

open Fir.LeanIR.Impure
open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Restart the closed validated active-code relation at an arbitrary residual
code node whose source and target caller stacks are empty. -/
theorem validatedCodeRestart
    {p : Fir.LeanIR.ImpureProgram}
    {ctx : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function}
    {target : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts}
    {impl : ExternalImpl}
    {facts : ReuseCapacityFacts}
    {bytes : Nat}
    {rt : RuntimeState}
    {env : Env}
    {code : Lean.Compiler.LCNF.Code .impure}
    {store : Wasm.Store Host}
    {locals : Wasm.Locals}
    {tape : Wasm.Program}
    {w : RefinementWitness}
    {source : MachineState}
    {state : StructuredWasmState Host}
    (spec : ConcreteSupportedFunction p ctx functionCode sm fn target hosts)
    (caches : ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames p)
    (focus : ConcreteStructuredCodeFocus ctx sm fn [] rt env code store locals
      tape w source state)
    (sourceFrames : source.frames = [])
    (stateFrames : state.frames = [])
    (validation : ConcreteStructuredAlignedValidationState p ctx
      spec.sourceResultKind code)
    (frame : ConcreteReuseCapacityCacheAbiFrame ctx sm fn impl facts bytes rt
      env store locals w) :
    ConcreteStructuredValidatedCodeOutcome p ctx functionCode sm fn target hosts
      spec impl [] rt store w spec.sourceResultKind none facts bytes rt env code
      store locals tape w source state := by
  cases source
  cases state
  simp only at sourceFrames stateFrames
  subst sourceFrames
  subst stateFrames
  have scope := ConcreteStructuredResourceScope.root frame
  have resources :
      ConcreteStructuredResourceStack p ctx sm fn impl rt rt store store w w
        facts bytes env locals spec.sourceResultKind none [] [] :=
    ConcreteStructuredResourceStack.root scope
  have frames :
      ConcreteStructuredValidatedFrameStack p sm target hosts
        spec.sourceResultKind none [] [] :=
    ConcreteStructuredValidatedFrameStack.nil
  have agrees : frames.supported.Agrees resources.suspended :=
    ConcreteStructuredSupportedFrameStack.Agrees.nil
  have validationAgrees :
      ConcreteStructuredValidationAgrees agrees frames.validation :=
    ⟨[], .nil⟩
  exact ⟨caches, ⟨⟨focus, resources⟩, validation⟩, frames, agrees,
    validationAgrees⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
