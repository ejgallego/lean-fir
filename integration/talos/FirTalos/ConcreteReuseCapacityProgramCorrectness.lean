module

public import FirTalos.ConcreteReuseCapacityCorrectness
public import FirTalos.ConcreteProgramCorrectness

@[expose] public section

namespace FirTalos.Concrete

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open FirTalos.Correctness

/--
Capacity-preserving result-step boundary.

`ordinaryStep` owns source control, the concrete execution, and the existing
W6 state refinement. The two indexed state relations state the additional
T4S obligation exactly: every fact in `facts` is valid before the step and
every fact selected by the validator in `nextFacts` is valid after binding the
result. Instantiating `ordinaryStep` with `CallLetStepSimulates` is the complete
interprocedural condition; no stronger property of the callee is hidden in
the recursive code certificate.
-/
structure ReuseCapacityResultStep
    (facts nextFacts : ReuseCapacityFacts)
    (sourceFunction : Fir.Wasm.Function)
    (sourceRuntime nextRuntime : RuntimeState)
    (sourceEnv : Env) (result : FVarId) (sourceValue : Value)
    (targetStore nextStore : Wasm.Store Host)
    (targetLocals nextLocals : Wasm.Locals)
    (beforeWitness afterWitness : RefinementWitness)
    (ordinaryStep : Prop) : Prop where
  ordinary : ordinaryStep
  initialRelated :
    ReuseCapacityStateRelated facts sourceFunction sourceRuntime sourceEnv
      targetStore targetLocals beforeWitness
  nextRelated :
    ReuseCapacityStateRelated nextFacts sourceFunction nextRuntime
      (bind sourceEnv result sourceValue) nextStore nextLocals afterWitness
  witnessTransport : WitnessTransport beforeWitness afterWitness
  capacityTransport :
    HeaderCapacityTransport targetStore.host.runtime.heap
      nextStore.host.runtime.heap beforeWitness

/-- Exact interprocedural W6/T4S boundary. In addition to the existing call
simulation, a successful callee must establish the validator-selected fact map
at the caller's bound result state. -/
abbrev ReuseCapacityCallLetStepSimulates
    (facts nextFacts : ReuseCapacityFacts)
    (context : Fir.Wasm.Context)
    (sourceFunction : Fir.Wasm.Function) (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host) (sourceExternals : ExternalImpl)
    (decl : LCNF.LetDecl .impure) (continuation : LCNF.Code .impure)
    (targetValue : Wasm.Program)
    (sourceRuntime nextRuntime : RuntimeState) (sourceEnv : Env)
    (sourceValue : Value)
    (targetStore nextStore : Wasm.Store Host)
    (targetLocals nextLocals : Wasm.Locals) (resultIndex : Nat)
    (beforeWitness afterWitness : RefinementWitness) : Prop :=
  ReuseCapacityResultStep facts nextFacts sourceFunction sourceRuntime
    nextRuntime sourceEnv decl.fvarId sourceValue targetStore nextStore
    targetLocals nextLocals beforeWitness afterWitness
    (CallLetStepSimulates context sourceFunction module hostEnv sourceExternals
      decl continuation targetValue sourceRuntime nextRuntime sourceEnv
      sourceValue targetStore nextStore targetLocals nextLocals resultIndex
      beforeWitness afterWitness)

/-- Any result step that transports witnesses and retained headers can erase
the destination's stale fact. This is the common constructor for direct lets,
calls, externals, and lazy-cache results that do not themselves create tracked
reuse evidence. -/
theorem ReuseCapacityResultStep.ofErase
    {facts : ReuseCapacityFacts}
    {sourceFunction : Fir.Wasm.Function}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env} {result : FVarId} {sourceValue : Value}
    {targetStore nextStore : Wasm.Store Host}
    {targetLocals nextLocals : Wasm.Locals}
    {beforeWitness afterWitness : RefinementWitness}
    {ordinaryStep : Prop} {resultIndex : Nat} {physical : Wasm.Value}
    (ordinary : ordinaryStep)
    (initialRelated :
      ReuseCapacityStateRelated facts sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals beforeWitness)
    (finalRelated :
      StateRelated sourceFunction nextRuntime
        (bind sourceEnv result sourceValue) nextStore nextLocals afterWitness)
    (resultFound :
      findFVar? (functionBindings sourceFunction) result = some resultIndex)
    (localUpdate :
      LocalUpdate targetLocals nextLocals resultIndex physical)
    (witnessTransport : WitnessTransport beforeWitness afterWitness)
    (capacityTransport :
      HeaderCapacityTransport targetStore.host.runtime.heap
        nextStore.host.runtime.heap beforeWitness) :
    ReuseCapacityResultStep facts (eraseReuseCapacityFact facts result)
      sourceFunction sourceRuntime nextRuntime sourceEnv result sourceValue
      targetStore nextStore targetLocals nextLocals beforeWitness afterWitness
      ordinaryStep :=
  ⟨ordinary, initialRelated,
    initialRelated.eraseResult finalRelated resultFound localUpdate
      witnessTransport capacityTransport,
    witnessTransport, capacityTransport⟩

/-- Construct the interprocedural call boundary for the validator's ordinary
result transfer. These three transport premises are exactly what the existing
`CallLetStepSimulates` contract does not expose: the checked destination write,
witness growth, and preservation of retained allocation headers. -/
theorem ReuseCapacityCallLetStepSimulates.ofErase
    {facts : ReuseCapacityFacts}
    {context : Fir.Wasm.Context}
    {sourceFunction : Fir.Wasm.Function} {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host} {sourceExternals : ExternalImpl}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {targetValue : Wasm.Program}
    {sourceRuntime nextRuntime : RuntimeState} {sourceEnv : Env}
    {sourceValue : Value}
    {targetStore nextStore : Wasm.Store Host}
    {targetLocals nextLocals : Wasm.Locals} {resultIndex : Nat}
    {beforeWitness afterWitness : RefinementWitness}
    {physical : Wasm.Value}
    (initialRelated :
      ReuseCapacityStateRelated facts sourceFunction sourceRuntime sourceEnv
        targetStore targetLocals beforeWitness)
    (step :
      CallLetStepSimulates context sourceFunction module hostEnv
        sourceExternals decl continuation targetValue sourceRuntime nextRuntime
        sourceEnv sourceValue targetStore nextStore targetLocals nextLocals
        resultIndex beforeWitness afterWitness)
    (resultFound :
      findFVar? (functionBindings sourceFunction) decl.fvarId =
        some resultIndex)
    (localUpdate :
      LocalUpdate targetLocals nextLocals resultIndex physical)
    (witnessTransport : WitnessTransport beforeWitness afterWitness)
    (capacityTransport :
      HeaderCapacityTransport targetStore.host.runtime.heap
        nextStore.host.runtime.heap beforeWitness) :
    ReuseCapacityCallLetStepSimulates facts
      (eraseReuseCapacityFact facts decl.fvarId) context sourceFunction module
      hostEnv sourceExternals decl continuation targetValue sourceRuntime
      nextRuntime sourceEnv sourceValue targetStore nextStore targetLocals
      nextLocals resultIndex beforeWitness afterWitness :=
  ReuseCapacityResultStep.ofErase step initialRelated step.2.2.1 resultFound
    localUpdate witnessTransport capacityTransport

end FirTalos.Concrete
