import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Resolve the compiled closure and result local slots, the result binding ABI
kind, the physical wasm32 closure address, and the witness location mapping for
a saturated closure call site from `ConcreteSupportedFunction` and state
refinement alone. -/
theorem saturated_address
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : LCNF.LetDecl .impure}
    {env : Env}
    {runtime : RuntimeState}
    {initial : Wasm.Store Host}
    {locals : Wasm.Locals}
    {witness : RefinementWitness}
    (spec : ConcreteSupportedFunction program context sourceCode sm sf target hosts)
    (site : SaturatedClosureCallSite context decl env)
    (r : SaturatedClosureCallResolution context runtime site)
    (related : StateRelated sf runtime env initial locals witness) :
    ∃ (ci : Nat) (address : Word32) (ri : Nat),
      findFVar? (functionBindings sf) site.closureId = some ci ∧
        findFVar? (functionBindings sf) decl.fvarId = some ri ∧
        (functionBindings sf)[ri]?.map Prod.snd = some site.resultKind ∧
        locals.get ci = some (.i32 (UInt32.ofNat address.value)) ∧
        witness.locations.lookup? r.location = some address := by
  obtain ⟨ci, closureFound, closureKindAt⟩ := spec.localsAligned site.closureCompiled
  obtain ⟨ri, resultFound, resultKindAt⟩ := spec.localsAligned site.resultCompiled
  have closureLookup : lookup env site.closureId = some (.object (.heap r.location)) :=
    site.sourceLookup.trans (congrArg some r.sourceClosureEq)
  obtain ⟨physical, closureLocal, valueRel⟩ :=
    related.resolve closureLookup closureFound closureKindAt
  obtain ⟨address, rfl, mapped⟩ := valueRel.heapAddress
  exact ⟨ci, address, ri, closureFound, resultFound, resultKindAt, closureLocal, mapped⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
