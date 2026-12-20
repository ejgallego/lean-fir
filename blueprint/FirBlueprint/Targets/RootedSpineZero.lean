import FirBlueprint.Targets.RootedBudget
import FirBlueprint.Targets.AddressSpaceZero

/-! Uniform address-space safety forces every charge along an arbitrary
rooted spine to vanish, independently of the available reserve. -/

open FirBlueprint.Contracts

namespace FirBlueprint.Targets.Rooted

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness FirTalos.Concrete
open Lean Lean.Compiler

variable {program : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {s t : MachineState} {w : RefinementWitness} {physical : StructuredWasmState Host}
  {ctx : Fir.Wasm.Context} {body code : LCNF.Code .impure} {fn : Fir.Wasm.Function}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {bytes reserve : Nat}

theorem Spine.zero_of_uniform (path : Spine ctx sym impl spec.sourceResultKind s code t bytes)
    (aligned : Focus spec impl s code reserve physical)
    (law : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl) :
    bytes = 0 := by
  induction path generalizing reserve physical with
  | ret => rfl
  | @direct _ _ _ decl _ _ supported step _ ih =>
    have free : directLetAllocationCost decl = 0 := by
      obtain ⟨_, _, _, facts, _, _, _, _, related, _⟩ := aligned
      exact AddressSpace.cost_eq_zero law related.core.core step (.directLet (supported facts))
    obtain ⟨_, _, _, next⟩ := aligned.stepDirect supported (by rw [free]; exact Nat.zero_le _) step
    rw [free, ih next]
  | @external _ _ _ _ _ _ _ _ _ price _ supported prepare invoke restore _ ih =>
    have free : price = 0 := by
      obtain ⟨_, _, _, _, _, _, _, _, related, _⟩ := aligned
      exact AddressSpace.cost_eq_zero law related.core.core prepare (.pureExternal supported)
    obtain ⟨_, _, _, next⟩ :=
      aligned.stepExternal supported (by rw [free]; exact Nat.zero_le _) prepare invoke restore
    rw [free, ih next]

theorem spineExport_zero_of_uniform {name : String} {st : Wasm.Store Host}
    {parameters : List Wasm.Value}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (caches : ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program)
    {facts rt env}
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (path : Spine ctx sym impl spec.sourceResultKind (sourceCodeState ctx rt env body) body t bytes)
    (law : ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl) :
    bytes = 0 :=
  path.zero_of_uniform
    (focus (spec.validatedCodeRoot caches entry.2)
      (spec.validatedCodeRoot_rootResult caches entry.2)) law

end FirBlueprint.Targets.Rooted
