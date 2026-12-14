import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Parameters for one in-place concrete constructor descriptor rebind in a
refinement witness. -/
structure ConstructorRebind where
  address : Word32
  info : LCNF.CtorInfo
  fieldKinds : Array AbiKind

private theorem rebindConstructors_aligned
    {program : Fir.LeanIR.ImpureProgram}
    (rebinds : List ConstructorRebind)
    {witness : RefinementWitness}
    (aligned : ClosureAllocationsAbiAligned program witness) :
    let final :=
      rebinds.foldl
        (fun current step =>
          current.rebindConstructor step.address step.info step.fieldKinds)
        witness
    ClosureAllocationsAbiAligned program final ∧
      final.closureDispatch = witness.closureDispatch ∧
      final.closureDescriptors = witness.closureDescriptors := by
  induction rebinds generalizing witness with
  | nil =>
      exact ⟨aligned, rfl, rfl⟩
  | cons step rest ih =>
      simpa [List.foldl, RefinementWitness.rebindConstructor] using
        ih (aligned.pushNonClosure (fun _ _ _ => by simp))

/-- Binding a fresh concrete constructor and applying an arbitrary sequence of
in-place constructor descriptor rebinds preserves `ClosureAllocationsAbiAligned`
and leaves both immutable closure tables (`closureDispatch` and
`closureDescriptors`) unchanged. -/
theorem closureReuse_aligned
    {program : Fir.LeanIR.ImpureProgram}
    {witness : RefinementWitness}
    (location : Location) (address : Word32)
    (info : LCNF.CtorInfo) (fieldKinds : Array AbiKind)
    (rebinds : List ConstructorRebind)
    (aligned : ClosureAllocationsAbiAligned program witness) :
    let final :=
      rebinds.foldl
        (fun current step =>
          current.rebindConstructor step.address step.info step.fieldKinds)
        (witness.bindConstructor location address info fieldKinds)
    ClosureAllocationsAbiAligned program final ∧
      final.closureDispatch = witness.closureDispatch ∧
      final.closureDescriptors = witness.closureDescriptors := by
  have bound :
      ClosureAllocationsAbiAligned program
        (witness.bindConstructor location address info fieldKinds) :=
    aligned.ofPersistent
      (ClosureAllocationsPersistent.bindConstructor witness location address
        info fieldKinds)
  exact rebindConstructors_aligned rebinds bound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
