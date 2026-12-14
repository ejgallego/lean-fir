import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Every `AbiKind` refines itself directly under `AbiKind.refines`. -/
theorem abiKind_refines_refl (kind : AbiKind) : kind.refines kind = true := by
  cases kind <;> rfl

/-- Pointwise ABI refinement is reflexive on any array of `AbiKind`s. -/
theorem kindsRefine_refl (kinds : Array AbiKind) : kindsRefine kinds kinds = true := by
  simp only [kindsRefine, beq_self_eq_true, Bool.true_and, Array.all_eq_true]
  intro i hi
  have hi' : i < kinds.size := by
    simpa [Array.size_zip] using hi
  simp only [Array.getElem_zip]
  exact abiKind_refines_refl kinds[i]

/-- Any strict prefix of a declaration's parameter ABI kinds is closure-ABI
compatible with that declaration. -/
theorem closurePrefix_abiCompatible
    {program : Fir.LeanIR.ImpureProgram} {target : LCNF.Decl .impure}
    {parameterKinds : Array AbiKind} {fixed : Nat}
    (targetFound : program.findDecl? target.name = some target)
    (parameters : declarationParameterKinds? program target = some parameterKinds)
    (fixedLt : fixed < parameterKinds.size) :
    ClosureAllocationAbiCompatible program target.name parameterKinds.size
      (parameterKinds.extract 0 fixed) := by
  refine ⟨target, parameterKinds, targetFound, parameters, rfl, ?_⟩
  have sizeEq : (parameterKinds.extract 0 fixed).size = fixed := by
    rw [Array.size_extract]
    omega
  rw [sizeEq]
  exact kindsRefine_refl (parameterKinds.extract 0 fixed)

/-- Binding a closure whose capture descriptor is a strict prefix of a
declaration's parameter ABI kinds preserves program-indexed closure ABI
alignment for arbitrary heap location and physical address. -/
theorem closurePrefix_bind_aligned
    {program : Fir.LeanIR.ImpureProgram} {witness : RefinementWitness}
    {target : LCNF.Decl .impure} {parameterKinds : Array AbiKind}
    {location : Location} {address : Word32} {fixed : Nat}
    (aligned : ClosureAllocationsAbiAligned program witness)
    (targetFound : program.findDecl? target.name = some target)
    (parameters : declarationParameterKinds? program target = some parameterKinds)
    (fixedLt : fixed < parameterKinds.size) :
    ClosureAllocationsAbiAligned program
      (witness.bindClosure location address target.name parameterKinds.size
        (parameterKinds.extract 0 fixed)) :=
  aligned.bindClosure (closurePrefix_abiCompatible targetFound parameters fixedLt)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
