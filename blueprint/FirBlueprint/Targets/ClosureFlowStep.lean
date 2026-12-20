import FirBlueprint.Targets.ClosureRemainingArity
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A nonempty call checks the remaining arity and updates the destination.
A strict call keeps the exact descriptor with a longer prefix. A saturated
call removes the destination shape, including a shadowed binding. -/
theorem closureFlow_step_fvar
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.LetDecl .impure}
    {shapes : ClosureShapes} {k : LCNF.Code .impure}
    {closureId : FVarId} {args : Array (LCNF.Arg .impure)}
    (valueEq : decl.value = .fvar closureId args)
    (nonempty : args.isEmpty = false)
    (safe : closureFlowSafeCode program shapes (.let decl k) = true) :
    ∃ shape,
      findClosureShape? shapes closureId = some shape ∧
      shape.fixed + args.size ≤ shape.arity ∧
      closureFlowSafeCode program
        (insertClosureShape shapes decl.fvarId
          (closureResultShape? program shapes decl.value)) k = true ∧
      (args.size < remainingArity shape →
        findClosureShape?
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? program shapes decl.value))
          decl.fvarId =
          some { shape with fixed := shape.fixed + args.size }) ∧
      (args.size = remainingArity shape →
        findClosureShape?
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? program shapes decl.value))
          decl.fvarId = none) := by
  rw [closureFlowSafeCode_let, Bool.and_eq_true] at safe
  obtain ⟨appSafe, contSafe⟩ := safe
  rw [valueEq] at appSafe
  obtain ⟨rem, remFound, leRem⟩ :=
    (closureApplicationSafe_fvar_iff_remainingArity shapes closureId args).mp appSafe
  unfold findRemainingArity? at remFound
  cases hFound : findClosureShape? shapes closureId with
  | none => simp [hFound] at remFound
  | some shape =>
    rw [hFound, Option.map_some, Option.some.injEq] at remFound
    subst remFound
    have pos : 0 < args.size := by
      cases hSize : args.size with
      | zero => simp [Array.isEmpty, hSize] at nonempty
      | succ _ => exact Nat.succ_pos _
    have bound : shape.fixed + args.size ≤ shape.arity :=
      (fixed_add_le_arity_iff_le_remaining_of_pos pos).mpr leRem
    refine ⟨shape, rfl, bound, contSafe, ?_, ?_⟩
    · intro under
      rw [findClosureShape?_insertClosureShape_self, valueEq,
        closureResultShape?_fvar_nonempty program hFound nonempty]
      simp [under]
    · intro sat
      rw [findClosureShape?_insertClosureShape_self, valueEq,
        closureResultShape?_fvar_nonempty program hFound nonempty]
      simp [sat]

/-- Decompose one closure-flow-safe nonempty closure application. Recovers the
tracked callee shape, proves the combined capture count fits the arity, carries
closure-flow safety into the continuation, and fixes the destination shape in
both the strict underapplication and exact saturation cases. -/
theorem closureFlow_step
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {shapes : ClosureShapes} {k : LCNF.Code .impure}
    (site : SaturatedClosureCallSite context decl env)
    (safe : closureFlowSafeCode context.program shapes (.let decl k) = true) :
    ∃ shape,
      findClosureShape? shapes site.closureId = some shape ∧
      shape.fixed + site.argumentKinds.size ≤ shape.arity ∧
      closureFlowSafeCode context.program
        (insertClosureShape shapes decl.fvarId
          (closureResultShape? context.program shapes decl.value)) k = true ∧
      (shape.fixed + site.argumentKinds.size < shape.arity →
        findClosureShape?
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? context.program shapes decl.value))
          decl.fvarId =
          some { shape with fixed := shape.fixed + site.argumentKinds.size }) ∧
      (shape.fixed + site.argumentKinds.size = shape.arity →
        findClosureShape?
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? context.program shapes decl.value))
          decl.fvarId = none) := by
  obtain ⟨shape, found, bound, contSafe, under, sat⟩ :=
    closureFlow_step_fvar site.valueEq site.nonempty safe
  refine ⟨shape, found, by rw [site.argumentKinds_size]; exact bound, contSafe, ?_, ?_⟩
  · intro lt
    rw [site.argumentKinds_size] at lt ⊢
    exact under ((fixed_add_lt_arity_iff_lt_remaining shape site.args.size).mp lt)
  · intro eq
    rw [site.argumentKinds_size] at eq
    apply sat
    unfold remainingArity
    omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
