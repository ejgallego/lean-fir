import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem findClosureShape?_filter_self (shapes : ClosureShapes) (fvarId : FVarId) :
    findClosureShape? (shapes.filter fun entry => entry.fst.name != fvarId.name) fvarId = none := by
  induction shapes with
  | nil => rfl
  | cons entry _ ih =>
    rcases entry with ⟨candidate, _⟩
    by_cases same : candidate.name = fvarId.name
    · simp only [List.filter_cons, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
    · have bne : (candidate.name != fvarId.name) = true := bne_iff_ne.mpr same
      have beq : (candidate.name == fvarId.name) = false := beq_eq_false_iff_ne.mpr same
      simp only [List.filter_cons, bne, ↓reduceIte, findClosureShape?, beq, Bool.false_eq_true, ih]

private theorem findClosureShape?_insertClosureShape_self
    (shapes : ClosureShapes) (fvarId : FVarId) (shape? : Option ClosureShape) :
    findClosureShape? (insertClosureShape shapes fvarId shape?) fvarId = shape? := by
  cases shape? with
  | none => exact findClosureShape?_filter_self shapes fvarId
  | some _ => simp only [insertClosureShape, findClosureShape?, beq_self_eq_true, ↓reduceIte]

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
  rw [closureFlowSafeCode_let, Bool.and_eq_true] at safe
  obtain ⟨appSafe, contSafe⟩ := safe
  rw [site.valueEq, closureApplicationSafe, site.nonempty] at appSafe
  simp only [Bool.false_eq_true, ↓reduceIte] at appSafe
  cases hFound : findClosureShape? shapes site.closureId with
  | none =>
    simp only [hFound, Option.any_none, Bool.false_eq_true] at appSafe
  | some shape =>
    simp only [hFound, Option.any_some, decide_eq_true_eq] at appSafe
    have bound : shape.fixed + site.argumentKinds.size ≤ shape.arity := by
      rw [site.argumentKinds_size]
      exact appSafe
    refine ⟨shape, rfl, bound, contSafe, ?_, ?_⟩
    · intro under
      rw [findClosureShape?_insertClosureShape_self]
      have underArgs : shape.fixed + site.args.size < shape.arity := by
        rw [← site.argumentKinds_size]
        exact under
      simp only [closureResultShape?, site.valueEq, hFound, site.nonempty, underArgs,
        site.argumentKinds_size, Bind.bind, Option.bind, Bool.false_eq_true, ↓reduceIte]
    · intro sat
      rw [findClosureShape?_insertClosureShape_self]
      have notUnderArgs : ¬(shape.fixed + site.args.size < shape.arity) := by
        rw [← site.argumentKinds_size, sat]
        exact Nat.lt_irrefl _
      simp only [closureResultShape?, site.valueEq, hFound, site.nonempty, notUnderArgs,
        Bind.bind, Option.bind, Bool.false_eq_true, ↓reduceIte]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
