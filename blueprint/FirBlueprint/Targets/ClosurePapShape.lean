import FirTalos.ConcreteFinalLcnfTyping
import Fir.Wasm.WellFormed
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- An undersaturated `.pap` let-binding records the exact static
`ClosureShape` at `decl.fvarId` and allocates a live semantic closure at
`runtime.nextLocation` with matching target name, arity, and capture count.
Because `semanticClosureResult` prepends the fresh cell at `runtime.nextLocation`,
no separate heap-freshness hypothesis is required. -/
theorem closurePap_shape
    {program : Fir.LeanIR.ImpureProgram} {shapes : ClosureShapes}
    {decl : LCNF.LetDecl .impure} {fn : Name} {args : Array (LCNF.Arg .impure)}
    {target : LCNF.Decl .impure} {env : Env} {captures : Array Value}
    {runtime : RuntimeState}
    (valueEq : decl.value = .pap fn args)
    (targetFound : program.findDecl? fn = some target)
    (evaluated : evalArgs env args = .ok captures)
    (under : args.size < target.params.size) :
    captures.size = args.size ∧
    captures.size < target.params.size ∧
    findClosureShape?
        (insertClosureShape shapes decl.fvarId (closureResultShape? program shapes decl.value))
        decl.fvarId =
      some { function := fn, arity := target.params.size, fixed := captures.size } ∧
    findCell? (semanticClosureResult runtime fn target.params.size captures).heap
        runtime.nextLocation =
      some (semanticClosureCell fn target.params.size captures) ∧
    (semanticClosureCell fn target.params.size captures).live = true ∧
    (semanticClosureCell fn target.params.size captures).object =
      .closure fn target.params.size captures := by
  have sizeEq : captures.size = args.size := FirTalos.Concrete.evalArgs_size_of_ok evaluated
  refine ⟨sizeEq, sizeEq ▸ under, ?_, ?_, rfl, rfl⟩
  · simp [valueEq, closureResultShape?, targetFound, under, insertClosureShape,
      findClosureShape?, sizeEq]
  · simp [semanticClosureResult, findCell?]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
