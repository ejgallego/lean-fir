import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.ClosureSelection
import FirBlueprint.Targets.ClosureFlowStep
import FirBlueprint.Targets.ClosurePapShape
import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Invert a compiled call immediately after a PAP. Connect the selected
declaration to the actual bound cell and the arity check to the new captures.
This does not decide argument compatibility or the result ABI. -/
theorem papCall_shape
    {context : Fir.Wasm.Context} {shapes : ClosureShapes} {env : Env}
    {pap decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {target : LCNF.Decl .impure} {names : Option (Array Name)}
    {fixed args : Array (LCNF.Arg .impure)} {captures values : Array Value}
    {parameterKinds : Array AbiKind} {resultKind : AbiKind} {runtime : RuntimeState}
    {code : List Fir.Wasm.Instruction}
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (candidates : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (allowed : names.elim True (fun ns => ns.contains target.name = true))
    (evaluated : evalArgs env fixed = .ok captures)
    (under : fixed.size < target.params.size)
    (safe : closureFlowSafeCode context.program shapes (.let pap (.let decl k)) = true)
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (compiled : compileLetValue context decl = .ok code)
    (arguments : evalArgs (bind env pap.fvarId (.object (.heap runtime.nextLocation))) args =
      .ok values)
    (kindEq : checkedAbiKind decl.type = .ok resultKind)
    (resultCompiled : getLocal context decl.fvarId = .ok (.localGet decl.fvarId, resultKind)) :
    let middle := insertClosureShape shapes pap.fvarId
      (closureResultShape? context.program shapes pap.value)
    let final := insertClosureShape middle decl.fvarId
      (closureResultShape? context.program middle decl.value)
    let sourceEnv := bind env pap.fvarId (.object (.heap runtime.nextLocation))
    ∃ site : SaturatedClosureCallSite context decl sourceEnv,
      site.sourceClosure = .object (.heap runtime.nextLocation) ∧
      site.semanticArgs = values ∧ site.resultKind = resultKind ∧
      target ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
      findCell? (semanticClosureResult runtime target.name parameterKinds.size captures).heap
        runtime.nextLocation = some (semanticClosureCell target.name parameterKinds.size captures) ∧
      closureFlowSafeCode context.program final k = true ∧
      ((captures.size + site.argumentKinds.size < parameterKinds.size ∧
        findClosureShape? final decl.fvarId =
          some ⟨target.name, parameterKinds.size, (captures ++ site.semanticArgs).size⟩) ∨
       (captures.size + site.argumentKinds.size = parameterKinds.size ∧
        findClosureShape? final decl.fvarId = none)) := by
  obtain ⟨selected, members⟩ := closureSelection_of_lookup candidates targetFound allowed
  obtain ⟨site, closureId, _, source, semantic, result, _⟩ :=
    closureSite_of_compile call nonempty compiled (lookup_bind_self _ _ _) arguments
      kindEq resultCompiled (fun {_} h => members _ h)
  obtain ⟨_, _, tracked, cell, _, _⟩ :=
    closurePap_shape (shapes := shapes) (runtime := runtime) producer targetFound evaluated under
  rw [closureFlowSafeCode_let, Bool.and_eq_true] at safe
  obtain ⟨shape, lookupShape, bound, tail, strict, full⟩ := closureFlow_step site safe.2
  rw [closureId, tracked] at lookupShape
  cases Option.some.inj lookupShape
  simp only [declarationParameterKinds?_size_of_some parameters]
  refine ⟨site, source, semantic, result, selected, cell, tail, ?_⟩
  rcases Nat.lt_or_eq_of_le bound with less | equal
  · exact .inl ⟨less, by
      rw [Array.size_append, site.semanticArgs_size, ← site.argumentKinds_size]
      exact strict less⟩
  · exact .inr ⟨equal, full equal⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
