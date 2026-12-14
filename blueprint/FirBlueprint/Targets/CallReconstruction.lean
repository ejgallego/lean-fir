import FirBlueprint.Targets.CallRefinement
import FirBlueprint.Targets.CallSaturation
import FirBlueprint.Targets.CallStageInversion
import FirBlueprint.Targets.CallTakeInversion
import FirBlueprint.Targets.CallSupportedParams
import FirBlueprint.Targets.CallCompiledWitness
import FirBlueprint.Targets.CallEnterExact
import FirBlueprint.Targets.CallValidationPrefix

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {rt : RuntimeState}

/-- The compiler site, the exact source transfer, and the remaining ABI
criterion all refer to the same target and split of its parameters. -/
def ReconstructedCall (context : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure)
    (code : List Fir.Wasm.Instruction) (s t : MachineState) (body : LCNF.Code .impure) : Prop :=
  ∃ site : SaturatedClosureCallSite context decl s.env, ∃ loc fn arity fixed target ks,
    compileClosureDispatch context decl.fvarId site.closureId site.resultKind
      site.argumentCode site.argumentKinds = code ∧
    site.sourceClosure = .object (.heap loc) ∧
    takeClosureApplication s.runtime loc = .ok (t.runtime, fn, arity, fixed) ∧
    context.program.findDecl? fn = some target ∧
    target ∈ (context.closureCandidates?.getD context.program.decls).toList ∧
    target.value = .code body ∧
    declarationParameterKinds? context.program target = some ks ∧
    arity = ks.size ∧ fixed.size < arity ∧
    fixed.size + site.argumentKinds.size = ks.size ∧
    bindParams target.params (fixed ++ site.semanticArgs) = .ok t.env ∧
    (Nonempty (SaturatedClosureCallResolution context s.runtime site) ↔
      CallRefinement site target ks fixed.size)

variable {names : Option (Array Name)} {id : FVarId} {args : Array (LCNF.Arg .impure)}
  {code : List Fir.Wasm.Instruction} {s mid t : MachineState} {k body : LCNF.Code .impure}
  {v : Value} {vs : Array Value}

/-- At the call, two core inspections suffice. A direct transition to
code without a new frame identifies exact saturation. No target, arity,
captured values or declaration membership is assumed at the site. -/
theorem reconstruct_call
    (accepted : WasmSupported context.program)
    (selection : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (origin : StateOrigin context.program (originNames context.program names) s)
    (start : s.control = .code (.let decl k))
    (value : decl.value = .fvar id args)
    (compiled : compileLetValue context decl = .ok code)
    (resultLocal : ∀ kind, checkedAbiKind decl.type = .ok kind →
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind))
    (stage : coreStep s = .next mid)
    (pending : mid.control = .invokeValue v vs)
    (step : coreStep mid = .next t)
    (entered : t.control = .code body)
    (same : t.frames = mid.frames) :
    ReconstructedCall context decl code s t body := by
  obtain ⟨lookup, eval, nonempty, supplied, midEq⟩ :=
    closure_stage_invert start value stage pending
  obtain ⟨site, source, values, _, _, dispatch⟩ :=
    closure_compiled_witness value nonempty compiled lookup eval resultLocal selection
  obtain ⟨loc, consumed, fn, arity, fixed, closure, take, call⟩ :=
    closure_invoke_invert pending step
  obtain ⟨target, actual, internal, size, bound⟩ :=
    invokeDecl_saturated_invert call entered same
  have found : context.program.findDecl? fn = some target := by
    rw [← origin.program]
    simpa only [midEq] using actual
  have nonemptyArgs : (fixed ++ vs).isEmpty = false := by
    have n : vs.size ≠ 0 := by simpa [Array.isEmpty] using supplied
    have m : (fixed ++ vs).size ≠ 0 := by rw [Array.size_append]; omega
    simpa [Array.isEmpty] using m
  have forward := invokeDecl_exact_of_bindParams actual internal bound nonemptyArgs
  have runtimeEq := congrArg MachineState.runtime (CoreResult.next.inj (call.symm.trans forward))
  have takeEq : takeClosureApplication s.runtime loc = .ok (t.runtime, fn, arity, fixed) := by
    rw [runtimeEq]
    simpa only [midEq] using take
  obtain ⟨cell, cellFound, live, obj, _⟩ := takeClosure_invert takeEq
  have candidates : context.closureCandidates? = none ∨
      context.closureCandidates? = some (context.program.decls.filter fun d =>
        (originNames context.program names).contains d.name) := by
    cases names with
    | none => exact .inl selection
    | some ns => exact .inr selection
  obtain ⟨other, targetFound, arityEq, strict, selected⟩ :=
    closureOrigin_candidate_of_optional origin.heap cellFound live obj candidates
  have otherEq := Option.some.inj (targetFound.symm.trans found)
  subst other
  obtain ⟨ks, params, count⟩ := supported_parameterKinds accepted found
  have exactSize : fixed.size + site.argumentKinds.size = ks.size := by
    rw [site.argumentKinds_size, ← site.semanticArgs_size, values, ← Array.size_append, size, count]
  rw [← values] at bound
  refine ⟨site, loc, fn, arity, fixed, target, ks, dispatch, source.trans closure,
    takeEq, found, selected, internal, params, arityEq.trans count.symm, strict,
    exactSize, bound, ?_⟩
  exact resolution_iff_refinement site (source.trans closure) cellFound live obj found
    params (arityEq.trans count.symm) exactSize internal bound selected

open private validationExternals from Fir.Validation.LCNF

/-- On an actual validation run, static site coverage and sufficient
entry arguments supply the invariant used to reconstruct the call. -/
theorem reconstruct_validation_call
    {n : Nat} {entry : Name} {inputs : Array Value}
    (accepted : WasmSupported context.program)
    (selection : context.closureCandidates? = names.map fun ns =>
      context.program.decls.filter fun d => ns.contains d.name)
    (covered : PapCoverage context.program names)
    (enough : ∀ d, context.program.findDecl? entry = some d → d.params.size ≤ inputs.size)
    (path : ExecSteps validationExternals n (initialState context.program entry inputs) s)
    (start : s.control = .code (.let decl k))
    (value : decl.value = .fvar id args)
    (compiled : compileLetValue context decl = .ok code)
    (resultLocal : ∀ kind, checkedAbiKind decl.type = .ok kind →
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind))
    (stage : coreStep s = .next mid)
    (pending : mid.control = .invokeValue v vs)
    (step : coreStep mid = .next t)
    (entered : t.control = .code body)
    (same : t.frames = mid.frames) :
    ReconstructedCall context decl code s t body :=
  reconstruct_call accepted selection (validation_prefix_origin accepted covered enough path)
    start value compiled resultLocal stage pending step entered same

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
