import FirBlueprint.Targets.ClosureCompiledSite

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {rt : RuntimeState}

/-- The two directional requirements left after source execution has
determined the callee and the split between captures and arguments. -/
def CallRefinement (site : SaturatedClosureCallSite context decl env)
    (target : LCNF.Decl .impure) (kinds : Array AbiKind) (fixed : Nat) : Prop :=
  kindsRefine site.argumentKinds (kinds.extract fixed kinds.size) = true ∧
  ∃ result, effectiveDeclarationResultKind? target = some result ∧
    result.refines site.resultKind = true

/-- On an internal entry with a known split, directional refinement is
both necessary and sufficient for an actual W6 resolution. Necessity uses
the runtime lookup, so a different callee cannot repair an ABI mismatch. -/
theorem resolution_iff_refinement
    (site : SaturatedClosureCallSite context decl env)
    {loc : Location} {cell : HeapCell} {fn : Name} {arity : Nat} {fixed : Array Value}
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {body : LCNF.Code .impure}
    {callee : Env}
    (closure : site.sourceClosure = .object (.heap loc))
    (found : findCell? rt.heap loc = some cell)
    (live : cell.live = true)
    (obj : cell.object = .closure fn arity fixed)
    (lookup : context.program.findDecl? fn = some target)
    (params : declarationParameterKinds? context.program target = some ks)
    (arityEq : arity = ks.size)
    (exactSize : fixed.size + site.argumentKinds.size = ks.size)
    (internal : target.value = .code body)
    (bound : bindParams target.params (fixed ++ site.semanticArgs) = .ok callee)
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList) :
    Nonempty (SaturatedClosureCallResolution context rt site) ↔
      CallRefinement site target ks fixed.size := by
  constructor
  · rintro ⟨r⟩
    have locEq : r.location = loc := by
      have h := r.sourceClosureEq.symm.trans closure
      simpa using h
    have cellEq : r.cell = cell :=
      Option.some.inj ((locEq ▸ r.cellFound : findCell? rt.heap loc = some r.cell).symm.trans found)
    have payload := r.cellObjectEq
    rw [cellEq, obj] at payload
    obtain ⟨fnEq, _, fixedEq⟩ := HeapObject.closure.inj payload
    have targetFound := r.targetFound
    rw [← fnEq, lookup] at targetFound
    have targetEq := Option.some.inj targetFound
    have known := r.parametersKnown
    rw [← targetEq, params] at known
    rw [targetEq, Option.some.inj known, fixedEq]
    exact ⟨r.argumentsRefine, r.targetResultKind, r.targetResult, r.targetResultRefines⟩
  · rintro ⟨args, result, resultEq, resultRefines⟩
    exact ⟨⟨loc, cell, fn, arity, fixed, target, ks, result, callee, body, closure,
      found, live, obj, lookup, params, arityEq, exactSize, args, resultEq,
      resultRefines, internal, bound, selected⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
