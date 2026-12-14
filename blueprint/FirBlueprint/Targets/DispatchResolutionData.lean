import FirBlueprint.Targets.CallMatcherCriterion

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Given a reconstructed saturated closure call together with an existing
call site and its runtime resolution, recover the exact semantic closure
consumption, callee body, callee environment, and compiled dispatch code
directly in terms of `site` and `r`. -/
theorem reconstructed_consumption
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
    {code : List Fir.Wasm.Instruction} {s t : MachineState} {body : LCNF.Code .impure}
    (call : ReconstructedCall context decl code s t body)
    (site : SaturatedClosureCallSite context decl s.env)
    (r : SaturatedClosureCallResolution context s.runtime site) :
    Fir.LeanIR.Impure.takeClosureApplication s.runtime r.location =
      .ok (t.runtime, r.function, r.arity, r.captures) ∧
    r.calleeCode = body ∧
    r.calleeEnv = t.env ∧
    compileClosureDispatch context decl.fvarId site.closureId site.resultKind
      site.argumentCode site.argumentKinds = code := by
  obtain ⟨site', loc, fn, arity, fixed, target, _, dispatch, closure, take,
    found, _, internal, _, _, _, _, bound, _⟩ := call
  have siteEq : site' = site := closure_site_unique site' site
  subst siteEq
  have locEq : r.location = loc := by
    have h := r.sourceClosureEq.symm.trans closure
    simpa using h
  obtain ⟨cell, cellFound, _, obj, _⟩ := takeClosure_invert take
  have cellEq : r.cell = cell :=
    Option.some.inj
      ((locEq ▸ r.cellFound : findCell? s.runtime.heap loc = some r.cell).symm.trans cellFound)
  have payload := r.cellObjectEq
  rw [cellEq, obj] at payload
  obtain ⟨fnEq, arityEq, capsEq⟩ := HeapObject.closure.inj payload
  have targetEq : r.target = target := by
    have h := r.targetFound
    rw [← fnEq, found] at h
    exact Option.some.inj h.symm
  have codeEq : r.calleeCode = body := by
    have h := r.bodyEq
    rw [targetEq, internal] at h
    cases h
    rfl
  have envEq : r.calleeEnv = t.env := by
    have h := r.parametersBound
    rw [targetEq, ← capsEq, bound] at h
    exact Except.ok.inj h.symm
  have takeEq : Fir.LeanIR.Impure.takeClosureApplication s.runtime r.location =
      .ok (t.runtime, r.function, r.arity, r.captures) := by
    rw [locEq, ← fnEq, ← arityEq, ← capsEq]
    exact take
  exact ⟨takeEq, codeEq, envEq, dispatch⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
