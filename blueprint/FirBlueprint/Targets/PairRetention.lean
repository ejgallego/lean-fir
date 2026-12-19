import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.DispatchCapacity
import FirTalos.ConcreteStructuredValidation

/-! Finite closure-take capacity, retention safety, and exact post-take runtime
for any balanced invocation `q : Invocation` on `q.liveHeap q.owners` at
location `0`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem resolution_on_liveHeap (q : Invocation)
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {site : SaturatedClosureCallSite context decl env}
    (resolution : SaturatedClosureCallResolution context (q.liveHeap q.owners) site) :
    resolution.location = 0 ∧
      resolution.cell = { semanticClosureCell `project 2 #[q.left] with rc := q.owners } ∧
      resolution.function = `project ∧
      resolution.arity = 2 ∧
      resolution.captures = #[q.left] := by
  have hFound := resolution.cellFound
  simp only [liveHeap, findCell?] at hFound
  split at hFound
  · rename_i hLoc
    have hLocEq : resolution.location = 0 := (beq_iff_eq.mp hLoc).symm
    have hCellEq : resolution.cell = { semanticClosureCell `project 2 #[q.left] with rc := q.owners } :=
      (Option.some.inj hFound).symm
    have hObj := resolution.cellObjectEq
    rw [hCellEq] at hObj
    simp only [semanticClosureCell] at hObj
    obtain ⟨hFn, hArity, hCaps⟩ := HeapObject.closure.inj hObj
    exact ⟨hLocEq, hCellEq, hFn.symm, hArity.symm, hCaps.symm⟩
  · cases hFound

/-- Taking the singleton closure at location `0` from `q.liveHeap q.owners`
succeeds via `applyEntry_take_singleton` and produces the exact runtime
`q.consumed`. -/
theorem take_singleton (q : Invocation) :
    Fir.LeanIR.Impure.takeClosureApplication (q.liveHeap q.owners) 0 =
      .ok (q.consumed, `project, 2, #[q.left]) := by
  have positive : 0 < q.owners :=
    (rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced).1
  have noHeap : ∀ l, Value.object (.heap l) ∉ (#[q.left] : Array Value).toList := by
    intro l hMem
    simp [left] at hMem
  exact applyEntry_take_singleton rfl positive noHeap

/-- Every live cell in `q.liveHeap q.owners` satisfies the static
alias-multiplicity bound against the captured immediate `#[q.left]`. -/
theorem liveHeap_capture_bound (q : Invocation) :
    ∀ l cell,
      findCell? (q.liveHeap q.owners).heap l = some cell →
      cell.live = true →
      cell.rc +
        (#[q.left] : Array Value).toList.countP
          (fun v => match v with | .object (.heap x) => x == l | _ => false) <
        UInt32.size := by
  have fits : q.owners < UInt32.size :=
    (rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced).2.1
  intro l cell found _
  simp only [liveHeap, findCell?] at found
  split at found
  · cases Option.some.inj found
    simpa [left] using fits
  · cases found

/-- Direct `ClosureRetainCapacity` premise for location `0` after decrementing
the shared owner count on `q.liveHeap q.owners`. -/
theorem take_retainCapacity (q : Invocation) :
    ∀ parentRuntime,
      setCell (q.liveHeap q.owners) 0
          { semanticClosureCell `project 2 #[q.left] with rc := q.owners - 1 } =
            .ok parentRuntime →
        ClosureRetainCapacity parentRuntime (#[q.left] : Array Value).toList := by
  exact saturated_capture_capacity
    (rt := q.liveHeap q.owners) (loc := 0)
    (parent := { semanticClosureCell `project 2 #[q.left] with rc := q.owners })
    (captures := #[q.left])
    rfl rfl (.of_bound q.liveHeap_capture_bound)

/-- Any saturated closure call resolution on `q.liveHeap q.owners` resolves to
location `0` and consumes it via `applyEntry_take_singleton` into `q.consumed`. -/
theorem resolution_take (q : Invocation)
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {site : SaturatedClosureCallSite context decl env}
    (resolution : SaturatedClosureCallResolution context (q.liveHeap q.owners) site) :
    Fir.LeanIR.Impure.takeClosureApplication (q.liveHeap q.owners) resolution.location =
      .ok (q.consumed, resolution.function, resolution.arity, resolution.captures) := by
  obtain ⟨hLoc, _, hFn, hArity, hCaps⟩ := q.resolution_on_liveHeap resolution
  rw [hLoc, hFn, hArity, hCaps]
  exact q.take_singleton

/-- Static alias-multiplicity bound on `q.liveHeap q.owners` for the captures of
any `SaturatedClosureCallResolution`. -/
theorem resolution_capture_bound (q : Invocation)
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {site : SaturatedClosureCallSite context decl env}
    (resolution : SaturatedClosureCallResolution context (q.liveHeap q.owners) site) :
    ∀ l cell,
      findCell? (q.liveHeap q.owners).heap l = some cell →
      cell.live = true →
      cell.rc +
        resolution.captures.toList.countP
          (fun v => match v with | .object (.heap x) => x == l | _ => false) <
        UInt32.size := by
  obtain ⟨_, _, _, _, hCaps⟩ := q.resolution_on_liveHeap resolution
  rw [hCaps]
  exact q.liveHeap_capture_bound

/-- Retention capacity (`ClosureRetainCapacity`) for the captures of any
`SaturatedClosureCallResolution` on `q.liveHeap q.owners`. -/
theorem resolution_retainCapacity (q : Invocation)
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {site : SaturatedClosureCallSite context decl env}
    (resolution : SaturatedClosureCallResolution context (q.liveHeap q.owners) site)
    (parentRuntime : RuntimeState)
    (parentSet :
      setCell (q.liveHeap q.owners) resolution.location
          { resolution.cell with rc := resolution.cell.rc - 1 } = .ok parentRuntime) :
    ClosureRetainCapacity parentRuntime resolution.captures.toList :=
  saturated_capture_capacity resolution.cellFound resolution.cellLive
    (.of_bound (q.resolution_capture_bound resolution)) parentRuntime parentSet

/-- Current-step finite runtime safety from `ConcreteStructuredValidation` holds
for any `.let` step on `q.liveHeap q.owners`. -/
theorem let_finiteRuntimeSafe (q : Invocation)
    (context : Fir.Wasm.Context) (env : Env)
    (decl : LCNF.LetDecl .impure) (continuation : LCNF.Code .impure) :
    ConcreteStructuredFiniteRuntimeSafeAt context (q.liveHeap q.owners) env
      (.let decl continuation) :=
  fun _ resolution parentRuntime parentSet =>
    q.resolution_retainCapacity resolution parentRuntime parentSet

/-- Current-step finite runtime safety at the pair program's closure-application
binding `.let applyPair (.return r)` in `q.callerContext`, `q.liveHeap q.owners`,
and `q.callerEnv`. -/
theorem apply_finiteRuntimeSafe (q : Invocation) :
    ConcreteStructuredFiniteRuntimeSafeAt q.callerContext (q.liveHeap q.owners) q.callerEnv
      (.let applyPair (.return r)) :=
  q.let_finiteRuntimeSafe q.callerContext q.callerEnv applyPair (.return r)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
