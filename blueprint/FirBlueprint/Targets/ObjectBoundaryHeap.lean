import FirBlueprint.Targets.ObjectBoundary
import FirBlueprint.Targets.PairOwnership
import FirBlueprint.Targets.PairRetention

/-! Source finite runtime safety, live closure origin, and singleton heap
ownership at `ObjectBoundary.Shape.atCall` for all `s : Shape` and arbitrary
immediate payloads `a b : UInt64`. -/

open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

variable (s : Shape) (a b : UInt64)

private theorem findDecl_project :
    s.source.findDecl? `project = some s.target :=
  rfl

private theorem originNames_contains_project {names? : Option (Array Name)}
    (allowed : names?.elim True (fun ns => ns.contains `project = true)) :
    (originNames s.source names?).contains `project = true := by
  cases names? with
  | none =>
      simp [originNames, source, target, caller, decl]
  | some ns =>
      exact allowed

/-- At `s.atCall a b`, the heap satisfies the complete singleton closure
ownership invariant with one live non-persistent closure at location `0`. -/
theorem atCall_ownership :
    (pair a b).SingletonClosureRuntime (s.atCall a b).runtime :=
  (pair a b).liveHeap_ownership Nat.zero_lt_one (by decide)

/-- Taking the live closure at location `0` from `s.atCall a b` succeeds and
yields the exact post-take runtime `(s.inside a b).runtime` (i.e.
`(pair a b).consumed`). -/
theorem atCall_take :
    takeClosureApplication (s.atCall a b).runtime 0 =
      .ok ((s.inside a b).runtime, `project, 2, #[(pair a b).left]) :=
  (pair a b).take_singleton

/-- Any `SaturatedClosureCallResolution` at `s.atCall a b` takes location `0`
and produces the exact released runtime `(s.inside a b).runtime`. -/
theorem atCall_resolution_take
    {context : Fir.Wasm.Context}
    {site : SaturatedClosureCallSite context s.call (s.atCall a b).env}
    (resolution : SaturatedClosureCallResolution context (s.atCall a b).runtime site) :
    takeClosureApplication (s.atCall a b).runtime resolution.location =
      .ok ((s.inside a b).runtime, resolution.function, resolution.arity, resolution.captures) :=
  (pair a b).resolution_take resolution

/-- After consuming the unique owner at `s.atCall a b`, the post-take runtime
`(s.inside a b).runtime` (also `(s.finished a b).runtime`) preserves singleton
ownership with cell `0` released (`rc = 0`, `live = false`) and no live cells
remaining. -/
theorem released_ownership :
    (pair a b).SingletonClosureRuntime (s.inside a b).runtime ∧
      findCell? (s.inside a b).runtime.heap 0 =
        some { semanticClosureCell `project 2 #[(pair a b).left] with rc := 0, live := false } ∧
      (∀ loc cell, findCell? (s.inside a b).runtime.heap loc = some cell → cell.live = false) := by
  refine ⟨(pair a b).consumed_ownership, rfl, ?_⟩
  intro loc cell found
  simp only [inside, Invocation.inside, Invocation.consumed, findCell?] at found
  split at found
  · cases Option.some.inj found
    rfl
  · cases found

/-- Static alias-multiplicity bound on `(s.atCall a b).runtime` for the single
captured immediate `#[(pair a b).left]`. -/
theorem atCall_capture_bound :
    ∀ l cell,
      findCell? (s.atCall a b).runtime.heap l = some cell →
      cell.live = true →
      cell.rc +
        (#[(pair a b).left] : Array Value).toList.countP
          (fun v => match v with | .object (.heap x) => x == l | _ => false) <
        UInt32.size :=
  (pair a b).liveHeap_capture_bound

/-- Retention capacity (`ClosureRetainCapacity`) for any
`SaturatedClosureCallResolution` at `s.atCall a b`. -/
theorem atCall_retainCapacity
    {context : Fir.Wasm.Context}
    {site : SaturatedClosureCallSite context s.call (s.atCall a b).env}
    (resolution : SaturatedClosureCallResolution context (s.atCall a b).runtime site)
    (parentRuntime : RuntimeState)
    (parentSet :
      setCell (s.atCall a b).runtime resolution.location
          { resolution.cell with rc := resolution.cell.rc - 1 } = .ok parentRuntime) :
    ClosureRetainCapacity parentRuntime resolution.captures.toList :=
  (pair a b).resolution_retainCapacity resolution parentRuntime parentSet

/-- Current-step source finite runtime safety at `s.atCall a b` holds for every
`Shape`, arbitrary immediate payloads `a b : UInt64`, and any compiler context
`context`. -/
theorem atCall_finiteRuntimeSafe (context : Fir.Wasm.Context) :
    ConcreteStructuredFiniteRuntimeSafeAt context (s.atCall a b).runtime (s.atCall a b).env
      (.let s.call (.return r)) :=
  (pair a b).let_finiteRuntimeSafe context (s.atCall a b).env s.call (.return r)

/-- Exact `ClosureOrigin` payload invariant for the live closure targeting
`` `project `` in `s.source`. -/
theorem atCall_closureOrigin {names : Array Name}
    (hasProject : names.contains `project = true) :
    ClosureOrigin s.source names `project 2 #[(pair a b).left] :=
  ⟨hasProject, s.target, s.findDecl_project, rfl, Nat.lt_succ_self 1⟩

/-- Every live closure in `(s.atCall a b).runtime.heap` satisfies
`ClosureOrigin s.source names` whenever `names` contains `` `project ``. -/
theorem atCall_closureHeap {names : Array Name}
    (hasProject : names.contains `project = true) :
    ClosureHeap (ClosureOrigin s.source names) (s.atCall a b).runtime.heap := by
  intro l c fn arity fixed found _ payload
  simp only [atCall, Invocation.liveHeap, findCell?] at found
  split at found
  · cases Option.some.inj found
    simp only [semanticClosureCell] at payload
    cases payload
    exact s.atCall_closureOrigin a b hasProject
  · cases found

/-- `s.atCall a b` satisfies `StateOrigin s.source names` for every name array
containing `` `project ``. -/
theorem atCall_stateOrigin_of_contains {names : Array Name}
    (hasProject : names.contains `project = true) :
    StateOrigin s.source names (s.atCall a b) :=
  ⟨rfl, s.atCall_closureHeap a b hasProject,
    by
      change CodeOrigin s.source names (.let s.call (.return r))
      rw [CodeOrigin]
      exact ⟨trivial, by rw [CodeOrigin]; trivial⟩,
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

/-- `s.atCall a b` satisfies `StateOrigin s.source (originNames s.source names?)`
for any optional closure-target selection `names?` that either keeps all
declarations (`none`) or contains `` `project `` (`some ns`). -/
theorem atCall_stateOrigin {names? : Option (Array Name)}
    (allowed : names?.elim True (fun ns => ns.contains `project = true)) :
    StateOrigin s.source (originNames s.source names?) (s.atCall a b) :=
  s.atCall_stateOrigin_of_contains a b (s.originNames_contains_project allowed)

/-- After release at `s.inside a b`, no live cells remain, so `ClosureHeap`
holds vacuously for any name array. -/
theorem released_closureHeap (names : Array Name) :
    ClosureHeap (ClosureOrigin s.source names) (s.inside a b).runtime.heap := by
  intro l c _ _ _ found live _
  have dead := (s.released_ownership a b).2.2 l c found
  simp [dead] at live

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
