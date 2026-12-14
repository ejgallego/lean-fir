import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.OriginCoverage

/-! Direct closure-origin invariant for every residual state of a `PairProgram`
invocation, proved syntactically from the singleton closure cell, declaration
table, and saved continuation frame without execution assumptions. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem codeOrigin_rcPrefix {p : Fir.LeanIR.ImpureProgram} {names : Array Name}
    {v : FVarId} {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    (hk : CodeOrigin p names k) :
    CodeOrigin p names (rcPrefix v steps k) := by
  induction steps with
  | nil => exact hk
  | cons step rest ih =>
    rcases step with ⟨isInc, count⟩
    cases isInc with
    | true =>
      change CodeOrigin p names (.inc v count true false (rcPrefix v rest k))
      rw [CodeOrigin]
      exact ih
    | false =>
      change CodeOrigin p names (.dec v count true false none (rcPrefix v rest k))
      rw [CodeOrigin]
      exact ih

private theorem findDecl_project :
    q.source.findDecl? `project = some (project q.first) := rfl

private theorem closureOrigin_project {names : Array Name}
    (hasProject : names.contains `project = true) :
    ClosureOrigin q.source names `project 2 #[q.left] :=
  ⟨hasProject, project q.first, q.findDecl_project, rfl, Nat.lt_succ_self 1⟩

private theorem closureHeap_singleton {names : Array Name} {cell : HeapCell}
    (hasProject : names.contains `project = true)
    (obj : cell.object = .closure `project 2 #[q.left]) :
    ClosureHeap (ClosureOrigin q.source names) [(0, cell)] := by
  intro l c fn arity fixed found _ payload
  simp only [findCell?] at found
  split at found
  · cases Option.some.inj found
    rw [obj] at payload
    cases payload
    exact q.closureOrigin_project hasProject
  · cases found

private theorem saved_frameOrigin {names : Array Name} :
    FrameOrigin q.source names q.saved :=
  ⟨by rw [CodeOrigin]; trivial, fun _ h => nomatch h⟩

private theorem frames_saved_origin {names : Array Name} :
    ∀ frame ∈ [q.saved], FrameOrigin q.source names frame := by
  intro frame mem
  rcases List.mem_singleton.mp mem with rfl
  exact q.saved_frameOrigin

/-- Every residual state satisfies `StateOrigin` for any name array containing
`` `project ``, established directly from the singleton closure cell,
declarations, and saved frame syntax. -/
theorem residual_origin_of_contains {names : Array Name} {s : MachineState}
    (hasProject : names.contains `project = true) (h : q.Residual s) :
    StateOrigin q.source names s := by
  cases h with
  | counts n rest _ _ _ =>
    refine ⟨rfl, q.closureHeap_singleton hasProject rfl, ?_, (fun _ h => nomatch h),
      (fun _ h => nomatch h)⟩
    change CodeOrigin q.source names (rcPrefix c rest (.let applyPair (.return r)))
    apply codeOrigin_rcPrefix
    rw [CodeOrigin]
    exact ⟨trivial, by rw [CodeOrigin]; trivial⟩
  | pending =>
    exact ⟨rfl, q.closureHeap_singleton hasProject rfl, trivial, (fun _ h => nomatch h),
      q.frames_saved_origin⟩
  | inside =>
    exact ⟨rfl, q.closureHeap_singleton hasProject rfl,
      by simp [inside, ControlOrigin, CodeOrigin],
      (fun _ h => nomatch h), q.frames_saved_origin⟩
  | yielded =>
    exact ⟨rfl, q.closureHeap_singleton hasProject rfl, trivial, (fun _ h => nomatch h),
      q.frames_saved_origin⟩
  | resumed =>
    exact ⟨rfl, q.closureHeap_singleton hasProject rfl,
      by simp [resumed, ControlOrigin, CodeOrigin],
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | finished =>
    exact ⟨rfl, q.closureHeap_singleton hasProject rfl, trivial, (fun _ h => nomatch h),
      (fun _ h => nomatch h)⟩

/-- Every residual state satisfies `StateOrigin` for the unfiltered declaration
names of `q.source`. -/
theorem residual_origin {s : MachineState} (h : q.Residual s) :
    StateOrigin q.source (originNames q.source none) s :=
  q.residual_origin_of_contains (by
    simp [originNames, source, program, project, entry, decl]) h

/-- Every residual state satisfies `StateOrigin` for the name filter
``some #[`project]``. -/
theorem residual_origin_project {s : MachineState} (h : q.Residual s) :
    StateOrigin q.source (originNames q.source (some #[`project])) s :=
  q.residual_origin_of_contains (by simp [originNames]) h

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
