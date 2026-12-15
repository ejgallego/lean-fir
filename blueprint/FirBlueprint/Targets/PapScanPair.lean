import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.ObjectBoundary

/-! Exact PAP target scans for the parameterized pair program and the
object-boundary shape family, reducing the total collector through
`rcPrefix` without assuming anything about the emitter's partial collector. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Scanning past an `rcPrefix` leaves the collected PAP targets unchanged. -/
theorem collectCode_rcPrefix (names : Array Name) (x : FVarId) (steps : List (Bool × Nat))
    (tail : LCNF.Code .impure) :
    collectCode names (rcPrefix x steps tail) = collectCode names tail := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨isInc, count⟩
    cases isInc with
    | true =>
      change collectCode names (.inc x count true false (rcPrefix x rest tail)) =
        collectCode names tail
      rw [collectCode]
      exact ih
    | false =>
      change collectCode names (.dec x count true false none (rcPrefix x rest tail)) =
        collectCode names tail
      rw [collectCode]
      exact ih

private theorem collectDecl_pairProject (first : Bool) :
    collectDecl #[] (PairProgram.project first) = #[] := by
  change collectCode #[] (.return (if first then x else y)) = #[]
  rw [collectCode]

private theorem collectDecl_pairEntry (steps : List (Bool × Nat)) :
    collectDecl #[] (PairProgram.entry steps) = #[`project] := by
  change collectCode #[] (.let capture (rcPrefix c steps (.let applyPair (.return r)))) =
    #[`project]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (rcPrefix c steps (.let applyPair (.return r))) =
    #[`project]
  rw [collectCode_rcPrefix]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (.return r) = #[`project]
  rw [collectCode]
  simp [addUniqueName]

/-- Exact PAP targets for any pair program, traversing an arbitrary `rcPrefix`. -/
theorem targets_pairProgram (first : Bool) (steps : List (Bool × Nat)) :
    targets (PairProgram.program first steps) = #[`project] := by
  unfold targets PairProgram.program
  change collectDecl (collectDecl #[] (PairProgram.project first)) (PairProgram.entry steps) =
    #[`project]
  rw [collectDecl_pairProject, collectDecl_pairEntry]

private theorem filter_two_first {α : Type} (p : α → Bool) (a b : α)
    (ha : p a = true) (hb : p b = false) :
    #[a, b].filter p = #[a] := by
  apply Array.ext'
  simp [ha, hb]

/-- Exact candidate declarations for any pair program. -/
theorem candidates_pairProgram (first : Bool) (steps : List (Bool × Nat)) :
    candidates (PairProgram.program first steps) = #[PairProgram.project first] := by
  unfold candidates
  rw [targets_pairProgram]
  exact filter_two_first _ _ _
    (by change #[`project].contains `project = true; simp)
    (by change #[`project].contains `main = false; simp)

/-- Exact PAP targets for an arbitrary pair invocation. -/
theorem targets_pairInvocation (q : PairProgram.Invocation) :
    targets q.source = #[`project] :=
  targets_pairProgram q.first q.steps

/-- Exact candidate declarations for an arbitrary pair invocation. -/
theorem candidates_pairInvocation (q : PairProgram.Invocation) :
    candidates q.source = #[PairProgram.project q.first] :=
  candidates_pairProgram q.first q.steps

private theorem collectDecl_objectBoundaryTarget (s : ObjectBoundary.Shape) :
    collectDecl #[] s.target = #[] := by
  change collectCode #[] (.return y) = #[]
  rw [collectCode]

private theorem collectDecl_objectBoundaryCaller (s : ObjectBoundary.Shape) :
    collectDecl #[] s.caller = #[`project] := by
  change collectCode #[] (.let capture (.let s.call (.return r))) = #[`project]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (.let s.call (.return r)) = #[`project]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (.return r) = #[`project]
  rw [collectCode]
  simp [addUniqueName]

/-- Exact PAP targets for an arbitrary object-boundary shape. -/
theorem targets_objectBoundary (s : ObjectBoundary.Shape) :
    targets s.source = #[`project] := by
  unfold targets ObjectBoundary.Shape.source
  change collectDecl (collectDecl #[] s.target) s.caller = #[`project]
  rw [collectDecl_objectBoundaryTarget, collectDecl_objectBoundaryCaller]

/-- Exact candidate declarations for an arbitrary object-boundary shape. -/
theorem candidates_objectBoundary (s : ObjectBoundary.Shape) :
    candidates s.source = #[s.target] := by
  unfold candidates
  rw [targets_objectBoundary]
  exact filter_two_first _ _ _
    (by change #[`project].contains `project = true; simp)
    (by change #[`project].contains `main = false; simp)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
