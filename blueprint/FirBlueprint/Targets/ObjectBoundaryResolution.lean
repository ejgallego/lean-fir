import FirBlueprint.Targets.ObjectBoundary

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem findDecl?_target (s : Shape) :
    s.ctx.program.findDecl? `project = some s.target := by
  simp [ctx, source, Fir.LeanIR.Program.findDecl?, target, decl]

/-- Binding `s.target`'s two parameters to the captured left value and the
supplied right value produces `(pair a b).calleeEnv` regardless of whether
the receiving parameter is tagged or general. -/
theorem bindParams_target (s : Shape) (a b : UInt64) :
    bindParams s.target.params (#[(pair a b).left] ++ #[(pair a b).right]) =
      .ok (pair a b).calleeEnv := by
  simp [bindParams, target, decl, param, PairProgram.Invocation.calleeEnv]

/-- Because `s.ctx.closureCandidates?` is unfiltered, `s.target` belongs to
the compiler's candidate declaration list. -/
theorem target_mem_candidates (s : Shape) :
    s.target ∈ (s.ctx.closureCandidates?.getD s.ctx.program.decls).toList := by
  simp [ctx, source]

/-- For any shape `s` and saturated call site at `(pair a b).callerEnv`
with the expected closure, semantic argument, and argument kind, a W6
saturated closure call resolution on `(pair a b).liveHeap 1` exists if and
only if directional `CallRefinement` holds for `s.target` with parameter
kinds `#[.tobject, kind s.taggedParam]` and 1 captured argument. -/
theorem resolution_iff_callRefinement (s : Shape) (a b : UInt64)
    (site : SaturatedClosureCallSite s.ctx s.call (pair a b).callerEnv)
    (hClosure : site.sourceClosure = .object (.heap 0))
    (hArgs : site.semanticArgs = #[(pair a b).right])
    (hArgKinds : site.argumentKinds = #[.tobject])
    (hParams : declarationParameterKinds? s.source s.target =
      some #[.tobject, kind s.taggedParam]) :
    Nonempty (SaturatedClosureCallResolution s.ctx ((pair a b).liveHeap 1) site) ↔
      CallRefinement site s.target #[.tobject, kind s.taggedParam] 1 :=
  resolution_iff_refinement site
    (loc := 0)
    (cell := { semanticClosureCell `project 2 #[(pair a b).left] with rc := 1 })
    (fn := `project)
    (arity := 2)
    (fixed := #[(pair a b).left])
    (target := s.target)
    (ks := #[.tobject, kind s.taggedParam])
    (body := .return y)
    (callee := (pair a b).calleeEnv)
    hClosure
    (by simp [PairProgram.Invocation.liveHeap, findCell?])
    rfl
    rfl
    s.findDecl?_target
    hParams
    rfl
    (by rw [hArgKinds]; rfl)
    rfl
    (by rw [hArgs]; exact s.bindParams_target a b)
    s.target_mem_candidates

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
