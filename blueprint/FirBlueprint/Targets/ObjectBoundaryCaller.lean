import FirBlueprint.Targets.ObjectBoundaryKinds
import FirBlueprint.Targets.ObjectBoundarySite

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram


private theorem collectLocals_code (s : Shape) :
    collectLocals [] s.code = .ok [(r, kind s.taggedBinder), (c, .tobject)] := by
  unfold collectLocals code
  rw [collectLocalKindInsertions, collectLocalKindInsertions, collectLocalKindInsertions]
  have hCall : letValueKind s.call = .ok (kind s.taggedBinder) :=
    s.checkedAbiKind_call
  have hCapture : letValueKind capture = .ok .tobject := rfl
  simp only [hCapture, hCall, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem refineNamedCallLocalKinds_code (s : Shape) :
    refineNamedCallLocalKinds s.source [(r, kind s.taggedBinder), (c, .tobject)] s.code =
      .ok [(r, kind s.taggedBinder), (c, .tobject)] := by
  unfold refineNamedCallLocalKinds code
  rw [collectEffectiveLocalKindUpdates, collectEffectiveLocalKindUpdates,
    collectEffectiveLocalKindUpdates]
  have hCall : effectiveLetValueKind s.source s.call = .ok (kind s.taggedBinder) := by
    have hKind : letValueKind s.call = .ok (kind s.taggedBinder) :=
      s.checkedAbiKind_call
    unfold effectiveLetValueKind
    simp only [hKind, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hCapture : effectiveLetValueKind s.source capture = .ok .tobject := rfl
  simp only [hCapture, hCall, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem capture_compiled (s : Shape) :
    compileLetValue s.ctx capture =
      .ok [.localGet u, .call (.runtime (partialOp `project))] := by
  have hParams : checkedDeclarationParameterKinds s.source s.target =
      .ok #[.tobject, kind s.taggedParam] := by
    rcases s with ⟨tp,tb⟩
    cases tp <;> cases tb <;> cbv
  have hOperands : compilePartialArguments s.ctx s.target #[.fvar u] =
      .ok ([.localGet u], #[.tobject]) := by
    unfold compilePartialArguments
    rw [show s.ctx.program = s.source from rfl, hParams]
    cases s with
    | mk tp tb =>
        cases tp <;> cases tb <;> cbv
  have hFound : s.ctx.program.findDecl? `project = some s.target := s.findDecl?_project
  exact compileLetValue_pap s.ctx c ty `project #[.fvar u] s.target .tobject
    [.localGet u] #[.tobject] rfl hOperands hFound (by simp [target, decl])

private theorem body_compiled (s : Shape) :
    compileCode s.ctx s.code = .ok s.callerRow.body := by
  have hRet : getLocal s.ctx r = .ok (.localGet r, kind s.taggedBinder) := rfl
  have hApplied := compileCode_let (s.compileLetValue_call) (compileCode_return hRet)
  have hWhole := compileCode_let (capture_compiled s) hApplied
  simpa only [callerRow, code, List.append_assoc, List.cons_append, List.nil_append] using! hWhole

/-- Lowering the `ObjectBoundary` caller declaration produces `s.callerRow`
for every shape `s`, keeping `s.callCode` unexpanded. -/
theorem lower_caller (s : Shape) :
    lowerDeclWithClosureCandidates s.source #[] none s.caller = .ok (some s.callerRow) := by
  have hVal : s.caller.value = .code s.code := rfl
  have hAdded := caller_addDeclarationParams s
  have hCollected := collectLocals_code s
  have hRefined := refineNamedCallLocalKinds_code s
  have hCompiled := body_compiled s
  have hResult := caller_effectiveDeclarationResultKind? s
  unfold lowerDeclWithClosureCandidates
  rw [hVal]
  simp only [hAdded, hCollected, hRefined, Bind.bind, Except.bind,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    show ({
      program := s.source
      localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, kind s.taggedBinder)]
      cachedDeclarations := #[]
      closureCandidates? := none } : Fir.Wasm.Context) = s.ctx from rfl,
    hCompiled, hResult, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
