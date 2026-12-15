import FirBlueprint.Targets.ObjectBoundaryKinds

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.InterpreterExamples
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Lowering the projection target preserves the receiving parameter's ABI kind
and refines the effective result kind accordingly. -/
theorem lower_target (s : Shape) :
    lowerDeclWithClosureCandidates s.source #[] none s.target = .ok (some s.targetRow) := by
  have hcode :
      compileCode
        { program := s.source
          localKinds := [(x, .tobject), (y, kind s.taggedParam)]
          cachedDeclarations := #[] }
        (.return y) =
      .ok [.localGet y, .ret] := by
    apply compileCode_return (kind := kind s.taggedParam)
    cases s.taggedParam <;> rfl
  have code : s.target.value = .code (.return y) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [code]
  simp only [target_addDeclarationParams, collectLocals, collectLocalKindInsertions,
    applyLocalKindInsertions, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    applyEffectiveLocalKindUpdates, List.foldl_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, Bind.bind, Except.bind,
    pure, Except.pure]
  rw [hcode, target_effectiveDeclarationResultKind?]
  rfl

/-- Neither declaration in `s.source` performs a zero-arity cached call. -/
theorem source_cache (s : Shape) :
    cachedDeclarationNames s.source = #[] := by
  have targetCode : s.target.value = .code (.return y) := rfl
  have callerCode : s.caller.value = .code s.code := rfl
  have callVal : s.call.value = .fvar c #[.fvar p] := rfl
  simp only [cachedDeclarationNames, ← Array.foldl_toList, source, List.foldl_cons, List.foldl_nil,
    targetCode, callerCode, code, collectCachedCallsCode,
    show capture.value = .pap `project #[.fvar u] from rfl, callVal]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
