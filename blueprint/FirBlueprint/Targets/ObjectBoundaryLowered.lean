import FirBlueprint.Targets.ObjectBoundarySupport
import FirBlueprint.Targets.ObjectBoundaryTarget
import FirBlueprint.Targets.ObjectBoundaryCaller
import FirBlueprint.Targets.ObjectBoundaryOperations
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

/-- The expected module includes the extra partial-application import
exactly when the result binder requires the tagged kind. -/
def symbolic : Fir.Wasm.Module :=
  { functions := #[s.targetRow, s.callerRow], exports := #[`project, `main]
    initializers := #[], imports := s.operations.mapIdx runtimeImport
    runtimeOperations := s.operations
    closureDispatch := collectClosureDispatch s.operations
    closureDescriptors := collectClosureDescriptors s.operations }

/-- Recover the generated functions, operations and imports from the
actual lowering pass for each choice of parameter and binder. -/
theorem lowered : lowerSupported s.source = .ok s.symbolic := by
  rw [lowerSupported, s.validated]
  simp only [lower, lowerWithClosureTargetFilter, s.source_cache, Option.map_none]
  have decls : s.source.decls.filterMapM
      (lowerDeclWithClosureCandidates s.source #[] none) =
        .ok #[s.targetRow, s.callerRow] := by
    change ([s.target, s.caller].toArray.filterMapM _) = _
    rw [List.filterMapM_toArray]
    simp only [List.filterMapM_cons, List.filterMapM_nil, s.lower_target, s.lower_caller,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  rw [decls]
  simp only [Bind.bind, Except.bind]
  rw [s.collected]
  simp only [s.operations_wellFormed, ↓reduceIte, source, List.filterMapM_toArray,
    List.filterMapM_cons, List.filterMapM_nil, target, caller, decl, Functor.map,
    Except.map, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
  have exports : (#[s.targetRow, s.callerRow]).map (·.name) = #[`project, `main] := by
    simp [targetRow, callerRow, projectRow, entryRow]
  rw [exports]
  rfl

/-- All four locals, their order, and the empty cache and candidate
settings agree with the context at lowering. -/
theorem generated_context :
    s.ctx = {
      program := s.source, localKinds := functionBindings s.callerRow,
      cachedDeclarations := cachedDeclarationNames s.source, closureCandidates? := none } := by
  rw [s.source_cache]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
