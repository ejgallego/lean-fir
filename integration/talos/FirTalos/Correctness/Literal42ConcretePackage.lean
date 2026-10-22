import FirTalos.ConcreteSupportedPipeline
import FirTalos.Correctness.FunctionExamples

namespace FirTalos.Concrete

open Lean.Compiler
open Fir.Wasm
open FirTalos.Correctness

/-- Concrete linear-memory hosts selected by the production resolver for the
literal fixture. These are not the symbolic handle-table hosts used by the
older `abiLiteralSupportedExport` example. -/
def literal42ConcreteHosts : ResolvedHosts :=
  match resolveHosts abiLiteralSourceModule with
  | .ok hosts => hosts
  | .error _ => { hosts := [] }

theorem literal42ConcreteHosts_resolved :
    resolveHosts abiLiteralSourceModule = .ok literal42ConcreteHosts := by
  have success : (resolveHosts abiLiteralSourceModule).isOk = true := by
    native_decide
  cases resolved : resolveHosts abiLiteralSourceModule with
  | error error =>
      rw [resolved] at success
      exact Bool.noConfusion success
  | ok hosts => simp [literal42ConcreteHosts, resolved]

/-- The source declaration selected from the actual fixture program. -/
def literal42SourceDeclaration : LCNF.Decl .impure :=
  abiLiteralProgram.decls[0]!

/-- Construct the concrete supported-export package from the actual lowering,
adaptation and resolution pipeline. No dynamic state relation, execution,
caller-chosen context or handwritten function row is supplied. -/
theorem literal42ConcreteSupportedExport :
    ∃ context sourceFunction,
      ∃ spec : ConcreteSupportedExport abiLiteralProgram context abiLiteralCode
          abiLiteralSourceModule sourceFunction abiLiteralAdaptedModule
          literal42ConcreteHosts "main",
      context.cachedDeclarations = cachedDeclarationNames abiLiteralProgram ∧
        spec.sourceDeclaration = literal42SourceDeclaration := by
  have closureFlow : closureFlowSafeProgram abiLiteralProgram = true := by
    native_decide
  have found :
      abiLiteralProgram.findDecl? literal42SourceDeclaration.name =
        some literal42SourceDeclaration := by
    rfl
  have body : literal42SourceDeclaration.value = .code abiLiteralCode := by
    rfl
  have classified :
      abiKind? literal42SourceDeclaration.type = .ok (some .tobject) := by
    have notObject : (LCNF.ImpureType.tobject == LCNF.ImpureType.object) = false := by
      native_decide
    have notTagged : (LCNF.ImpureType.tobject == LCNF.ImpureType.tagged) = false := by
      native_decide
    have same : (LCNF.ImpureType.tobject == LCNF.ImpureType.tobject) = true := by
      native_decide
    simp [abiKind?, literal42SourceDeclaration, abiLiteralProgram,
      Fir.LeanIR.InterpreterExamples.decl, Fir.Wasm.tobjectType,
      notObject, notTagged, same]
    rfl
  have exportName : literal42SourceDeclaration.name.toString = "main" := by
    native_decide
  have package :=
    ConcreteSupportedExport.exists_ofSupportedPipeline closureFlow
      abiLiteralSourceModule_lowered abiLiteralAdaptedModule_adapted
      literal42ConcreteHosts_resolved found body classified
  rw [exportName] at package
  exact package

private abbrev literal42FVarIdDecidableEq : DecidableEq Lean.FVarId
  | ⟨left⟩, ⟨right⟩ => decidable_of_iff (left = right) (by simp)

attribute [local instance] literal42FVarIdDecidableEq

/-- The layout facts belong to the very same production-selected package,
not a separately chosen context or handwritten target function. The fixture's
single source row and named export identify the selected functions uniquely.
No execution, lookup, checked write or allocation is assumed here. -/
theorem literal42ConcreteSelectedLayout
    {context : Fir.Wasm.Context} {sourceFunction : Fir.Wasm.Function}
    (spec : ConcreteSupportedExport abiLiteralProgram context abiLiteralCode
      abiLiteralSourceModule sourceFunction abiLiteralAdaptedModule
      literal42ConcreteHosts "main") :
    context.localKinds = [(abiLiteralDecl.fvarId, .tobject)] ∧
      spec.targetFunction.params = [] ∧
      spec.targetFunction.locals = [.i32] := by
  have sourceCount : abiLiteralSourceModule.functions.size = 1 := by
    native_decide
  obtain ⟨sourceBound, _⟩ :=
    Array.getElem?_eq_some_iff.mp spec.sourceFunctionFound
  have sourceIndex : spec.sourceFunctionIndex = 0 := by omega
  have sourceFound := spec.sourceFunctionFound
  rw [sourceIndex] at sourceFound
  have sourceEq : sourceFunction = abiLiteralSourceFunction :=
    Option.some.inj (sourceFound.symm.trans abiLiteralSourceFunction_found)
  have targetIndex : spec.targetFunctionIndex = 1 :=
    Option.some.inj (spec.exported.symm.trans abiLiteralMain_exported)
  have targetFound := spec.targetFunctionFound
  rw [targetIndex] at targetFound
  have targetEq : spec.targetFunction = abiLiteralMainFunction :=
    Option.some.inj (targetFound.symm.trans abiLiteralMain_found)
  have bindings : functionBindings abiLiteralSourceFunction =
      [(abiLiteralDecl.fvarId, .tobject)] := by
    native_decide
  refine ⟨?_, ?_, ?_⟩
  · rw [spec.localKindsExact, sourceEq]
    exact bindings
  · rw [targetEq]
    native_decide
  · rw [targetEq]
    native_decide

end FirTalos.Concrete
