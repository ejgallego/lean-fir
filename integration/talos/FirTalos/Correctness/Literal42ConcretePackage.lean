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

end FirTalos.Concrete
