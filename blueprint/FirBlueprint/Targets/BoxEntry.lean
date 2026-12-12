import FirBlueprint.Targets.UnboxRoot
import FirBlueprint.Targets.UnifiedReuseClosureExtension

/-! A generated boxing export, parameterized by every supported scalar kind. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.AddressSpace.Writer
open FirBlueprint.Targets.UnifiedFragment (checkUnifiedCompilation)
open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

def name : Name := .num .anonymous 8
def input : FVarId := ⟨`input⟩
def operand (kind : BoxedScalarKind) : LCNF.Param .impure :=
  { fvarId := input, binderName := input.name, type := kind.semanticType, borrow := false }

def binder (kind : BoxedScalarKind) : LCNF.LetDecl .impure :=
  { fvarId := ⟨`result⟩, binderName := `result, type := LCNF.ImpureType.tobject, value := .box kind.semanticType input }

def body (kind : BoxedScalarKind) : LCNF.Code .impure :=
  .let (binder kind) (.return (binder kind).fvarId)

def declaration (kind : BoxedScalarKind) : LCNF.Decl .impure :=
  { name, type := LCNF.ImpureType.tobject, params := #[operand kind], levelParams := [], inlineAttr? := none,
    value := .code (body kind) }

def program (kind : BoxedScalarKind) : Fir.LeanIR.ImpureProgram := ⟨#[declaration kind]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem compiler (kind : BoxedScalarKind) :
    WasmSupported (program kind) ∧
    ∃ symbolic target hosts,
      lowerSupported (program kind) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  refine ⟨?_, ?_⟩
  · cases kind <;> cbv
  · have success : (checkUnifiedCompilation (program kind)).toOption.isSome := by
      cases kind <;> cbv
    cases compiled : checkUnifiedCompilation (program kind) with
    | error err => rw [compiled] at success; contradiction
    | ok c => exact ⟨_, _, _, compilationEquations compiled⟩

def result (kind : BoxedScalarKind) : AbiKind := boxResultKind kind.semanticType .tobject

theorem sources (kind : BoxedScalarKind) :
    abiKind? (declaration kind).type = .ok (some .tobject) ∧
    declarationParameterKinds? (program kind) (declaration kind) = some #[kind.abiKind] ∧
    letValueKind (binder kind) = .ok (result kind) := by
  cases kind <;> cbv


variable {kind : BoxedScalarKind}

theorem selected {ctx sym fn target hosts}
    (spec : ConcreteSupportedFunction (program kind) ctx (body kind) sym fn target hosts)
    (declEq : spec.sourceDeclaration = declaration kind) :
    BoxSupported ctx (binder kind) := by
  obtain ⟨row⟩ := spec.loweredInternalDeclaration
  have params : row.paramLocals = [(input, kind.abiKind)] := by
    exact Except.ok.inj (row.paramsAdded.symm.trans (by rw [declEq]; cases kind <;> cbv))
  have raw : row.rawBodyLocals = [((binder kind).fvarId, result kind)] :=
    Except.ok.inj (row.localsCollected.symm.trans (by cases kind <;> cbv))
  have refined : row.bodyLocals = [((binder kind).fvarId, result kind)] := by
    have eq := row.localsRefined
    rw [raw] at eq
    exact Except.ok.inj (eq.symm.trans (by cases kind <;> cbv))
  refine ⟨input, kind, result kind, rfl, (sources kind).2.2, rfl, ?_, by cases kind <;> cbv, ?_⟩
  all_goals
    rw [Fir.Wasm.getLocal, spec.localKindsExact, row.sourceFunctionEq, params, refined]
    cases kind <;> cbv

theorem rowExists {sym target hosts}
    (supported : WasmSupported (program kind)) (lower : lowerSupported (program kind) = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target) (resolved : resolveHosts sym = .ok hosts) :
    ∃ ctx fn, ∃ row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
        ctx (body kind) sym fn target,
      ∃ spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString,
        spec.targetFunction = row.targetFunction ∧ BoxSupported ctx (binder kind) := by
  have found : (program kind).findDecl? (declaration kind).name = some (declaration kind) := rfl
  have code : (declaration kind).value = .code (body kind) := rfl
  obtain ⟨rootCtx, _, root, caches, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lower).mp supported)
    lower adapted resolved found code (sources kind).1
  obtain ⟨ctx, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := rootCtx) root.contextProgram caches root.programNamesUnique
    lower adapted found code (sources kind).1
  let spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString :=
    { row.toSupportedFunction root with exported := row.canonicalExport root.programNamesUnique lower adapted }
  exact ⟨ctx, fn, row, spec, rfl, selected spec.toConcreteSupportedFunction rfl⟩

end FirBlueprint.Targets.AddressSpace.Writer
