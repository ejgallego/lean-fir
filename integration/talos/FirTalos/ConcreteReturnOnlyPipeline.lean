import FirTalos.ConcreteSupportedPipeline
import Fir.Wasm.LoweredCalls

namespace FirTalos.Concrete

open Lean Lean.Compiler Fir.Wasm

private theorem compiledReturn_body
    {context : Fir.Wasm.Context} {returned : FVarId}
    {body : List Instruction}
    (compiled : compileCode context (.return returned) = .ok body) :
    body = [.localGet returned, .ret] := by
  cases found : findLocalKind? context.localKinds returned with
  | none =>
      simp [compileCode, finishCompileResult, compileCodeCore.eq_def,
        liftCompileResult, getLocal, found, Functor.map, ExceptT.map,
        ExceptT.mk] at compiled
  | some kind =>
      simpa [compileCode, finishCompileResult, compileCodeCore.eq_def,
        liftCompileResult, getLocal, found, Functor.map, ExceptT.map,
        ExceptT.mk, Option.map, Except.map] using compiled.symm

private theorem singletonReturn_runtimeOps_empty
    {program : Fir.LeanIR.ImpureProgram} {declaration : LCNF.Decl .impure}
    {returned : FVarId} {source : Fir.Wasm.Module}
    (declarations : program.decls = #[declaration])
    (body : declaration.value = .code (.return returned))
    (lowered : Fir.Wasm.lower program = .ok source) :
    Fir.Wasm.collectRuntimeOps source.functions = #[] := by
  have free : Fir.Wasm.ApplicationFree program := by
    intro other member code value
    rw [declarations, List.mem_toArray, List.mem_singleton] at member
    subst other
    rw [body] at value
    cases value
    exact fun applied => nomatch applied
  have functions := Fir.Wasm.applyFunctions_empty_of_lower free lowered
  rw [declarations] at functions
  cases selected : Fir.Wasm.lowerDeclWithClosureCandidates program
      (Fir.Wasm.cachedDeclarationNames program) none declaration with
  | error error =>
      simp [Array.filterMapM, selected, Bind.bind, Except.bind,
        pure, Except.pure] at functions
  | ok result =>
      cases result with
      | none =>
          have table : source.functions = #[] := by
            simpa [Array.filterMapM, selected, Bind.bind, Except.bind,
              pure, Except.pure] using functions.symm
          simp [table, Fir.Wasm.collectRuntimeOps, Fir.Wasm.collectRuntimeOpsFrom]
      | some function =>
          have table : source.functions = #[function] := by
            simpa [Array.filterMapM, selected, Bind.bind, Except.bind,
              pure, Except.pure] using functions.symm
          obtain ⟨row⟩ := LoweredInternalDeclaration.exists_of_lowerDecl body selected
          have returnedBody := compiledReturn_body row.compileCode
          simp [table, Fir.Wasm.collectRuntimeOps, Fir.Wasm.collectRuntimeOpsFrom,
            returnedBody, Fir.Wasm.collectRuntimeOpsFrom.collectInstruction]

/-- Successful production lowering of a singleton return body emits neither
runtime imports nor external imports. Classification results and the computed
cache-name table remain abstract: no separate certificate about them is used. -/
theorem lowerSupported_singletonReturn_imports_empty
    {program : Fir.LeanIR.ImpureProgram} {declaration : LCNF.Decl .impure}
    {returned : FVarId} {source : Fir.Wasm.Module}
    (declarations : program.decls = #[declaration])
    (body : declaration.value = .code (.return returned))
    (lowered : Fir.Wasm.lowerSupported program = .ok source) :
    source.imports = #[] := by
  have ordinary := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨externals, importsEq, externalEq⟩ :=
    LoweredInternalDeclaration.imports_of_lower ordinary
  have externalEmpty : externals = #[] := by
    simpa [declarations, body, Array.filterMapM, Bind.bind, Except.bind,
      pure, Except.pure] using externalEq.symm
  rw [importsEq, singletonReturn_runtimeOps_empty declarations body ordinary,
    externalEmpty]
  rfl

/-- The exact lowered source module resolves to the canonical empty concrete
host table. Symbolic validation is the only additional guard needed by the
resolver; a consumer can obtain it from its existing successful adaptation.
This does not prove successful lowering or adaptation and adds no classifier,
cache-table, source execution or target execution premise. -/
theorem resolveHosts_of_singletonReturnLowering
    {program : Fir.LeanIR.ImpureProgram} {declaration : LCNF.Decl .impure}
    {returned : FVarId} {source : Fir.Wasm.Module}
    (declarations : program.decls = #[declaration])
    (body : declaration.value = .code (.return returned))
    (lowered : Fir.Wasm.lowerSupported program = .ok source)
    (validated : Fir.Wasm.validateModule source = .ok ()) :
    resolveHosts source = .ok { hosts := [] } := by
  have importsEq := lowerSupported_singletonReturn_imports_empty
    declarations body lowered
  simp only [resolveHosts, resolveHostsIn, validated, importsEq, Bind.bind, Except.bind,
    pure, Except.pure]
  rfl

end FirTalos.Concrete
