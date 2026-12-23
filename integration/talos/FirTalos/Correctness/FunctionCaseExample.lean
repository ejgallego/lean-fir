import FirTalos.Correctness.FunctionCtorProjectionExample

open private firstDuplicateIndexed? validateModuleShapeWithIndex
  validateLazyCacheInitializers validateFunctionWithIndex from Fir.Wasm.Validate

namespace FirTalos.Correctness

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples

private def caseBodyCheck : Wasm.Program → Bool
  | [.call alloc, .localSet cIndex,
      .localGet cLoad0, .call getTag0, .constI64 falseTag, .eqI64,
      .iff depth0 results0
        [.call literal0, .localSet falseIndex, .localGet falseLoad, .ret]
        [.localGet cLoad1, .call getTag1, .constI64 trueTag, .eqI64,
          .iff depth1 results1
            [.call literal1, .localSet trueIndex, .localGet trueLoad, .ret]
            [.unreachable]],
      .unreachable] =>
      alloc == 0 && cIndex == 0 && cLoad0 == 0 && getTag0 == 1 &&
      falseTag == 0 && depth0 == 0 && results0 == 0 &&
      literal0 == 2 && falseIndex == 1 && falseLoad == 1 &&
      cLoad1 == 0 && getTag1 == 1 && trueTag == 1 &&
      depth1 == 0 && results1 == 0 && literal1 == 3 &&
      trueIndex == 2 && trueLoad == 2
  | _ => false

private theorem caseBody_eq_of_check {body : Wasm.Program}
    (checked : caseBodyCheck body = true) :
    body = [.call 0, .localSet 0,
      .localGet 0, .call 1, .constI64 0, .eqI64,
      .iff 0 0
        [.call 2, .localSet 1, .localGet 1, .ret]
        [.localGet 0, .call 1, .constI64 1, .eqI64,
          .iff 0 0
            [.call 3, .localSet 2, .localGet 2, .ret]
            [.unreachable]],
      .unreachable] := by
  unfold caseBodyCheck at checked
  split at checked <;> simp_all

private def caseOperationsCheck : List HostOperation → Bool
  | [.allocCtor info fields resultKind, .getTag,
      .naturalLiteral falseValue falseKind,
      .naturalLiteral trueValue trueKind] =>
      decide (info = trueInfo) && fields == #[] && resultKind == .tagged &&
      falseValue == 0 && falseKind == .tobject &&
      trueValue == 1 && trueKind == .tobject
  | _ => false

private theorem caseOperations_eq_of_check {operations : List HostOperation}
    (checked : caseOperationsCheck operations = true) :
    operations = [
      .allocCtor trueInfo #[] .tagged,
      .getTag,
      .naturalLiteral 0 .tobject,
      .naturalLiteral 1 .tobject] := by
  unfold caseOperationsCheck at checked
  split at checked <;> simp_all

/-- Checked symbolic module for W3's explicit constructor-case fixture. -/
def abiCaseSourceModule : Fir.Wasm.Module :=
  match Fir.Wasm.lowerSupported abiCaseProgram with
  | .ok source => source
  | .error _ => default

attribute [local cbv_opaque] effectiveDeclarationResultKind?
attribute [local cbv_eval] exampleMainName_toString

private theorem abiCaseResultKind_cases :
    effectiveDeclarationResultKind? abiCaseProgram.decls[0]! = some .tobject ∨
      effectiveDeclarationResultKind? abiCaseProgram.decls[0]! = some .object ∨
      effectiveDeclarationResultKind? abiCaseProgram.decls[0]! = some .tagged :=
  effectiveTObjectResultKind_cases abiCaseProgram.decls[0]! abiKind?_tobject

private def caseSymbolicModule (result : AbiKind) : Fir.Wasm.Module :=
  let alloc := RuntimeOp.allocCtor trueInfo #[] .tagged
  let first := RuntimeOp.literal (.nat 0) .tobject
  let second := RuntimeOp.literal (.nat 1) .tobject
  exampleSymbolicModule result #[(c, .tagged), (r, .tobject), (u, .tobject)]
    #[alloc, .getTag, first, second]
    [.call (.runtime alloc), .localSet c,
      .localGet c, .call (.runtime .getTag), .i64Const .uint64 0, .i64Eq,
      .ifElse [.call (.runtime first), .localSet r, .localGet r, .ret]
        [.localGet c, .call (.runtime .getTag), .i64Const .uint64 1, .i64Eq,
          .ifElse [.call (.runtime second), .localSet u, .localGet u, .ret]
            [.unreachable]]]

private theorem abiCaseLoweredModule :
    lowerSupported abiCaseProgram =
      .ok (caseSymbolicModule
        ((effectiveDeclarationResultKind? abiCaseProgram.decls[0]!).getD .tobject)) := by
  rcases abiCaseResultKind_cases with selected | selected | selected
  all_goals
    cbv at selected ⊢
    rw [selected]
    cbv
    rw [selected]
    cbv

@[local cbv_eval] private theorem abiCaseSourceModule_eq :
    abiCaseSourceModule = caseSymbolicModule
      ((effectiveDeclarationResultKind? abiCaseProgram.decls[0]!).getD .tobject) := by
  simp [abiCaseSourceModule, abiCaseLoweredModule]

theorem abiCaseSourceModule_lowered :
    Fir.Wasm.lowerSupported abiCaseProgram = .ok abiCaseSourceModule := by
  rw [abiCaseSourceModule_eq, abiCaseLoweredModule]

def abiCaseSourceFunction : Fir.Wasm.Function :=
  match abiCaseSourceModule.functions[0]? with
  | some function => function
  | none => default

theorem abiCaseSourceFunction_found :
    abiCaseSourceModule.functions[0]? = some abiCaseSourceFunction := by
  have present : abiCaseSourceModule.functions[0]?.isSome = true := by
    cbv
  cases found : abiCaseSourceModule.functions[0]? with
  | none => simp [found] at present
  | some function => simp [abiCaseSourceFunction, found]

def abiCaseDeclC : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl c taggedType (.ctor trueInfo #[])

def abiCaseDeclFalse : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl r tobjectType (.lit (.nat 0))

def abiCaseDeclTrue : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl u tobjectType (.lit (.nat 1))

def abiCaseFalseCode : Lean.Compiler.LCNF.Code .impure :=
  .let abiCaseDeclFalse (.return r)

def abiCaseTrueCode : Lean.Compiler.LCNF.Code .impure :=
  .let abiCaseDeclTrue (.return u)

def abiCaseCases : Lean.Compiler.LCNF.Cases .impure :=
  .mk ``Bool tobjectType c #[
    .ctorAlt falseInfo abiCaseFalseCode,
    .ctorAlt trueInfo abiCaseTrueCode]

def abiCaseCode : Lean.Compiler.LCNF.Code .impure :=
  .let abiCaseDeclC (.cases abiCaseCases)

def abiCaseContext : Fir.Wasm.Context :=
  { program := abiCaseProgram
    localKinds := [(u, .tobject), (r, .tobject), (c, .tagged)] }

private def emptyCaseAdaptedModule : AdaptedModule :=
  { wasmModule := default, sourceMap := default }

/-- Executable Talos module adapted from the checked case fixture. -/
def abiCaseAdaptedModule : AdaptedModule :=
  match adapt abiCaseSourceModule with
  | .ok target => target
  | .error _ => emptyCaseAdaptedModule

/-- The compositional compiler body, before the adapter's validation marker. -/
def abiCaseMainCore : Wasm.Program :=
  [.call 0, .localSet 0,
    .localGet 0, .call 1, .constI64 0, .eqI64,
    .iff 0 0
      [.call 2, .localSet 1, .localGet 1, .ret]
      [.localGet 0, .call 1, .constI64 1, .eqI64,
        .iff 0 0
          [.call 3, .localSet 2, .localGet 2, .ret]
          [.unreachable]]]

private def caseTargetModule : AdaptedModule :=
  exampleTargetModule [.i32, .i32, .i32]
    (caseSymbolicModule .tobject).runtimeOperations
    (abiCaseMainCore ++ [.unreachable])

private theorem caseValidateModule (result : AbiKind)
    (selected : result = .tobject ∨ result = .object ∨ result = .tagged) :
    validateModule (caseSymbolicModule result) = .ok () := by
  have shape : validateModuleShape (caseSymbolicModule result) = .ok () := by
    rcases selected with rfl | rfl | rfl <;> cbv
  have cache : validateLazyCacheInitializers (caseSymbolicModule result) = .ok () := by
    rcases selected with rfl | rfl | rfl <;> cbv
  have fnOk : validateFunction (caseSymbolicModule result)
      (caseSymbolicModule result).functions[0]! = .ok () := by
    have noDupFvars : firstDuplicateIndexed? (#[c, r, u] : Array FVarId) = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [c, r, u])
    have fvarEq (res : AbiKind) :
        ((caseSymbolicModule res).functions[0]!.params ++
          (caseSymbolicModule res).functions[0]!.locals).map (·.fst) = #[c, r, u] := by
      simp [caseSymbolicModule, exampleSymbolicModule]
    rcases selected with rfl | rfl | rfl
    all_goals
      unfold validateFunction validateFunctionWithIndex
      simp only [fvarEq, noDupFvars]
      cbv
  unfold validateModule
  have shape' :
      validateModuleShapeWithIndex (caseSymbolicModule result).checkIndex
        (caseSymbolicModule result) = .ok () := shape
  have fnOk' :
      validateFunctionWithIndex (caseSymbolicModule result).checkIndex
        (caseSymbolicModule result)
        (caseSymbolicModule result).functions[0]! = .ok () := fnOk
  simp only [shape', cache, Bind.bind, Except.bind]
  change ((caseSymbolicModule result).functions.toList.forM
    (validateFunctionWithIndex (caseSymbolicModule result).checkIndex
      (caseSymbolicModule result))) = .ok ()
  have listEq : (caseSymbolicModule result).functions.toList =
      [(caseSymbolicModule result).functions[0]!] := rfl
  rw [listEq]
  simpa [List.forM] using fnOk'

private theorem abiCaseAdapt :
    adapt abiCaseSourceModule = .ok caseTargetModule := by
  rw [abiCaseSourceModule_eq]
  rcases abiCaseResultKind_cases with selected | selected | selected
  all_goals
    rw [selected]
    simp only [Option.getD_some]
    unfold adapt
    rw [caseValidateModule _ (by simp)]
    cbv

@[local cbv_eval] private theorem abiCaseAdaptedModule_eq :
    abiCaseAdaptedModule = caseTargetModule := by
  simp [abiCaseAdaptedModule, abiCaseAdapt]

theorem abiCaseAdaptedModule_adapted :
    adapt abiCaseSourceModule = .ok abiCaseAdaptedModule := by
  rw [abiCaseAdaptedModule_eq, abiCaseAdapt]

def abiCaseResolvedHosts : ResolvedHosts :=
  match resolveHosts abiCaseSourceModule with
  | .ok resolved => resolved
  | .error _ => { operations := [] }

private def caseExpectedHosts : ResolvedHosts :=
  { operations := [
      .allocCtor trueInfo #[] .tagged,
      .getTag,
      .naturalLiteral 0 .tobject,
      .naturalLiteral 1 .tobject] }

private theorem abiCaseResolve :
    resolveHosts abiCaseSourceModule = .ok caseExpectedHosts := by
  rw [abiCaseSourceModule_eq]
  rcases abiCaseResultKind_cases with selected | selected | selected
  all_goals
    rw [selected]
    simp only [Option.getD_some]
    unfold resolveHosts
    rw [caseValidateModule _ (by simp)]
    cbv

@[local cbv_eval] private theorem abiCaseResolvedHosts_eq :
    abiCaseResolvedHosts = caseExpectedHosts := by
  simp [abiCaseResolvedHosts, abiCaseResolve]

theorem abiCaseResolvedHosts_resolved :
    resolveHosts abiCaseSourceModule = .ok abiCaseResolvedHosts := by
  rw [abiCaseResolvedHosts_eq, abiCaseResolve]

theorem abiCaseResolvedHosts_operations :
    abiCaseResolvedHosts.operations = [
      .allocCtor trueInfo #[] .tagged,
      .getTag,
      .naturalLiteral 0 .tobject,
      .naturalLiteral 1 .tobject] := by
  apply caseOperations_eq_of_check
  cbv

def abiCaseMainFunction : Wasm.Function :=
  match abiCaseAdaptedModule.wasmModule.funcs[
      4 - abiCaseAdaptedModule.wasmModule.imports.length]? with
  | some function => function
  | none => default

theorem abiCaseMain_found :
    abiCaseAdaptedModule.wasmModule.funcs[
        4 - abiCaseAdaptedModule.wasmModule.imports.length]? =
      some abiCaseMainFunction := by
  have present :
      (abiCaseAdaptedModule.wasmModule.funcs[
        4 - abiCaseAdaptedModule.wasmModule.imports.length]?).isSome = true := by
    cbv
  cases found : abiCaseAdaptedModule.wasmModule.funcs[
      4 - abiCaseAdaptedModule.wasmModule.imports.length]? with
  | none => simp [found] at present
  | some function => simp [abiCaseMainFunction, found]

theorem abiCaseMain_body :
    abiCaseMainFunction.body = [.call 0, .localSet 0,
      .localGet 0, .call 1, .constI64 0, .eqI64,
      .iff 0 0
        [.call 2, .localSet 1, .localGet 1, .ret]
        [.localGet 0, .call 1, .constI64 1, .eqI64,
          .iff 0 0
            [.call 3, .localSet 2, .localGet 2, .ret]
            [.unreachable]],
      .unreachable] := by
  apply caseBody_eq_of_check
  cbv

theorem abiCaseMain_body_eq_core :
    abiCaseMainFunction.body = abiCaseMainCore ++ [.unreachable] := by
  rw [abiCaseMain_body]
  rfl

theorem abiCaseMain_exported :
    abiCaseAdaptedModule.wasmModule.findExport "main" = some 4 := by
  cbv

theorem abiCaseMain_notImport :
    abiCaseAdaptedModule.wasmModule.imports[4]? = none := by
  cbv

theorem abiCaseMain_resultCount :
    abiCaseMainFunction.results.length = 1 := by
  cbv

theorem abiCaseHostsMatch :
    HostsMatch abiCaseResolvedHosts abiCaseSourceModule := by
  unfold HostsMatch
  cbv

/-- Checked whole-pipeline package for the explicit constructor-case export. -/
def abiCaseSupportedExport :
    SupportedExport abiCaseProgram abiCaseContext abiCaseCode
      abiCaseSourceModule abiCaseSourceFunction abiCaseAdaptedModule
      abiCaseResolvedHosts "main" :=
  { programSupported := by
      unfold Fir.Wasm.WasmSupported
      cbv
      rcases abiCaseResultKind_cases with selected | selected | selected
      all_goals
        cbv at selected
        rw [selected]
        decide +kernel
    contextProgram := rfl
    lowered := abiCaseSourceModule_lowered
    sourceFunctionIndex := 0
    sourceFunctionFound := abiCaseSourceFunction_found
    adapted := abiCaseAdaptedModule_adapted
    hostsResolved := abiCaseResolvedHosts_resolved
    hostsMatch := abiCaseHostsMatch
    targetFunctionIndex := 4
    targetFunction := abiCaseMainFunction
    exported := abiCaseMain_exported
    notImport := abiCaseMain_notImport
    targetFunctionFound := abiCaseMain_found
    singleResult := abiCaseMain_resultCount }

theorem abiCaseHostsSatisfy :
    abiCaseResolvedHosts.env.Satisfies abiCaseAdaptedModule.wasmModule
      abiCaseResolvedHosts.spec :=
  abiCaseSupportedExport.hostsSatisfy

def abiCaseTrueValue : Value :=
  .object (.tagged (UInt64.ofNat 1))

def abiCaseHandlesC : HandleTable :=
  { entries := [(1, abiCaseTrueValue)], next := 2 }

def abiCaseInitialStore : Wasm.Store RuntimeHost :=
  abiCaseAdaptedModule.wasmModule.initialStore

def abiCaseStoreC : Wasm.Store RuntimeHost :=
  successfulHostStore abiCaseInitialStore {} abiCaseHandlesC

def abiCaseStoreU : Wasm.Store RuntimeHost :=
  successfulHostStore abiCaseStoreC {} abiCaseHandlesC

def abiCaseLocalsC : Wasm.Locals :=
  { locals := [.i32 1, .i32 0, .i32 0] }

def abiCaseLocalsU : Wasm.Locals :=
  { locals := [.i32 1, .i32 0, .i32 1] }

def abiCaseEnvC : Env :=
  bind [] c abiCaseTrueValue

def abiCaseEnvU : Env :=
  bind abiCaseEnvC u abiCaseTrueValue

def abiCaseImport (index : Nat) : Wasm.ImportDecl :=
  abiCaseAdaptedModule.wasmModule.imports[index]!

theorem abiCaseImport0_found :
    abiCaseAdaptedModule.wasmModule.imports[0]? =
      some (abiCaseImport 0) := by
  cbv

theorem abiCaseImport1_found :
    abiCaseAdaptedModule.wasmModule.imports[1]? =
      some (abiCaseImport 1) := by
  cbv

theorem abiCaseImport2_found :
    abiCaseAdaptedModule.wasmModule.imports[2]? =
      some (abiCaseImport 2) := by
  cbv

theorem abiCaseImport3_found :
    abiCaseAdaptedModule.wasmModule.imports[3]? =
      some (abiCaseImport 3) := by
  cbv

theorem abiCaseInitialState_related :
    StateRelated abiCaseSourceFunction {} [] abiCaseInitialStore
      (abiCaseMainFunction.toLocals []) := by
  unfold StateRelated
  refine ⟨rfl, rfl, rfl, handleTableInvariant_empty, ?_⟩
  intro fvar value found
  simp [lookup] at found

theorem abiCaseAllocated :
    allocCtor abiCaseInitialStore.host.runtime trueInfo #[] =
      .ok ({}, abiCaseTrueValue) := by
  rfl

theorem abiCaseEncodeC :
    abiCaseInitialStore.host.handles.encode .tagged abiCaseTrueValue =
      .ok (abiCaseHandlesC, 1) := by
  rfl

theorem abiCaseSetC :
    (abiCaseMainFunction.toLocals []).set? 0 (.i32 1) =
      some abiCaseLocalsC := by
  cbv

theorem abiCaseDecodedC :
    decodeArgs abiCaseStoreC.host.handles #[.tobject] [.i32 1] =
      .ok #[abiCaseTrueValue] := by
  rfl

theorem abiCaseTagC :
    getTag abiCaseStoreC.host.runtime abiCaseTrueValue = .ok 1 := by
  rfl

theorem abiCaseEncodeU :
    abiCaseStoreC.host.handles.encode .tobject abiCaseTrueValue =
      .ok (abiCaseHandlesC, 1) := by
  rfl

theorem abiCaseSetU :
    abiCaseLocalsC.set? 2 (.i32 1) = some abiCaseLocalsU := by
  cbv

theorem abiCaseDeclC_kind :
    Fir.Wasm.letValueKind abiCaseDeclC = .ok .tagged := by
  simp [Fir.Wasm.letValueKind, abiCaseDeclC, letDecl, taggedType]

theorem abiCaseDeclFalse_kind :
    Fir.Wasm.letValueKind abiCaseDeclFalse = .ok .tobject := by
  simp [Fir.Wasm.letValueKind, abiCaseDeclFalse, letDecl, tobjectType]

theorem abiCaseDeclTrue_kind :
    Fir.Wasm.letValueKind abiCaseDeclTrue = .ok .tobject := by
  simp [Fir.Wasm.letValueKind, abiCaseDeclTrue, letDecl, tobjectType]

theorem abiCaseCompileArgs :
    Fir.Wasm.compileArgs abiCaseContext #[] = .ok ([], #[]) := by
  rfl

theorem abiCaseCompileC :
    Fir.Wasm.compileLetValue abiCaseContext abiCaseDeclC =
      .ok [.call (.runtime (.allocCtor trueInfo #[] .tagged))] := by
  simpa using compileLetValue_constructor
    (context := abiCaseContext) (decl := abiCaseDeclC)
    (info := trueInfo) (args := #[]) rfl (by cbv)
    abiCaseDeclC_kind abiCaseCompileArgs

theorem abiCaseCompileFalse :
    Fir.Wasm.compileLetValue abiCaseContext abiCaseDeclFalse =
      .ok [.call (.runtime (.literal (.nat 0) .tobject))] :=
  compileLetValue_naturalLiteral rfl abiCaseDeclFalse_kind

theorem abiCaseCompileTrue :
    Fir.Wasm.compileLetValue abiCaseContext abiCaseDeclTrue =
      .ok [.call (.runtime (.literal (.nat 1) .tobject))] :=
  compileLetValue_naturalLiteral rfl abiCaseDeclTrue_kind

theorem abiCaseGetR :
    Fir.Wasm.getLocal abiCaseContext r = .ok (.localGet r, .tobject) := by
  simp [Fir.Wasm.getLocal, abiCaseContext, Fir.Wasm.findLocalKind?, r, u, c]

theorem abiCaseGetU :
    Fir.Wasm.getLocal abiCaseContext u = .ok (.localGet u, .tobject) := by
  simp [Fir.Wasm.getLocal, abiCaseContext, Fir.Wasm.findLocalKind?, u, r, c]

theorem abiCaseAllocCall_found :
    callIndex? abiCaseSourceModule
        (.runtime (.allocCtor trueInfo #[] .tagged)) = some 0 := by
  cbv

theorem abiCaseGetTagCall_found :
    callIndex? abiCaseSourceModule (.runtime .getTag) = some 1 := by
  cbv

theorem abiCaseLiteral0Call_found :
    callIndex? abiCaseSourceModule
        (.runtime (.literal (.nat 0) .tobject)) = some 2 := by
  cbv

theorem abiCaseLiteral1Call_found :
    callIndex? abiCaseSourceModule
        (.runtime (.literal (.nat 1) .tobject)) = some 3 := by
  cbv

theorem abiCaseC_found :
    findFVar? (functionBindings abiCaseSourceFunction) c = some 0 := by
  cbv

theorem abiCaseR_found :
    findFVar? (functionBindings abiCaseSourceFunction) r = some 1 := by
  cbv

theorem abiCaseU_found :
    findFVar? (functionBindings abiCaseSourceFunction) u = some 2 := by
  cbv

theorem abiCaseArgumentsEvaluated :
    evalArgs [] #[] = .ok #[] := by
  unfold evalArgs
  simp
  rfl

theorem abiCaseFallbackCompiled :
    Fir.Wasm.compileCaseFallback abiCaseContext abiCaseCases.alts.toList =
      .ok [.unreachable] := by
  change Fir.Wasm.compileCaseFallbackWithM (Fir.Wasm.compileCode abiCaseContext)
    abiCaseCases.alts.toList = .ok [.unreachable]
  unfold Fir.Wasm.compileCaseFallbackWithM
  have missing :
      (abiCaseCases.alts.toList.find? Fir.Wasm.isDefaultAlt).isNone = true := by
    cbv
  have noDefault :
      abiCaseCases.alts.toList.find? Fir.Wasm.isDefaultAlt = none := by
    cases found : abiCaseCases.alts.toList.find? Fir.Wasm.isDefaultAlt with
    | none => exact found
    | some alt =>
        rw [found] at missing
        contradiction
  rw [noDefault]
  rfl

theorem abiCaseCtorStep :
    LetStepSimulates abiCaseContext abiCaseSourceFunction
      abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env abiCaseDeclC
      [.call 0] {} {} [] abiCaseTrueValue abiCaseInitialStore abiCaseStoreC
      (abiCaseMainFunction.toLocals []) abiCaseLocalsC 0 := by
  apply letStepSimulates_constructor
    (context := abiCaseContext)
    (sourceFunction := abiCaseSourceFunction)
    (module := abiCaseAdaptedModule.wasmModule)
    (hostEnv := abiCaseResolvedHosts.env)
    (spec := abiCaseResolvedHosts.spec)
    (id := 0) (imp := abiCaseImport 0)
    (decl := abiCaseDeclC) (info := trueInfo) (args := #[])
    (sourceEnv := []) (initial := abiCaseInitialStore)
    (locals := abiCaseMainFunction.toLocals [])
    (updated := abiCaseLocalsC) (indices := []) (physicalArgs := [])
    (semanticArgs := #[]) (nextRuntime := {})
    (sourceValue := abiCaseTrueValue) (resultIndex := 0)
    (fieldKinds := #[]) (resultKind := .tagged)
    (after := abiCaseHandlesC) (handle := 1)
    rfl abiCaseArgumentsEvaluated abiCaseAllocated abiCaseInitialState_related
    (by cbv) (by cbv) .nil
    abiCaseImport0_found abiCaseHostsSatisfy (by cbv)
    (by simp [ResolvedHosts.spec, abiCaseResolvedHosts_operations])
    (by cbv) (by cbv) rfl rfl abiCaseEncodeC abiCaseSetC

theorem abiCaseStateC_related :
    StateRelated abiCaseSourceFunction {} abiCaseEnvC abiCaseStoreC
      abiCaseLocalsC := by
  simpa [abiCaseEnvC, abiCaseStoreC, abiCaseDeclC, letDecl] using
    abiCaseCtorStep.2.2.1

theorem abiCaseFalseBranch_adapted {labels : LabelContext} :
    CodeAdapted abiCaseContext abiCaseSourceModule abiCaseSourceFunction labels
      abiCaseFalseCode [.call 2, .localSet 1, .localGet 1, .ret] := by
  have valueAdapted :
      instructions abiCaseSourceModule abiCaseSourceFunction labels
          [.call (.runtime (.literal (.nat 0) .tobject))] =
        .ok [.call 2] := by
    simp [instructions, instruction, abiCaseLiteral0Call_found]
    rfl
  have returned :
      CodeAdapted abiCaseContext abiCaseSourceModule abiCaseSourceFunction labels
        (.return r) [.localGet 1, .ret] := codeAdapted_return
    (sourceModule := abiCaseSourceModule)
    (sourceFunction := abiCaseSourceFunction) (labels := labels)
    (resultIndex := 1) abiCaseGetR (by simpa [functionBindings] using abiCaseR_found)
  simpa [abiCaseFalseCode] using
    codeAdapted_let (resultIndex := 1) abiCaseCompileFalse valueAdapted
      (by simpa [functionBindings, abiCaseDeclFalse, letDecl] using abiCaseR_found)
      returned

theorem abiCaseTrueBranch_simulation {labels : LabelContext} :
    CodeSimulation abiCaseContext abiCaseSourceModule abiCaseSourceFunction labels
      abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
      {} abiCaseEnvC abiCaseTrueCode
      [.call 3, .localSet 2, .localGet 2, .ret]
      abiCaseStoreC abiCaseLocalsC {} abiCaseTrueValue .tobject := by
  have valueAdapted :
      instructions abiCaseSourceModule abiCaseSourceFunction labels
          [.call (.runtime (.literal (.nat 1) .tobject))] =
        .ok [.call 3] := by
    simp [instructions, instruction, abiCaseLiteral1Call_found]
    rfl
  have step := letStepSimulates_naturalLiteral
    (context := abiCaseContext) (sourceFunction := abiCaseSourceFunction)
    (module := abiCaseAdaptedModule.wasmModule)
    (hostEnv := abiCaseResolvedHosts.env)
    (spec := abiCaseResolvedHosts.spec)
    (id := 3) (imp := abiCaseImport 3)
    (decl := abiCaseDeclTrue) (resultIndex := 2) (value := 1)
    (after := abiCaseHandlesC) (handle := 1) (updated := abiCaseLocalsU)
    rfl abiCaseStateC_related (by cbv) (by cbv)
    abiCaseImport3_found abiCaseHostsSatisfy (by cbv)
    (by simp [ResolvedHosts.spec, abiCaseResolvedHosts_operations])
    (by cbv) (by cbv)
    (by simpa [abiCaseTrueValue, literal, maxTaggedPayload] using abiCaseEncodeU)
    abiCaseSetU
  simp only [abiCaseTrueCode]
  apply CodeSimulation.letValue abiCaseCompileTrue valueAdapted
    (by cbv) step
  apply CodeSimulation.ret abiCaseGetU (by cbv) (by cbv)
    (lookup_bind_self abiCaseEnvC u abiCaseTrueValue)
  simpa [abiCaseDeclTrue, letDecl, abiCaseTrueValue, literal,
    maxTaggedPayload, successfulHostStore, abiCaseStoreC] using step.2.2.1

theorem abiCaseTrueBranch_codeWP {labels : LabelContext} :
    CodeWP abiCaseContext abiCaseSourceModule abiCaseSourceFunction labels
      abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
      {} abiCaseEnvC abiCaseTrueCode
      [.call 3, .localSet 2, .localGet 2, .ret]
      abiCaseStoreC abiCaseLocalsC []
      (ReturnPost {} abiCaseTrueValue .tobject []) :=
  abiCaseTrueBranch_simulation.toCodeWP

/-- Path-sensitive transformer for the source-selected `Bool.true` branch. -/
theorem abiCaseCasesStep :
    CasesStepSimulates abiCaseContext abiCaseSourceModule abiCaseSourceFunction
      [] [none, none] abiCaseAdaptedModule.wasmModule
      abiCaseResolvedHosts.env
      {} abiCaseEnvC abiCaseCases abiCaseTrueCode
      [.localGet 0, .call 1, .constI64 0, .eqI64,
        .iff 0 0
          [.call 2, .localSet 1, .localGet 1, .ret]
          [.localGet 0, .call 1, .constI64 1, .eqI64,
            .iff 0 0
              [.call 3, .localSet 2, .localGet 2, .ret]
              [.unreachable]]]
      [.call 3, .localSet 2, .localGet 2, .ret]
      abiCaseStoreC abiCaseLocalsC {} abiCaseTrueValue .tobject := by
  constructor
  · refine ⟨abiCaseTrueValue, 1, ?_, abiCaseTagC, ?_⟩
    · have sameName : c.name = abiCaseCases.discr.name := by
        cbv
      simp [lookupValue, abiCaseEnvC, Fir.LeanIR.Impure.bind, lookup,
        sameName]
    · rfl
  · intro selectedCorrect
    let Q : Wasm.Assertion RuntimeHost :=
      ReturnPost {} abiCaseTrueValue .tobject []
    have trueBranch :
        CodeWP abiCaseContext abiCaseSourceModule abiCaseSourceFunction
          [none, none]
          abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
          {} abiCaseEnvC abiCaseTrueCode
          [.call 3, .localSet 2, .localGet 2, .ret]
          abiCaseStoreC abiCaseLocalsC []
          (CaseResumePost abiCaseAdaptedModule.wasmModule
            abiCaseResolvedHosts.env []
            (CaseResumePost abiCaseAdaptedModule.wasmModule
              abiCaseResolvedHosts.env [] Q []) []) := by
      apply selectedCorrect.conseq
      intro continuation returned
      rcases returned with ⟨store, physical, rfl, runtimeEq, decoded⟩
      exact ⟨store, physical, rfl, runtimeEq, decoded⟩
    have fallbackAdapted :
        CaseChainAdapted abiCaseContext abiCaseSourceModule
          abiCaseSourceFunction [none, none] c [] [.unreachable]
            [.unreachable] := by
      apply caseChainAdapted_nil
      simp [instructions, instruction]
      rfl
    have trueChain :
        CaseChainWP abiCaseContext abiCaseSourceModule abiCaseSourceFunction
          [none]
          abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
          {} abiCaseEnvC c
          [.ctorAlt trueInfo abiCaseTrueCode] [.unreachable]
          [.localGet 0, .call 1, .constI64 1, .eqI64,
            .iff 0 0
              [.call 3, .localSet 2, .localGet 2, .ret]
              [.unreachable]]
          abiCaseStoreC abiCaseLocalsC []
          (CaseResumePost abiCaseAdaptedModule.wasmModule
            abiCaseResolvedHosts.env [] Q []) := by
      apply caseChainWP_constructor_hit
        (spec := abiCaseResolvedHosts.spec)
        (imp := abiCaseImport 1) (sourceObject := abiCaseTrueValue)
        (actualTag := 1) (handle := 1)
      · cbv
      · cbv
      · exact trueBranch
      · exact fallbackAdapted
      · rfl
      · cbv
      · cbv
      · cbv
      · exact abiCaseImport1_found
      · exact abiCaseHostsSatisfy
      · cbv
      · simp [ResolvedHosts.spec, abiCaseResolvedHosts_operations]
      · cbv
      · cbv
      · exact abiCaseDecodedC
      · exact abiCaseTagC
      · cbv
      · cbv
    have wholeChain :
        CaseChainWP abiCaseContext abiCaseSourceModule abiCaseSourceFunction []
          abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
          {} abiCaseEnvC c abiCaseCases.alts.toList [.unreachable]
          [.localGet 0, .call 1, .constI64 0, .eqI64,
            .iff 0 0
              [.call 2, .localSet 1, .localGet 1, .ret]
              [.localGet 0, .call 1, .constI64 1, .eqI64,
                .iff 0 0
                  [.call 3, .localSet 2, .localGet 2, .ret]
                  [.unreachable]]]
          abiCaseStoreC abiCaseLocalsC [] Q := by
      apply caseChainWP_constructor_miss
        (spec := abiCaseResolvedHosts.spec)
        (imp := abiCaseImport 1) (sourceObject := abiCaseTrueValue)
        (actualTag := 1) (handle := 1)
      · cbv
      · cbv
      · exact abiCaseFalseBranch_adapted
      · simpa [abiCaseCases] using trueChain
      · cbv
      · cbv
      · cbv
      · cbv
      · exact abiCaseImport1_found
      · exact abiCaseHostsSatisfy
      · cbv
      · simp [ResolvedHosts.spec, abiCaseResolvedHosts_operations]
      · cbv
      · cbv
      · exact abiCaseDecodedC
      · exact abiCaseTagC
      · cbv
      · cbv
    exact codeWP_cases abiCaseFallbackCompiled wholeChain

/-- Program-level W4 simulation for allocation and explicit constructor cases. -/
theorem abiCaseMain_simulation :
    CodeSimulation abiCaseContext abiCaseSourceModule abiCaseSourceFunction []
      abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
      {} [] abiCaseCode abiCaseMainCore abiCaseInitialStore
      (abiCaseMainFunction.toLocals []) {} abiCaseTrueValue .tobject := by
  have valueAdapted :
      instructions abiCaseSourceModule abiCaseSourceFunction []
          [.call (.runtime (.allocCtor trueInfo #[] .tagged))] =
        .ok [.call 0] := by
    simp [instructions, instruction, abiCaseAllocCall_found]
    rfl
  simp only [abiCaseCode, abiCaseMainCore]
  apply CodeSimulation.letValue abiCaseCompileC valueAdapted
    (by cbv) abiCaseCtorStep
  apply CodeSimulation.caseOf abiCaseCasesStep
  exact abiCaseTrueBranch_simulation

/-- The local judgment is a corollary of the program-level induction. -/
theorem abiCaseMain_codeWP :
    CodeWP abiCaseContext abiCaseSourceModule abiCaseSourceFunction []
      abiCaseAdaptedModule.wasmModule abiCaseResolvedHosts.env
      {} [] abiCaseCode abiCaseMainCore abiCaseInitialStore
      (abiCaseMainFunction.toLocals []) []
      (ReturnPost {} abiCaseTrueValue .tobject []) :=
  abiCaseMain_simulation.toCodeWP

theorem abiCaseObservation_related :
    compareObservations
        (ReturnedObservation {} abiCaseTrueValue)
        (.returned abiCaseTrueValue {}) =
      .related (ReturnedObservation {} abiCaseTrueValue)
        (.returned abiCaseTrueValue {}) := by
  unfold compareObservations ReturnedObservation
  simp only [TargetObservation.toSource?]
  have noDifferences :
      observationDifferences
          { outcome := .returned abiCaseTrueValue
            heap := ({} : RuntimeState).heap
            world := ({} : RuntimeState).world
            trace := ({} : RuntimeState).trace }
          { outcome := .returned abiCaseTrueValue
            heap := ({} : RuntimeState).heap
            world := ({} : RuntimeState).world
            trace := ({} : RuntimeState).trace } = #[] := by
    cbv
  rw [noDifferences]
  rfl

/-- The generic W4 theorem closes source evaluation and the selected target case. -/
theorem abiCaseMain_correct :
    CodeEvaluates abiCaseContext {} [] abiCaseCode {} abiCaseTrueValue ∧
      ExportTerminatesWith abiCaseResolvedHosts.env
        abiCaseAdaptedModule.wasmModule "main" abiCaseInitialStore []
        (RelatedPost #[.tobject]
          (ReturnedObservation {} abiCaseTrueValue)) := by
  apply abiCaseSupportedExport.correct_of_simulation_with_suffix
    abiCaseObservation_related (suffix := [.unreachable])
  · simpa [abiCaseSupportedExport, abiCaseInitialStore] using
      abiCaseMain_simulation
  · simpa [abiCaseSupportedExport] using abiCaseMain_body_eq_core
  · simp [abiCaseSupportedExport]

/-- End-to-end W3/W4 theorem for the generated explicit constructor case. -/
theorem abiCaseMain_export_correct :
    ExportTerminatesWith abiCaseResolvedHosts.env
      abiCaseAdaptedModule.wasmModule "main" abiCaseInitialStore []
      (RelatedPost #[.tobject]
        (ReturnedObservation {} abiCaseTrueValue)) :=
  abiCaseMain_correct.2

/-- Successful source evaluation is provided by the same case induction. -/
theorem abiCaseMain_source_evaluates :
    CodeEvaluates abiCaseContext {} [] abiCaseCode {} abiCaseTrueValue :=
  abiCaseMain_correct.1

/-- Executable-source and exported-target correctness from one certificate. -/
theorem abiCaseMain_exec_correct (externals : ExternalImpl) :
    ExecEvaluates externals
        (sourceCodeState abiCaseContext {} [] abiCaseCode)
        (ReturnedObservation {} abiCaseTrueValue) ∧
      ExportTerminatesWith abiCaseResolvedHosts.env
        abiCaseAdaptedModule.wasmModule "main" abiCaseInitialStore []
        (RelatedPost #[.tobject]
          (ReturnedObservation {} abiCaseTrueValue)) := by
  exact ⟨abiCaseMain_correct.1.execEvaluates externals,
    abiCaseMain_correct.2⟩

end FirTalos.Correctness
