import FirTalos.Correctness.FunctionExamples
import Fir.Wasm.Examples
import Std.Data.HashSet.Lemmas
import Batteries.Tactic.OpenPrivate

open private firstDuplicateIndexed? validateModuleShapeWithIndex
  validateLazyCacheInitializers validateFunctionWithIndex from Fir.Wasm.Validate

namespace FirTalos.Correctness

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples

deriving instance DecidableEq for Lean.Compiler.LCNF.CtorInfo

private def ctorProjectionBodyCheck : Wasm.Program → Bool
  | [.call literal7, .localSet xIndex,
      .call literal8, .localSet yIndex,
      .localGet xLoad, .localGet yLoad, .call constructor, .localSet pIndex,
      .localGet pLoad, .call projection, .localSet rIndex,
      .localGet rLoad, .ret] =>
      literal7 == 0 && xIndex == 0 && literal8 == 1 && yIndex == 1 &&
      xLoad == 0 && yLoad == 1 && constructor == 2 && pIndex == 2 &&
      pLoad == 2 && projection == 3 && rIndex == 3 && rLoad == 3
  | _ => false

private theorem ctorProjectionBody_eq_of_check {body : Wasm.Program}
    (checked : ctorProjectionBodyCheck body = true) :
    body = [.call 0, .localSet 0, .call 1, .localSet 1,
      .localGet 0, .localGet 1, .call 2, .localSet 2,
      .localGet 2, .call 3, .localSet 3, .localGet 3, .ret] := by
  unfold ctorProjectionBodyCheck at checked
  split at checked <;> simp_all

private def ctorProjectionOperationsCheck : List HostOperation → Bool
  | [.naturalLiteral first firstKind, .naturalLiteral second secondKind,
      .allocCtor info fields resultKind, .objectProj index projectionKind] =>
      first == 7 && firstKind == .tobject &&
      second == 8 && secondKind == .tobject &&
      decide (info = pairInfo) && fields == #[.tobject, .tobject] &&
      resultKind == .object && index == 0 && projectionKind == .tobject
  | _ => false

private theorem ctorProjectionOperations_eq_of_check
    {operations : List HostOperation}
    (checked : ctorProjectionOperationsCheck operations = true) :
    operations = [
      .naturalLiteral 7 .tobject,
      .naturalLiteral 8 .tobject,
      .allocCtor pairInfo #[.tobject, .tobject] .object,
      .objectProj 0 .tobject] := by
  unfold ctorProjectionOperationsCheck at checked
  split at checked <;> simp_all

/-- Checked symbolic module for W3's constructor/projection fixture. -/
def abiCtorProjectionSourceModule : Fir.Wasm.Module :=
  match Fir.Wasm.lowerSupported abiCtorProjectionProgram with
  | .ok source => source
  | .error _ => default

attribute [local cbv_opaque] effectiveDeclarationResultKind?
attribute [local cbv_eval] exampleMainName_toString

private theorem abiCtorProjectionResultKind_cases :
    effectiveDeclarationResultKind? abiCtorProjectionProgram.decls[0]! = some .tobject ∨
      effectiveDeclarationResultKind? abiCtorProjectionProgram.decls[0]! = some .object ∨
      effectiveDeclarationResultKind? abiCtorProjectionProgram.decls[0]! = some .tagged :=
  effectiveTObjectResultKind_cases abiCtorProjectionProgram.decls[0]! abiKind?_tobject

private def ctorProjectionSymbolicModule (result : AbiKind) : Fir.Wasm.Module :=
  let first := RuntimeOp.literal (.nat 7) .tobject
  let second := RuntimeOp.literal (.nat 8) .tobject
  let alloc := RuntimeOp.allocCtor pairInfo #[.tobject, .tobject] .object
  let project := RuntimeOp.objectProj 0 .tobject
  exampleSymbolicModule result #[(x, .tobject), (y, .tobject), (p, .object), (r, .tobject)]
    #[first, second, alloc, project]
    [.call (.runtime first), .localSet x, .call (.runtime second), .localSet y,
      .localGet x, .localGet y, .call (.runtime alloc), .localSet p,
      .localGet p, .call (.runtime project), .localSet r, .localGet r, .ret]

private theorem abiCtorProjectionLoweredModule :
    lowerSupported abiCtorProjectionProgram =
      .ok (ctorProjectionSymbolicModule
        ((effectiveDeclarationResultKind? abiCtorProjectionProgram.decls[0]!).getD .tobject)) := by
  rcases abiCtorProjectionResultKind_cases with selected | selected | selected
  all_goals
    cbv at selected ⊢
    rw [selected]
    cbv
    rw [selected]
    cbv

@[local cbv_eval] private theorem abiCtorProjectionSourceModule_eq :
    abiCtorProjectionSourceModule = ctorProjectionSymbolicModule
      ((effectiveDeclarationResultKind? abiCtorProjectionProgram.decls[0]!).getD .tobject) := by
  simp [abiCtorProjectionSourceModule, abiCtorProjectionLoweredModule]

theorem abiCtorProjectionSourceModule_lowered :
    Fir.Wasm.lowerSupported abiCtorProjectionProgram = .ok abiCtorProjectionSourceModule := by
  rw [abiCtorProjectionSourceModule_eq, abiCtorProjectionLoweredModule]

def abiCtorProjectionSourceFunction : Fir.Wasm.Function :=
  match abiCtorProjectionSourceModule.functions[0]? with
  | some function => function
  | none => default

theorem abiCtorProjectionSourceFunction_found :
    abiCtorProjectionSourceModule.functions[0]? =
      some abiCtorProjectionSourceFunction := by
  have present : abiCtorProjectionSourceModule.functions[0]?.isSome = true := by
    cbv
  cases found : abiCtorProjectionSourceModule.functions[0]? with
  | none => simp [found] at present
  | some function => simp [abiCtorProjectionSourceFunction, found]

def abiCtorProjectionDeclX : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl x tobjectType (.lit (.nat 7))

def abiCtorProjectionDeclY : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl y tobjectType (.lit (.nat 8))

def abiCtorProjectionDeclP : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl p objType (.ctor pairInfo #[.fvar x, .fvar y])

def abiCtorProjectionDeclR : Lean.Compiler.LCNF.LetDecl .impure :=
  letDecl r tobjectType (.oproj 0 p)

def abiCtorProjectionCode : Lean.Compiler.LCNF.Code .impure :=
  .let abiCtorProjectionDeclX <|
  .let abiCtorProjectionDeclY <|
  .let abiCtorProjectionDeclP <|
  .let abiCtorProjectionDeclR <|
  .return r

def abiCtorProjectionContext : Fir.Wasm.Context :=
  { program := abiCtorProjectionProgram
    localKinds := [(r, .tobject), (p, .object), (y, .tobject), (x, .tobject)] }

private def emptyCtorProjectionAdaptedModule : AdaptedModule :=
  { wasmModule := default, sourceMap := default }

/-- Executable Talos module adapted from the checked fixture. -/
def abiCtorProjectionAdaptedModule : AdaptedModule :=
  match adapt abiCtorProjectionSourceModule with
  | .ok target => target
  | .error _ => emptyCtorProjectionAdaptedModule

private def ctorProjectionTargetModule : AdaptedModule :=
  exampleTargetModule [.i32, .i32, .i32, .i32]
    (ctorProjectionSymbolicModule .tobject).runtimeOperations
    ([.call 0, .localSet 0, .call 1, .localSet 1,
      .localGet 0, .localGet 1, .call 2, .localSet 2,
      .localGet 2, .call 3, .localSet 3, .localGet 3, .ret])

theorem firstDuplicateIndexed_eq_none_of_nodup [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  let step (a : α) (state : Std.HashSet α × Std.HashSet α) : Id (ForInStep _) :=
    if state.1.contains a then pure (.yield (state.1, state.2.insert a))
    else pure (.yield (state.1.insert a, state.2))
  have scan (list : List α) (seen duplicates : Std.HashSet α)
      (unique : list.Nodup) (fresh : ∀ a ∈ list, a ∉ seen) :
      ((forIn list (seen, duplicates) step : Id _).run).2 = duplicates := by
    induction list generalizing seen with
    | nil => rfl
    | cons a rest ih =>
      have absent : seen.contains a = false := Std.HashSet.contains_eq_false_iff_not_mem.mpr
        (fresh a (by simp))
      have newFresh : ∀ b ∈ rest, b ∉ seen.insert a := by
        intro b member
        have different : a ≠ b := fun e => (List.nodup_cons.mp unique).1 (e ▸ member)
        simp only [Std.HashSet.mem_insert, not_or]
        exact ⟨fun e => different (LawfulBEq.eq_of_beq e), fresh b (List.mem_cons_of_mem _ member)⟩
      simp only [List.forIn_cons, step, absent, Bool.false_eq_true, ↓reduceIte,
        Id.run_bind, Id.run_pure]
      exact ih (seen.insert a) (List.nodup_cons.mp unique).2 newFresh
  let empty : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  have scanned : ((forIn values (empty, empty) step : Id _).run).2 = empty := by
    rw [← Array.forIn_toList]
    exact scan _ _ _ unique (by simp [empty])
  unfold firstDuplicateIndexed?
  simp only [Id.run_bind]
  dsimp only [step, empty] at scanned
  rw [scanned, ← Array.forIn_toList]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte]
  have noHit (list : List α) :
      (forIn list ((none : Option (Option α)), ()) (fun _ _ =>
        pure (.yield (none, ()))) : Id _) = (none, ()) := by
    induction list with
    | nil => rfl
    | cons a rest ih => simpa only [List.forIn_cons, pure_bind] using ih
  rw [noHit]
  rfl

theorem firstDuplicateFVarIds_eq_none_of_nodup (values : Array FVarId) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  have : LawfulBEq FVarId := {
    eq_of_beq := by
      intro a b h
      cases a; cases b
      exact congrArg FVarId.mk (LawfulBEq.eq_of_beq (α := Name) h)
    rfl := by
      intro a
      cases a
      exact beq_self_eq_true (α := Name) _
  }
  have : LawfulHashable FVarId := {
    hash_eq := by
      intro a b h
      have : a = b := LawfulBEq.eq_of_beq h
      subst this
      rfl
  }
  exact firstDuplicateIndexed_eq_none_of_nodup values unique

private theorem ctorProjectionValidateModule (result : AbiKind)
    (selected : result = .tobject ∨ result = .object ∨ result = .tagged) :
    validateModule (ctorProjectionSymbolicModule result) = .ok () := by
  have shape : validateModuleShape (ctorProjectionSymbolicModule result) = .ok () := by
    rcases selected with rfl | rfl | rfl <;> cbv
  have cache : validateLazyCacheInitializers (ctorProjectionSymbolicModule result) = .ok () := by
    rcases selected with rfl | rfl | rfl <;> cbv
  have fnOk : validateFunction (ctorProjectionSymbolicModule result)
      (ctorProjectionSymbolicModule result).functions[0]! = .ok () := by
    have noDupFvars : firstDuplicateIndexed? (#[x, y, p, r] : Array FVarId) = none :=
      firstDuplicateFVarIds_eq_none_of_nodup _ (by simp [x, y, p, r])
    have fvarEq (res : AbiKind) :
        ((ctorProjectionSymbolicModule res).functions[0]!.params ++
          (ctorProjectionSymbolicModule res).functions[0]!.locals).map (·.fst) =
          #[x, y, p, r] := by
      simp [ctorProjectionSymbolicModule, exampleSymbolicModule]
    rcases selected with rfl | rfl | rfl
    all_goals
      unfold validateFunction validateFunctionWithIndex
      simp only [fvarEq, noDupFvars]
      cbv
  unfold validateModule
  have shape' :
      validateModuleShapeWithIndex (ctorProjectionSymbolicModule result).checkIndex
        (ctorProjectionSymbolicModule result) = .ok () := shape
  have fnOk' :
      validateFunctionWithIndex (ctorProjectionSymbolicModule result).checkIndex
        (ctorProjectionSymbolicModule result)
        (ctorProjectionSymbolicModule result).functions[0]! = .ok () := fnOk
  simp only [shape', cache, Bind.bind, Except.bind]
  change ((ctorProjectionSymbolicModule result).functions.toList.forM
    (validateFunctionWithIndex (ctorProjectionSymbolicModule result).checkIndex
      (ctorProjectionSymbolicModule result))) = .ok ()
  have listEq : (ctorProjectionSymbolicModule result).functions.toList =
      [(ctorProjectionSymbolicModule result).functions[0]!] := rfl
  rw [listEq]
  simpa [List.forM] using fnOk'

private theorem abiCtorProjectionAdapt :
    adapt abiCtorProjectionSourceModule = .ok ctorProjectionTargetModule := by
  rw [abiCtorProjectionSourceModule_eq]
  rcases abiCtorProjectionResultKind_cases with selected | selected | selected
  all_goals
    rw [selected]
    simp only [Option.getD_some]
    unfold adapt
    rw [ctorProjectionValidateModule _ (by simp)]
    cbv

@[local cbv_eval] private theorem abiCtorProjectionAdaptedModule_eq :
    abiCtorProjectionAdaptedModule = ctorProjectionTargetModule := by
  simp [abiCtorProjectionAdaptedModule, abiCtorProjectionAdapt]

theorem abiCtorProjectionAdaptedModule_adapted :
    adapt abiCtorProjectionSourceModule = .ok abiCtorProjectionAdaptedModule := by
  rw [abiCtorProjectionAdaptedModule_eq, abiCtorProjectionAdapt]

def abiCtorProjectionResolvedHosts : ResolvedHosts :=
  match resolveHosts abiCtorProjectionSourceModule with
  | .ok resolved => resolved
  | .error _ => { operations := [] }

private def ctorProjectionExpectedHosts : ResolvedHosts :=
  { operations := [
      .naturalLiteral 7 .tobject,
      .naturalLiteral 8 .tobject,
      .allocCtor pairInfo #[.tobject, .tobject] .object,
      .objectProj 0 .tobject] }

private theorem abiCtorProjectionResolve :
    resolveHosts abiCtorProjectionSourceModule = .ok ctorProjectionExpectedHosts := by
  rw [abiCtorProjectionSourceModule_eq]
  rcases abiCtorProjectionResultKind_cases with selected | selected | selected
  all_goals
    rw [selected]
    simp only [Option.getD_some]
    unfold resolveHosts
    rw [ctorProjectionValidateModule _ (by simp)]
    cbv

@[local cbv_eval] private theorem abiCtorProjectionResolvedHosts_eq :
    abiCtorProjectionResolvedHosts = ctorProjectionExpectedHosts := by
  simp [abiCtorProjectionResolvedHosts, abiCtorProjectionResolve]

theorem abiCtorProjectionResolvedHosts_resolved :
    resolveHosts abiCtorProjectionSourceModule =
      .ok abiCtorProjectionResolvedHosts := by
  rw [abiCtorProjectionResolvedHosts_eq, abiCtorProjectionResolve]

theorem abiCtorProjectionResolvedHosts_operations :
    abiCtorProjectionResolvedHosts.operations = [
      .naturalLiteral 7 .tobject,
      .naturalLiteral 8 .tobject,
      .allocCtor pairInfo #[.tobject, .tobject] .object,
      .objectProj 0 .tobject] := by
  apply ctorProjectionOperations_eq_of_check
  cbv

def abiCtorProjectionMainFunction : Wasm.Function :=
  match abiCtorProjectionAdaptedModule.wasmModule.funcs[
      4 - abiCtorProjectionAdaptedModule.wasmModule.imports.length]? with
  | some function => function
  | none => default

theorem abiCtorProjectionMain_found :
    abiCtorProjectionAdaptedModule.wasmModule.funcs[
        4 - abiCtorProjectionAdaptedModule.wasmModule.imports.length]? =
      some abiCtorProjectionMainFunction := by
  have present :
      (abiCtorProjectionAdaptedModule.wasmModule.funcs[
        4 - abiCtorProjectionAdaptedModule.wasmModule.imports.length]?).isSome =
        true := by
    cbv
  cases found : abiCtorProjectionAdaptedModule.wasmModule.funcs[
      4 - abiCtorProjectionAdaptedModule.wasmModule.imports.length]? with
  | none => simp [found] at present
  | some function => simp [abiCtorProjectionMainFunction, found]

theorem abiCtorProjectionMain_body :
    abiCtorProjectionMainFunction.body =
      [.call 0, .localSet 0, .call 1, .localSet 1,
        .localGet 0, .localGet 1, .call 2, .localSet 2,
        .localGet 2, .call 3, .localSet 3, .localGet 3, .ret] := by
  apply ctorProjectionBody_eq_of_check
  cbv

theorem abiCtorProjectionMain_exported :
    abiCtorProjectionAdaptedModule.wasmModule.findExport "main" = some 4 := by
  cbv

theorem abiCtorProjectionMain_notImport :
    abiCtorProjectionAdaptedModule.wasmModule.imports[4]? = none := by
  cbv

theorem abiCtorProjectionMain_resultCount :
    abiCtorProjectionMainFunction.results.length = 1 := by
  cbv

theorem abiCtorProjectionHostsMatch :
    HostsMatch abiCtorProjectionResolvedHosts abiCtorProjectionSourceModule := by
  unfold HostsMatch
  cbv

/-- Checked whole-pipeline package for constructor allocation and projection. -/
def abiCtorProjectionSupportedExport :
    SupportedExport abiCtorProjectionProgram abiCtorProjectionContext
      abiCtorProjectionCode abiCtorProjectionSourceModule
      abiCtorProjectionSourceFunction abiCtorProjectionAdaptedModule
      abiCtorProjectionResolvedHosts "main" :=
  { programSupported := by
      unfold Fir.Wasm.WasmSupported
      cbv
      rcases abiCtorProjectionResultKind_cases with selected | selected | selected
      all_goals
        cbv at selected
        rw [selected]
        decide +kernel
    contextProgram := rfl
    lowered := abiCtorProjectionSourceModule_lowered
    sourceFunctionIndex := 0
    sourceFunctionFound := abiCtorProjectionSourceFunction_found
    adapted := abiCtorProjectionAdaptedModule_adapted
    hostsResolved := abiCtorProjectionResolvedHosts_resolved
    hostsMatch := abiCtorProjectionHostsMatch
    targetFunctionIndex := 4
    targetFunction := abiCtorProjectionMainFunction
    exported := abiCtorProjectionMain_exported
    notImport := abiCtorProjectionMain_notImport
    targetFunctionFound := abiCtorProjectionMain_found
    singleResult := abiCtorProjectionMain_resultCount }

theorem abiCtorProjectionHostsSatisfy :
    abiCtorProjectionResolvedHosts.env.Satisfies
      abiCtorProjectionAdaptedModule.wasmModule
      abiCtorProjectionResolvedHosts.spec :=
  abiCtorProjectionSupportedExport.hostsSatisfy

def abiCtorProjectionValue7 : Value :=
  .object (.tagged (UInt64.ofNat 7))

def abiCtorProjectionValue8 : Value :=
  .object (.tagged (UInt64.ofNat 8))

def abiCtorProjectionPairValue : Value :=
  .object (.heap 0)

def abiCtorProjectionRuntime : RuntimeState :=
  { heap := [(0, {
      object := .ctor {
        tag := pairInfo.cidx
        objectFields := #[abiCtorProjectionValue7, abiCtorProjectionValue8]
        usizeFields := #[]
        scalarFields := [] } })]
    nextLocation := 1 }

def abiCtorProjectionHandlesX : HandleTable :=
  { entries := [(1, abiCtorProjectionValue7)], next := 2 }

def abiCtorProjectionHandlesY : HandleTable :=
  { entries := [
      (2, abiCtorProjectionValue8),
      (1, abiCtorProjectionValue7)]
    next := 3 }

def abiCtorProjectionHandlesP : HandleTable :=
  { entries := [
      (3, abiCtorProjectionPairValue),
      (2, abiCtorProjectionValue8),
      (1, abiCtorProjectionValue7)]
    next := 4 }

def abiCtorProjectionInitialStore : Wasm.Store RuntimeHost :=
  abiCtorProjectionAdaptedModule.wasmModule.initialStore

def abiCtorProjectionStoreX : Wasm.Store RuntimeHost :=
  successfulHostStore abiCtorProjectionInitialStore {} abiCtorProjectionHandlesX

def abiCtorProjectionStoreY : Wasm.Store RuntimeHost :=
  successfulHostStore abiCtorProjectionStoreX {} abiCtorProjectionHandlesY

def abiCtorProjectionStoreP : Wasm.Store RuntimeHost :=
  successfulHostStore abiCtorProjectionStoreY abiCtorProjectionRuntime
    abiCtorProjectionHandlesP

def abiCtorProjectionStoreR : Wasm.Store RuntimeHost :=
  successfulHostStore abiCtorProjectionStoreP abiCtorProjectionRuntime
    abiCtorProjectionHandlesP

def abiCtorProjectionLocalsX : Wasm.Locals :=
  { locals := [.i32 1, .i32 0, .i32 0, .i32 0] }

def abiCtorProjectionLocalsY : Wasm.Locals :=
  { locals := [.i32 1, .i32 2, .i32 0, .i32 0] }

def abiCtorProjectionLocalsP : Wasm.Locals :=
  { locals := [.i32 1, .i32 2, .i32 3, .i32 0] }

def abiCtorProjectionLocalsR : Wasm.Locals :=
  { locals := [.i32 1, .i32 2, .i32 3, .i32 1] }

def abiCtorProjectionEnvX : Env :=
  bind [] x abiCtorProjectionValue7

def abiCtorProjectionEnvY : Env :=
  bind abiCtorProjectionEnvX y abiCtorProjectionValue8

def abiCtorProjectionEnvP : Env :=
  bind abiCtorProjectionEnvY p abiCtorProjectionPairValue

def abiCtorProjectionEnvR : Env :=
  bind abiCtorProjectionEnvP r abiCtorProjectionValue7

theorem abiCtorProjectionInitialState_related :
    StateRelated abiCtorProjectionSourceFunction {} []
      abiCtorProjectionInitialStore
      (abiCtorProjectionMainFunction.toLocals []) := by
  unfold StateRelated
  refine ⟨rfl, rfl, rfl, handleTableInvariant_empty, ?_⟩
  intro fvar value found
  simp [lookup] at found

theorem abiCtorProjectionEncodeX :
    abiCtorProjectionInitialStore.host.handles.encode .tobject
        abiCtorProjectionValue7 =
      .ok (abiCtorProjectionHandlesX, 1) := by
  rfl

theorem abiCtorProjectionEncodeY :
    abiCtorProjectionStoreX.host.handles.encode .tobject
        abiCtorProjectionValue8 =
      .ok (abiCtorProjectionHandlesY, 2) := by
  rfl

theorem abiCtorProjectionAllocated :
    allocCtor abiCtorProjectionStoreY.host.runtime pairInfo
        #[abiCtorProjectionValue7, abiCtorProjectionValue8] =
      .ok (abiCtorProjectionRuntime, abiCtorProjectionPairValue) := by
  simp [allocCtor, abiCtorProjectionStoreY, successfulHostStore,
    abiCtorProjectionRuntime, abiCtorProjectionPairValue,
    abiCtorProjectionValue7, abiCtorProjectionValue8, pairInfo, alloc]
  rfl

theorem abiCtorProjectionEncodeP :
    abiCtorProjectionStoreY.host.handles.encode .object
        abiCtorProjectionPairValue =
      .ok (abiCtorProjectionHandlesP, 3) := by
  rfl

theorem abiCtorProjectionProjected :
    getObjectField abiCtorProjectionStoreP.host.runtime
        abiCtorProjectionPairValue 0 =
      .ok abiCtorProjectionValue7 := by
  rfl

theorem abiCtorProjectionEncodeR :
    abiCtorProjectionStoreP.host.handles.encode .tobject
        abiCtorProjectionValue7 =
      .ok (abiCtorProjectionHandlesP, 1) := by
  rfl

theorem abiCtorProjectionSetX :
    (abiCtorProjectionMainFunction.toLocals []).set? 0 (.i32 1) =
      some abiCtorProjectionLocalsX := by
  cbv

theorem abiCtorProjectionSetY :
    abiCtorProjectionLocalsX.set? 1 (.i32 2) =
      some abiCtorProjectionLocalsY := by
  cbv

theorem abiCtorProjectionSetP :
    abiCtorProjectionLocalsY.set? 2 (.i32 3) =
      some abiCtorProjectionLocalsP := by
  cbv

theorem abiCtorProjectionSetR :
    abiCtorProjectionLocalsP.set? 3 (.i32 1) =
      some abiCtorProjectionLocalsR := by
  cbv

def abiCtorProjectionImport (index : Nat) : Wasm.ImportDecl :=
  abiCtorProjectionAdaptedModule.wasmModule.imports[index]!

theorem abiCtorProjectionImport0_found :
    abiCtorProjectionAdaptedModule.wasmModule.imports[0]? =
      some (abiCtorProjectionImport 0) := by
  cbv

theorem abiCtorProjectionImport1_found :
    abiCtorProjectionAdaptedModule.wasmModule.imports[1]? =
      some (abiCtorProjectionImport 1) := by
  cbv

theorem abiCtorProjectionImport2_found :
    abiCtorProjectionAdaptedModule.wasmModule.imports[2]? =
      some (abiCtorProjectionImport 2) := by
  cbv

theorem abiCtorProjectionImport3_found :
    abiCtorProjectionAdaptedModule.wasmModule.imports[3]? =
      some (abiCtorProjectionImport 3) := by
  cbv

theorem abiCtorProjectionDeclX_kind :
    Fir.Wasm.letValueKind abiCtorProjectionDeclX = .ok .tobject := by
  simp [Fir.Wasm.letValueKind, abiCtorProjectionDeclX, letDecl, tobjectType]

theorem abiCtorProjectionDeclY_kind :
    Fir.Wasm.letValueKind abiCtorProjectionDeclY = .ok .tobject := by
  simp [Fir.Wasm.letValueKind, abiCtorProjectionDeclY, letDecl, tobjectType]

theorem abiCtorProjectionDeclP_kind :
    Fir.Wasm.letValueKind abiCtorProjectionDeclP = .ok .object := by
  simp [Fir.Wasm.letValueKind, abiCtorProjectionDeclP, letDecl, objType]

theorem abiCtorProjectionDeclR_kind :
    Fir.Wasm.letValueKind abiCtorProjectionDeclR = .ok .tobject := by
  simp [Fir.Wasm.letValueKind, abiCtorProjectionDeclR, letDecl, tobjectType]

theorem abiCtorProjectionCompileX :
    Fir.Wasm.compileLetValue abiCtorProjectionContext abiCtorProjectionDeclX =
      .ok [.call (.runtime (.literal (.nat 7) .tobject))] :=
  compileLetValue_naturalLiteral rfl abiCtorProjectionDeclX_kind

theorem abiCtorProjectionCompileY :
    Fir.Wasm.compileLetValue abiCtorProjectionContext abiCtorProjectionDeclY =
      .ok [.call (.runtime (.literal (.nat 8) .tobject))] :=
  compileLetValue_naturalLiteral rfl abiCtorProjectionDeclY_kind

theorem abiCtorProjectionCompileArgs :
    Fir.Wasm.compileArgs abiCtorProjectionContext #[.fvar x, .fvar y] =
      .ok ([.localGet x, .localGet y], #[.tobject, .tobject]) := by
  simp [Fir.Wasm.compileArgs, Fir.Wasm.compileArg, abiCtorProjectionContext,
    Fir.Wasm.findLocalKind?, x, y, p, r]
  rfl

theorem abiCtorProjectionCompileP :
    Fir.Wasm.compileLetValue abiCtorProjectionContext abiCtorProjectionDeclP =
      .ok ([.localGet x, .localGet y] ++ [
        .call (.runtime (.allocCtor pairInfo #[.tobject, .tobject] .object))]) := by
  apply compileLetValue_constructor rfl
  · cbv
  · exact abiCtorProjectionDeclP_kind
  · exact abiCtorProjectionCompileArgs

theorem abiCtorProjectionGetP :
    Fir.Wasm.getLocal abiCtorProjectionContext p =
      .ok (.localGet p, .object) := by
  simp [Fir.Wasm.getLocal, abiCtorProjectionContext,
    Fir.Wasm.findLocalKind?, x, y, p, r]

theorem abiCtorProjectionCompileR :
    Fir.Wasm.compileLetValue abiCtorProjectionContext abiCtorProjectionDeclR =
      .ok [.localGet p, .call (.runtime (.objectProj 0 .tobject))] := by
  apply compileLetValue_objectProjection rfl abiCtorProjectionDeclR_kind
    abiCtorProjectionGetP

theorem abiCtorProjectionGetR :
    Fir.Wasm.getLocal abiCtorProjectionContext r =
      .ok (.localGet r, .tobject) := by
  simp [Fir.Wasm.getLocal, abiCtorProjectionContext,
    Fir.Wasm.findLocalKind?, x, y, p, r]

theorem abiCtorProjectionLiteral7 :
    literal abiCtorProjectionInitialStore.host.runtime (.nat 7) =
      ({}, abiCtorProjectionValue7) := by
  simp [literal, maxTaggedPayload, abiCtorProjectionValue7]
  rfl

theorem abiCtorProjectionLiteral8 :
    literal abiCtorProjectionStoreX.host.runtime (.nat 8) =
      ({}, abiCtorProjectionValue8) := by
  simp [literal, maxTaggedPayload, abiCtorProjectionStoreX,
    successfulHostStore, abiCtorProjectionValue8]

theorem abiCtorProjectionArgumentsEvaluated :
    evalArgs abiCtorProjectionEnvY #[.fvar x, .fvar y] =
      .ok #[abiCtorProjectionValue7, abiCtorProjectionValue8] := by
  have yNeX : (y.name == x.name) = false := by
    cbv
  simp [evalArgs, evalArg, abiCtorProjectionEnvY, abiCtorProjectionEnvX,
    Fir.LeanIR.Impure.bind, lookup, yNeX]
  rfl

theorem abiCtorProjectionObjectLookup :
    lookupValue abiCtorProjectionEnvP p =
      .ok abiCtorProjectionPairValue := by
  simp [lookupValue, abiCtorProjectionEnvP, Fir.LeanIR.Impure.bind, lookup]

theorem abiCtorProjectionConstructorDecoded :
    decodeArgs abiCtorProjectionStoreY.host.handles #[.tobject, .tobject]
        [.i32 1, .i32 2] =
      .ok #[abiCtorProjectionValue7, abiCtorProjectionValue8] := by
  rfl

theorem abiCtorProjectionObjectDecoded :
    decodeArgs abiCtorProjectionStoreP.host.handles #[.tobject] [.i32 3] =
      .ok #[abiCtorProjectionPairValue] := by
  rfl

/-- Program-level W4 simulation for literal/literal/constructor/projection. -/
theorem abiCtorProjectionMain_simulation :
    CodeSimulation abiCtorProjectionContext abiCtorProjectionSourceModule
      abiCtorProjectionSourceFunction []
      abiCtorProjectionAdaptedModule.wasmModule
      abiCtorProjectionResolvedHosts.env
      {} [] abiCtorProjectionCode abiCtorProjectionMainFunction.body
      abiCtorProjectionInitialStore
      (abiCtorProjectionMainFunction.toLocals []) abiCtorProjectionRuntime
      abiCtorProjectionValue7 .tobject := by
  have contract0 :
      abiCtorProjectionResolvedHosts.spec.contracts[0]? =
        some (hostContract (.naturalLiteral 7 .tobject)) := by
    simp [ResolvedHosts.spec, abiCtorProjectionResolvedHosts_operations]
  have contract1 :
      abiCtorProjectionResolvedHosts.spec.contracts[1]? =
        some (hostContract (.naturalLiteral 8 .tobject)) := by
    simp [ResolvedHosts.spec, abiCtorProjectionResolvedHosts_operations]
  have contract2 :
      abiCtorProjectionResolvedHosts.spec.contracts[2]? =
        some (hostContract
          (.allocCtor pairInfo #[.tobject, .tobject] .object)) := by
    simp [ResolvedHosts.spec, abiCtorProjectionResolvedHosts_operations]
  have contract3 :
      abiCtorProjectionResolvedHosts.spec.contracts[3]? =
        some (hostContract (.objectProj 0 .tobject)) := by
    simp [ResolvedHosts.spec, abiCtorProjectionResolvedHosts_operations]

  have adaptedX :
      instructions abiCtorProjectionSourceModule
          abiCtorProjectionSourceFunction []
          [.call (.runtime (.literal (.nat 7) .tobject))] =
        .ok [.call 0] := by
    have callFound :
        callIndex? abiCtorProjectionSourceModule
          (.runtime (.literal (.nat 7) .tobject)) = some 0 := by
      cbv
    simp [instructions, instruction, callFound]
    rfl
  have adaptedY :
      instructions abiCtorProjectionSourceModule
          abiCtorProjectionSourceFunction []
          [.call (.runtime (.literal (.nat 8) .tobject))] =
        .ok [.call 1] := by
    have callFound :
        callIndex? abiCtorProjectionSourceModule
          (.runtime (.literal (.nat 8) .tobject)) = some 1 := by
      cbv
    simp [instructions, instruction, callFound]
    rfl
  have adaptedP :
      instructions abiCtorProjectionSourceModule
          abiCtorProjectionSourceFunction []
          [.localGet x, .localGet y,
            .call (.runtime
              (.allocCtor pairInfo #[.tobject, .tobject] .object))] =
        .ok [.localGet 0, .localGet 1, .call 2] := by
    have xFound :
        findFVar? (abiCtorProjectionSourceFunction.params.toList ++
          abiCtorProjectionSourceFunction.locals.toList) x = some 0 := by
      cbv
    have yFound :
        findFVar? (abiCtorProjectionSourceFunction.params.toList ++
          abiCtorProjectionSourceFunction.locals.toList) y = some 1 := by
      cbv
    have callFound :
        callIndex? abiCtorProjectionSourceModule
          (.runtime (.allocCtor pairInfo #[.tobject, .tobject] .object)) =
            some 2 := by
      cbv
    simp [instructions, instruction, xFound, yFound, callFound]
    rfl
  have adaptedR :
      instructions abiCtorProjectionSourceModule
          abiCtorProjectionSourceFunction []
          [.localGet p, .call (.runtime (.objectProj 0 .tobject))] =
        .ok [.localGet 2, .call 3] := by
    have pFound :
        findFVar? (abiCtorProjectionSourceFunction.params.toList ++
          abiCtorProjectionSourceFunction.locals.toList) p = some 2 := by
      cbv
    have callFound :
        callIndex? abiCtorProjectionSourceModule
          (.runtime (.objectProj 0 .tobject)) = some 3 := by
      cbv
    simp [instructions, instruction, pFound, callFound]
    rfl

  have stepX := letStepSimulates_naturalLiteral
    (context := abiCtorProjectionContext)
    (sourceFunction := abiCtorProjectionSourceFunction)
    (module := abiCtorProjectionAdaptedModule.wasmModule)
    (hostEnv := abiCtorProjectionResolvedHosts.env)
    (spec := abiCtorProjectionResolvedHosts.spec)
    (id := 0) (imp := abiCtorProjectionImport 0)
    (decl := abiCtorProjectionDeclX) (sourceEnv := [])
    (initial := abiCtorProjectionInitialStore)
    (locals := abiCtorProjectionMainFunction.toLocals [])
    (updated := abiCtorProjectionLocalsX) (resultIndex := 0)
    (value := 7) (after := abiCtorProjectionHandlesX) (handle := 1)
    rfl abiCtorProjectionInitialState_related
    (by cbv) (by cbv)
    abiCtorProjectionImport0_found abiCtorProjectionHostsSatisfy
    (by cbv) contract0 (by cbv) (by cbv)
    (by simpa [abiCtorProjectionLiteral7] using abiCtorProjectionEncodeX)
    abiCtorProjectionSetX
  have relatedX :
      StateRelated abiCtorProjectionSourceFunction {}
        abiCtorProjectionEnvX abiCtorProjectionStoreX
        abiCtorProjectionLocalsX := by
    simpa [abiCtorProjectionEnvX, abiCtorProjectionStoreX,
      abiCtorProjectionLiteral7, abiCtorProjectionDeclX, letDecl]
      using stepX.2.2.1

  have stepY := letStepSimulates_naturalLiteral
    (context := abiCtorProjectionContext)
    (sourceFunction := abiCtorProjectionSourceFunction)
    (module := abiCtorProjectionAdaptedModule.wasmModule)
    (hostEnv := abiCtorProjectionResolvedHosts.env)
    (spec := abiCtorProjectionResolvedHosts.spec)
    (id := 1) (imp := abiCtorProjectionImport 1)
    (decl := abiCtorProjectionDeclY) (sourceEnv := abiCtorProjectionEnvX)
    (initial := abiCtorProjectionStoreX) (locals := abiCtorProjectionLocalsX)
    (updated := abiCtorProjectionLocalsY) (resultIndex := 1)
    (value := 8) (after := abiCtorProjectionHandlesY) (handle := 2)
    rfl relatedX (by cbv) (by cbv)
    abiCtorProjectionImport1_found abiCtorProjectionHostsSatisfy
    (by cbv) contract1 (by cbv) (by cbv)
    (by simpa [abiCtorProjectionLiteral8] using abiCtorProjectionEncodeY)
    abiCtorProjectionSetY
  have relatedY :
      StateRelated abiCtorProjectionSourceFunction {}
        abiCtorProjectionEnvY abiCtorProjectionStoreY
        abiCtorProjectionLocalsY := by
    simpa [abiCtorProjectionEnvY, abiCtorProjectionStoreY,
      abiCtorProjectionLiteral8, abiCtorProjectionDeclY, letDecl]
      using stepY.2.2.1

  have stepP := letStepSimulates_constructor
    (context := abiCtorProjectionContext)
    (sourceFunction := abiCtorProjectionSourceFunction)
    (module := abiCtorProjectionAdaptedModule.wasmModule)
    (hostEnv := abiCtorProjectionResolvedHosts.env)
    (spec := abiCtorProjectionResolvedHosts.spec)
    (id := 2) (imp := abiCtorProjectionImport 2)
    (decl := abiCtorProjectionDeclP) (info := pairInfo)
    (args := #[.fvar x, .fvar y]) (sourceEnv := abiCtorProjectionEnvY)
    (initial := abiCtorProjectionStoreY) (locals := abiCtorProjectionLocalsY)
    (updated := abiCtorProjectionLocalsP) (indices := [0, 1])
    (physicalArgs := [.i32 1, .i32 2])
    (semanticArgs := #[abiCtorProjectionValue7, abiCtorProjectionValue8])
    (nextRuntime := abiCtorProjectionRuntime)
    (sourceValue := abiCtorProjectionPairValue) (resultIndex := 2)
    (fieldKinds := #[.tobject, .tobject]) (resultKind := .object)
    (after := abiCtorProjectionHandlesP) (handle := 3)
    rfl abiCtorProjectionArgumentsEvaluated abiCtorProjectionAllocated relatedY
    (by cbv) (by cbv) (.cons rfl (.cons rfl .nil))
    abiCtorProjectionImport2_found abiCtorProjectionHostsSatisfy
    (by cbv) contract2 (by cbv) (by cbv)
    abiCtorProjectionConstructorDecoded rfl abiCtorProjectionEncodeP
    abiCtorProjectionSetP
  have relatedP :
      StateRelated abiCtorProjectionSourceFunction abiCtorProjectionRuntime
        abiCtorProjectionEnvP abiCtorProjectionStoreP
        abiCtorProjectionLocalsP := by
    simpa [abiCtorProjectionEnvP, abiCtorProjectionStoreP,
      abiCtorProjectionDeclP, letDecl] using stepP.2.2.1

  have stepR := letStepSimulates_objectProjection
    (context := abiCtorProjectionContext)
    (sourceFunction := abiCtorProjectionSourceFunction)
    (module := abiCtorProjectionAdaptedModule.wasmModule)
    (hostEnv := abiCtorProjectionResolvedHosts.env)
    (spec := abiCtorProjectionResolvedHosts.spec)
    (id := 3) (imp := abiCtorProjectionImport 3)
    (decl := abiCtorProjectionDeclR) (sourceEnv := abiCtorProjectionEnvP)
    (index := 0) (objectId := p) (initial := abiCtorProjectionStoreP)
    (locals := abiCtorProjectionLocalsP) (updated := abiCtorProjectionLocalsR)
    (objectIndex := 2) (resultIndex := 3) (objectHandle := 3)
    (sourceObject := abiCtorProjectionPairValue)
    (sourceValue := abiCtorProjectionValue7) (resultKind := .tobject)
    (after := abiCtorProjectionHandlesP) (resultHandle := 1)
    rfl abiCtorProjectionObjectLookup abiCtorProjectionProjected relatedP
    (by cbv) (by cbv) (by cbv)
    abiCtorProjectionImport3_found abiCtorProjectionHostsSatisfy
    (by cbv) contract3 (by cbv) (by cbv)
    abiCtorProjectionObjectDecoded rfl abiCtorProjectionEncodeR
    abiCtorProjectionSetR
  have relatedR :
      StateRelated abiCtorProjectionSourceFunction abiCtorProjectionRuntime
        abiCtorProjectionEnvR abiCtorProjectionStoreR
        abiCtorProjectionLocalsR := by
    simpa [abiCtorProjectionEnvR, abiCtorProjectionStoreR,
      abiCtorProjectionStoreP, abiCtorProjectionDeclR, letDecl,
      successfulHostStore]
      using stepR.2.2.1
  rw [abiCtorProjectionMain_body]
  simp only [abiCtorProjectionCode]
  apply CodeSimulation.letValue abiCtorProjectionCompileX adaptedX
    (by cbv) stepX
  apply CodeSimulation.letValue abiCtorProjectionCompileY adaptedY
    (by cbv) stepY
  apply CodeSimulation.letValue abiCtorProjectionCompileP adaptedP
    (by cbv) stepP
  apply CodeSimulation.letValue abiCtorProjectionCompileR adaptedR
    (by cbv) stepR
  apply CodeSimulation.ret abiCtorProjectionGetR
    (by cbv) (by cbv)
    (lookup_bind_self abiCtorProjectionEnvP r abiCtorProjectionValue7)
    relatedR

/-- The local judgment is derived uniformly from the simulation certificate. -/
theorem abiCtorProjectionMain_codeWP :
    CodeWP abiCtorProjectionContext abiCtorProjectionSourceModule
      abiCtorProjectionSourceFunction []
      abiCtorProjectionAdaptedModule.wasmModule
      abiCtorProjectionResolvedHosts.env
      {} [] abiCtorProjectionCode abiCtorProjectionMainFunction.body
      abiCtorProjectionInitialStore
      (abiCtorProjectionMainFunction.toLocals []) []
      (ReturnPost abiCtorProjectionRuntime abiCtorProjectionValue7 .tobject []) :=
  abiCtorProjectionMain_simulation.toCodeWP

theorem abiCtorProjectionObservation_related :
    compareObservations
        (ReturnedObservation abiCtorProjectionRuntime abiCtorProjectionValue7)
        (.returned abiCtorProjectionValue7 abiCtorProjectionRuntime) =
      .related
        (ReturnedObservation abiCtorProjectionRuntime abiCtorProjectionValue7)
        (.returned abiCtorProjectionValue7 abiCtorProjectionRuntime) := by
  unfold compareObservations ReturnedObservation
  simp only [TargetObservation.toSource?]
  have noDifferences :
      observationDifferences
          { outcome := .returned abiCtorProjectionValue7
            heap := abiCtorProjectionRuntime.heap
            world := abiCtorProjectionRuntime.world
            trace := abiCtorProjectionRuntime.trace }
          { outcome := .returned abiCtorProjectionValue7
            heap := abiCtorProjectionRuntime.heap
            world := abiCtorProjectionRuntime.world
            trace := abiCtorProjectionRuntime.trace } = #[] := by
    cbv
  rw [noDifferences]
  rfl

/-- The generic W4 theorem simultaneously closes source and target execution. -/
theorem abiCtorProjectionMain_correct :
    CodeEvaluates abiCtorProjectionContext {} [] abiCtorProjectionCode
        abiCtorProjectionRuntime abiCtorProjectionValue7 ∧
      ExportTerminatesWith abiCtorProjectionResolvedHosts.env
        abiCtorProjectionAdaptedModule.wasmModule "main"
        abiCtorProjectionInitialStore []
        (RelatedPost #[.tobject]
          (ReturnedObservation abiCtorProjectionRuntime
            abiCtorProjectionValue7)) := by
  apply abiCtorProjectionSupportedExport.correct_of_simulation
    abiCtorProjectionObservation_related
  · simpa [abiCtorProjectionSupportedExport, abiCtorProjectionInitialStore] using
      abiCtorProjectionMain_simulation
  · simp [abiCtorProjectionSupportedExport]

/--
End-to-end W3/W4 theorem for the generated constructor/projection fixture.
The actual adapted `main` export terminates with an observation related to the
source pair allocation followed by projection of its first field.
-/
theorem abiCtorProjectionMain_export_correct :
    ExportTerminatesWith abiCtorProjectionResolvedHosts.env
      abiCtorProjectionAdaptedModule.wasmModule "main"
      abiCtorProjectionInitialStore []
      (RelatedPost #[.tobject]
        (ReturnedObservation abiCtorProjectionRuntime
          abiCtorProjectionValue7)) :=
  abiCtorProjectionMain_correct.2

/-- Successful source evaluation follows from the same induction certificate. -/
theorem abiCtorProjectionMain_source_evaluates :
    CodeEvaluates abiCtorProjectionContext {} [] abiCtorProjectionCode
      abiCtorProjectionRuntime abiCtorProjectionValue7 :=
  abiCtorProjectionMain_correct.1

/-- Executable-source and exported-target correctness from one certificate. -/
theorem abiCtorProjectionMain_exec_correct (externals : ExternalImpl) :
    ExecEvaluates externals
        (sourceCodeState abiCtorProjectionContext {} [] abiCtorProjectionCode)
        (ReturnedObservation abiCtorProjectionRuntime
          abiCtorProjectionValue7) ∧
      ExportTerminatesWith abiCtorProjectionResolvedHosts.env
        abiCtorProjectionAdaptedModule.wasmModule "main"
        abiCtorProjectionInitialStore []
        (RelatedPost #[.tobject]
          (ReturnedObservation abiCtorProjectionRuntime
            abiCtorProjectionValue7)) := by
  apply abiCtorProjectionSupportedExport.execCorrect_of_simulation
    abiCtorProjectionObservation_related
  · simpa [abiCtorProjectionSupportedExport, abiCtorProjectionInitialStore] using
      abiCtorProjectionMain_simulation
  · simp [abiCtorProjectionSupportedExport]

end FirTalos.Correctness
