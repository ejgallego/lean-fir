import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.NatFragmentAcceptance
import FirBlueprint.Targets.CoreFragmentLowering

/-! Kernel-checked artifacts for the two exports of the unified showcase. -/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.Examples
open private showcaseDecl factorialDecl natImport from FirBlueprint.Targets.UnifiedFragmentAcceptance
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.Examples
namespace ShowcaseCompiler
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local cbv_eval] compileCodeCore.eq_def

private def mainRow : { fn : Function //
    lowerDeclWithClosureCandidates showcaseProgram #[] none showcaseDecl = .ok (some fn) } :=
  ⟨_, by conv_lhs => cbv; rfl⟩

private def factorialRow : { fn : Function //
    lowerDeclWithClosureCandidates showcaseProgram #[] none factorialDecl = .ok (some fn) } :=
  ⟨_, by conv_lhs => cbv; rfl⟩

/-- The runtime import order is determined by the two compiler-produced instruction lists. -/
private def opRows : { ops : Array RuntimeOp // collectRuntimeOps #[mainRow.1, factorialRow.1] = ops } :=
  ⟨_, by
    conv_lhs =>
      simp only [mainRow, factorialRow, collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
        List.foldl_cons, List.foldl_nil, collectInstruction, Std.HashSet.contains_emptyWithCapacity]
      cbv⟩

-- Keep external names symbolic until checking their printed import identities.
section
attribute [local cbv_opaque] Lean.Name.toString

private def generated : { mod : Fir.Wasm.Module // lowerSupported showcaseProgram = .ok mod } :=
  ⟨_, by
    rw [lowerSupported, unifiedValidateSupported showcaseAdmitted]
    simp only [lower, lowerWithClosureTargetFilter, unifiedCacheEmpty showcaseAdmitted, Option.map_none]
    rw [show (showcaseProgram.decls.filterMapM (lowerDeclWithClosureCandidates showcaseProgram #[] none)) =
        .ok #[mainRow.1, factorialRow.1] by
      change ([showcaseDecl, natImport ``Nat.decEq _, factorialDecl, natImport ``Nat.mul _,
        natImport ``Nat.sub _].toArray.filterMapM _) = _
      rw [List.filterMapM_toArray]
      simp [List.filterMapM_cons, mainRow.2, factorialRow.2, show ∀ n t,
        lowerDeclWithClosureCandidates showcaseProgram #[] none (natImport n t) = .ok none from fun _ _ => rfl,
        Bind.bind, Except.bind, pure, Except.pure]]
    simp only [Bind.bind, Except.bind]
    rw [opRows.2]
    have wf : opRows.1.all RuntimeOp.abiWellFormed = true := by decide +kernel
    simp only [wf, ↓reduceIte, pure, Except.pure]
    conv_lhs =>
      pattern Array.filterMapM ..
      cbv⟩

end

open private validateModuleShapeWithIndex validateFunctionWithIndex validateLazyCacheInitializers
  firstDuplicateIndexed? from Fir.Wasm.Validate
open private FirBlueprint.Targets.CoreFragment.arrayForM_ok from FirBlueprint.Targets.CoreFragmentLowering
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance

private abbrev sym := generated.1
private theorem funcs : sym.functions = #[mainRow.1, factorialRow.1] := rfl
private theorem ops : sym.runtimeOperations = opRows.1 := rfl
private theorem fnUnique : firstDuplicateIndexed? (sym.functions.map Function.name) = none := by cbv
private theorem keyUnique : firstDuplicateIndexed? (sym.imports.map (·.key)) = none := by cbv

open private externalPrinted from FirBlueprint.Targets.UnifiedFragmentAcceptance

attribute [local cbv_opaque] Lean.Name.toString in
private theorem impUnique : firstDuplicateIndexed? (sym.imports.map fun i => (i.moduleName, i.itemName)) = none := by
  apply noDuplicate
  conv =>
    pattern Array.toList _
    cbv
  simp only [show (``Nat.decEq : Name).toString = "Nat.decEq" from externalPrinted (.nat .eq),
    show (``Nat.mul : Name).toString = "Nat.mul" from externalPrinted (.nat .mul),
    show (``Nat.sub : Name).toString = "Nat.sub" from externalPrinted (.nat .sub)]
  decide +kernel

private theorem declUnique : firstDuplicateIndexed?
    (sym.imports.filterMap (·.declaration?) ++ sym.functions.map Function.name) = none := by cbv
private theorem exportUnique : firstDuplicateIndexed? sym.exports = none := by cbv

private theorem prefixOk : validateImportPrefix (sym.runtimeOperations.mapIdx runtimeImport).toList
    sym.imports.toList 0 = .ok () := by cbv
private theorem operationsOk : validateOperations sym.runtimeOperations.toList 0 = .ok () := by cbv

private theorem order : (sym.runtimeOperations == collectRuntimeOps sym.functions) = true := by
  rw [funcs, opRows.2, ops]
  exact BEq.rfl

private theorem shape : validateModuleShape sym = .ok () := by
  have dispatch : sym.closureDispatch = #[] := rfl
  have descriptors : sym.closureDescriptors = #[] := rfl
  have memory : sym.memory = none := rfl
  have segments : sym.dataSegments = #[] := rfl
  have init : sym.initializers = #[] := rfl
  have globals : sym.globals = #[] := rfl
  simp only [validateModuleShape, validateModuleShapeWithIndex, fnUnique, dispatch,
    descriptors, keyUnique, impUnique, declUnique, exportUnique, order, operationsOk, prefixOk,
    memory, segments, init, globals,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    show firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn sym.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    cbv
  simp only
  conv_lhs =>
    pattern (forIn sym.exports PUnit.unit _ : Except SymbolicError PUnit)
    cbv
  rfl

private theorem validated (h : validateModuleShape sym = .ok ()) : validateModule sym = .ok () := by
  have mainValid : validateFunctionWithIndex sym.checkIndex sym mainRow.1 = .ok () := by cbv
  have facValid : validateFunctionWithIndex sym.checkIndex sym factorialRow.1 = .ok () := by cbv
  have lazy : validateLazyCacheInitializers sym = .ok () := by cbv
  unfold validateModuleShape at h
  simp only [validateModule, h, lazy, Bind.bind, Except.bind]
  apply FirBlueprint.Targets.CoreFragment.arrayForM_ok
  intro fn member
  rw [funcs] at member
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact mainValid
  · exact facValid

open private resolveImports from FirTalos.ConcreteResolver

private theorem adapted (valid : validateModule sym = .ok ()) : ∃ t, FirTalos.adapt sym = .ok t := by
  simp only [FirTalos.adapt, valid, pure, Except.pure, Bind.bind, Except.bind]
  conv =>
    pattern List.mapM ..
    cbv
  simp only
  conv =>
    pattern Wasm.Module.validate _
    cbv
  exact ⟨_, rfl⟩

private theorem resolved (valid : validateModule sym = .ok ()) : ∃ hosts, resolveHosts sym = .ok hosts := by
  simp only [resolveHosts, valid, pure, Except.pure, Bind.bind, Except.bind]
  generalize eq : resolveImports 0 sym.imports.toList = found
  cases found with
  | ok hs => exact ⟨_, rfl⟩
  | error error =>
    have ok : (resolveImports 0 sym.imports.toList).isOk = true := by cbv
    rw [eq] at ok
    contradiction

end ShowcaseCompiler

/-- Both the recursive factorial and the mixed-ABI entry are exports of the
same lowered module. Its symbolic and physical validators and its host
resolver all succeed. -/
theorem showcaseCompilerAcceptance :
    ∃ symbolic target hosts, lowerSupported showcaseProgram = .ok symbolic ∧
      validateModule symbolic = .ok () ∧ FirTalos.adapt symbolic = .ok target ∧
      resolveHosts symbolic = .ok hosts := by
  have valid := ShowcaseCompiler.validated ShowcaseCompiler.shape
  obtain ⟨target, adapted⟩ := ShowcaseCompiler.adapted valid
  obtain ⟨hosts, resolved⟩ := ShowcaseCompiler.resolved valid
  exact ⟨_, target, hosts, ShowcaseCompiler.generated.2, valid, adapted, resolved⟩

end FirBlueprint.Targets.UnifiedFragment.Examples
