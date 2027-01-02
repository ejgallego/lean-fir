module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.RoutedLayout
public import FirTalos.Binary.ExternalNameFinish
public import FirTalos.Binary.CoreHelperStays
import all Fir.Wasm.Emit.ResidentPanicReport
import all FirTalos.Binary.CoreHelperStays
import all FirTalos.Binary.GetTagPlacement

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Routed

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports
open FirTalos.Renaming
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)

/-- A prepared module's initializer names are either source definitions or
source externals. Hierarchical external names cannot be flat linker helpers. -/
theorem prepared_initializer_not_helper_hier {m : Mod}
    (valid : validateModule (BinaryNames.prepare m) = .ok ())
    (hier : ∀ n ∈ Renaming.externals m, ¬FirTalos.Binary.ExternalNames.Flat n)
    {x : Name} (mem : x ∈ (BinaryNames.prepare m).initializers) : ¬Helper x := by
  obtain ⟨_, signature⟩ := Renaming.initializers_known valid x (by simpa using mem)
  have declared := Renaming.declared_of_signature signature
  rcases List.mem_append.mp declared with external | definition
  · have known : x ∈ Renaming.externals m := by
      rw [Renaming.prepare_eq, Renaming.externals_ren] at external
      exact external
    intro helper
    obtain ⟨s, eq, _⟩ := helper
    exact (hier x known) ⟨s, eq⟩
  · unfold Renaming.defined at definition
    rw [BinaryNames.prepare_definitions] at definition
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp definition
    exact FirTalos.Binary.CompiledEntry.binaryName_not_helper n

end FirTalos.Routed

namespace FirTalos.Linker

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Binary.HelperExports
open FirTalos.Renaming
open private compiled_plan from FirTalos.Binary.GetTagPlacement
open private installFunctions_preserves_ops from FirTalos.Binary.CoreHelperStays
open private installPanic_facts buildPanicFunction_facts installPanic_import_mem_of_nonRuntime
  installPanic_preserves_nonPanic_import array_mapM_mem_of_mem from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic buildPanicFunction)

private theorem initializer_params_empty {m : Mod} (valid : Fir.Wasm.validateModule m = .ok ())
    {x : Name} {sig : Fir.Wasm.Signature}
    (mem : x ∈ m.initializers) (hSig : m.callSignature? (.declaration x) = some sig) :
    sig.params = #[] := by
  have hValid := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at hValid
  have hDecl := (Array.all_eq_true'.mp hValid.2) x mem
  have hPair : sig.params = #[] ∧ sig.results.size = 1 := by
    simpa [hSig] using hDecl
  exact hPair.1

private theorem install_shape_general {m p : Mod} {d : ResidentPanicReport.Descriptor}
    {config : ResidentPanicReport.Config}
    (valid : Fir.Wasm.validateModule m = .ok ())
    (ok : ResidentPanicReport.installFunctions config m = .ok (p, d)) :
    ∃ extra : List Fir.Wasm.Function,
      (∀ x, x ∈ p.functions.toList.map (·.name) ++ p.imports.toList.filterMap (·.declaration?) ↔
        x ∈ m.functions.toList.map (·.name) ++ m.imports.toList.filterMap (·.declaration?) ∨
        x ∈ [ResidentPanicReport.appendName, ResidentPanicReport.resetName]) ∧
      p.initializers = m.initializers ∧
      (∀ name kind, Fir.Wasm.RuntimeOp.cacheSet name kind ∈ m.runtimeOperations →
        Fir.Wasm.RuntimeOp.cacheSet name kind ∈ p.runtimeOperations) ∧
      p.functions.toList = m.functions.toList ++ extra ∧
      (∀ g ∈ extra, g.name ∉ m.initializers ∨
        g.name ∈ [ResidentPanicReport.appendName, ResidentPanicReport.resetName]) := by
  have hOps := (installFunctions_preserves_ops valid ok).1
  unfold ResidentPanicReport.installFunctions at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  split at ok
  · dsimp only at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨desc, _, ok⟩ := bind_ok ok
    obtain ⟨m1, hPan, ok⟩ := bind_ok ok
    obtain ⟨res, hVal, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same hVal
    obtain ⟨_, hInit, _, _, _, _, _, added, hFns, _, hAdded⟩ := installPanic_facts hPan
    have hUsedPan : ∀ x,
        x ∈ m1.functions.toList.map (·.name) ++ m1.imports.toList.filterMap (·.declaration?) ↔
        x ∈ m.functions.toList.map (·.name) ++ m.imports.toList.filterMap (·.declaration?) := by
      intro x
      constructor
      · intro hx
        simp only [List.mem_append, List.mem_map, List.mem_filterMap, Array.mem_toList_iff] at hx ⊢
        rcases hx with ⟨f, hf, rfl⟩ | ⟨imp, hImp, hDecl⟩
        · rw [hFns] at hf
          rcases Array.mem_append.mp hf with hOld | hNew
          · exact .inl ⟨f, hOld, rfl⟩
          · obtain ⟨imp, hImpM, _, hBuild⟩ := hAdded f hNew
            obtain ⟨nm, hDecl, hFnNm, _⟩ := buildPanicFunction_facts hBuild
            exact .inr ⟨imp, hImpM, by rw [hFnNm]; exact hDecl⟩
        · have hOpNone : imp.operation?.isNone = true := by
            cases hK : imp.key <;> simp [Fir.Wasm.Import.declaration?, Fir.Wasm.Import.operation?, hK] at hDecl ⊢
          exact .inr ⟨imp, (installPanic_import_mem_of_nonRuntime hPan hImp hOpNone).1, hDecl⟩
      · intro hx
        simp only [List.mem_append, List.mem_map, List.mem_filterMap, Array.mem_toList_iff] at hx ⊢
        rcases hx with ⟨f, hf, rfl⟩ | ⟨imp, hImp, hDecl⟩
        · exact .inl ⟨f, by rw [hFns]; exact Array.mem_append_left _ hf, rfl⟩
        · by_cases hIsPan : ResidentPanicReport.isPanicImport imp = true
          · have hHasFn : ∃ f ∈ added, f.name = x := by
              unfold installPanic at hPan
              have hFiltMem : imp ∈ m.imports.filter ResidentPanicReport.isPanicImport :=
                Array.mem_filter.mpr ⟨hImp, hIsPan⟩
              have hNotEmpty : (m.imports.filter ResidentPanicReport.isPanicImport).isEmpty = false := by
                rw [Array.isEmpty_eq_false_iff_exists_mem]; exact ⟨imp, hFiltMem⟩
              simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hPan
              cases hMap : (m.imports.filter ResidentPanicReport.isPanicImport).mapM buildPanicFunction with
              | error _ => rw [hMap] at hPan; cases hPan
              | ok pFns =>
                rw [hMap] at hPan
                simp only [pure, Except.pure, Except.ok.injEq] at hPan
                have hEqA : pFns = added := by
                  have hList := congrArg (fun mod => mod.functions.toList) hPan
                  rw [hFns] at hList
                  simpa [Array.toList_append] using hList
                subst hEqA
                obtain ⟨_, hFwd⟩ := array_mapM_mem_of_mem hMap
                obtain ⟨f, hfMem, hBuild⟩ := hFwd imp hFiltMem
                obtain ⟨nm, hDecl', hFnNm, _⟩ := buildPanicFunction_facts hBuild
                exact ⟨f, hfMem, hFnNm.trans (Option.some.inj (hDecl'.symm.trans hDecl))⟩
            obtain ⟨f, hfAdded, rfl⟩ := hHasFn
            exact .inl ⟨f, by rw [hFns]; exact Array.mem_append_right _ hfAdded, rfl⟩
          · have hNotPan : ResidentPanicReport.isPanicImport imp = false :=
              Bool.eq_false_iff.mpr hIsPan
            have hOpNone : imp.operation?.isNone = true := by
              cases hK : imp.key <;> simp [Fir.Wasm.Import.declaration?, Fir.Wasm.Import.operation?, hK] at hDecl ⊢
            exact .inr ⟨imp, installPanic_preserves_nonPanic_import hPan hImp hOpNone hNotPan, hDecl⟩
    refine ⟨added.toList ++ [ResidentPanicReport.appendFunction d, ResidentPanicReport.resetFunction d],
      ?_, hInit, fun name kind mem => hOps (.cacheSet name kind) mem,
      by simp [hFns, Array.toList_append], ?_⟩
    · intro x
      have hP := hUsedPan x
      simp only [Array.toList_append, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hP ⊢
      simp only [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction]
      tauto
    · intro g hg
      rcases List.mem_append.mp hg with hAdd | hRep
      · left
        intro hMemInit
        obtain ⟨imp, hImpM, _, hBuild⟩ := hAdded g (Array.mem_toList_iff.mp hAdd)
        obtain ⟨nm, hDecl, hFnNm, _, hNonEmpty, _⟩ := buildPanicFunction_facts hBuild
        have hCallSig := Renaming.signature_external valid hImpM hDecl
        have hEmpty := initializer_params_empty valid (hFnNm ▸ hMemInit) hCallSig
        simp [hEmpty] at hNonEmpty
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hRep
        rcases hRep with rfl | rfl <;> simp [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok

/-- The routed front layout also holds when every source external has a
hierarchical name, including when a hierarchical panic-core alias is installed. -/
theorem compiled_routed_hier {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {R : Mod}
    (ok : compileBinaryArtifact p entries = .ok art)
    (hier : ∀ n ∈ Renaming.externals art.source,
      ¬FirTalos.Binary.ExternalNames.Flat n)
    (routed : CachedExport.route (BinaryNames.prepare art.source)
      (entries.map binaryName) = .ok R) :
    ∃ pMod d s Rp, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
        (BinaryNames.prepare art.source) = .ok (pMod, d) ∧
      Front (artifactFrontPolicy art entries) pMod s ∧
      RoutedOf (artifactFrontPolicy art entries) pMod Rp ∧
      (∀ f ∈ R.functions, f ∈ Rp.functions) ∧
      Rp.initializers = R.initializers := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  obtain ⟨pMod, d, s, out, install, front, _⟩ := compiled_plan ok
  obtain ⟨extra, used, inits, cacheSets, funs, extraQuiet⟩ := install_shape_general valid install
  have reserved : ∀ x ∈ [ResidentPanicReport.appendName, ResidentPanicReport.resetName] ++
      ResidentLinker.allocatorExports.toList,
      x ∉ (BinaryNames.prepare art.source).initializers := by
    intro x member initialized
    have notHelper := Routed.prepared_initializer_not_helper_hier valid hier initialized
    rcases List.mem_append.mp member with report | allocator
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at report
      rcases report with rfl | rfl <;> apply notHelper <;> helper
    · simp only [ResidentLinker.allocatorExports, List.mem_cons,
        List.not_mem_nil, or_false] at allocator
      rcases allocator with rfl | rfl | rfl | rfl <;> apply notHelper <;> helper
  obtain ⟨Rp, routedPrepared, sub, initializersSame⟩ := Routed.route_wide_flex
    (more := ResidentLinker.allocatorExports.push ResidentPanicReport.resetName)
    used inits cacheSets funs
    (fun y hy x => by
      have hPl := Routed.report_plain d
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hPl (ResidentPanicReport.appendFunction d) (by simp) x
      · exact hPl (ResidentPanicReport.resetFunction d) (by simp) x)
    (fun g mem => by
      rcases extraQuiet g mem with hNotInit | hRep
      · exact hNotInit
      · exact reserved g.name (List.mem_append_left _ hRep))
    (fun x mem => reserved x (by
      rcases Array.mem_push.mp mem with old | rfl
      · simp [old]
      · simp))
    routed
  refine ⟨pMod, d, s, Rp, install, front, ?_, sub, initializersSame⟩
  have routeNames : (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName =
      entries.map binaryName ++ ResidentLinker.allocatorExports.push ResidentPanicReport.resetName := by
    simp
  show CachedExport.route pMod
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName) = .ok Rp
  rw [routeNames]
  exact routedPrepared

end FirTalos.Linker
