import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralCases
import FirTalos.HostedExternalServiceBridge
import FirTalos.HostedInitialStore

/-!
# Initialization for a regular hosted entry

Initialize a regular public function with an arbitrary collection of
internal cache slots. The instance image provides the initial heap and
the restored cache values. A single result is required, including the
erased result lane. A void function has no result lane.

The contract proof at the end consumes these facts, the general frame
cases and the actual host service. It requires agreement of the compiled
symbolic module with the direct lowering. Rewritten exports and tail
calls are treated separately.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Fir.Compiler.Primitives (MemRel hostHeapRel hostMapped)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private hostedLookupExport_source_fields from FirTalos.HostedBackend
open private validateFunction_checked from FirTalos.HostedDirectCall
open private genuineCaches_of_persistentPreserved from FirTalos.HostedBalancedRC
open private declarationNames_nodup from Fir.Wasm.Validate

/-! ## Non-Void Result-Kind Soundness (Including `ty = .erased`) -/

/-- Generalizes `lowerDeclWithClosureCandidates_resultKind_sound` to every non-`.void`
return type `ty` (including `ty = .erased`, which lowers to `fn.results = #[.erased]`). -/
theorem lowerDeclWithClosureCandidates_resultKind_sound_not_void
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function} {ty : ImpureType}
    (isCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hLower : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn)) :
    ∃ kRet, fn.results = #[kRet] ∧
      ∀ ky v, kRet.leanCompatible ky = true → v.matchesType ty = true → ValueMatchesKind ky v := by
  by_cases hErased : ty = .erased
  · subst ty
    obtain ⟨_, _, _, _, results, _, _, _, _, hRes, _, _, hFnRes, _, _⟩ :=
      Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode hLower
    have hAbi : Fir.Wasm.abiKind? decl.type = .ok (some .erased) := by
      simpa [Fir.Wasm.impureTypeToAbiKind?] using
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type .erased hTy
    have hEff : Fir.Wasm.effectiveDeclarationResultKind? decl = some .erased := by
      simp [Fir.Wasm.effectiveDeclarationResultKind?, hAbi]
    rw [hEff] at hRes
    have hFnResEq : fn.results = #[.erased] := hFnRes.trans hRes
    refine ⟨.erased, hFnResEq, ?_⟩
    intro ky v hCompat hMatch
    have hVMEr : ValueMatchesKind .erased v :=
      valueMatchesKind_of_matchesType (ty := .erased) (k := .erased) rfl hMatch
    exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp hVMEr
  · exact lowerDeclWithClosureCandidates_resultKind_sound isCode hTy ⟨hErased, hNotVoid⟩ hLower

/-! ## Entry Hygiene Helper -/

private theorem entry_binderNamesUnique
    {mod : Spec.Module} {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {input : SourceInput}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hDeclMem : decl ∈ mod.program.decls)
    (isCode : decl.value = .code body)
    (hBindEntry : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse) :
    ImpureHygiene.BinderNamesUnique
      ((entryScope decl input ty).env.map Prod.fst ++
        (entryScope decl input ty).joins.map Prod.fst ++
        ImpureHygiene.codeBinders body) := by
  have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
    (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
  have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
  simp only [ImpureHygiene.declBinders, isCode] at hBNU
  have hSz : input.args.size = decl.params.size := (Spec.RC.bindParams_typed hBindEntry).1.symm
  have hMapRev : ((Spec.RC.pairs decl.params.toList input.args.toList).reverse.map Prod.fst).Perm
      (ImpureHygiene.paramIds decl.params) := by
    rw [List.map_reverse]
    have hMapP : (Spec.RC.pairs decl.params.toList input.args.toList).map Prod.fst =
        decl.params.toList.map (·.fvarId) := by
      have hLen0 : input.args.toList.length = decl.params.toList.length := by simpa using hSz
      generalize decl.params.toList = qs at hLen0 ⊢
      generalize input.args.toList = vs at hLen0 ⊢
      induction qs generalizing vs with
      | nil => cases vs <;> simp [Spec.RC.pairs] at hLen0 ⊢
      | cons q qs' ih =>
          cases vs with
          | nil => simp at hLen0
          | cons v vs' =>
              have hSub : vs'.length = qs'.length := by simpa using hLen0
              simpa [Spec.RC.pairs] using ih vs' hSub
    rw [hMapP]
    exact List.reverse_perm _
  have hPermAll : ((Spec.RC.pairs decl.params.toList input.args.toList).reverse.map Prod.fst ++
      ImpureHygiene.codeBinders body).Perm
      (ImpureHygiene.paramIds decl.params ++ ImpureHygiene.codeBinders body) :=
    hMapRev.append_right _
  have hNd : ((ImpureHygiene.paramIds decl.params ++ ImpureHygiene.codeBinders body).map (·.name)).Nodup :=
    List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hBNU)
  have hNd' : (((Spec.RC.pairs decl.params.toList input.args.toList).reverse.map Prod.fst ++
      ImpureHygiene.codeBinders body).map (·.name)).Nodup :=
    (hPermAll.map (·.name)).nodup_iff.mpr hNd
  simpa [entryScope, ImpureHygiene.BinderNamesUnique] using
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hNd')

/-! ## General Initial `SimStateRel` Constructors -/

/-- **Core general initial `SimStateRel` constructor (`mkInitialSimState_of_row`):**
Constructs `SimStateRel` at `(n = 2, time = 0)` for any regular `.code` entry
(`ty ≠ .void`) whose symbolic function row `fnSym ∈ art.symbolic.functions` is
directly lowered by `lowerDeclWithClosureCandidates mod.program caches closureCands decl`.
Works polymorphically over `{reuse : FirTalos.Concrete.Hosting}`, arbitrary `caches`, arbitrary `closureCands`,
arbitrary `art.symbolic.initializers`, arbitrary `CustomFrame`, and arbitrary `budgetGuard`. -/
theorem mkInitialSimState_of_row {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {fnSym : Fir.Wasm.Function}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hFnMem : fnSym ∈ art.symbolic.functions)
    (hLower : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fnSym))
    (translated : FirTalos.function art.symbolic fnSym = .ok f)
    (tablesEq : tables = ClosureTables.ofModule art.symbolic)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse tables) am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art caches)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) := by
  have hCheckedMod := (accepted_start accepted).1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨d', lookup, inputs⟩ := hEntryArgs.params
  rw [found] at lookup; cases lookup
  obtain ⟨t', result, entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result; cases result
  have hUnique := checkedModule_declarationParams_nodup hCheckedMod found
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have hNodup := validateFunction_localsNodup hValidatedMod hFnMem
  obtain ⟨retKind, hResults, hRetSound⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound_not_void isCode repr hNotVoid hLower
  obtain ⟨order, compiled⟩ := regular_lower hUnique isCode hLower
  obtain ⟨locImage⟩ := entry_locals (ty := ty) order hUnique inputs hArgs translated
  have hTypedDecl := (Spec.checkModule_sound hCheckedMod).typed.declarations decl hDeclMem
  obtain ⟨_, g0, _, _, hChk0⟩ := hTypedDecl
  rw [isCode] at hChk0
  have hBindEntry : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse :=
    inputs.bind
  have hKS : KindSound
      (fnSym.params.toList ++ fnSym.locals.toList)
      (entryScope decl input ty) :=
    lowerDeclWithClosureCandidates_param_kindSound hUnique isCode hLower hBindEntry
  have hProgEq : ∃ codeProg,
      instructions art.symbolic fnSym [] fnSym.body = .ok codeProg ∧
      f.body = codeProg ++ functionTerminal art.symbolic fnSym := by
    unfold FirTalos.function at translated
    cases hP : instructions art.symbolic fnSym [] fnSym.body with
    | error _ => simp [hP, Bind.bind, Except.bind] at translated
    | ok codeProg =>
        simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at translated
        exact ⟨codeProg, rfl, by rw [← translated]⟩
  obtain ⟨codeProg, hEmitted, hBodyEq⟩ := hProgEq
  obtain ⟨initFlow, hValFlow⟩ : ∃ flow,
      checkInstructions (fnCheckContextWithLabels art.symbolic fnSym []) (some [])
        fnSym.body = .ok flow :=
    validateFunction_checked hValidatedMod hFnMem
  have hEntryHyg := entry_binderNamesUnique (ty := ty) hCheckedMod hDeclMem isCode hBindEntry
  let store0 := initializeInstance art init (services.externals tgt)
  have hHeapEq : store0.host.runtime.heap = init.state.mem :=
    initializeInstance_heap art init (services.externals tgt)
  have hWorldEq : store0.host.runtime.world = init.world :=
    initializeInstance_world art init (services.externals tgt)
  have hTraceEq : store0.host.runtime.trace = #[] :=
    initializeInstance_trace art init (services.externals tgt)
  have hDescEq : store0.host.closureDescriptors = tables.descriptors := by
    rw [tablesEq]
    exact initializeInstance_closureDescriptors art init (services.externals tgt)
  have hReady0 : clearFailure store0 = store0 :=
    clearFailure_of_failure_none image.initialReady
  have hTarget0 : atTime
      (returnMachine (readInstance art init) (services.trap tgt)
        art.adapted.wasmModule hosts.env)
      (entryFrame store0 f init) 0 =
      .inr ⟨store0, .running (entryLocals f init)
        (codeProg ++ functionTerminal art.symbolic fnSym),
        [] ++ []⟩ := by
    simp [atTime_zero, entryFrame, entryLocals, hBodyEq]
  have hTrace0 : TraceRel Eq
      (store0.host.runtime.trace.filterMap (services.observe tgt))
      (publicObservedTrace mod input.rt.trace) := by
    rw [hTraceEq, hTrace]
    refine ⟨by simp [publicObservedTrace, Spec.publicTrace], fun i hi => ?_⟩
    simp at hi
  have hWorld0 : store0.host.runtime.world = input.rt.world :=
    hWorldEq.trans hWorld
  have hHiddenWorld0 : ∀ (i : Nat), i ≤ store0.host.runtime.trace.size →
      (∀ j, i ≤ j → (hj : j < store0.host.runtime.trace.size) →
        services.observe tgt store0.host.runtime.trace[j] = none) →
      (match i with
       | 0 => init.world
       | k + 1 =>
         match store0.host.runtime.trace[k]? with
         | some e => e.worldAfter
         | none => init.world) = store0.host.runtime.world := by
    intro i hi _
    have hSz0 : store0.host.runtime.trace.size = 0 := by rw [hTraceEq]; rfl
    have hI0 : i = 0 := by omega
    subst i
    exact hWorldEq.symm
  have hHeap0 : MemRel reuse tables input.rt.heap store0.host.runtime.heap am0 := by
    rw [hHeapEq]; exact related.heap
  have hCharge0 : budgetGuard → WithinBudget init.state.mem input.rt →
      WithinBudget store0.host.runtime.heap input.rt := by
    intro _; rw [hHeapEq]; exact id
  exact ⟨
    { n := 2, time := 0
      decl := decl, declBody := body, fn := fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := initFlow
      sc := entryScope decl input ty, body := body, sFrames := [], rt := input.rt
      am := am0, store := store0, ls := entryLocals f init
      code := fnSym.body, prog := codeProg
      outer := functionTerminal art.symbolic fnSym
      curLabels := [], restWasm := []
      resTy := ty, retKind := retKind
      declMem := hDeclMem, declCode := isCode, lowered := hLower, results := hResults
      bodySub := .refl body, checkCode := ⟨g0, hChk0⟩
      declTy := repr, resEq := rfl, retSound := hRetSound
      compiled := compiled, emitted := hEmitted, validated := hValFlow, nodup := hNodup
      image := locImage, emptyStack := rfl, kindSound := hKS, hygiene := hEntryHyg
      labelStack := .nil, stackRel := .nil
      sourceAt := entered
      traceRel := hTrace0, worldEq := hWorld0, hiddenWorld := hHiddenWorld0, cachesRel := image
      cacheLayout := rows.withPolicy noGround
      genuineLift := fun hGen hP => genuineCaches_of_persistentPreserved hOwned.heap hGen rfl hP
      amExt := .refl am0, heapRel := hHeap0, descriptors := hDescEq
      ready := hReady0, chargeKeep := hCharge0, targetAt := hTarget0 }⟩

/-- **Direct general replacement for `HostedGeneralSimulationWitness.mkInitialSimState`:**
Takes `GeneralInternalFuncEntry mod art caches closureCands decl body` with arbitrary
`caches`, `closureCands`, `art.symbolic.initializers`, `{reuse : FirTalos.Concrete.Hosting}`, `CustomFrame`,
and `budgetGuard` (NO `hNoInit`, NO `#[]`/`none` restrictions, NO `ty ≠ .erased` needed!). -/
theorem mkInitialSimState_general {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {expSym : HostedExport}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hEntry : GeneralInternalFuncEntry mod art caches closureCands decl body)
    (hSameSym : expSym.symbolicFunction = hEntry.fnSym)
    (translated : FirTalos.function art.symbolic expSym.symbolicFunction = .ok f)
    (tablesEq : tables = ClosureTables.ofModule art.symbolic)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse tables) am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art caches)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) :=
  mkInitialSimState_of_row accepted noGround found regular isCode repr hNotVoid
    (hSameSym ▸ Array.mem_of_getElem? hEntry.symAt)
    (hSameSym ▸ hEntry.lowered)
    translated tablesEq hTrace hEntryArgs hOwned hWorld related hArgs rows image

/-- **Compiled-artifact drop-in for `general_meetsContract.initAndObs` (`mkInitialSimState_of_compiled`):**
Automatically derives `art.exportSymbol.symbolicFunction ∈ art.artifact.symbolic.functions`
and `FirTalos.function ... = .ok f` from `art : CompiledArtifact FirTalos.hostedBackend ...`
and `hSelected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f`. -/
theorem mkInitialSimState_of_compiled {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hLowerDirect : lowerDeclWithClosureCandidates mod.program caches closureCands decl =
      .ok (some art.exportSymbol.symbolicFunction))
    (hSelected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art.artifact caches)
    (image : InstanceImage art.artifact init am0 input.rt.globals
      (initializeInstance art.artifact init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init) reuse) := by
  obtain ⟨_, _, f', hSel', hTrans'⟩ := compiled_function art
  have hFEq : f' = f := Option.some.inj (hSel'.symm.trans hSelected)
  subst hFEq
  obtain ⟨_, _, hAtSym, _, _, _⟩ := hostedLookupExport_source_fields art.exported
  have hFnMem : art.exportSymbol.symbolicFunction ∈ art.artifact.symbolic.functions :=
    Array.mem_of_getElem? hAtSym
  exact mkInitialSimState_of_row accepted noGround found regular isCode repr hNotVoid
    hFnMem hLowerDirect hTrans' rfl hTrace hEntryArgs hOwned hWorld related hArgs rows image

/-- Exact `GeneralInternalFuncEntry` specialization of `mkInitialSimState_of_compiled`. -/
theorem mkInitialSimState_of_compiled_entry {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hEntry : GeneralInternalFuncEntry mod art.artifact caches closureCands decl body)
    (hSameSym : art.exportSymbol.symbolicFunction = hEntry.fnSym)
    (hSelected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art.artifact caches)
    (image : InstanceImage art.artifact init am0 input.rt.globals
      (initializeInstance art.artifact init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
      hosts services oracle tgt caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init) reuse) :=
  mkInitialSimState_of_compiled art accepted noGround found regular isCode repr hNotVoid
    (hSameSym ▸ hEntry.lowered) hSelected hTrace hEntryArgs hOwned hWorld related hArgs rows image

/-- **Uncached, unchanged-row compiled entry (`mkInitialSimState_of_uncached_noSelfTail`):**
Given `art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry`,
`accepted`, `noGround`, and ONLY:
- `regular : (mod.metaOf entry).initClass = .regular`,
- `hUncached : entry ∉ cachedDeclarationNames mod.program`,
- `hNotVoid : ∀ decl ty, mod.program.findDecl? entry = some decl → ImpureType.ofExpr? decl.type = some ty → ty ≠ .void`,
- `hUnchanged : ∀ decl raw, mod.program.findDecl? entry = some decl → lowerDecl mod.program (cachedDeclarationNames mod.program) decl = .ok (some raw) → (Fir.Wasm.Emit.TailCall.rewriteFunction raw).1 = raw`,
derives `decl`, `body`, `ty`, direct lowering, `translated`, and `SimStateRel` at
`caches = cachedDeclarationNames mod.program` and `closureCands = none`. -/
theorem mkInitialSimState_of_uncached_noSelfTail {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (regular : (mod.metaOf entry).initClass = .regular)
    (hUncached : entry ∉ cachedDeclarationNames mod.program)
    (hNotVoid : ∀ decl ty, mod.program.findDecl? entry = some decl →
      ImpureType.ofExpr? decl.type = some ty → ty ≠ .void)
    (hUnchanged : ∀ decl raw, mod.program.findDecl? entry = some decl →
      lowerDecl mod.program (cachedDeclarationNames mod.program) decl = .ok (some raw) →
      (Fir.Wasm.Emit.TailCall.rewriteFunction raw).1 = raw)
    (hSelected : art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art.artifact (cachedDeclarationNames mod.program))
    (image : InstanceImage art.artifact init am0 input.rt.globals
      (initializeInstance art.artifact init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
      hosts services oracle tgt (cachedDeclarationNames mod.program) none
      CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init) reuse) := by
  have hChecked := (accepted_start accepted).1
  obtain ⟨_, decl, raw, hFound, hLowerRaw, hExportEq⟩ := hostedCompiled_origin art hChecked
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFound
  obtain ⟨ty, _, hTy, _, _⟩ := (Spec.checkModule_sound hChecked).typed.declarations decl hDeclMem
  cases hVal : decl.value with
  | extern _ =>
      simp only [lowerDecl, lowerDeclWithClosureCandidates, hVal, pure, Except.pure,
        Except.ok.injEq] at hLowerRaw
      cases hLowerRaw
  | code body =>
      have hSymEq : art.exportSymbol.symbolicFunction = raw :=
        (hExportEq hUncached).trans (hUnchanged decl raw hFound hLowerRaw)
      exact mkInitialSimState_of_compiled art accepted noGround hFound regular hVal hTy
        (hNotVoid decl ty hFound hTy) (hSymEq ▸ hLowerRaw) hSelected hTrace hEntryArgs hOwned
        hWorld related hArgs rows image

/-! ## Pre-Tail-Call Lowering Entry & `generalFrameV2` / `general_meetsContract` Composition -/

/-- **Pre-tail-call raw lowering entry (`mkInitialSimState_of_lower`):**
Constructs `SimStateRel` directly from `hLower : lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic`
for any regular `.code` entry (`ty ≠ .void`) whose export points to the lowered function row
(matching `generalFrameV2_openStepObligations` in `HostedGeneralCases.lean`). -/
theorem mkInitialSimState_of_lower {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {expSym : HostedExport}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hExpAt : art.symbolic.functions[expSym.sourceIndex]? = some expSym.symbolicFunction)
    (hExpName : expSym.symbolicFunction.name = entry)
    (hSelected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) := by
  have hChecked := (accepted_start accepted).1
  have hValid := adapt_source_valid art.adaptedFromSource
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hDeclName : decl.name = entry := by
    simpa [Program.findDecl?] using Array.find?_some found
  obtain ⟨hEntry⟩ := internalFuncEntry_of_lower (art := art) hChecked hLower hValid
    hDeclMem isCode repr hNotVoid
  have hFindName : art.symbolic.functions.findIdx? (·.name == entry) = some hEntry.idx := by
    simpa [hDeclName] using hEntry.findIdx
  have hIdxEq : expSym.sourceIndex = hEntry.idx := by
    have hNodupFn : (art.symbolic.functions.toList.map (·.name)).Nodup := by
      have hDeclNd := declarationNames_nodup hValid
      rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
      exact hDeclNd.2.1
    obtain ⟨hLtExp, hValExp⟩ := Array.getElem?_eq_some_iff.mp hExpAt
    obtain ⟨hLtEnt, hValEnt⟩ := Array.getElem?_eq_some_iff.mp hEntry.symAt
    have hMapExp : (art.symbolic.functions.toList.map (·.name))[expSym.sourceIndex]? = some entry := by
      rw [List.getElem?_map, Array.getElem?_toList, hExpAt]
      simp [hExpName]
    have hMapEnt : (art.symbolic.functions.toList.map (·.name))[hEntry.idx]? = some entry := by
      rw [List.getElem?_map, Array.getElem?_toList, hEntry.symAt]
      simp [hEntry.nameEq, hDeclName]
    have hLtMapExp : expSym.sourceIndex < (art.symbolic.functions.toList.map (·.name)).length := by
      simpa using hLtExp
    have hLtMapEnt : hEntry.idx < (art.symbolic.functions.toList.map (·.name)).length := by
      simpa using hLtEnt
    have hEqElem : (art.symbolic.functions.toList.map (·.name))[expSym.sourceIndex]'hLtMapExp =
        (art.symbolic.functions.toList.map (·.name))[hEntry.idx]'hLtMapEnt := by
      have h1 : (art.symbolic.functions.toList.map (·.name))[expSym.sourceIndex]'hLtMapExp = entry :=
        Option.some.inj ((List.getElem?_eq_getElem hLtMapExp).symm.trans hMapExp)
      have h2 : (art.symbolic.functions.toList.map (·.name))[hEntry.idx]'hLtMapEnt = entry :=
        Option.some.inj ((List.getElem?_eq_getElem hLtMapEnt).symm.trans hMapEnt)
      exact h1.trans h2.symm
    exact (List.Nodup.getElem_inj_iff hNodupFn).mp hEqElem
  have hSameSym : expSym.symbolicFunction = hEntry.fnSym := by
    rw [hIdxEq] at hExpAt
    exact Option.some.inj (hExpAt.symm.trans hEntry.symAt)
  have hFEq : f = hEntry.fWasm := by
    rw [hIdxEq] at hSelected
    exact Option.some.inj (hSelected.symm.trans hEntry.funcAt)
  subst hFEq
  exact mkInitialSimState_general accepted noGround found regular isCode repr hNotVoid
    hEntry hSameSym (hSameSym ▸ hEntry.adaptedFn) rfl hTrace hEntryArgs hOwned hWorld
    related hArgs rows image

/-- **Combined `(SimStateRel, OpenStepObligations)` producer for `GeneralFrameV2`:**
Combines `mkInitialSimState_of_lower` with `generalFrameV2_openStepObligations` in ONE
call. The remaining callback is the external service step. -/
theorem generalFrameV2_entry_and_openStepObligations {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {expSym : HostedExport}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (hExpAt : art.symbolic.functions[expSym.sourceIndex]? = some expSym.symbolicFunction)
    (hExpName : expSym.symbolicFunction.name = entry)
    (hSelected : art.adapted.wasmModule.funcs[expSym.sourceIndex]? = some f)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args)
    (rows : CacheRows mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (externalCall : ∀ (st : SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
        hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0
        (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st)) :
    Nonempty (SimStateRel mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) ∧
    Nonempty (OpenStepObligations mod entry art (ClosureTables.ofModule art.symbolic)
      hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) :=
  ⟨mkInitialSimState_of_lower hLower accepted noGround found regular isCode repr hNotVoid
    hExpAt hExpName hSelected hTrace hEntryArgs hOwned hWorld related hArgs rows image,
   ⟨generalFrameV2_openStepObligations hLower (adapt_source_valid art.adaptedFromSource)
    accepted admissible resolved hEntryArgs hOwned externalCall⟩⟩

/-- Both allocator modes run the same checked service. On a regular
entry with an unchanged lowering, no target-step cases remain to be supplied
by the caller. Live fields at source host calls, source faults, and repeated
ground evaluation remain explicit conditions. -/
theorem generalFrameV2_compiled_meetsContract {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {oracle : Spec.ExternalOracle .bits32}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program none = .ok art.artifact.symbolic)
    (accepted : Accepted mod entry)
    (noGround : NoSimpleGround mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (hNotVoid : ty ≠ .void)
    (tgt : TargetOracle)
    (relatedHost : OracleRel mod
      (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) oracle tgt)
    (fields : ∀ {srcOracle : Spec.ExternalOracle .bits32} {src : SourceInput},
      Spec.ExternalOracle.Admissible mod srcOracle →
      OracleRel mod (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) srcOracle tgt →
      src.rt.trace = #[] →
      Spec.EntryArgs mod entry src.args src.base →
      Spec.Owned mod (Spec.start mod entry src.args src.rt) [] Spec.noSlots src.base →
      ExternalFieldsLive mod entry srcOracle src)
    (noExhaustOnSourceFault :
      ∀ {srcOracle : Spec.ExternalOracle .bits32} {src : SourceInput} {dst : TargetInit}
        {faultN : Nat} {faultTr : Array (Spec.Event .bits32)}
        {tr : Array Observed} {w : Nat} {ev : ExhaustionWitness},
        Spec.ExternalOracle.Admissible mod srcOracle →
        Frugal mod (hostHeapRel reuse (ClosureTables.ofModule art.artifact.symbolic)) srcOracle tgt →
        WithinCharge dst.state.mem src.rt.heap →
        SmallRun mod srcOracle entry src →
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) srcOracle
          (Spec.start mod entry src.args src.rt) faultN = .inl (.goesWrong faultTr) →
        ¬ (hostedModelIn reuse hostedServices).Behaves tgt art.artifact art.exportSymbol dst (.exhausted tr w ev)) :
    MeetsContract (hostedModelIn reuse hostedServices) art oracle tgt := by
  obtain ⟨_, _, hExpAt, _, _, hExpName⟩ := hostedLookupExport_source_fields art.exported
  exact general_meetsContract (reuse := reuse)
    (caches := cachedDeclarationNames mod.program) (closureCands := none)
    (CustomFrame := GeneralFrameV2 mod art.artifact (cachedDeclarationNames mod.program) none)
    art accepted noGround admissible hostedServices tgt relatedHost
    (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
    noExhaustOnSourceFault
    (fun hRes srcOracle input init am0 f hNoGround hAdm hHost hSel hTr hArgs hOwn hW hRel hAR rows image =>
      generalFrameV2_entry_and_openStepObligations (closureTargets? := none)
        hLower accepted hNoGround hAdm hRes found regular isCode repr hNotVoid
        hExpAt hExpName hSel hTr hArgs hOwn hW hRel hAR rows image
        (hostedServices_externalCall_obligation art accepted hAdm hRes
          (fun h ext => GeneralFrameV2.mono h ext) hArgs hOwn hHost (fun h => h)
          (fields hAdm hHost hTr hArgs hOwn)))

end FirTalos.HostedSteps
