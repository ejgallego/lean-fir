module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedProtocolRegular
import all Fir.Wasm.Validate
import all FirTalos.HostedDirectCall
import all FirTalos.HostedGeneralEntry
import all FirTalos.HostedProtocolRegular
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedProtocolCold

/-!
# Void-returning public entries and unified hosted protocol contract

Eliminates the non-void ABI restriction (`result : (art.abi : HostedAbi).results ≠ []`)
from `HostedProtocolRegular.compiled_meetsContract_of_nonvoid_protocol`.

1. `mkInitialSimState_of_void_row`: constructs an initial `SimStateRel` for any
   regular `.code` entry whose source return type is `.void` (using the weakened
   `SimStateRel.results : resTy ≠ .void → fn.results = #[retKind]` and dummy
   `retKind := .erased`, for which `retSound` holds since `.erased` is the unique
   source value matching `.void`).
2. `slotted_implies_nonvoid`: every slotted compiled entry (`entry ∈ instanceSlots`)
   has a validated singleton-result cache initializer signature, hence cannot have
   source return type `.void`.
3. `compiled_meetsContract_of_void_regular`: proves `MeetsContract` for any
   regular `.void`-returning hosted export across export routing, tail elimination,
   and both `Hosting` modes.
4. `compiled_meetsContract_of_protocol`: unifies regular (void and non-void) and
   requested slotted `closedLazy` entries under one theorem with NO
   `(art.abi : HostedAbi).results ≠ []` hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace FirTalos.TailCallRefinement FirTalos.ExportRoutingRefinement

open private entry_binderNamesUnique from FirTalos.HostedGeneralEntry
open private validateFunction_checked from FirTalos.HostedDirectCall
open private genuineCaches_of_persistentPreserved from FirTalos.HostedBalancedRC
open private declarationNames_nodup from Fir.Wasm.Validate
open private routed_artN_facts routed_artN_protocolBehaves_iff routed_artN_cacheRows
  routed_artN_instanceImage routed_openStepObligations from FirTalos.HostedProtocolCold
open private regular_row from FirTalos.HostedProtocolRegular

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {reuse : FirTalos.Concrete.Hosting}

/-! ## 1. Initial `SimStateRel` for a `.void`-Returning Regular Entry -/

/-- Only `.erased` matches `ImpureType.void` in `Spec.Value.matchesType`. -/
private theorem value_eq_erased_of_matchesType_void {v : Spec.Value .bits32}
    (h : v.matchesType .void = true) : v = .erased := by
  cases v with
  | erased => rfl
  | object ref => cases ref <;> cases h
  | scalar _ => cases h

/-- Construct `SimStateRel` at `(n = 2, time = 0)` for any regular `.code` entry
with source return type `.void`. Uses dummy `retKind := .erased`; `results` is
vacuous for `.void`, and `retSound` holds because `.erased` is the unique value
matching `.void`. Note that by `SimStateRel.return_not_void`, a validated lowered
`.void` function can never execute `.return x`. -/
theorem mkInitialSimState_of_void_row {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code}
    {art : HostedArtifact} {fnSym : Fir.Wasm.Function}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some .void)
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
    (layout : CacheLayout mod art caches)
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt))) :
    Nonempty (SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) := by
  have hCheckedMod := accepted.start.1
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
  have hRetSound : ∀ ky v, AbiKind.erased.leanCompatible ky = true →
      v.matchesType .void = true → ValueMatchesKind ky v := by
    intro ky v hCompat hMatch
    rw [value_eq_erased_of_matchesType_void hMatch]
    exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp rfl
  obtain ⟨order, compiled⟩ := regular_lower hUnique isCode hLower
  obtain ⟨locImage⟩ := entry_locals (ty := .void) order hUnique inputs hArgs translated
  have hTypedDecl := (Spec.checkModule_sound hCheckedMod).typed.declarations decl hDeclMem
  obtain ⟨_, g0, _, _, hChk0⟩ := hTypedDecl
  rw [isCode] at hChk0
  have hBindEntry : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse :=
    inputs.bind
  have hKS : KindSound
      (fnSym.params.toList ++ fnSym.locals.toList)
      (entryScope decl input .void) :=
    lowerDeclWithClosureCandidates_param_kindSound hUnique isCode hLower (accepted.entry_unrefined found) hBindEntry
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
  have hEntryHyg := entry_binderNamesUnique (ty := .void) hCheckedMod hDeclMem isCode hBindEntry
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
  have hCharge0 : budgetGuard → ∀ {extra}, WithinReserve extra init.state.mem input.rt →
      WithinReserve extra store0.host.runtime.heap input.rt := by
    intro _ extra; rw [hHeapEq]; exact id
  exact ⟨
    { n := 2, time := 0
      decl := decl, declBody := body, fn := fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := initFlow
      sc := entryScope decl input .void, body := body, sFrames := [], rt := input.rt
      am := am0, store := store0, ls := entryLocals f init
      code := fnSym.body, prog := codeProg
      outer := functionTerminal art.symbolic fnSym
      curLabels := [], restWasm := []
      resTy := .void, retKind := .erased
      declMem := hDeclMem, declCode := isCode, lowered := hLower
      results := fun h => absurd rfl h
      bodySub := .refl body, checkCode := ⟨g0, hChk0⟩
      declTy := repr, resEq := rfl, retSound := hRetSound
      compiled := compiled, emitted := hEmitted, validated := hValFlow, nodup := hNodup
      image := locImage, emptyStack := rfl, kindSound := hKS, hygiene := hEntryHyg
      labelStack := .nil, stackRel := .nil
      sourceAt := entered
      traceRel := hTrace0, worldEq := hWorld0, hiddenWorld := hHiddenWorld0, cachesRel := image
      cacheLayout := layout
      genuineLift := fun hGen hP => genuineCaches_of_persistentPreserved hOwned.heap hGen rfl hP
      amExt := .refl am0, heapRel := hHeap0, descriptors := hDescEq
      ready := hReady0
      idle := (initializeInstance_closures art init _).1
      dispatch := (initializeInstance_closures art init _).2.trans (congrArg _ tablesEq.symm)
      chargeKeep := hCharge0, targetAt := hTarget0 }⟩

/-! ## 2. Slotted Initializers Cannot Be `.void` -/

/-- A compiled entry that has an instance cache slot (`entry ∈ instanceSlots art.artifact`)
necessarily has a singleton-result validated initializer signature and therefore
cannot have source return type `.void`. -/
theorem slotted_implies_nonvoid
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (slotted : entry ∈ instanceSlots art.artifact) :
    ty ≠ .void := by
  have checked := accepted.start.1
  have hValid := adapt_source_valid art.artifact.adaptedFromSource
  have hMemInit : entry ∈ art.artifact.symbolic.initializers.toList := by
    unfold instanceSlots at slotted
    rwa [cacheDeclarationNames art.artifact] at slotted
  obtain ⟨kind, hInitKind⟩ := Fir.Wasm.initializerResultKind_of_validateModule hValid hMemInit
  obtain ⟨⟨idx, fn, hAt, hName, _, _, hAbiEq⟩, _⟩ := hostedCompiled_origin art checked
  have hDeclNd := declarationNames_nodup hValid
  rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
  have hFnMem : fn ∈ art.artifact.symbolic.functions := Array.mem_of_getElem? hAt
  have hNoImp : art.artifact.symbolic.imports.find? (fun imp => imp.declaration? == some entry) = none := by
    rw [Array.find?_eq_none]
    intro imp hImpMem
    by_contra hTrue
    have hMatch : imp.declaration? = some entry := by simpa using hTrue
    have hInImp : entry ∈ art.artifact.symbolic.imports.toList.filterMap (·.declaration?) :=
      List.mem_filterMap.mpr ⟨imp, Array.mem_toList_iff.mpr hImpMem, hMatch⟩
    have hInFn : entry ∈ art.artifact.symbolic.functions.toList.map (·.name) :=
      List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hFnMem, hName⟩
    exact hDeclNd.2.2 entry hInImp entry hInFn rfl
  have hFindFn : art.artifact.symbolic.functions.find? (·.name == entry) = some fn := by
    rw [← Array.find?_toList]
    cases hF : art.artifact.symbolic.functions.toList.find? (·.name == entry) with
    | none =>
        have hAll := List.find?_eq_none.mp hF fn (Array.mem_toList_iff.mpr hFnMem)
        simp [hName] at hAll
    | some fn' =>
        have hMem' : fn' ∈ art.artifact.symbolic.functions.toList := List.mem_of_find?_eq_some hF
        have hName' : fn'.name = entry := by simpa using List.find?_some hF
        obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hMem'
        obtain ⟨i2, hi2, hEq2⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr hFnMem)
        have hIdxEq : i1 = i2 := by
          have hMapEq : (art.artifact.symbolic.functions.toList.map (·.name))[i1]'(by simpa using hi1) =
              (art.artifact.symbolic.functions.toList.map (·.name))[i2]'(by simpa using hi2) := by
            simp only [List.getElem_map, hName', hEq2, hName]
          exact Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hDeclNd.2.1)
            (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ := ⟨i2, by simpa using hi2⟩) hMapEq)
        subst hIdxEq
        rw [hEq2]
  have hSigEq : art.artifact.symbolic.callSignature? (.declaration entry) = some fn.signature := by
    simp [Fir.Wasm.Module.callSignature?, hNoImp, hFindFn]
  rw [hSigEq] at hInitKind
  have hResNonempty : (symbolicFunctionAbi fn).results ≠ [] := by
    intro hEmpty
    have hFnEmpty : fn.results = #[] := by
      have hLen : fn.results.toList.length = 0 := by
        simpa [symbolicFunctionAbi] using congrArg List.length hEmpty
      exact Array.eq_empty_of_size_eq_zero (by simpa using hLen)
    simp [Function.signature, hFnEmpty] at hInitKind
  obtain ⟨d', _, t', found', _, repr', hNeVoid⟩ :=
    compiled_nonvoid_entry art accepted hAbiEq hResNonempty
  rw [found] at found'; cases found'
  rw [repr] at repr'; cases repr'
  exact hNeVoid

/-! ## 3. Void-Returning Regular Protocol Contract -/

/-- Prepare the lowered row and restored instance once for both simulation runs
of a regular `.void`-returning export. -/
private theorem void_regular_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some .void)
    (m : Fir.Wasm.Module) (pre : AdaptedModule)
    (lower : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (input : SourceInput) (init : TargetInit)
    (legal : LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
      ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    (∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (fun _ _ _ => True) b s) ∧
    ((hostedModelIn reuse hostedServices).FitsHeadroom art.artifact src tgt mod entry input init →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev)) := by
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lower
  obtain ⟨mid, adapted⟩ :=
    adapt_routed_of_compiled art accepted.start.1 m n lower order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  have uncached := CacheArity.regular_not_cached mod entry accepted.start.1 found regular
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  let exp : HostedExport := { art.exportSymbol with symbolicFunction := sym }
  obtain ⟨_, tables, _, slots, resolveEq, _⟩ :=
    routed_artN_facts (reuse := reuse) art order layout adapted init (hostedServices.externals tgt)
  obtain ⟨hosts, resolvedM⟩ := resolveHostsIn_of_lowerProgram reuse
    (Spec.checkModule_sound accepted.start.1).typed lower valid
  have resolved : FirTalos.Concrete.resolveHostsIn reuse before.symbolic = .ok hosts :=
    resolveEq.trans resolvedM
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel reuse (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have runs (b : TargetBehavior) :=
    (routed_artN_protocolBehaves_iff (reuse := reuse) art order layout adapted
      hostedServices tgt init exp rfl b).mp
  let frame := GeneralFrameV2 mod before (cachedDeclarationNames mod.program) none
  have ready (oracle : Spec.ExternalOracle .bits32) (guard : Prop) :=
    mkInitialSimState_of_void_row (art := before) (hosts := hosts) (services := hostedServices)
      (oracle := oracle) (tgt := tgt) (CustomFrame := frame) (budgetGuard := guard)
      accepted found regular code repr mem lowered translated rfl
      legal.trace legal.args legal.owned world relN args cache imageN
  constructor
  · intro b run
    have hostN : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using relatedHost
    have legalN : LegalInput mod entry (instanceSlots before) src
        (MemRel reuse (ClosureTables.ofModule before.symbolic)) HostedAbiMatches art.abi input := by
      rw [slots, tables]
      exact legal
    obtain ⟨st⟩ := ready src False
    let steps := routed_openStepObligations (reuse := reuse) (budgetGuard := False)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted closures admissible resolved legal.args legal.owned hostN (fun h => h.elim)
    obtain ⟨s, source, refines⟩ := general_refines_artifact before exp art.abi
      accepted admissible resolved selected hostedServices tgt
      (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
      legalN relN imageN.initialReady st steps (runs b run)
    refine ⟨s, source, ?_⟩
    rw [tables] at refines
    cases b <;> cases s <;> first | exact refines | exact ⟨trivial, refines.2⟩
  · rintro ⟨within, _, host, frugal, small⟩ tr w ev run
    have hostN : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using host.related.paid
    have budgetN : PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using frugal.paid
    obtain ⟨st⟩ := ready src True
    let steps := routed_openStepObligations (reuse := reuse) (budgetGuard := True)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted closures host.admissible resolved legal.args legal.owned hostN (fun _ => budgetN)
    exact general_noExhaustion before exp accepted host.admissible resolved selected
      hostedServices tgt legal.trace legal.args legal.owned trivial within small
      imageN.initialReady st steps (runs _ run)

/-- Regular `.void`-returning hosted exports after export routing and tail
elimination, across both `Hosting` modes. -/
theorem compiled_meetsContract_of_void_regular
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some .void)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  have both := void_regular_protocol art src tgt accepted closures admissible relatedHost
    found regular code repr
  exact FirTalos.ExportRoutingRefinement.compiled_meetsContract_of_protocol
    art src tgt (fun _ _ _ _ => True)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).1)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).2)

/-! ## 4. Unified Protocol Contract (Eliminating `(art.abi : HostedAbi).results ≠ []`) -/

/-- A compiled hosted export always comes from a `.code` declaration with a
classified source return type (void or non-void). -/
private theorem compiled_code_entry
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    ∃ d b t, mod.program.findDecl? entry = some d ∧ d.value = .code b ∧
      ImpureType.ofExpr? d.type = some t := by
  have checked := accepted.start.1
  obtain ⟨_, d, _, found, made, _⟩ := hostedCompiled_origin h checked
  have member : d ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨t, _, repr, _⟩ := (Spec.checkModule_sound checked).typed.declarations d member
  cases code : d.value with
  | extern _ =>
      simp only [lowerDecl, lowerDeclWithClosureCandidates, code, pure, Except.pure,
        Except.ok.injEq] at made
      cases made
  | code body =>
      exact ⟨d, body, t, found, code, repr⟩

/-- **Unified hosted protocol contract (`compiled_meetsContract_of_protocol`):**
Covers EVERY regular export (including `.void`-returning exports!) and EVERY
requested slotted `closedLazy` export, across BOTH `Hosting` modes (`.frontier`
and `.lists guard`), with NO `(art.abi : HostedAbi).results ≠ []` hypothesis. -/
theorem compiled_meetsContract_of_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (covered : (mod.metaOf entry).initClass = .regular ∨
      (entry ∈ entries ∧ entry ∈ instanceSlots art.artifact))
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
  by_cases hVoid : t = .void
  · subst hVoid
    rcases covered with hReg | ⟨_, hSlotted⟩
    · exact compiled_meetsContract_of_void_regular art src tgt accepted closures admissible
        relatedHost found hReg code repr
    · exact absurd rfl (slotted_implies_nonvoid art accepted found repr hSlotted)
  · cases empty : d.params.isEmpty with
    | false =>
        exact compiled_meetsContract_of_regular_protocol art src tgt accepted closures admissible
          relatedHost found (regular_of_nonempty_params accepted found empty) code repr hVoid
    | true =>
        have nullary : d.params = #[] := by simpa using empty
        obtain ⟨_, kind, _⟩ := accepted_nullary_entry_facts accepted found nullary
        obtain ⟨request, slotted⟩ := covered.resolve_left (by
          intro eq
          rw [eq] at kind
          simp at kind)
        exact compiled_meetsContract_of_closedLazy_cold_full art src tgt request accepted closures
          admissible relatedHost slotted found nullary repr (kind.imp_right (·.1)) code hVoid

end FirTalos.HostedSteps
