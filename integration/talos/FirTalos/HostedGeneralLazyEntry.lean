import Batteries.Tactic.OpenPrivate
import FirTalos.ExportRoutingRefinementCache
import FirTalos.HostedGeneralCases
import FirTalos.HostedInitialStore

/-!
# Public calls to a routed lazy initializer

A hit returns the cached value directly. A miss reaches the private
evaluator with a cache publication frame. The dispatch theorems below
combine these cases for either allocator. The cold case requires the
evaluator row and step obligations on the same artifact as the guard.
Applying the general simulation to the plain lowering also requires a
transfer from that protocol to the public export.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Compiler.Primitives (MemRel)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open FirTalos.ExportRoutingRefinement

/-! ## Source Entry Facts for Tier-1 Accepted `closedLazy` Declarations -/

/-- For any accepted nullary declaration, the ownership check guarantees:
`mod.initOrder = []`, the entry is either `.simpleGround` or non-eager `.closedLazy`,
and its definition is `.code body` (nullary `.extern` entries are rejected). -/
theorem accepted_nullary_entry_facts
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[]) :
    mod.initOrder = [] ∧
    ((mod.metaOf entry).initClass = .simpleGround ∨
      ((mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)) ∧
    ∃ body, decl.value = .code body :=
  WideCheck.wide_nullary accepted.1 found nullary

private theorem entryArgs_empty_of_nullary
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {input : SourceInput}
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base) :
    input.args = #[] := by
  obtain ⟨d', hLook, hInputs⟩ := entryArgs.params
  rw [found] at hLook
  cases hLook
  have hSize : input.args.size = 0 := by
    have hLen := hInputs.length
    simpa [nullary] using hLen.symm
  exact Array.eq_empty_of_size_eq_zero hSize

/-- Source warm cache hit for a public nullary (`.simpleGround` or `.closedLazy`) entry: in two steps,
`Spec.start` returns the cached value `v` with unchanged `input.rt` and empty frames
(for arbitrary result type `evalTy` — scalar, object, tagged, or erased). -/
theorem source_closedLazy_hit_atTwo
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {evalTy : ImpureType}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput} {v : Spec.Value .bits32}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (hit : input.rt.globals.lookup entry = some v) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.ret v, [], input.rt⟩ := by
  have hArgsEmpty := entryArgs_empty_of_nullary found nullary entryArgs
  have hStep1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 1 = .inr ⟨.call entry #[], [], input.rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      accepted.start.2, hArgsEmpty,
      Bind.bind, Except.bind, pure, Except.pure]
  have hStep2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry #[], [], input.rt⟩ = .inr ⟨.ret v, [], input.rt⟩ := by
    rcases lazy with hGr | hLz
    · simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, hGr, hit,
        Spec.bindParams, Spec.need, Spec.ensure, Bind.bind, Except.bind,
        pure, Except.pure]
    · simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, hLz, hit,
        Spec.bindParams, Spec.need, Spec.ensure, Bind.bind, Except.bind,
        pure, Except.pure]
  rw [Spec.atTime, hStep1]
  exact hStep2

/-- Source cold cache miss for a public nullary (`.simpleGround` or `.closedLazy`) entry: in two steps,
`Spec.start` enters the evaluator body `body` with empty environment, expected
result type `some evalTy`, and the top-level publication frame `[.cache entry]`. -/
theorem source_closedLazy_miss_atTwo
    {mod : Spec.Module} {entry : Name} {decl : Spec.Decl} {body : Spec.Code}
    {evalTy : ImpureType} {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (miss : input.rt.globals.lookup entry = none) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
        .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ := by
  have hArgsEmpty := entryArgs_empty_of_nullary found nullary entryArgs
  obtain ⟨hInitOrd, hKind, _⟩ := accepted_nullary_entry_facts accepted found nullary
  have hStep1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 1 = .inr ⟨.call entry #[], [], input.rt⟩ := by
    simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
      hInitOrd, hArgsEmpty, Bind.bind, Except.bind, pure, Except.pure]
  have hStep2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call entry #[], [], input.rt⟩ =
        .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ := by
    rcases hKind with hGr | ⟨hLz, hNotEager⟩
    · simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, hGr,
        miss, declCode, Spec.bindParams, Spec.need, Spec.ensure,
        Bind.bind, Except.bind, pure, Except.pure]
    · have hNotIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
      simp [Spec.step, Spec.advance, Spec.invoke, found, nullary, declTy, hLz, hNotEager,
        hNotIo, miss, declCode, Spec.bindParams, Spec.need, Spec.ensure,
        Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.atTime, hStep1]
  exact hStep2

/-! ## Routed `closedLazy` Public Entry & Translated Evaluator Row Interface -/

/-- Public routed cache-wrapper row for a `.closedLazy` export `entry`,
matching `ExportRoutingRefinement.Installed` (`publicRow` and `call` + `slotAt`).
Sufficient by itself for the warm cache-hit path (no evaluator body is entered
on a hit). -/
structure RoutedLazyEntry
    (mod : Spec.Module) (art : HostedArtifact) (expSym : HostedExport)
    (entry : Name) (s : ExportRoutingRefinement.Slot) : Prop where
  nameEq : s.name = entry
  slotRef : CacheSlotRef art entry s.slot s.kind s.mark
  publicRow : art.adapted.wasmModule.funcs[expSym.sourceIndex]? =
    some (s.entry art.adapted.wasmModule.imports.length)

/-- Explicit translated-evaluator row facts for the cold-miss path of a routed
`closedLazy` export. Factored cleanly so `ExportRoutingRefinement` discharges
every field at integration even when the private evaluator is installed under a
fresh alias name in `art.symbolic.functions`. -/
structure RoutedLazyEvaluator
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (decl : Spec.Decl) (body : Spec.Code)
    (s : ExportRoutingRefinement.Slot) where
  fnSym : Fir.Wasm.Function
  fnWasm : Wasm.Function
  evalRow : art.adapted.wasmModule.funcs[s.evaluator]? = some fnWasm
  lowered : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fnSym)
  effectiveKind : effectiveDeclarationResultKind? decl = some s.kind
  adapted : FirTalos.function art.symbolic fnSym = .ok fnWasm
  nodup : ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup
  validated : ∃ fl, checkInstructions (fnCheckContextWithLabels art.symbolic fnSym [])
    (some []) fnSym.body = .ok fl

/-! ## Case 2: Public `closedLazy` Warm Cache-Hit Entry (Direct Terminal Match) -/

/-! ## Case 1: Public `closedLazy` Cold Cache-Miss Entry (`SimStateRel` + `cacheTop`) -/

/-- **Case 1 — Public `closedLazy` cold cache-miss entry (`entry_simStateRel_of_closedLazy_miss`):**
For ANY `{reuse : FirTalos.Concrete.Hosting}`, ANY `budgetGuard : Prop`, and ANY admissible `oracle`
(usable for BOTH Run 1 on the caller's oracle and Run 2 on the frugal oracle — no
`GenuineCaches` required!), when `input.rt.globals.lookup entry = none`, steps the
routed wrapper guard (`ExportRoutingRefinement.Slot.entry_miss_to_evaluator`) into
the translated evaluator body (`RoutedLazyEvaluator`) and builds the exact initial
`SimStateRel` with `GeneralFrameV2.cacheTop` on `st.sFrames`/`st.restWasm`. -/
noncomputable def entry_simStateRel_of_closedLazy_miss
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entry : Name} {decl : Spec.Decl}
    {body : Spec.Code} {evalTy : ImpureType} {art : HostedArtifact}
    {expSym : HostedExport} {hosts : FirTalos.Concrete.ResolvedHosts}
    {s : ExportRoutingRefinement.Slot} {services : HostServices}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (declTy : ImpureType.ofExpr? decl.type = some evalTy)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (declCode : decl.value = .code body)
    (routed : RoutedLazyEntry mod art expSym entry s)
    (eval : RoutedLazyEvaluator mod art (cachedDeclarationNames mod.program) closureCands
      decl body s)
    (hTrace : input.rt.trace = #[])
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (MemRel reuse (ClosureTables.ofModule art.symbolic))
      am0 input.rt init.state input.base init.hostAddrs)
    (layout : CacheLayout mod art (cachedDeclarationNames mod.program))
    (image : InstanceImage art init am0 input.rt.globals
      (initializeInstance art init (services.externals tgt)))
    (hMiss : input.rt.globals.lookup entry = none) :
    SimStateRel mod entry art (ClosureTables.ofModule art.symbolic) hosts services oracle tgt
      (cachedDeclarationNames mod.program) closureCands
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
      budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt))
        (s.entry art.adapted.wasmModule.imports.length) init)
      reuse := by
  let store := initializeInstance art init (services.externals tgt)
  let guard := s.entry art.adapted.wasmModule.imports.length
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hDeclName : decl.name = entry := by simpa using Array.find?_some found
  have hUniqueParams := checkedModule_declarationParams_nodup hChecked found
  obtain ⟨hParamOrder, hEvalCompiledRaw⟩ := regular_lower hUniqueParams declCode eval.lowered
  have hEvalCompiled : compileCode
      { program := mod.program
        localKinds := eval.fnSym.params.toList ++ eval.fnSym.locals.toList
        joins := []
        cachedDeclarations := cachedDeclarationNames mod.program
        closureCandidates? := closureCands } body = .ok eval.fnSym.body := by
    simpa [entryContext] using hEvalCompiledRaw
  obtain ⟨hEvalResults, hEvalRetSound⟩ :=
    lowerCode_effective_result_kind_sound declCode declTy eval.effectiveKind eval.lowered
  have hEmitEx : ∃ evalProg, instructions art.symbolic eval.fnSym [] eval.fnSym.body = .ok evalProg ∧
      eval.fnWasm.params = [] ∧ eval.fnWasm.results = [abiKind s.kind] ∧
      eval.fnWasm.body = evalProg ++ functionTerminal art.symbolic eval.fnSym := by
    have hAdapted := eval.adapted
    unfold FirTalos.function at hAdapted
    cases hEmit : instructions art.symbolic eval.fnSym [] eval.fnSym.body with
    | error err => simp [hEmit, bind, Except.bind] at hAdapted
    | ok evalProg =>
        simp only [hEmit, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdapted
        have hParamsNil : eval.fnSym.params.toList = [] := by
          have hMapNil : eval.fnSym.params.toList.map Prod.fst = [] := by
            simpa [nullary] using hParamOrder
          cases hP : eval.fnSym.params.toList with
          | nil => rfl
          | cons _ _ => simp [hP] at hMapNil
        refine ⟨evalProg, rfl, ?_, ?_, ?_⟩
        · rw [← hAdapted]; simp [hParamsNil]
        · rw [← hAdapted]; simp [hEvalResults]
        · rw [← hAdapted]
  let evalProg := hEmitEx.choose
  have hEmit : instructions art.symbolic eval.fnSym [] eval.fnSym.body = .ok evalProg :=
    hEmitEx.choose_spec.1
  have hWasmParams : eval.fnWasm.params = [] := hEmitEx.choose_spec.2.1
  have hWasmResults : eval.fnWasm.results = [abiKind s.kind] := hEmitEx.choose_spec.2.2.1
  have hWasmBody : eval.fnWasm.body = evalProg ++ functionTerminal art.symbolic eval.fnSym :=
    hEmitEx.choose_spec.2.2.2
  have hCold : EmptySlot store entry s.slot s.kind :=
    image.slot_miss routed.slotRef.slotAt hMiss
  have hTarget3 : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) (entryFrame store guard init) 3 =
      .inr ⟨store, .running (eval.fnWasm.toLocals [])
        (evalProg ++ functionTerminal art.symbolic eval.fnSym),
        [] ++ [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
          .label 0 [] (cacheReadRetProg s.slot)]⟩ := by
    have hMissStep := s.entry_miss_to_evaluator (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env (start := entryFrame store guard init)
      (time := 0) (frames := []) (rest := []) (locals := entryLocals guard init)
      eval.evalRow hWasmParams hWasmResults hCold.flag rfl
    have hGuardEmpty : (entryLocals guard init).values = [] := by
      simp [entryLocals, Wasm.Function.toLocals]
    simpa [hWasmBody, hGuardEmpty, Slot.publish, Slot.read,
      cachePublishProg, cacheReadRetProg] using hMissStep
  have hSource2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code { env := [], result := some evalTy } body, [.cache entry], input.rt⟩ :=
    source_closedLazy_miss_atTwo accepted found nullary entryArgs declTy lazy declCode hMiss
  have hCheckBody : ∃ g, Spec.Check.code g body = .ok () := by
    obtain ⟨ty', g', hTy', _, hChk⟩ :=
      (Spec.checkModule_sound hChecked).typed.declarations decl hDeclMem
    rw [declCode] at hChk
    exact ⟨g', hChk⟩
  have hArgsRelEmpty : TraceRel (SpecValueRel am0)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hLocalImage : LocalImage am0 { env := [], result := some evalTy } (fun _ => True)
      eval.fnSym (eval.fnWasm.toLocals []) := by
    have hImg := callee_entry_locals (am := am0) (ty := evalTy) (cs := []) (bs := [])
      hParamOrder hUniqueParams (by simp [nullary]) hArgsRelEmpty eval.adapted
    have hImg' : Nonempty (LocalImage am0 { env := [], result := some evalTy }
        (fun _ => True) eval.fnSym (eval.fnWasm.toLocals [])) := by
      simpa [nullary, Fir.LeanIR.Spec.RC.pairs] using hImg
    exact Classical.choice hImg'
  have hKindSound : KindSound (eval.fnSym.params.toList ++ eval.fnSym.locals.toList)
      ({ env := [], result := some evalTy } : Spec.Scope .bits32) := by
    intro x v k hGet _
    simp [Spec.Scope.get, Spec.need] at hGet
  have hHygiene : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders body) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, nullary, declCode] using hBNU
  have hGuardEmpty : (entryLocals guard init).values = [] := by
    simp [entryLocals, Wasm.Function.toLocals]
  have hStackRel : GeneralFrameStackRel mod art (cachedDeclarationNames mod.program)
      closureCands (GeneralFrameV2 mod art (cachedDeclarationNames mod.program) closureCands)
      [.cache entry]
      [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
       .label 0 [] (cacheReadRetProg s.slot)]
      am0 s.kind :=
    .custom (.cacheTop routed.slotRef hDeclMem hDeclName lazy declTy hGuardEmpty)
  have hStoreHeap : store.host.runtime.heap = init.state.mem :=
    initializeInstance_heap art init (services.externals tgt)
  have hStoreTrace : store.host.runtime.trace = #[] :=
    initializeInstance_trace art init (services.externals tgt)
  have hStoreWorld : store.host.runtime.world = init.world :=
    initializeInstance_world art init (services.externals tgt)
  have hStoreDesc : store.host.closureDescriptors =
      (ClosureTables.ofModule art.symbolic).descriptors :=
    initializeInstance_closureDescriptors art init (services.externals tgt)
  have hStoreReady : clearFailure store = store :=
    clearFailure_of_failure_none image.initialReady
  have hTraceRel : TraceRel Eq
      (store.host.runtime.trace.filterMap (services.observe tgt))
      (publicObservedTrace mod input.rt.trace) := by
    simp [hStoreTrace, hTrace, publicObservedTrace, Spec.publicTrace, TraceRel]
  have hHiddenWorld : ∀ (i : Nat), i ≤ store.host.runtime.trace.size →
      (∀ j, i ≤ j → (hj : j < store.host.runtime.trace.size) →
        services.observe tgt store.host.runtime.trace[j] = none) →
      (match i with
       | 0 => init.world
       | k + 1 =>
         match store.host.runtime.trace[k]? with
         | some e => e.worldAfter
         | none => init.world) = store.host.runtime.world := by
    intro i hi _
    rw [hStoreTrace] at hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact hStoreWorld.symm
  exact {
    n := 2
    time := 3
    decl := decl
    declBody := body
    fn := eval.fnSym
    labels := []
    joinsCtx := []
    checkLabels := []
    curFlow := eval.validated.choose
    sc := { env := [], result := some evalTy }
    body := body
    sFrames := [.cache entry]
    rt := input.rt
    am := am0
    store := store
    ls := eval.fnWasm.toLocals []
    code := eval.fnSym.body
    prog := evalProg
    outer := functionTerminal art.symbolic eval.fnSym
    curLabels := []
    restWasm := [.call 1 [] (entryLocals guard init) (cachePublishProg s.mark s.slot),
      .label 0 [] (cacheReadRetProg s.slot)]
    resTy := evalTy
    retKind := s.kind
    declMem := hDeclMem
    declCode := declCode
    lowered := eval.lowered
    results := fun _ => hEvalResults
    bodySub := .refl body
    checkCode := hCheckBody
    declTy := declTy
    resEq := rfl
    retSound := hEvalRetSound
    compiled := hEvalCompiled
    emitted := hEmit
    validated := eval.validated.choose_spec
    nodup := eval.nodup
    image := hLocalImage
    emptyStack := by simp [Wasm.Function.toLocals]
    kindSound := hKindSound
    hygiene := hHygiene
    labelStack := .nil
    stackRel := hStackRel
    sourceAt := hSource2
    traceRel := hTraceRel
    worldEq := hStoreWorld.trans hWorld
    hiddenWorld := hHiddenWorld
    cachesRel := image
    cacheLayout := layout
    genuineLift := fun hGen0 hPres =>
      genuineLift_of_atTime accepted entryArgs owned admissible hSource2 hGen0 hPres
    amExt := .refl am0
    heapRel := by simpa [hStoreHeap] using related.heap
    descriptors := hStoreDesc
    ready := hStoreReady
    idle := (initializeInstance_closures art init _).1
    dispatch := (initializeInstance_closures art init _).2
    chargeKeep := fun _ hBudget => by simpa [hStoreHeap] using hBudget
    targetAt := hTarget3
  }

/-! ## Combined Cold + Warm Routed `closedLazy` Public Entry Dispatcher -/

end FirTalos.HostedSteps
