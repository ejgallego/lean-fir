import FirTalos.HostedGeneralFrameRelV2

/-!
# Entering the evaluator on a cold cache access

An absent source binding implies an empty concrete slot. Run the source
call and the target guard, derive the evaluator's result kind from lowering,
and save the actual publication and binding code on the caller stack.
No allocation or external service is needed on this part of the path.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private check_let_tail_dc' from FirTalos.HostedDirectCallContract

theorem effective_kind_source_type_not_void
    {decl : Spec.Decl} {ty : ImpureType} {kind : AbiKind}
    (typeAtDecl : ImpureType.ofExpr? decl.type = some ty)
    (selected : Fir.Wasm.effectiveDeclarationResultKind? decl = some kind) :
    ty ≠ .void := by
  intro typeIsVoid
  subst ty
  have abi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type .void typeAtDecl
  have classified : Fir.Wasm.abiKind? decl.type = .ok none := by
    simpa [Fir.Wasm.impureTypeToAbiKind?] using abi
  simp [Fir.Wasm.effectiveDeclarationResultKind?, classified] at selected

theorem lowerCode_effective_result_kind_sound
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function}
    {ty : ImpureType} {kind : AbiKind}
    (isCode : decl.value = .code body)
    (typeAtDecl : ImpureType.ofExpr? decl.type = some ty)
    (selected : Fir.Wasm.effectiveDeclarationResultKind? decl = some kind)
    (lowered : Fir.Wasm.lowerDeclWithClosureCandidates program caches closureCands decl =
      .ok (some fn)) :
    fn.results = #[kind] ∧
      (∀ ky value, kind.leanCompatible ky = true → value.matchesType ty = true →
        ValueMatchesKind ky value) := by
  obtain ⟨_, _, _, _, results, _, _, _, _, selectedResult, _, _, functionResults, _, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields isCode lowered
  have resultEq : results = #[kind] := by
    rw [selected] at selectedResult
    simpa using selectedResult
  have resultSig : fn.results = #[kind] := by
    rw [resultEq] at functionResults
    exact functionResults
  obtain ⟨declared, declaredAtAbi, refines⟩ :=
    effective_result_refines_declared selected
  have sourceAtAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type ty typeAtDecl
  have directSource : Fir.Wasm.directAbiKind? decl.type = Fir.Wasm.impureTypeToAbiKind? ty := by
    unfold Fir.Wasm.directAbiKind?
    rw [sourceAtAbi]
    cases Fir.Wasm.impureTypeToAbiKind? ty <;> simp
  have sourceKind : Fir.Wasm.impureTypeToAbiKind? ty = some declared := by
    rw [directSource] at declaredAtAbi
    exact declaredAtAbi
  have declaredCompatible : kind.leanCompatible declared = true := by
    simp [AbiKind.leanCompatible, refines]
  refine ⟨resultSig, ?_⟩
  intro ky value compatible hMatches
  have declaredMatches : ValueMatchesKind declared value :=
    valueMatchesKind_of_matchesType sourceKind hMatches
  have selectedMatches : ValueMatchesKind kind value :=
    valueMatchesKind_of_leanCompatible declaredCompatible declaredMatches
  exact (valueMatchesKind_of_leanCompatible_iff compatible).mp selectedMatches

/-- On a cold generated cache guard, the first call enters the compiled
nullary evaluator and installs its one-result call frame above the guard
label. This entry fact is independent of heap charge. -/
theorem GeneralInternalFuncEntry.enterColdCacheEvaluator
    {mod : Spec.Module} {art : HostedArtifact}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code}
    (e : GeneralInternalFuncEntry mod art caches closureCands decl body)
    {name : Name} {slot evalId setId dest : Nat}
    {ty : ImpureType} {kind : AbiKind}
    {am : AddrMap}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {initial : StructuredWasmState Host} {time : Nat}
    {store : Wasm.Store Host} {ls : Wasm.Locals}
    {last outer : Wasm.Program} {frames : List StructuredWasmFrame}
    (nameEq : decl.name = name)
    (nullary : decl.params = #[])
    (evalLookup : callIndex? art.symbolic (.declaration name) = some evalId)
    (cold : EmptySlot store name slot kind)
    (stackEmpty : ls.values = [])
    (reached : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env)
      initial time = .inr ⟨store, .running ls
        ((cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last) ++ outer), frames⟩) :
    ∃ locals,
      locals.values = [] ∧
      Nonempty (LocalImage am ({env := [], result := some ty} : Spec.Scope .bits32)
        (fun _ => True) e.fnSym locals) ∧
      KindSound (e.fnSym.params.toList ++ e.fnSym.locals.toList)
        ({env := [], result := some ty} : Spec.Scope .bits32) ∧
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 3) =
        .inr ⟨store,
          .running locals (e.calleeProg ++ functionTerminal art.symbolic e.fnSym),
          .call 1 [] ls
            [.call setId, .globalSet (2 * slot + 1), .const 1,
              .globalSet (2 * slot)] ::
          .label 0 []
            (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ outer)) :: frames⟩ := by
  have callIndexEq : evalId = art.symbolic.imports.size + e.idx := by
    have h := e.callId
    rw [nameEq] at h
    rw [evalLookup] at h
    exact Option.some.inj h
  have importCount : art.adapted.wasmModule.imports.length = art.symbolic.imports.size :=
    adapt_preserves_import_count art.adaptedFromSource
  have afterGuard : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env)
      initial (time + 2) =
      .inr ⟨store, .running ls
        (.call evalId :: [.call setId, .globalSet (2 * slot + 1), .const 1,
          .globalSet (2 * slot)]),
        .label 0 []
          (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ outer)) :: frames⟩ := by
    have guardShape : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env)
        initial time = .inr ⟨store, .running ls
          (.globalGet (2 * slot) ::
            .iff 0 0 [] [.call evalId, .call setId, .globalSet (2 * slot + 1),
              .const 1, .globalSet (2 * slot)] ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ outer)), frames⟩ := by
      simpa [cacheGuardProgram, List.append_assoc] using reached
    simpa [returnMachine, cacheMachine, stackEmpty] using
      cacheMiss_enterEvaluator (isAtomic := hostedAtomic)
        (fun b => b.host.runtime.trace) (readReturn cache)
        (classifyHeapTrap (viewEvents id) trap) art.adapted.wasmModule hosts.env
        (fun _ => rfl) (slot := slot) (rest := .localSet dest :: (last ++ outer))
        (cacheSetId := setId) (evaluatorId := evalId) cold.flag guardShape rfl
  have entered : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env)
      initial (time + 3) =
      .inr ⟨store, .running (e.fWasm.toLocals [])
        (e.calleeProg ++ functionTerminal art.symbolic e.fnSym),
        .call 1 [] ls
          [.call setId, .globalSet (2 * slot + 1), .const 1,
            .globalSet (2 * slot)] ::
        .label 0 []
          (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ outer)) :: frames⟩ := by
    rw [show time + 3 = (time + 2) + 1 by omega, atTime_succ, afterGuard]
    have noImportAt : art.adapted.wasmModule.imports[evalId]? = none := by
      rw [callIndexEq]
      exact e.noWasmImport
    have functionIndexEq : evalId - art.adapted.wasmModule.imports.length = e.idx := by
      rw [callIndexEq, importCount]
      omega
    simp [returnMachine, targetStepWithTerminal, noImportAt, functionIndexEq,
      e.funcAt, Wasm.Function.numParams, e.resultsLen, e.bodyEq, stackEmpty]
  have unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup := by
    simp [nullary]
  have argsRel : TraceRel (SpecValueRel am)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) := by
    refine ⟨rfl, ?_⟩
    intro i h₁ _
    simp at h₁
  have emptyImage : Nonempty (LocalImage am
      ({env := [], result := some ty} : Spec.Scope .bits32)
      (fun _ => True) e.fnSym (e.fWasm.toLocals [])) := by
    have image := callee_entry_locals (am := am) (ty := ty) (cs := []) (bs := [])
      e.paramOrder unique (by simp [nullary]) argsRel e.adaptedFn
    simpa [nullary, Fir.LeanIR.Spec.RC.pairs] using image
  have kindSound : KindSound (e.fnSym.params.toList ++ e.fnSym.locals.toList)
      ({env := [], result := some ty} : Spec.Scope .bits32) := by
    intro x v k get _
    simp [Spec.Scope.get, Spec.need] at get
  refine ⟨e.fWasm.toLocals [], ?_, emptyImage, kindSound, ?_⟩
  · simp [Wasm.Function.toLocals]
  · simpa [Wasm.Function.toLocals] using entered

/-- Every validated pre-tail cached nullary miss has a real cold evaluator
entry segment. The source enters the lazy declaration's body and the target
executes its guard and evaluator call, with `cacheBind` recording the return
and caller continuation. -/
theorem generalFrameV2_coldCall
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : Bool}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial reuse)
    (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee #[])
    (hMiss : st.rt.globals.lookup callee = none) :
    Nonempty (GeneralStepOutcome st) := by
  classical
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have hSrcAt := st.sourceAt
  rw [hBody] at hSrcAt
  have hComp := st.compiled
  rw [hBody] at hComp
  have hHyg := st.hygiene
  rw [hBody] at hHyg
  simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode
  rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  obtain ⟨calleeDecl, kind, slot, evalId, setId, dest, rest, last, restFlow,
      found, nullary, result, index, evalCall, setCall, localLookup,
      ⟨destKind, findKind, compatible⟩, restCompiled, restEmitted,
      shape, tailValid, branches⟩ :=
    cachedCall_validated_continuation (ctx := st.ctx) (mod := mod)
      rfl hVal hComp st.emitted st.nodup st.validated
  have selected := st.cacheLayout.rows callee calleeDecl kind slot found result index
  have notGround := st.cacheLayout.nonGround callee calleeDecl slot found index
  have hProducer : Spec.RC.KeptProducer mod st.sc d :=
    checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨constantBody, _kept⟩ := hProducer.2 trivial
  obtain ⟨constantDecl, calleeBody, constantFound, calleeCode, classCase⟩ := constantBody
  have sameDecl : constantDecl = calleeDecl := Option.some.inj (constantFound.symm.trans found)
  subst constantDecl
  have lazyAndNotEager : (mod.metaOf callee).initClass = .closedLazy ∧
      (mod.metaOf callee).eager = false := by
    rcases classCase with ground | ⟨lazy, notEager⟩
    · exact False.elim (notGround ground)
    · exact ⟨lazy, notEager⟩
  have hCalleeMem : calleeDecl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  have hCalleeName : calleeDecl.name = callee := by
    have h := Array.find?_some found
    simpa using h
  have hNullary : calleeDecl.params = #[] :=
    Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using nullary)
  obtain ⟨calleeTy, gCallee, hCalleeTy, _, hCalleeCheck⟩ :=
    (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hCalleeMem
  rw [calleeCode] at hCalleeCheck
  have hNotVoid := effective_kind_source_type_not_void hCalleeTy result
  obtain ⟨e⟩ := internalFuncEntry_of_lower hChecked hLower hValid
    hCalleeMem calleeCode hCalleeTy hNotVoid
  obtain ⟨hResults, hRetSound⟩ :=
    lowerCode_effective_result_kind_sound calleeCode hCalleeTy result e.lowered
  have hCacheName : ((cacheDeclarations art.symbolic).map Prod.fst)[slot]? = some callee := by
    rw [List.getElem?_map]
    simpa using congrArg (Option.map Prod.fst) selected
  have hSlotAt : art.symbolic.initializers[slot]? = some callee := by
    rw [cacheDeclarationNames art] at hCacheName
    simpa using hCacheName
  let slotRef : CacheSlotRef art callee slot kind setId := ⟨hSlotAt, setCall⟩
  have emptySlot := st.cachesRel.slot_miss selected hMiss
  have atColdGuard : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial st.time =
      .inr ⟨st.store, .running st.ls
        ((cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last) ++ st.outer),
        st.curLabels ++ st.restWasm⟩ := by
    have hAt := st.targetAt
    rw [shape] at hAt
    simpa [List.append_assoc] using hAt
  obtain ⟨locals, localsEmpty, ⟨localsImage⟩, localsKindSound, targetLater⟩ :=
    e.enterColdCacheEvaluator hCalleeName hNullary evalCall emptySlot st.emptyStack atColdGuard
  let call : NullaryCallFacts mod callee d calleeDecl tDecl calleeTy :=
    ⟨hVal, hTyDecl, found, hNullary, hCalleeTy⟩
  have sourceLater := call.cold_code hSrcAt lazyAndNotEager.1 lazyAndNotEager.2 hMiss calleeCode
  have hFnMem : e.fnSym ∈ art.symbolic.functions := Array.mem_of_getElem? e.symAt
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have calleeNodup := validateFunction_localsNodup hValidatedMod hFnMem
  obtain ⟨calleeFlow, calleeValidated⟩ := e.validated
  have calleeHygiene : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders calleeBody) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene calleeDecl hCalleeMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, hNullary, calleeCode] using hBNU
  have calleeCompiled : compileCode
      { program := mod.program, localKinds := e.fnSym.params.toList ++ e.fnSym.locals.toList,
        joins := [], cachedDeclarations := cachedDeclarationNames mod.program,
        closureCandidates? := closureTargets?.map fun names =>
          mod.program.decls.filter fun target => names.contains target.name }
      calleeBody = .ok e.fnSym.body := by
    simpa [entryContext] using e.compiled
  have customFrame : GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
      (.call 1 [] st.ls (cachePublishProg setId slot) ::
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
        (st.curLabels ++ st.restWasm)) st.am kind := by
    exact .cacheBind slotRef hCalleeMem hCalleeName lazyAndNotEager.1 hCalleeTy
      st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
      ⟨g', hChkRest⟩ st.declTy st.resEq restCompiled restEmitted tailValid
      localLookup findKind compatible st.nodup st.retSound st.emptyStack st.image st.kindSound
      hHyg
      (st.labelStack.weakenFlow branches) (.refl st.am) st.stackRel
  have targetLater' : atTime (returnMachine (readInstance art init) (services.trap tgt)
      art.adapted.wasmModule hosts.env) initial (st.time + 3) =
      .inr ⟨st.store, .running locals (e.calleeProg ++ functionTerminal art.symbolic e.fnSym),
        .call 1 [] st.ls [.call setId, .globalSet (2 * slot + 1), .const 1,
          .globalSet (2 * slot)] ::
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
        (st.curLabels ++ st.restWasm)⟩ := by
    simpa [cachePublishProg] using targetLater
  exact ⟨.next
    { st with
      n := st.n + 2, time := st.time + 3
      decl := calleeDecl, declBody := calleeBody, fn := e.fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
      sc := { env := [], result := some calleeTy }, body := calleeBody
      sFrames := .cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames
      ls := locals, code := e.fnSym.body, prog := e.calleeProg
      outer := functionTerminal art.symbolic e.fnSym, curLabels := []
      restWasm := .call 1 [] st.ls [.call setId, .globalSet (2 * slot + 1), .const 1,
        .globalSet (2 * slot)] ::
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
        (st.curLabels ++ st.restWasm)
      resTy := calleeTy, retKind := kind
      declMem := hCalleeMem, declCode := calleeCode, lowered := e.lowered, results := hResults
      bodySub := .refl calleeBody, checkCode := ⟨gCallee, hCalleeCheck⟩
      declTy := hCalleeTy, resEq := rfl, retSound := hRetSound
      compiled := calleeCompiled, emitted := e.emitted, validated := calleeValidated
      nodup := calleeNodup, image := localsImage, emptyStack := localsEmpty
      kindSound := localsKindSound, hygiene := by simpa using calleeHygiene
      labelStack := .nil, stackRel := .custom customFrame
      sourceAt := sourceLater, targetAt := targetLater' }
    (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

end FirTalos.HostedSteps
