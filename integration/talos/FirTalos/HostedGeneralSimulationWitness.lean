import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralSimulation

/-!
# Hosted Wave 5: Non-Vacuity & Composition Verification (`HostedGeneralSimulationWitness.lean`)

Verifies that `HostedGeneralSimulation`:
1. **Strictly subsumes `DirectCallProgram`** (`DirectCallProgram.meetsContract_via_general`)
   with ZERO open obligations needed.
2. **Covers the full closed fragment `GeneralDirectProgram`** (`GeneralDirectProgram.artifactRefines`
   under Tier-1 `Accepted`, and `GeneralDirectProgram.meetsContract` under Tier-0 `Spec.checkOwnership`)
   — combining `.jp`/`.jmp` (with parameters), `.box` (tagged & heap), `.oset`/`.uset`/`.sset`/
   `.setTag`/`.del`, `.erased`, internal multi-function `.fap`, `.cases` (`scalarUInt8` &
   `objectTag`), `.inc`/`.dec` (persistent & non-persistent), `.ctor` (enum & heap),
   `.oproj`/`.uproj`/`.sproj`/`.unbox`/`.isShared`, and scalar `.lit` — with ZERO open obligations!
3. **Instantiates non-vacuously on two concrete multi-function programs** strictly beyond
   `DirectCallProgram`:
   - `generalDirectJpBox_meetsContract`: full `MeetsContract` (via `general_meetsContract_of_checkOwnership`)
     on a 2-function program using `.jp`/`.jmp` with parameters, `.box` (tagged `UInt8` & heap `UInt64`),
     `.erased`, multi-function `.fap`, `.cases` (`scalarUInt8`), `.ctor` (enum & heap), `.inc`/`.dec`,
     and scalar `.lit`.
   - `generalKitchenSink_artifactRefines`: Tier-1 `ArtifactRefines` (via `general_artifactRefines`,
     under `Accepted` alone — NO `checkOwnership`/`NoFault`!) on a 2-function program ALSO exercising
     `.oset`, `.uset`, `.sset`, `.setTag`, `.del`, `.oproj`, `.uproj`, `.sproj`, `.unbox`,
     `.isShared`, and `.cases` (`objectTag` via `getTag`), with ZERO open obligations.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private Elided.lower from FirTalos.HostedContinuation
open private return_compiled from FirTalos.HostedReturn
open private literal_compiled from Fir.Compiler.HeapLiterals
open private bind_success from FirTalos.HostedEntry
open private findDecl_of_nameUnique_mem lower_functions_of_success hostedCompile_lower_and_route
  filterMapM_source_of_mem list_mapM_getElem? from FirTalos.HostedBackend
open private validateOperations_ok_of_validateModule validateOperations_abiWellFormed
  validator_bind_ok from FirTalos.HostedReadResolver
open private BalancedRCRuntimeOp.concrete_resolves PersistentPreserved persistentPreserved_refl
  genuineCaches_of_persistentPreserved from FirTalos.HostedBalancedRC
open private projection_compiled usize_compiled scalar_compiled unbox_compiled shared_compiled
  from FirTalos.HostedReads
open private containsDirectSelfTailCall instructionContainsDirectSelfTailCall
  Fir.Wasm.Emit.TailCall.sameFVar
  from Fir.Wasm.Emit.TailCall
open private route_empty_dc containsDirectSelfTailCall_declArgs
  containsDirectSelfTailCall_operands_dc containsDirectSelfTailCall_cases_chain
  check_let_tail_dc check_sproj_not_usize_dc check_inc_tail_dc check_dec_tail_dc
  filterMapM_exists_some filterMapM_names_nodup
  lowerDecl_name_eq lowerDecl_code_isSome array_findIdx?_of_mem_nodup
  lowerWithClosureTargetFilter_imports_no_code_decl lowerDecl_results_size_one
  validateFunction_checked from FirTalos.HostedDirectCall
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private Fir.LeanIR.Spec.RC.checkLet Fir.LeanIR.Spec.RC.checkFields
  Fir.LeanIR.Spec.RC.attempt Fir.LeanIR.Spec.RC.scopedJoin Fir.LeanIR.Spec.RC.hit
  from Fir.LeanIR.Spec.OwnershipCheck

/-! ## 1. Reusable Initial `SimStateRel` Constructor (`mkInitialSimState`) -/

/-- Build the initial `SimStateRel` at `(n = 2, time = 0)` for any regular
function entry in a module whose compiled artifact has no cache initializers
(`art.artifact.symbolic.initializers = #[]`) and a resolved
`GeneralInternalFuncEntry`. -/
theorem mkInitialSimState
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (hNoInit : art.artifact.symbolic.initializers = #[])
    (hEntry : GeneralInternalFuncEntry mod art.artifact #[] none decl body)
    (hSameSym : art.exportSymbol.symbolicFunction = hEntry.fnSym)
    (translated : FirTalos.function art.artifact.symbolic art.exportSymbol.symbolicFunction = .ok f)
    (tablesEq : tables = ClosureTables.ofModule art.artifact.symbolic)
    (hTrace : input.rt.trace = #[])
    (hEntryArgs : Spec.EntryArgs mod entry input.args input.base)
    (hOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (hWorld : init.world = input.rt.world)
    (related : StateRel (HeapRel tables) am0 input.rt init.state input.base init.hostAddrs)
    (hArgs : TraceRel (SpecValueRel am0) init.args input.args) :
    Nonempty (SimStateRel mod entry art.artifact tables hosts services oracle tgt
      #[] none CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) := by
  have hCheckedMod := (accepted_start accepted).1
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨d', lookup, inputs⟩ := hEntryArgs.params
  rw [found] at lookup; cases lookup
  obtain ⟨t', result, entered⟩ :=
    regular_start (oracle := oracle) accepted found regular isCode inputs
  rw [repr] at result; cases result
  have hUnique := checkedModule_declarationParams_nodup hCheckedMod found
  have hFnMem : art.exportSymbol.symbolicFunction ∈ art.artifact.symbolic.functions := by
    rw [hSameSym]; exact Array.mem_of_getElem? hEntry.symAt
  have hValidatedMod := adapt_source_valid art.artifact.adaptedFromSource
  have hNodup := validateFunction_localsNodup hValidatedMod hFnMem
  have hLowerExport : lowerDeclWithClosureCandidates mod.program #[] none decl =
      .ok (some art.exportSymbol.symbolicFunction) := by
    rw [hSameSym]; exact hEntry.lowered
  obtain ⟨retKind, _, hRetSound⟩ :=
    lowerDeclWithClosureCandidates_resultKind_sound isCode repr kept hLowerExport
  have hLowerReg : lowerDecl mod.program #[] decl = .ok (some art.exportSymbol.symbolicFunction) :=
    hLowerExport
  obtain ⟨order, compiled⟩ := regular_lower hUnique isCode hLowerReg
  obtain ⟨image⟩ := entry_locals (ty := ty) order hUnique inputs hArgs translated
  have hTypedDecl := (Spec.checkModule_sound hCheckedMod).typed.declarations decl hDeclMem
  obtain ⟨_, g0, _, _, hChk0⟩ := hTypedDecl
  rw [isCode] at hChk0
  have hBindEntry : Spec.bindParams [] decl.params input.args =
      .ok (Spec.RC.pairs decl.params.toList input.args.toList).reverse :=
    inputs.bind
  have hKS : KindSound
      (art.exportSymbol.symbolicFunction.params.toList ++ art.exportSymbol.symbolicFunction.locals.toList)
      (entryScope decl input ty) :=
    lowerDecl_param_kindSound hUnique isCode hLowerReg hBindEntry
  have hProgEq : ∃ codeProg,
      instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
        art.exportSymbol.symbolicFunction.body = .ok codeProg ∧
      f.body = codeProg ++ functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction := by
    unfold FirTalos.function at translated
    cases hP : instructions art.artifact.symbolic art.exportSymbol.symbolicFunction []
        art.exportSymbol.symbolicFunction.body with
    | error _ => simp [hP, Bind.bind, Except.bind] at translated
    | ok codeProg =>
        simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at translated
        exact ⟨codeProg, rfl, by rw [← translated]⟩
  obtain ⟨codeProg, hEmitted, hBodyEq⟩ := hProgEq
  obtain ⟨initFlow, hValFlow⟩ : ∃ flow,
      checkInstructions (fnCheckContextWithLabels art.artifact.symbolic
        art.exportSymbol.symbolicFunction []) (some [])
        art.exportSymbol.symbolicFunction.body = .ok flow := by
    rw [hSameSym]; exact hEntry.validated
  have hEntryHyg : ImpureHygiene.BinderNamesUnique
      ((entryScope decl input ty).env.map Prod.fst ++ (entryScope decl input ty).joins.map Prod.fst ++
        ImpureHygiene.codeBinders body) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hCheckedMod).typed.hygiene decl hDeclMem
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
  let store0 := initializeInstance art.artifact init (services.externals tgt)
  have hStoreEq : store0 = entryStore art.artifact init (services.externals tgt) :=
    initializeInstance_empty hNoInit
  have hReadEq : readInstance art.artifact init store0 = init.state.caches := by
    rw [readInstance_empty hNoInit]
  have hTarget0 : atTime
      (returnMachine (readInstance art.artifact init) (services.trap tgt)
        art.artifact.adapted.wasmModule hosts.env)
      (entryFrame store0 f init) 0 =
      .inr ⟨store0, .running (entryLocals f init)
        (codeProg ++ functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction),
        [] ++ []⟩ := by
    simp [atTime_zero, entryFrame, entryLocals, hBodyEq]
  have hTrace0 : TraceRel Eq
      (store0.host.runtime.trace.filterMap (services.observe tgt))
      (publicObservedTrace mod input.rt.trace) := by
    rw [hStoreEq, hTrace]
    refine ⟨by simp [entryStore, initialStore, initialHost, publicObservedTrace, Spec.publicTrace], fun i hi => ?_⟩
    simp [entryStore, initialStore, initialHost] at hi
  have hWorld0 : store0.host.runtime.world = input.rt.world := by
    rw [hStoreEq]; exact hWorld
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
    have hSz0 : store0.host.runtime.trace.size = 0 := by
      rw [hStoreEq]; rfl
    have hI0 : i = 0 := by omega
    subst i
    rw [hStoreEq]; rfl
  have hCaches0 : CacheView (instanceSlots art.artifact) am0 input.rt.globals (readInstance art.artifact init store0) := by
    rw [hReadEq]; exact CacheView.exactView related.caches
  have hDesc0 : store0.host.closureDescriptors = tables.descriptors := by
    rw [hStoreEq, tablesEq]; rfl
  have hReady0 : clearFailure store0 = store0 := by
    rw [hStoreEq]; rfl
  have hHeap0 : HeapRel tables input.rt.heap store0.host.runtime.heap am0 := by
    rw [hStoreEq]; exact related.heap
  have hCharge0 : budgetGuard → WithinBudget init.state.mem input.rt →
      WithinBudget store0.host.runtime.heap input.rt := by
    intro _; rw [hStoreEq]; exact id
  exact ⟨
    { n := 2, time := 0
      decl := decl, declBody := body, fn := art.exportSymbol.symbolicFunction
      labels := [], joinsCtx := [], checkLabels := [], curFlow := initFlow
      sc := entryScope decl input ty, body := body, sFrames := [], rt := input.rt
      am := am0, store := store0, ls := entryLocals f init
      code := art.exportSymbol.symbolicFunction.body, prog := codeProg
      outer := functionTerminal art.artifact.symbolic art.exportSymbol.symbolicFunction
      curLabels := [], restWasm := []
      resTy := ty, retKind := retKind
      declMem := hDeclMem, declCode := isCode, bodySub := .refl body, checkCode := ⟨g0, hChk0⟩
      declTy := repr, resEq := rfl, retSound := hRetSound
      compiled := compiled, emitted := hEmitted, validated := hValFlow, nodup := hNodup
      image := image, emptyStack := rfl, kindSound := hKS, hygiene := hEntryHyg
      labelStack := .nil, stackRel := .nil
      sourceAt := entered
      traceRel := hTrace0, worldEq := hWorld0, hiddenWorld := hHiddenWorld0, cachesRel := hCaches0
      genuineLift := fun hGen hP => genuineCaches_of_persistentPreserved hOwned.heap hGen rfl hP
      amExt := .refl am0, heapRel := hHeap0, descriptors := hDesc0
      ready := hReady0, chargeKeep := hCharge0, targetAt := hTarget0 }⟩

/-! ## 2. Full Closed Fragment `GeneralDirectBody` / `GeneralDirectProgram` -/

/-- Extended `NotDirectReturn` predicate ensuring a function body has no
direct self-tail-call rewritten by `Fir.Wasm.Emit.TailCall.rewriteFunction`. -/
inductive GeneralNotDirectReturn (x : FVarId) : Spec.Code → Prop where
  | otherReturn {y : FVarId} (ne : y.name ≠ x.name) : GeneralNotDirectReturn x (.return y)
  | letBind {d : LCNF.LetDecl .impure} {k : Spec.Code} : GeneralNotDirectReturn x (.let d k)
  | inc {y : FVarId} {amount : Nat} {check : Bool} {k : Spec.Code} :
      GeneralNotDirectReturn x (.inc y amount check false k)
  | dec {y : FVarId} {amount : Nat} {check : Bool} {known : Option Nat} {k : Spec.Code} :
      GeneralNotDirectReturn x (.dec y amount check false known k)
  | oset {y : FVarId} {i : Nat} {arg : Spec.Arg} {k : Spec.Code} :
      GeneralNotDirectReturn x (.oset y i arg k)
  | uset {y : FVarId} {i : Nat} {z : FVarId} {k : Spec.Code} :
      GeneralNotDirectReturn x (.uset y i z k)
  | sset {y : FVarId} {w off : Nat} {z : FVarId} {ty : Expr} {k : Spec.Code} :
      GeneralNotDirectReturn x (.sset y w off z ty k)
  | setTag {y : FVarId} {tag : Nat} {k : Spec.Code} :
      GeneralNotDirectReturn x (.setTag y tag k)
  | del {y : FVarId} {k : Spec.Code} :
      GeneralNotDirectReturn x (.del y k)
  | cases {cs : LCNF.Cases .impure} (hasCtor : ∃ info c, .ctorAlt info c ∈ cs.alts.toList) :
      GeneralNotDirectReturn x (.cases cs)
  | jp {d : LCNF.FunDecl .impure} {k : Spec.Code} : GeneralNotDirectReturn x (.jp d k)
  | jmp {j : FVarId} {args : Array Spec.Arg} : GeneralNotDirectReturn x (.jmp j args)

mutual

/-- Complete syntactic fragment directly discharged by `general_step` with ZERO
open obligations: covers `.return`, scalar `.lit`, `.erased`, `.ctor` (enum & heap),
all `ReadBinding`s (`.oproj`, `.uproj`, `.sproj`, `.unbox`, `.isShared`), `.box`
(tagged & heap), `.inc`/`.dec` (persistent & non-persistent), `.oset`/`.uset`/
`.sset`/`.setTag`/`.del`, `.cases` (`scalarUInt8` & `objectTag`), `.jp`/`.jmp`
(with parameters), and internal multi-function `.fap` calls. -/
inductive GeneralDirectBody (program : ImpureProgram) (selfName : Name) : Spec.Code → Prop where
  | done (x : FVarId) : GeneralDirectBody program selfName (.return x)
  | erased {d : LCNF.LetDecl .impure} {tail : Spec.Code}
      (value : d.value = .erased)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | literal {d : LCNF.LetDecl .impure} {lit : LCNF.LitValue} {tail : Spec.Code}
      (value : d.value = .lit lit) (scalar : ¬∃ p, RuntimeLiteral lit p)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | enumCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {tail : Spec.Code}
      (value : d.value = .ctor info #[]) (tag : info.isRef = false)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | refCtor {d : LCNF.LetDecl .impure} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
      {tail : Spec.Code}
      (value : d.value = .ctor info raw) (ref : info.isRef = true)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | read {d : LCNF.LetDecl .impure} {tail : Spec.Code}
      (kind : ReadBinding d) (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | box {d : LCNF.LetDecl .impure} {type : Expr} {x : FVarId} {tail : Spec.Code}
      (value : d.value = .box type x)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | inc {x : FVarId} {amount : Nat} {check : Bool} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.inc x amount check false tail)
  | dec {x : FVarId} {amount : Nat} {check : Bool} {known : Option Nat} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.dec x amount check false known tail)
  | persistent {code tail : Spec.Code}
      (skip : Elided code tail) (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName code
  | oset {x : FVarId} {i : Nat} {arg : Spec.Arg} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.oset x i arg tail)
  | uset {x : FVarId} {i : Nat} {y : FVarId} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.uset x i y tail)
  | sset {x : FVarId} {width offset : Nat} {y : FVarId} {ty : Expr} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.sset x width offset y ty tail)
  | setTag {x : FVarId} {tag : Nat} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.setTag x tag tail)
  | del {x : FVarId} {tail : Spec.Code}
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.del x tail)
  | jp {d : LCNF.FunDecl .impure} {k : Spec.Code}
      (noErasedParams : ∀ p ∈ d.params.toList, ImpureType.ofExpr? p.type ≠ some .erased)
      (bodyOk : GeneralDirectBody program selfName d.value)
      (contOk : GeneralDirectBody program selfName k) :
      GeneralDirectBody program selfName (.jp d k)
  | jmp {j : FVarId} {args : Array Spec.Arg} :
      GeneralDirectBody program selfName (.jmp j args)
  | directCall {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
      {tail : Spec.Code} {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
      (value : d.value = .fap callee args)
      (nonempty : args.isEmpty = false)
      (targetFound : program.findDecl? callee = some calleeDecl)
      (targetCode : calleeDecl.value = .code calleeBody)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
      (erasedArgs : ∀ (i : Nat) (p : Spec.Param) (a : Spec.Arg),
        calleeDecl.params[i]? = some p → args[i]? = some a →
        ImpureType.ofExpr? p.type = some .erased → a = .erased)
      (notSelfTail : callee ≠ selfName ∨ GeneralNotDirectReturn d.fvarId tail)
      (rest : GeneralDirectBody program selfName tail) :
      GeneralDirectBody program selfName (.let d tail)
  | cases {cs : LCNF.Cases .impure}
      (altsOk : ∀ alt ∈ cs.alts.toList, GeneralDirectAlt program selfName alt) :
      GeneralDirectBody program selfName (.cases cs)

inductive GeneralDirectAlt (program : ImpureProgram) (selfName : Name) :
    LCNF.Alt .impure → Prop where
  | ctor {info : LCNF.CtorInfo} {body : Spec.Code}
      (ok : GeneralDirectBody program selfName body) :
      GeneralDirectAlt program selfName (.ctorAlt info body)
  | default {body : Spec.Code}
      (ok : GeneralDirectBody program selfName body) :
      GeneralDirectAlt program selfName (.default body)

end

/-- Module-level closed fragment for `HostedGeneralSimulation`: every code
declaration is a regular non-void/non-erased `GeneralDirectBody`! -/
def GeneralDirectProgram (mod : Spec.Module) : Prop :=
  ∀ d ∈ mod.program.decls,
    ((mod.metaOf d.name).initClass = .regular ∧
      (∃ ty, ImpureType.ofExpr? d.type = some ty ∧ ty ≠ .erased ∧ ty ≠ .void) ∧
      ∃ body, d.value = .code body ∧ GeneralDirectBody mod.program d.name body) ∨
    (∃ attr, d.value = .extern attr)

/-- `GeneralDirectBody` is downward-closed under `SubCode`. -/
theorem GeneralDirectBody.of_subCode {program : ImpureProgram} {selfName : Name}
    {sub root : Spec.Code}
    (hRoot : GeneralDirectBody program selfName root)
    (hSub : SubCode sub root) :
    GeneralDirectBody program selfName sub := by
  induction hSub with
  | refl => exact hRoot
  | letTail _ ih =>
      cases ih hRoot with
      | erased _ r | literal _ _ r | enumCtor _ _ _ r | refCtor _ _ r
      | read _ r | box _ _ r | directCall _ _ _ _ _ _ _ r => exact r
      | persistent skip _ => cases skip
  | incTail _ ih =>
      cases ih hRoot with
      | inc r => exact r
      | persistent skip r => cases skip; exact r
  | decTail _ ih =>
      cases ih hRoot with
      | dec r => exact r
      | persistent skip r => cases skip; exact r
  | osetTail _ ih =>
      cases ih hRoot with
      | oset r => exact r
      | persistent skip _ => cases skip
  | usetTail _ ih =>
      cases ih hRoot with
      | uset r => exact r
      | persistent skip _ => cases skip
  | ssetTail _ ih =>
      cases ih hRoot with
      | sset r => exact r
      | persistent skip _ => cases skip
  | setTagTail _ ih =>
      cases ih hRoot with
      | setTag r => exact r
      | persistent skip _ => cases skip
  | delTail _ ih =>
      cases ih hRoot with
      | del r => exact r
      | persistent skip _ => cases skip
  | casesAlt hMem _ ih =>
      cases ih hRoot with
      | cases altsOk =>
          cases altsOk _ hMem with
          | ctor ok | default ok => exact ok
      | persistent skip _ => cases skip
  | jpBody _ ih =>
      cases ih hRoot with
      | jp _ bOk _ => exact bOk
      | persistent skip _ => cases skip
  | jpCont _ ih =>
      cases ih hRoot with
      | jp _ _ cOk => exact cOk
      | persistent skip _ => cases skip

private theorem SubCode.trans {a b c : Spec.Code} (h1 : SubCode a b) (h2 : SubCode b c) :
    SubCode a c := by
  induction h1 with
  | refl => exact h2
  | letTail _ ih => exact .letTail (ih h2)
  | incTail _ ih => exact .incTail (ih h2)
  | decTail _ ih => exact .decTail (ih h2)
  | osetTail _ ih => exact .osetTail (ih h2)
  | usetTail _ ih => exact .usetTail (ih h2)
  | ssetTail _ ih => exact .ssetTail (ih h2)
  | setTagTail _ ih => exact .setTagTail (ih h2)
  | delTail _ ih => exact .delTail (ih h2)
  | casesAlt hM _ ih => exact .casesAlt hM (ih h2)
  | jpBody _ ih => exact .jpBody (ih h2)
  | jpCont _ ih => exact .jpCont (ih h2)

/-! ## 3. Cache-Freedom, Tail-Call Invariance, Host Resolution, and `GeneralInternalFuncEntry` -/

private theorem stable_fold_gd {α β : Type} {xs : Array α} {step : β → α → β} (s : β)
    (stable : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  rw [← Array.foldl_toList]
  have keep : ∀ x ∈ xs.toList, step s x = s := by simpa using stable
  generalize xs.toList = items at keep ⊢
  induction items with
  | nil => rfl
  | cons x xs ih =>
      rw [List.foldl_cons, keep x (by simp)]
      exact ih fun y h => keep y (List.mem_cons_of_mem _ h)

mutual

private theorem generalDirectBody_no_cache {program : ImpureProgram} {selfName : Name} :
    ∀ {body : Spec.Code}, GeneralDirectBody program selfName body →
      ∀ names, collectCachedCallsCode names body = names
  | _, .done _, names => by simp [collectCachedCallsCode]
  | _, .erased value rest, names => by
      simpa [collectCachedCallsCode, value] using generalDirectBody_no_cache rest names
  | _, .literal value _ rest, names => by
      simpa [collectCachedCallsCode, value] using generalDirectBody_no_cache rest names
  | _, .enumCtor value _ _ rest, names => by
      simpa [collectCachedCallsCode, value] using generalDirectBody_no_cache rest names
  | _, .refCtor value _ rest, names => by
      simpa [collectCachedCallsCode, value] using generalDirectBody_no_cache rest names
  | _, .read kind rest, names => by
      cases kind <;> simp [collectCachedCallsCode, *, generalDirectBody_no_cache rest names]
  | _, .box value _ rest, names => by
      simpa [collectCachedCallsCode, value] using generalDirectBody_no_cache rest names
  | _, .inc rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .dec rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .persistent skip rest, names => by
      cases skip <;> simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .oset rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .uset rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .sset rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .setTag rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .del rest, names => by
      simpa [collectCachedCallsCode] using generalDirectBody_no_cache rest names
  | _, .jp _ bodyOk contOk, names => by
      simp [collectCachedCallsCode, generalDirectBody_no_cache bodyOk,
        generalDirectBody_no_cache contOk]
  | _, .jmp, names => by simp [collectCachedCallsCode]
  | _, .directCall value nonempty _ _ _ _ _ rest, names => by
      simp [collectCachedCallsCode, value, nonempty, generalDirectBody_no_cache rest names]
  | _, .cases altsOk, names => by
      simp only [collectCachedCallsCode]
      apply stable_fold_gd names
      intro alt _
      exact generalDirectAlt_no_cache (altsOk alt.val (Array.mem_toList_iff.mpr alt.property)) names

private theorem generalDirectAlt_no_cache {program : ImpureProgram} {selfName : Name} :
    ∀ {alt : LCNF.Alt .impure}, GeneralDirectAlt program selfName alt →
      ∀ names, collectCachedCallsAlt names alt = names
  | _, .ctor ok, names => by
      simpa [collectCachedCallsAlt] using generalDirectBody_no_cache ok names
  | _, .default ok, names => by
      simpa [collectCachedCallsAlt] using generalDirectBody_no_cache ok names

end

theorem GeneralDirectProgram.no_cache {mod : Spec.Module}
    (fragment : GeneralDirectProgram mod) :
    cachedDeclarationNames mod.program = #[] := by
  unfold cachedDeclarationNames
  apply stable_fold_gd
  intro d member
  rcases fragment d member with ⟨_, _, body, value, hBody⟩ | ⟨_, value⟩
  · simp only [value]; exact generalDirectBody_no_cache hBody #[]
  · simp [value]

theorem GeneralDirectProgram.no_initializers {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    art.artifact.symbolic.initializers = #[] := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, _runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact fragment.no_cache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  rw [← same]; exact loweredEmpty

private theorem containsDirectSelfTailCall_jumpArgs (fn : Fir.Wasm.Function)
    {xs rest : List Instruction}
    (hArgs : ∀ i ∈ xs, JumpArgInst i)
    (hRest : containsDirectSelfTailCall fn rest = false) :
    containsDirectSelfTailCall fn (xs ++ rest) = false := by
  induction xs with
  | nil => exact hRest
  | cons i is ih =>
      have hI := hArgs i (by simp)
      cases hI with
      | localGet _ | localGetObject _ | constZero _ _ =>
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
            ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))

private theorem containsDirectSelfTailCall_block_cons (fn : Fir.Wasm.Function)
    {l : FVarId} {entryCode bodyCode : List Instruction}
    (hEntry : containsDirectSelfTailCall fn entryCode = false)
    (hBody : containsDirectSelfTailCall fn bodyCode = false) :
    containsDirectSelfTailCall fn (.block l entryCode :: bodyCode) = false := by
  simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall, hEntry, hBody]

private theorem containsDirectSelfTailCall_localSets (fn : Fir.Wasm.Function)
    {ps : List Spec.Param} {rest : List Instruction}
    (hRest : containsDirectSelfTailCall fn rest = false) :
    containsDirectSelfTailCall fn ((ps.map fun p => Instruction.localSet p.fvarId) ++ rest) = false := by
  induction ps with
  | nil => exact hRest
  | cons _ _ ih =>
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using ih

private theorem compileJump_shape {ctx : Fir.Wasm.Context} {j : FVarId}
    {args : Array Spec.Arg} {code : List Instruction}
    (hJmp : compileJump ctx j args = .ok code) :
    ∃ (decl : LCNF.FunDecl .impure) (argCode : List Instruction), (∀ i ∈ argCode, JumpArgInst i) ∧
      code = argCode ++ ((decl.params.toList.map fun p => Instruction.localSet p.fvarId).reverse ++ [.br j]) := by
  unfold compileJump at hJmp
  cases hFind : findJoinPoint? ctx.joins j with
  | none => rw [hFind] at hJmp; simp [throw, throwThe, MonadExceptOf.throw] at hJmp
  | some decl =>
      rw [hFind] at hJmp; dsimp only at hJmp
      by_cases hEqSz : args.size = decl.params.size
      · simp only [bne_iff_ne, ne_eq, hEqSz, not_true_eq_false, ↓reduceIte] at hJmp
        obtain ⟨argCode, hFold, hEq⟩ := bind_success hJmp
        simp only [pure, Except.pure, Except.ok.injEq] at hEq
        refine ⟨decl, argCode, ?_, by simpa [List.map_reverse] using hEq.symm⟩
        rw [← Array.foldlM_toList] at hFold
        let stepFn : List Instruction → Spec.Param × Spec.Arg → Except CompileError (List Instruction) :=
          fun (instructions : List Instruction) (pair : Spec.Param × Spec.Arg) => do
            let expected ← checkedJoinParamKind decl pair.fst
            let (argument, actual) ←
              match pair.snd, expected with
              | .erased, .object => pure ([Instruction.i32Const AbiKind.object 0], AbiKind.object)
              | arg@(.fvar fvarId), .object =>
                  let compiled@(_, actual) ← compileArg ctx arg
                  if actual == AbiKind.tobject && guardedObjectJoinParam decl pair.fst then
                    pure ([Instruction.localGetObject fvarId], AbiKind.object)
                  else pure compiled
              | arg, _ => compileArg ctx arg
            unless actual.leanCompatible expected do
              throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
            return instructions ++ argument
        have hStepOne : ∀ {ac m : List Instruction} {pr : Spec.Param × Spec.Arg},
            stepFn ac pr = .ok m → ∃ i1, JumpArgInst i1 ∧ m = ac ++ [i1] := by
          intro ac m ⟨p', a'⟩ hm
          dsimp only [stepFn] at hm
          obtain ⟨exp', _, hm⟩ := bind_success hm
          have hRun : ∀ (c1 : List Instruction) (act' : AbiKind),
              (do
                unless act'.leanCompatible exp' do
                  throw (CompileError.malformed "jump argument is not Lean-compatible with its join parameter ABI")
                pure (ac ++ c1) : Except CompileError (List Instruction)) = Except.ok m →
              m = ac ++ c1 := by
            intro c1 act' hI
            by_cases hC : act'.leanCompatible exp' = true
            · simp only [hC, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hI; exact hI.symm
            · simp [hC, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hI
          cases a' with
          | erased =>
              cases exp' with
              | object =>
                  simp only [pure, Except.pure, Bind.bind, Except.bind] at hm
                  exact ⟨.i32Const .object 0, .constZero .object rfl, hRun _ _ hm⟩
              | _ =>
                  simp only [compileArg, pure, Except.pure, Bind.bind, Except.bind] at hm
                  exact ⟨.i32Const .erased 0, .constZero .erased rfl, hRun _ _ hm⟩
          | type _ hTy => nomatch hTy
          | fvar y =>
              cases exp' with
              | object =>
                  obtain ⟨⟨c1, act1⟩, hCA, hm⟩ := bind_success hm
                  cases hF : findLocalKind? ctx.localKinds y with
                  | none => simp [compileArg, hF] at hCA
                  | some kY =>
                      simp only [compileArg, hF, Except.ok.injEq, Prod.mk.injEq] at hCA
                      obtain ⟨rfl, rfl⟩ := hCA
                      by_cases hG : (kY == AbiKind.tobject && guardedObjectJoinParam decl p') = true
                      · simp only [hG, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hm
                        exact ⟨.localGetObject y, .localGetObject y, hRun _ _ hm⟩
                      · simp only [hG, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hm
                        exact ⟨.localGet y, .localGet y, hRun _ _ hm⟩
              | _ =>
                  obtain ⟨⟨c1, act1⟩, hCA, hm⟩ := bind_success hm
                  cases hF : findLocalKind? ctx.localKinds y with
                  | none => simp [compileArg, hF] at hCA
                  | some kY =>
                      simp only [compileArg, hF, Except.ok.injEq, Prod.mk.injEq] at hCA
                      obtain ⟨rfl, rfl⟩ := hCA
                      simp only [pure, Except.pure, Bind.bind, Except.bind] at hm
                      exact ⟨.localGet y, .localGet y, hRun _ _ hm⟩
        have go : ∀ (prs : List (Spec.Param × Spec.Arg)) (ac oc : List Instruction),
            (∀ i ∈ ac, JumpArgInst i) → prs.foldlM stepFn ac = .ok oc →
            ∀ i ∈ oc, JumpArgInst i := by
          intro prs; induction prs with
          | nil => intro ac oc hA hF; simp [pure, Except.pure] at hF; subst oc; exact hA
          | cons pr prs' ih =>
              intro ac oc hA hF; rw [List.foldlM_cons] at hF
              obtain ⟨m, hm, hr⟩ := bind_success hF
              obtain ⟨i1, hI1, rfl⟩ := hStepOne hm
              exact ih (ac ++ [i1]) oc (fun i hi => by
                rcases List.mem_append.mp hi with hL | hR
                · exact hA i hL
                · simp at hR; subst i; exact hI1) hr
        exact go (decl.params.zip args).toList [] argCode (by simp) hFold
      · simp [bne_iff_ne, ne_eq, hEqSz, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hJmp

private theorem generalNotDirectReturn_tail_ne {ctx : Fir.Wasm.Context} {x : FVarId}
    {tail : Spec.Code} {restCode : List Instruction}
    (hNot : GeneralNotDirectReturn x tail)
    (hComp : compileCode ctx tail = .ok restCode) :
    ∀ {y : FVarId}, y.name = x.name → restCode ≠ [.localGet y, .ret] := by
  intro y hSame
  cases hNot with
  | otherReturn ne =>
      rw [return_compiled hComp]; intro hEq
      have hName : _ = _ := congrArg FVarId.name (Instruction.localGet.inj (List.cons.inj hEq).1)
      exact ne (hName.trans hSame)
  | letBind =>
      obtain ⟨vCode, rCode, hHead, _, rfl⟩ := compileCode_let_inv hComp
      intro hEq
      cases vCode with
      | nil => simp at hEq
      | cons i1 is1 =>
          cases is1 with
          | nil =>
              cases rCode with
              | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hEq
                  cases hEq.2.1
              | cons _ _ =>
                  have hLen := congrArg List.length hEq; simp at hLen
          | cons _ _ =>
              have hLen := congrArg List.length hEq; simp at hLen
  | inc =>
      obtain ⟨_, _, rfl⟩ := compileCode_inc_nonPersistent_inv hComp
      intro hEq; simp at hEq
  | dec =>
      obtain ⟨_, _, rfl⟩ := compileCode_dec_nonPersistent_inv hComp
      intro hEq; simp at hEq
  | @oset _ idx _ _ =>
      obtain ⟨fc, fk, rc, _, _, rfl⟩ := compileCode_oset_inv hComp
      intro hEq
      have hMem : Instruction.call (.runtime (.objectSet idx fk)) ∈ [.localGet y, .ret] := by
        rw [← hEq]; simp
      simp at hMem
  | uset =>
      obtain ⟨_, _, rfl⟩ := compileCode_uset_inv hComp
      intro hEq; simp at hEq
  | sset =>
      obtain ⟨_, _, _, _, rfl⟩ := compileCode_sset_inv hComp
      intro hEq; simp at hEq
  | setTag =>
      obtain ⟨_, _, rfl⟩ := compileCode_setTag_inv hComp
      intro hEq; simp at hEq
  | del =>
      obtain ⟨_, _, rfl⟩ := compileCode_del_inv hComp
      intro hEq; simp at hEq
  | jp =>
      obtain ⟨_, _, _, _, rfl⟩ := compileCode_jp_inv_gen hComp
      intro hEq; simp at hEq
  | jmp =>
      obtain ⟨decl, argCode, _, rfl⟩ := compileJump_shape (compileCode_jmp_inv_gen hComp)
      intro hR
      have hLast := congrArg List.getLast? hR
      simp at hLast
  | @cases cs hasCtor =>
      obtain ⟨info0, c0, hMem0⟩ := hasCtor
      have hCore := finishCompileResult_eq_ok_iff.mp hComp
      rw [compileCodeCore.eq_def] at hCore; simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              have go : ∀ (alts : List (LCNF.Alt .impure)) (out : List Instruction),
                  (∃ info c, .ctorAlt info c ∈ alts) →
                  compileCaseChainWithM (compileCodeCore ctx) (caseDiscriminatorMode ctx cs.discr)
                    cs.discr alts fb = some (.ok out) →
                  out ≠ [.localGet y, .ret] := by
                intro alts
                induction alts with
                | nil => intro _ ⟨_, _, h⟩ _; cases h
                | cons a as ih =>
                    intro out hEx hCh
                    cases a with
                    | default _ =>
                        rw [compileCaseChainWithM.eq_def] at hCh
                        obtain ⟨i, c, hM⟩ := hEx
                        rcases List.mem_cons.mp hM with hH | hT
                        · cases hH
                        · exact ih out ⟨i, c, hT⟩ hCh
                    | alt _ _ _ h => nomatch h
                    | ctorAlt info c =>
                        rw [compileCaseChainWithM.eq_def] at hCh; dsimp only at hCh
                        by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx cs.discr) info = true
                        · simp only [hFit, ↓reduceIte] at hCh
                          cases h1 : compileCodeCore ctx c with
                          | none => rw [h1] at hCh; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh
                          | some r1 =>
                              cases r1 with
                              | error _ => rw [h1] at hCh; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh; cases hCh
                              | ok thenB =>
                                  rw [h1] at hCh
                                  cases h2 : compileCaseChainWithM (compileCodeCore ctx)
                                      (caseDiscriminatorMode ctx cs.discr) cs.discr as fb with
                                  | none => rw [h2] at hCh; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh
                                  | some r2 =>
                                      cases r2 with
                                      | error _ => rw [h2] at hCh; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hCh; cases hCh
                                      | ok elseB =>
                                          rw [h2] at hCh
                                          simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                                            ExceptT.mk, pure, ExceptT.pure] at hCh
                                          have hOut := Except.ok.inj (Option.some.inj hCh)
                                          subst out; intro hEq
                                          have hLen := congrArg List.length hEq
                                          cases hMode : caseDiscriminatorMode ctx cs.discr <;>
                                            simp [caseTagTest, caseTagEq, hMode] at hLen
                        · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hCh; cases hCh
              exact go cs.alts.toList restCode ⟨info0, c0, hMem0⟩ hCore

private theorem erased_compiled_gd {ctx : Fir.Wasm.Context} {d : LCNF.LetDecl .impure}
    {code : List Instruction} (hVal : d.value = .erased)
    (hComp : compileLetValue ctx d = .ok code) :
    code = [.i32Const .erased 0] := by
  unfold compileLetValue at hComp
  obtain ⟨_, _, hComp⟩ := bind_success hComp
  rw [hVal] at hComp
  simp only [pure, Except.pure, Except.ok.injEq] at hComp
  exact hComp.symm

private theorem compileArg_shape_gd {ctx : Fir.Wasm.Context} {arg : Spec.Arg}
    {fieldCode : List Instruction} {fieldKind : AbiKind}
    (hArg : compileArg ctx arg = .ok (fieldCode, fieldKind)) :
    fieldCode = [.i32Const .erased 0] ∨ ∃ y, fieldCode = [.localGet y] := by
  cases arg with
  | erased =>
      simp only [compileArg, Except.ok.injEq, Prod.mk.injEq] at hArg
      exact .inl hArg.1.symm
  | type _ hTy => nomatch hTy
  | fvar y =>
      cases hF : findLocalKind? ctx.localKinds y with
      | none => simp [compileArg, hF] at hArg
      | some _ =>
          simp only [compileArg, hF, Except.ok.injEq, Prod.mk.injEq] at hArg
          exact .inr ⟨y, hArg.1.symm⟩

mutual

private theorem generalDirectBody_no_selfTail {program : ImpureProgram} (fn : Fir.Wasm.Function) :
    ∀ {body : Spec.Code}, GeneralDirectBody program fn.name body →
      ∀ {ctx : Fir.Wasm.Context} {code : List Instruction},
      compileCode ctx body = .ok code →
      containsDirectSelfTailCall fn code = false
  | _, .done _, _, _, compiled => by
      rw [return_compiled compiled]
      simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
  | _, .erased value rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      rw [bodyEq, erased_compiled_gd value valueCompiled]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .literal (lit := lit) value scalar rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨_, _, _, valueEq⟩ := literal_compiled value valueCompiled
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [compileLiteral, containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
            using generalDirectBody_no_selfTail fn rest restCompiled
  | _, .enumCtor value _ _ rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨_, hEq⟩ := enum_compiled value valueCompiled
      rw [bodyEq, hEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .refCtor (raw := raw) value _ rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨_, _, hEq, _⟩ := compiled_constructor value valueCompiled
      rw [bodyEq, hEq, List.append_assoc, List.append_assoc, Array.toList_map]
      apply containsDirectSelfTailCall_operands_dc fn raw.toList
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .read kind rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      have hRest := generalDirectBody_no_selfTail fn rest restCompiled
      cases kind with
      | object _ _ rhs _ =>
          obtain ⟨_, hEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, hEq]
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hRest
      | usize _ _ rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hRest
      | scalar _ _ _ rhs shape =>
          obtain ⟨_, hTy⟩ := shape
          rw [bodyEq, scalar_compiled rhs hTy valueCompiled]
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hRest
      | unbox _ rhs shape =>
          obtain ⟨_, hTy⟩ := shape
          rw [bodyEq, unbox_compiled rhs hTy valueCompiled]
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hRest
      | shared _ rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using hRest
  | _, .box value _ rest, _, _, compiled => by
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ :=
        compileCode_let_inv compiled
      obtain ⟨_, _, _, _, _, hEq⟩ := Fir.Wasm.Concrete.SpecHeap.compiled_box value valueCompiled
      rw [bodyEq, hEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .inc rest, _, _, compiled => by
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_inc_nonPersistent_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .dec rest, _, _, compiled => by
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_dec_nonPersistent_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .persistent skip rest, _, _, compiled => by
      rw [Elided.lower skip] at compiled
      exact generalDirectBody_no_selfTail fn rest compiled
  | _, .oset rest, _, _, compiled => by
      obtain ⟨fieldCode, _, restCode, hArg, restCompiled, bodyEq⟩ := compileCode_oset_inv compiled
      rw [bodyEq]
      rcases compileArg_shape_gd hArg with rfl | ⟨_, rfl⟩ <;>
        simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
          generalDirectBody_no_selfTail fn rest restCompiled
  | _, .uset rest, _, _, compiled => by
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_uset_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .sset rest, _, _, compiled => by
      obtain ⟨_, restCode, _, restCompiled, bodyEq⟩ := compileCode_sset_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .setTag rest, _, _, compiled => by
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_setTag_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .del rest, _, _, compiled => by
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_del_inv compiled
      rw [bodyEq]
      simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall] using
        generalDirectBody_no_selfTail fn rest restCompiled
  | _, .jp _ bodyOk contOk, _, _, compiled => by
      obtain ⟨entryCode, bodyCode, hEntry, hBody, bodyEq⟩ := compileCode_jp_inv_gen compiled
      rw [bodyEq]
      exact containsDirectSelfTailCall_block_cons fn
        (generalDirectBody_no_selfTail fn contOk hEntry)
        (generalDirectBody_no_selfTail fn bodyOk hBody)
  | _, .jmp, _, _, compiled => by
      obtain ⟨decl, argCode, hArgs, bodyEq⟩ := compileJump_shape (compileCode_jmp_inv_gen compiled)
      rw [bodyEq]
      apply containsDirectSelfTailCall_jumpArgs fn hArgs
      rw [← List.map_reverse]
      exact containsDirectSelfTailCall_localSets fn
        (by simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall])
  | _, .directCall (d := d) (callee := callee) value nonempty _ _ _ _ notSelfTail rest, _, _, compiled => by
      obtain ⟨_, argCode, _, restCode, _, hArgs, hRest, rfl⟩ :=
        directCall_lowered value nonempty compiled
      rw [List.append_assoc]
      apply containsDirectSelfTailCall_declArgs fn (compileDeclarationArguments_all_declArgInst hArgs)
      have hTail := generalDirectBody_no_selfTail fn rest hRest
      simp only [List.cons_append, List.nil_append]
      rcases notSelfTail with hNe | hNotRet
      · cases restCode with
        | nil =>
            simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
        | cons r1 rs =>
            cases r1 with
            | localGet y =>
                cases rs with
                | cons r2 rs' =>
                    cases r2 with
                    | ret =>
                        cases rs' with
                        | nil =>
                            have hNeB : (callee == fn.name) = false := beq_false_of_ne hNe
                            simp [containsDirectSelfTailCall, hNeB]
                        | cons _ _ =>
                            simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                              using hTail
                    | _ =>
                        simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                          using hTail
                | nil =>
                    simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
            | _ =>
                simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                  using hTail
      · cases restCode with
        | nil =>
            simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
        | cons r1 rs =>
            cases r1 with
            | localGet y =>
                cases rs with
                | cons r2 rs' =>
                    cases r2 with
                    | ret =>
                        cases rs' with
                        | nil =>
                            by_cases hSame : y.name = d.fvarId.name
                            · exact False.elim (generalNotDirectReturn_tail_ne hNotRet hRest hSame rfl)
                            · simp only [containsDirectSelfTailCall, Bool.and_eq_false_iff]
                              left; right
                              have hNeS : (d.fvarId.name == y.name) = false :=
                                beq_false_of_ne (Ne.symm hSame)
                              simpa [Fir.Wasm.Emit.TailCall.sameFVar] using hNeS
                        | cons _ _ =>
                            simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                              using hTail
                    | _ =>
                        simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                          using hTail
                | nil =>
                    simp [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
            | _ =>
                simpa [containsDirectSelfTailCall, instructionContainsDirectSelfTailCall]
                  using hTail
  | _, .cases (cs := cs) altsOk, ctx, _, compiled => by
      have hCore := finishCompileResult_eq_ok_iff.mp compiled
      rw [compileCodeCore.eq_def] at hCore; simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              have hFbOk : containsDirectSelfTailCall fn fb = false := by
                unfold compileCaseFallbackWithM at hFb
                cases hFind : cs.alts.toList.find? isDefaultAlt with
                | none =>
                    rw [hFind] at hFb; simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                    cases hFb; rfl
                | some a =>
                    rw [hFind] at hFb
                    cases a with
                    | ctorAlt _ _ =>
                        simp [pure, ExceptT.pure, ExceptT.mk] at hFb; cases hFb; rfl
                    | alt _ _ _ h => nomatch h
                    | default c =>
                        have hMem : LCNF.Alt.default c ∈ cs.alts.toList :=
                          List.mem_of_find?_eq_some hFind
                        exact generalDirectAlt_no_selfTail fn (altsOk (.default c) hMem)
                          (finishCompileResult_eq_ok_iff.mpr hFb)
              exact containsDirectSelfTailCall_cases_chain fn hFbOk
                (fun info c hm code' hc' =>
                  generalDirectAlt_no_selfTail fn (altsOk (.ctorAlt info c) hm) hc')
                hCore

private theorem generalDirectAlt_no_selfTail {program : ImpureProgram} (fn : Fir.Wasm.Function) :
    ∀ {alt : LCNF.Alt .impure}, GeneralDirectAlt program fn.name alt →
      ∀ {ctx : Fir.Wasm.Context} {code : List Instruction},
      compileCode ctx alt.getCode = .ok code →
      containsDirectSelfTailCall fn code = false
  | _, .ctor ok, _, _, compiled => generalDirectBody_no_selfTail fn ok compiled
  | _, .default ok, _, _, compiled => generalDirectBody_no_selfTail fn ok compiled

end

theorem GeneralDirectBody.unchanged {program : ImpureProgram} {ctx : Fir.Wasm.Context}
    {fn : Fir.Wasm.Function} {body : Spec.Code}
    (hBody : GeneralDirectBody program fn.name body)
    (compiled : compileCode ctx body = .ok fn.body) :
    (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
  simp only [Fir.Wasm.Emit.TailCall.rewriteFunction,
    generalDirectBody_no_selfTail fn hBody compiled, Bool.not_false, ↓reduceIte]

/-- Runtime operations that can be emitted by any `GeneralDirectBody`. -/
inductive GeneralDirectRuntimeOp : RuntimeOp → Prop where
  | direct {op : RuntimeOp} (h : DirectCallRuntimeOp op) : GeneralDirectRuntimeOp op
  | box (scalar res : AbiKind) : GeneralDirectRuntimeOp (.box scalar res)
  | objectSet (i : Nat) (fk : AbiKind) : GeneralDirectRuntimeOp (.objectSet i fk)
  | usizeSet (i : Nat) : GeneralDirectRuntimeOp (.usizeSet i)
  | scalarSet (w off : Nat) (fk : AbiKind) (hNotUsize : fk ≠ .usize) :
      GeneralDirectRuntimeOp (.scalarSet w off fk)
  | setTag (tag : Nat) : GeneralDirectRuntimeOp (.setTag tag)
  | delete : GeneralDirectRuntimeOp .delete

def onlyGeneralDirectRuntime : List Instruction → Prop
  | [] => True
  | .call (.runtime op) :: rest => GeneralDirectRuntimeOp op ∧ onlyGeneralDirectRuntime rest
  | .block _ body :: rest => onlyGeneralDirectRuntime body ∧ onlyGeneralDirectRuntime rest
  | .loop _ body :: rest => onlyGeneralDirectRuntime body ∧ onlyGeneralDirectRuntime rest
  | .ifElse yes no :: rest =>
      onlyGeneralDirectRuntime yes ∧ onlyGeneralDirectRuntime no ∧ onlyGeneralDirectRuntime rest
  | _ :: rest => onlyGeneralDirectRuntime rest
termination_by code => sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals omega

private theorem onlyGeneralDirectRuntime_declArgs {xs rest : List Instruction}
    (hArgs : ∀ i ∈ xs, DeclArgInst i) (hRest : onlyGeneralDirectRuntime rest) :
    onlyGeneralDirectRuntime (xs ++ rest) := by
  induction xs with
  | nil => exact hRest
  | cons i is ih =>
      have hHead := hArgs i (by simp)
      have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      cases hHead <;> simpa [onlyGeneralDirectRuntime] using hTail

private theorem onlyGeneralDirectRuntime_jumpArgs {xs rest : List Instruction}
    (hArgs : ∀ i ∈ xs, JumpArgInst i) (hRest : onlyGeneralDirectRuntime rest) :
    onlyGeneralDirectRuntime (xs ++ rest) := by
  induction xs with
  | nil => exact hRest
  | cons i is ih =>
      have hHead := hArgs i (by simp)
      have hTail := ih (fun j hj => hArgs j (List.mem_cons_of_mem _ hj))
      cases hHead <;> simpa [onlyGeneralDirectRuntime] using hTail

private theorem onlyGeneralDirectRuntime_operands (raw : List Spec.Arg)
    {rest : List Instruction} (hb : onlyGeneralDirectRuntime rest) :
    onlyGeneralDirectRuntime (raw.map operand ++ rest) := by
  induction raw with
  | nil => exact hb
  | cons arg args ih =>
      cases arg with
      | erased => simp only [List.map_cons, operand, List.cons_append, onlyGeneralDirectRuntime]; exact ih
      | fvar y => simp only [List.map_cons, operand, List.cons_append, onlyGeneralDirectRuntime]; exact ih
      | type _ hTy => nomatch hTy

private theorem onlyGeneralDirectRuntime_fold_good (code : List Instruction)
    (allowed : onlyGeneralDirectRuntime code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (good : ∀ op ∈ state.1, GeneralDirectRuntimeOp op) :
    ∀ op ∈ (code.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state).1,
      GeneralDirectRuntimeOp op := by
  cases code with
  | nil => simpa using good
  | cons instruction rest =>
      have restAllowed : onlyGeneralDirectRuntime rest := by
        cases instruction with
        | call target => cases target <;> simp_all [onlyGeneralDirectRuntime]
        | _ => simp_all [onlyGeneralDirectRuntime]
      have afterHead : ∀ op ∈ (Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state instruction).1,
          GeneralDirectRuntimeOp op := by
        cases instruction with
        | call target =>
            cases target with
            | runtime op =>
                simp [onlyGeneralDirectRuntime] at allowed
                have opAllowed : GeneralDirectRuntimeOp op := allowed.1
                simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
                by_cases seen : state.2.contains op
                · simp only [seen]; exact good
                · simp only [seen]
                  intro other member
                  rcases Array.mem_push.mp member with old | equal
                  · exact good other old
                  · cases equal; exact opAllowed
            | declaration _ =>
                simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
        | block _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyGeneralDirectRuntime] at allowed
            exact onlyGeneralDirectRuntime_fold_good body allowed.1 state good
        | loop _ body =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyGeneralDirectRuntime] at allowed
            exact onlyGeneralDirectRuntime_fold_good body allowed.1 state good
        | ifElse yes no =>
            simp only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def]
            simp [onlyGeneralDirectRuntime] at allowed
            have first := onlyGeneralDirectRuntime_fold_good yes allowed.1 state good
            exact onlyGeneralDirectRuntime_fold_good no allowed.2.1 _ first
        | _ => simpa only [Fir.Wasm.collectRuntimeOpsFrom.collectInstruction.eq_def] using good
      exact onlyGeneralDirectRuntime_fold_good rest restAllowed _ afterHead
termination_by sizeOf code
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals omega

private theorem collectRuntimeOps_generalDirect_good {functions : Array Fir.Wasm.Function}
    (goodFunctions : ∀ fn ∈ functions, onlyGeneralDirectRuntime fn.body) :
    ∀ op ∈ Fir.Wasm.collectRuntimeOps functions, GeneralDirectRuntimeOp op := by
  unfold Fir.Wasm.collectRuntimeOps Fir.Wasm.collectRuntimeOpsFrom
  rw [← Array.foldl_toList]
  let state0 : Array RuntimeOp × Std.HashSet RuntimeOp :=
    (#[], Std.HashSet.emptyWithCapacity functions.size)
  have stateGood : ∀ op ∈ state0.1, GeneralDirectRuntimeOp op := by
    intro op member; simp [state0] at member
  have go : ∀ rows : List Fir.Wasm.Function,
      (∀ fn ∈ rows, onlyGeneralDirectRuntime fn.body) →
      ∀ (state : Array RuntimeOp × Std.HashSet RuntimeOp), (∀ op ∈ state.1, GeneralDirectRuntimeOp op) →
        ∀ op ∈ (rows.foldl (fun (state : Array RuntimeOp × Std.HashSet RuntimeOp) (fn : Fir.Wasm.Function) =>
          fn.body.foldl Fir.Wasm.collectRuntimeOpsFrom.collectInstruction state) state).1,
          GeneralDirectRuntimeOp op := by
    intro rows
    induction rows with
    | nil => intro _ state good; simpa using good
    | cons fn rest ih =>
        intro permitted state good
        have bodyGood := onlyGeneralDirectRuntime_fold_good fn.body
          (permitted fn (by simp)) state good
        exact ih (fun other member => permitted other (List.mem_cons_of_mem _ member)) _ bodyGood
  have finalGood := go functions.toList (fun fn member => goodFunctions fn
    (Array.mem_toList_iff.mp member)) state0 stateGood
  simpa [state0, Array.foldl_toList] using finalGood

private theorem onlyGeneralDirectRuntime_cases_chain
    {ctx : Fir.Wasm.Context} {discr : FVarId} {alts : List (LCNF.Alt .impure)}
    {fb out : List Instruction}
    (hFb : onlyGeneralDirectRuntime fb)
    (hAlts : ∀ info c, .ctorAlt info c ∈ alts → ∀ code, compileCode ctx c = .ok code →
      onlyGeneralDirectRuntime code)
    (hChain : compileCaseChainWithM (compileCodeCore ctx)
      (caseDiscriminatorMode ctx discr) discr alts fb = some (.ok out)) :
    onlyGeneralDirectRuntime out := by
  induction alts generalizing out with
  | nil =>
      rw [compileCaseChainWithM.eq_def] at hChain
      simp [pure, ExceptT.pure, ExceptT.mk] at hChain
      cases hChain; exact hFb
  | cons a as ih =>
      cases a with
      | default _ =>
          rw [compileCaseChainWithM.eq_def] at hChain
          exact ih (fun i c hm => hAlts i c (List.mem_cons_of_mem _ hm)) hChain
      | alt _ _ _ h => nomatch h
      | ctorAlt info c =>
          rw [compileCaseChainWithM.eq_def] at hChain; dsimp only at hChain
          by_cases hFit : caseConstructorTagFits (caseDiscriminatorMode ctx discr) info = true
          · simp only [hFit, ↓reduceIte] at hChain
            cases h1 : compileCodeCore ctx c with
            | none => rw [h1] at hChain; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
            | some r1 =>
                cases r1 with
                | error _ => rw [h1] at hChain; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain; cases hChain
                | ok thenB =>
                    rw [h1] at hChain
                    cases h2 : compileCaseChainWithM (compileCodeCore ctx)
                        (caseDiscriminatorMode ctx discr) discr as fb with
                    | none => rw [h2] at hChain; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain
                    | some r2 =>
                        cases r2 with
                        | error _ => rw [h2] at hChain; simp [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk] at hChain; cases hChain
                        | ok elseB =>
                            rw [h2] at hChain
                            simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont,
                              ExceptT.mk, pure, ExceptT.pure] at hChain
                            have hOut := Except.ok.inj (Option.some.inj hChain)
                            subst out
                            have hThen := hAlts info c (by simp) thenB (finishCompileResult_eq_ok_iff.mpr h1)
                            have hElse := ih (fun i' c' hm => hAlts i' c' (List.mem_cons_of_mem _ hm)) h2
                            cases hMode : caseDiscriminatorMode ctx discr <;>
                              simp [caseTagTest, caseTagEq, onlyGeneralDirectRuntime,
                                GeneralDirectRuntimeOp.direct, DirectCallRuntimeOp.getTag, hThen, hElse]
          · simp [hFit, throw, throwThe, MonadExceptOf.throw, ExceptT.mk] at hChain; cases hChain

private theorem check_update_tail_gd {g : Spec.Check.Context} :
    (∀ {x i arg tail}, Spec.Check.code g (.oset x i arg tail) = .ok () → Spec.Check.code g tail = .ok ()) ∧
    (∀ {x i y tail}, Spec.Check.code g (.uset x i y tail) = .ok () → Spec.Check.code g tail = .ok ()) ∧
    (∀ {x w off y ty tail}, Spec.Check.code g (.sset x w off y ty tail) = .ok () → Spec.Check.code g tail = .ok ()) ∧
    (∀ {x tag tail}, Spec.Check.code g (.setTag x tag tail) = .ok () → Spec.Check.code g tail = .ok ()) ∧
    (∀ {x tail}, Spec.Check.code g (.del x tail) = .ok () → Spec.Check.code g tail = .ok ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x i arg tail h
    unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    exact h
  · intro x i y tail h
    unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    exact h
  · intro x w off y ty tail h
    unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    exact h
  · intro x tag tail h
    unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    exact h
  · intro x tail h
    unfold Spec.Check.code at h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    obtain ⟨_, _, h⟩ := validator_bind_ok h
    exact h

private theorem onlyGeneralDirectRuntime_localSets {ps : List Spec.Param}
    {rest : List Instruction} (hRest : onlyGeneralDirectRuntime rest) :
    onlyGeneralDirectRuntime ((ps.map fun p => Instruction.localSet p.fvarId) ++ rest) := by
  induction ps with
  | nil => exact hRest
  | cons _ _ ih => simpa [onlyGeneralDirectRuntime] using ih

mutual

theorem GeneralDirectBody.only_runtime_ops {program : ImpureProgram} {selfName : Name} :
    ∀ {body : Spec.Code}, GeneralDirectBody program selfName body →
      ∀ {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction},
        Spec.Check.code g body = .ok () →
        compileCode ctx body = .ok code →
        (∀ x w off y ty tail, SubCode (.sset x w off y ty tail) body →
          findLocalKind? ctx.localKinds y ≠ some .usize) →
        onlyGeneralDirectRuntime code
  | _, .done _, _, _, _, _, compiled, _ => by
      rw [return_compiled compiled]; simp [onlyGeneralDirectRuntime]
  | _, .erased value rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      rw [bodyEq, erased_compiled_gd value valueCompiled]
      simpa [onlyGeneralDirectRuntime] using
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))
  | _, .literal (lit := lit) rhs scalar rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨_, _, _, valueEq⟩ := literal_compiled rhs valueCompiled
      cases lit with
      | nat n => exact False.elim (scalar ⟨_, .nat n⟩)
      | str s => exact False.elim (scalar ⟨_, .str s⟩)
      | _ =>
          rw [bodyEq, valueEq]
          simpa [onlyGeneralDirectRuntime, compileLiteral] using
            GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
              (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))
  | _, .enumCtor rhs _ _ rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨_, constructorCode⟩ := enum_compiled rhs valueCompiled
      rw [bodyEq, constructorCode]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.direct, DirectCallRuntimeOp.balanced,
        BalancedRCRuntimeOp.allocCtor,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))]
  | _, .refCtor (info := info) (raw := raw) rhs _ rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨kinds, result, valueEq, _⟩ := compiled_constructor rhs valueCompiled
      rw [bodyEq, valueEq, List.append_assoc, List.append_assoc, Array.toList_map]
      apply onlyGeneralDirectRuntime_operands raw.toList
      simp only [List.cons_append, List.nil_append, onlyGeneralDirectRuntime]
      exact ⟨.direct (.balanced (.allocCtor info kinds result)),
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))⟩
  | _, .read kind rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨checkedTy, _, typeFromCheck, headChecked, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      have restAllowed := GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
        (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))
      cases kind with
      | object i x rhs _ =>
          obtain ⟨_, valueEq⟩ := projection_compiled rhs valueCompiled
          rw [bodyEq, valueEq]
          simp [onlyGeneralDirectRuntime, restAllowed, GeneralDirectRuntimeOp.direct,
            DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.objectProj]
      | usize i x rhs =>
          rw [bodyEq, usize_compiled rhs valueCompiled]
          simp [onlyGeneralDirectRuntime, restAllowed, GeneralDirectRuntimeOp.direct,
            DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.usizeProj]
      | scalar i off x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          have sameTy : checkedTy = .scalar scalarTy :=
            Option.some.inj (typeFromCheck.symm.trans scalarType)
          subst checkedTy
          have notUSize : scalarTy ≠ .usize := check_sproj_not_usize_dc rhs headChecked
          rw [bodyEq, scalar_compiled rhs scalarType valueCompiled]
          have laneNotUSize : (scalarKind scalarTy).abiKind ≠ .usize := by
            cases scalarTy <;> first | exact False.elim (notUSize rfl) | simp [scalarKind, BoxedScalarKind.abiKind]
          simp only [List.cons_append, List.nil_append, onlyGeneralDirectRuntime]
          exact ⟨.direct (.balanced (.scalarProj i off (scalarKind scalarTy).abiKind laneNotUSize)), restAllowed⟩
      | unbox x rhs scalarShape =>
          obtain ⟨scalarTy, scalarType⟩ := scalarShape
          rw [bodyEq, unbox_compiled rhs scalarType valueCompiled]
          simp [onlyGeneralDirectRuntime, restAllowed, GeneralDirectRuntimeOp.direct,
            DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.unbox]
      | shared x rhs =>
          rw [bodyEq, shared_compiled rhs valueCompiled]
          simp [onlyGeneralDirectRuntime, restAllowed, GeneralDirectRuntimeOp.direct,
            DirectCallRuntimeOp.balanced, BalancedRCRuntimeOp.shared]
  | _, .box rhs _ rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨valueCode, restCode, valueCompiled, restCompiled, bodyEq⟩ := compileCode_let_inv compiled
      obtain ⟨sK, rK, _, _, _, valueEq⟩ := Fir.Wasm.Concrete.SpecHeap.compiled_box rhs valueCompiled
      rw [bodyEq, valueEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.box,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))]
  | _, .inc rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_inc_tail_dc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_inc_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.direct, DirectCallRuntimeOp.balanced,
        BalancedRCRuntimeOp.inc,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.incTail (.refl _))))]
  | _, .dec rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_dec_tail_dc checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_dec_nonPersistent_inv compiled
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.direct, DirectCallRuntimeOp.balanced,
        BalancedRCRuntimeOp.dec,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.decTail (.refl _))))]
  | _, .persistent (tail := tail') skip rest, g, _, _, checked, compiled, hNoU => by
      have tailChecked : Spec.Check.code g tail' = .ok () := by
        cases skip with
        | inc => exact check_inc_tail_dc checked
        | dec => exact check_dec_tail_dc checked
      rw [Elided.lower skip] at compiled
      exact GeneralDirectBody.only_runtime_ops rest tailChecked compiled (by
        intro x w off y ty t hSub
        cases skip with
        | inc => exact hNoU x w off y ty t (hSub.trans (.incTail (.refl _)))
        | dec => exact hNoU x w off y ty t (hSub.trans (.decTail (.refl _))))
  | _, .oset rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_update_tail_gd.1 checked
      obtain ⟨fieldCode, _, restCode, hArg, restCompiled, bodyEq⟩ := compileCode_oset_inv compiled
      rw [bodyEq]
      rcases compileArg_shape_gd hArg with rfl | ⟨_, rfl⟩ <;>
        simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.objectSet,
          GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
            (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.osetTail (.refl _))))]
  | _, .uset rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_update_tail_gd.2.1 checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_uset_inv compiled
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.usizeSet,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.usetTail (.refl _))))]
  | _, .sset rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_update_tail_gd.2.2.1 checked
      obtain ⟨fk, restCode, hFind, restCompiled, bodyEq⟩ := compileCode_sset_inv compiled
      have hNotU : fk ≠ .usize := by
        intro hEq; subst fk
        exact hNoU _ _ _ _ _ _ (.refl _) hFind
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.scalarSet _ _ _ hNotU,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.ssetTail (.refl _))))]
  | _, .setTag rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_update_tail_gd.2.2.2.1 checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_setTag_inv compiled
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.setTag,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.setTagTail (.refl _))))]
  | _, .del rest, _, _, _, checked, compiled, hNoU => by
      have tailChecked := check_update_tail_gd.2.2.2.2 checked
      obtain ⟨restCode, restCompiled, bodyEq⟩ := compileCode_del_inv compiled
      rw [bodyEq]
      simp [onlyGeneralDirectRuntime, GeneralDirectRuntimeOp.delete,
        GeneralDirectBody.only_runtime_ops rest tailChecked restCompiled
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.delTail (.refl _))))]
  | _, .jp _ bodyOk contOk, _, _, _, checked, compiled, hNoU => by
      obtain ⟨⟨gB, hCB⟩, ⟨gK, hCK⟩⟩ := check_jp_inv checked
      obtain ⟨entryCode, bodyCode, hEntry, hBody, bodyEq⟩ := compileCode_jp_inv_gen compiled
      rw [bodyEq]
      simp only [List.singleton_append, onlyGeneralDirectRuntime]
      exact ⟨GeneralDirectBody.only_runtime_ops contOk hCK hEntry
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.jpCont (.refl _)))),
        GeneralDirectBody.only_runtime_ops bodyOk hCB hBody
          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.jpBody (.refl _))))⟩
  | _, .jmp, _, _, _, _, compiled, _ => by
      obtain ⟨decl, argCode, hArgs, bodyEq⟩ := compileJump_shape (compileCode_jmp_inv_gen compiled)
      rw [bodyEq]
      apply onlyGeneralDirectRuntime_jumpArgs hArgs
      rw [← List.map_reverse]
      exact onlyGeneralDirectRuntime_localSets (by simp [onlyGeneralDirectRuntime])
  | _, .directCall value nonempty _ _ _ _ _ rest, _, _, _, checked, compiled, hNoU => by
      obtain ⟨_, _, _, _, tailChecked⟩ := check_let_tail_dc checked
      obtain ⟨_, argCode, _, restCode, _, hArgs, hRest, rfl⟩ :=
        directCall_lowered value nonempty compiled
      rw [List.append_assoc]
      apply onlyGeneralDirectRuntime_declArgs (compileDeclarationArguments_all_declArgInst hArgs)
      simp only [List.cons_append, List.nil_append, onlyGeneralDirectRuntime]
      exact GeneralDirectBody.only_runtime_ops rest tailChecked hRest
        (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.letTail (.refl _))))
  | _, .cases (cs := cs) altsOk, _, ctx, _, checked, compiled, hNoU => by
      obtain ⟨_, hAltsCheck⟩ := check_cases_alts_dc checked
      have hCore := finishCompileResult_eq_ok_iff.mp compiled
      rw [compileCodeCore.eq_def] at hCore; simp only at hCore
      cases hFb : compileCaseFallbackWithM (compileCodeCore ctx) cs.alts.toList with
      | none => rw [hFb] at hCore; cases hCore
      | some fbRes =>
          cases fbRes with
          | error _ => rw [hFb] at hCore; cases hCore
          | ok fb =>
              rw [hFb] at hCore
              have hFbOk : onlyGeneralDirectRuntime fb := by
                unfold compileCaseFallbackWithM at hFb
                cases hFind : cs.alts.toList.find? isDefaultAlt with
                | none =>
                    rw [hFind] at hFb; simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                    cases hFb; simp [onlyGeneralDirectRuntime]
                | some a =>
                    rw [hFind] at hFb
                    cases a with
                    | ctorAlt _ _ =>
                        simp [pure, ExceptT.pure, ExceptT.mk] at hFb
                        cases hFb; simp [onlyGeneralDirectRuntime]
                    | alt _ _ _ h => nomatch h
                    | default c =>
                        have hMem : LCNF.Alt.default c ∈ cs.alts.toList := List.mem_of_find?_eq_some hFind
                        obtain ⟨g', hG'⟩ := hAltsCheck (.default c) hMem
                        exact GeneralDirectAlt.only_runtime_ops (altsOk (.default c) hMem)
                          hG' (finishCompileResult_eq_ok_iff.mpr hFb)
                          (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.casesAlt hMem (.refl _))))
              exact onlyGeneralDirectRuntime_cases_chain hFbOk
                (fun info c hm code' hc' => by
                  obtain ⟨g', hG'⟩ := hAltsCheck (.ctorAlt info c) hm
                  exact GeneralDirectAlt.only_runtime_ops (altsOk (.ctorAlt info c) hm) hG' hc'
                    (fun x w off y ty t hSub => hNoU x w off y ty t (hSub.trans (.casesAlt hm (.refl _)))))
                hCore

private theorem GeneralDirectAlt.only_runtime_ops {program : ImpureProgram} {selfName : Name} :
    ∀ {alt : LCNF.Alt .impure}, GeneralDirectAlt program selfName alt →
      ∀ {g : Spec.Check.Context} {ctx : Fir.Wasm.Context} {code : List Instruction},
        Spec.Check.code g alt.getCode = .ok () →
        compileCode ctx alt.getCode = .ok code →
        (∀ x w off y ty tail, SubCode (.sset x w off y ty tail) alt.getCode →
          findLocalKind? ctx.localKinds y ≠ some .usize) →
        onlyGeneralDirectRuntime code
  | _, .ctor hB, _, _, _, hC, hComp, hNoU => GeneralDirectBody.only_runtime_ops hB hC hComp hNoU
  | _, .default hB, _, _, _, hC, hComp, hNoU => GeneralDirectBody.only_runtime_ops hB hC hComp hNoU

end

private theorem GeneralDirectRuntimeOp.concrete_resolves {operation : RuntimeOp}
    (allowed : GeneralDirectRuntimeOp operation) (wellFormed : operation.abiWellFormed = true) :
    ConcreteRuntimeImportResolves operation := by
  cases allowed with
  | direct h =>
      cases h with
      | balanced hb => exact BalancedRCRuntimeOp.concrete_resolves hb wellFormed
      | getTag => refine ⟨FirTalos.Concrete.getTagFn, rfl, ?_, ?_⟩ <;> rfl
  | box scalar res =>
      have hSc : scalar.isScalar = true :=
        (by simpa [RuntimeOp.abiWellFormed, Bool.and_eq_true] using wellFormed :
          scalar.isScalar = true ∧ res.isObjectLike = true).1
      cases scalar <;> simp [AbiKind.isScalar] at hSc
      · refine ⟨FirTalos.Concrete.boxFn .uint8 res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .uint16 res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .uint32 res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .uint64 res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .usize res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .float32 res, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.boxFn .float res, rfl, ?_, ?_⟩ <;> rfl
  | objectSet i fk =>
      refine ⟨FirTalos.Concrete.objectSetFn i fk, rfl, ?_, ?_⟩ <;>
        cases fk <;> rfl
  | usizeSet i =>
      refine ⟨FirTalos.Concrete.usizeSetFn i, rfl, ?_, ?_⟩ <;> rfl
  | scalarSet w off fk hNotUsize =>
      have hSc : fk.isScalar = true := by simpa [RuntimeOp.abiWellFormed] using wellFormed
      cases fk <;> simp [AbiKind.isScalar] at hSc
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .uint8, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .uint16, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .uint32, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .uint64, rfl, ?_, ?_⟩ <;> rfl
      · exact False.elim (hNotUsize rfl)
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .float32, rfl, ?_, ?_⟩ <;> rfl
      · refine ⟨FirTalos.Concrete.scalarSetFn w off .float, rfl, ?_, ?_⟩ <;> rfl
  | setTag tag =>
      refine ⟨FirTalos.Concrete.setTagFn tag, rfl, ?_, ?_⟩ <;> rfl
  | delete =>
      refine ⟨FirTalos.Concrete.deleteFn, rfl, ?_, ?_⟩ <;> rfl

theorem GeneralDirectProgram.resolved_hosts {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (hNoUsizeSset : ∀ (d : Spec.Decl) (body : Spec.Code) (fn : Fir.Wasm.Function),
      d ∈ mod.program.decls → d.value = .code body →
      lowerDecl mod.program #[] d = .ok (some fn) →
      ∀ x w off y ty tail, SubCode (.sset x w off y ty tail) body →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) y ≠ some .usize) :
    ∃ hosts, FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts := by
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, _imports, _exports, initializers, runtimeOps, _functions⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have noCache : cachedDeclarationNames mod.program = #[] := fragment.no_cache
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact noCache
  have loweredEmpty : lowered.initializers = #[] := initializers.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have same : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have checked := (accepted_start accepted).1
  have rows := lower_functions_of_success sourceLowered
  rw [noCache] at rows
  have rowsList : List.filterMapM (lowerDecl mod.program #[]) mod.program.decls.toList =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have goodFunctions : ∀ fn ∈ source.functions, onlyGeneralDirectRuntime fn.body := by
    intro fn fnMember
    obtain ⟨d, declMember, result⟩ := filterMapM_source_of_mem rowsList (by simpa using fnMember)
    have declarationMember : d ∈ mod.program.decls := Array.mem_toList_iff.mp declMember
    rcases fragment d declarationMember with ⟨_, _, code, isCode, hBody⟩ | ⟨_, isExtern⟩
    · have typed := (Spec.checkModule_sound checked).typed.declarations d declarationMember
      obtain ⟨_, g, _, _, typedCode⟩ := typed
      rw [isCode] at typedCode
      have names := (Spec.checkModule_sound checked).typed.names
      have found := findDecl_of_nameUnique_mem names declarationMember rfl
      have unique := checkedModule_declarationParams_nodup checked found
      obtain ⟨_, compiled⟩ := regular_lower unique isCode result
      exact hBody.only_runtime_ops typedCode compiled
        (hNoUsizeSset d code fn declarationMember isCode result)
    · simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates,
        isExtern, pure, Except.pure] at result
  have validated := adapt_source_valid art.artifact.adaptedFromSource
  have runtimeHosts : ∀ operation ∈ art.artifact.symbolic.runtimeOperations.toList,
      ConcreteRuntimeImportResolves operation := by
    intro operation member
    have operationsValid := validateOperations_ok_of_validateModule validated
    have wellFormed := validateOperations_abiWellFormed
      art.artifact.symbolic.runtimeOperations.toList 0 operationsValid operation member
    have inSource : operation ∈ collectRuntimeOps source.functions := by
      have m' : operation ∈ art.artifact.symbolic.runtimeOperations :=
        Array.mem_toList_iff.mp member
      rw [← same, runtimeOps,
        (Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.2.1] at m'
      exact m'
    exact (collectRuntimeOps_generalDirect_good goodFunctions operation inSource).concrete_resolves
      wellFormed
  exact FirTalos.Concrete.resolveHosts_ok_of_validated art.artifact.symbolic validated runtimeHosts

/-- Build the `GeneralInternalFuncEntry` for any `.code` declaration `d`
in a compiled `GeneralDirectProgram`. -/
theorem GeneralDirectProgram.internalFuncEntry {mod : Spec.Module}
    {entries : Array Name} {entry : Name}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    {d : Spec.Decl} {body : Spec.Code}
    (hMem : d ∈ mod.program.decls) (isCode : d.value = .code body) :
    Nonempty (GeneralInternalFuncEntry mod art.artifact #[] none d body) := by
  have checked := (accepted_start accepted).1
  have names := (Spec.checkModule_sound checked).typed.names
  have found := findDecl_of_nameUnique_mem names hMem rfl
  obtain ⟨lowered, lowerSuccess, routeSuccess⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, sourceLowered, hImportsEq, _exports, hInitEq, _runtimeOps, _fns⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables lowerSuccess
  have noCache : cachedDeclarationNames mod.program = #[] := fragment.no_cache
  have sourceEmpty : source.initializers = #[] := by
    rw [(Fir.Compiler.Coverage.lower_success_field_equations sourceLowered).2.1]
    exact noCache
  have loweredEmpty : lowered.initializers = #[] := hInitEq.trans sourceEmpty
  have noOp : route lowered entries = .ok lowered := route_empty_dc loweredEmpty entries
  have symEq : lowered = art.artifact.symbolic := Except.ok.inj (noOp.symm.trans routeSuccess)
  have rows := lower_functions_of_success sourceLowered
  rw [noCache] at rows
  have rowsList : mod.program.decls.toList.filterMapM (lowerDecl mod.program #[]) =
      .ok source.functions.toList := by
    rw [← Array.toList_filterMapM, rows]; rfl
  have allUnchanged : ∀ fn ∈ source.functions,
      (Fir.Wasm.Emit.TailCall.rewriteFunction fn).1 = fn := by
    intro fn fnMem
    obtain ⟨d', hd'Mem, hd'Res⟩ := filterMapM_source_of_mem rowsList (Array.mem_toList_iff.mpr fnMem)
    have hd'In : d' ∈ mod.program.decls := Array.mem_toList_iff.mp hd'Mem
    rcases fragment d' hd'In with ⟨_, _, b', isC', hB'⟩ | ⟨_, isE'⟩
    · have hFound' := findDecl_of_nameUnique_mem names hd'In rfl
      have hUniq' := checkedModule_declarationParams_nodup checked hFound'
      obtain ⟨_, hComp'⟩ := regular_lower hUniq' isC' hd'Res
      obtain ⟨fn', hSome', hName'⟩ := lowerDecl_code_isSome isC' hd'Res
      cases hSome'
      rw [← hName'] at hB'
      exact hB'.unchanged hComp'
    · simp [Fir.Wasm.lowerDecl, Fir.Wasm.lowerDeclWithClosureCandidates, isE',
        pure, Except.pure] at hd'Res
  have fnsEq : art.artifact.symbolic.functions = source.functions := by
    rw [← symEq, _fns]
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_map]
      exact allUnchanged source.functions[i] (Array.getElem_mem hi2)
  have importsEq : art.artifact.symbolic.imports = source.imports := by
    rw [← symEq]; exact hImportsEq
  obtain ⟨ob, hLowerD, hInFns⟩ := filterMapM_exists_some rowsList (Array.mem_toList_iff.mpr hMem)
  obtain ⟨fnSym, rfl, hNameEq⟩ := lowerDecl_code_isSome isCode hLowerD
  have hFnMem : fnSym ∈ art.artifact.symbolic.functions := by
    rw [fnsEq]; exact Array.mem_toList_iff.mp (hInFns fnSym rfl)
  obtain ⟨idx, hIdxLt, hIdxEq⟩ := Array.mem_iff_getElem.mp hFnMem
  have hSymAt : art.artifact.symbolic.functions[idx]? = some fnSym := by
    rw [Array.getElem?_eq_getElem hIdxLt, hIdxEq]
  have hDeclNamesNodup : (mod.program.decls.toList.map (·.name)).Nodup := by
    have hPw : List.Pairwise (fun a b => a.name ≠ b.name) mod.program.decls.toList := by
      simpa [Fir.LeanIR.Program.NamesUnique] using names
    exact List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hPw)
  have hFnNamesNodup : (art.artifact.symbolic.functions.toList.map (·.name)).Nodup := by
    rw [fnsEq]
    exact filterMapM_names_nodup (·.name) (·.name) (fun _ _ h => lowerDecl_name_eq h)
      hDeclNamesNodup rowsList
  have hUniqueName : ∀ j y, art.artifact.symbolic.functions[j]? = some y →
      (y.name == d.name) = true → j = idx := by
    intro j y hAtJ hEqName
    have hYName : y.name = d.name := beq_iff_eq.mp hEqName
    have hAtIdx : (art.artifact.symbolic.functions.toList.map (·.name))[idx]? = some d.name := by
      simp [hSymAt, hNameEq]
    have hAtJ' : (art.artifact.symbolic.functions.toList.map (·.name))[j]? = some d.name := by
      simp [hAtJ, hYName]
    have hLtJ : j < (art.artifact.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtJ').1
    have hLtI : idx < (art.artifact.symbolic.functions.toList.map (·.name)).length :=
      (List.getElem?_eq_some_iff.mp hAtIdx).1
    have hEqElem : (art.artifact.symbolic.functions.toList.map (·.name))[j]'hLtJ =
        (art.artifact.symbolic.functions.toList.map (·.name))[idx]'hLtI := by
      have h1 := List.getElem?_eq_getElem hLtJ
      have h2 := List.getElem?_eq_getElem hLtI
      rw [h1] at hAtJ'; rw [h2] at hAtIdx
      exact Option.some.inj (hAtJ'.trans hAtIdx.symm)
    exact Fin.mk.inj (List.nodup_iff_injective_getElem.mp hFnNamesNodup
      (a₁ := ⟨j, hLtJ⟩) (a₂ := ⟨idx, hLtI⟩) hEqElem)
  have hFindIdx : art.artifact.symbolic.functions.findIdx? (·.name == d.name) = some idx :=
    array_findIdx?_of_mem_nodup hSymAt (by simp [hNameEq]) hUniqueName
  have hNoImport : findImportTarget? art.artifact.symbolic (.declaration d.name) = none := by
    have hSrc := lowerWithClosureTargetFilter_imports_no_code_decl names sourceLowered hMem isCode
    unfold findImportTarget? at hSrc ⊢
    rw [importsEq]; exact hSrc
  have hCallId : callIndex? art.artifact.symbolic (.declaration d.name) =
      some (art.artifact.symbolic.imports.size + idx) := by
    simp [callIndex?, hNoImport, findFunctionTarget?, hFindIdx, Option.orElse]
  have adapted := art.artifact.adaptedFromSource
  have impCount := adapt_preserves_import_count adapted
  have hNoWasmImp : art.artifact.adapted.wasmModule.imports[art.artifact.symbolic.imports.size + idx]? = none := by
    apply List.getElem?_eq_none
    rw [impCount]; omega
  obtain ⟨wasmFns, hMapped, hLayout⟩ := adapt_preserves_module_layout adapted
  have hAtList : art.artifact.symbolic.functions.toList[idx]? = some fnSym := by simpa using hSymAt
  obtain ⟨fWasm, hWasmAt, hAdaptFn⟩ := list_mapM_getElem? hMapped hAtList
  have hFuncAt : art.artifact.adapted.wasmModule.funcs[idx]? = some fWasm := by
    rw [hLayout]; exact hWasmAt
  have hUnique := checkedModule_declarationParams_nodup checked found
  obtain ⟨hParamOrder, hCompiled⟩ := regular_lower hUnique isCode hLowerD
  have hProgEq : ∃ calleeProg,
      instructions art.artifact.symbolic fnSym [] fnSym.body = .ok calleeProg ∧
      fWasm.body = calleeProg ++ functionTerminal art.artifact.symbolic fnSym := by
    unfold FirTalos.function at hAdaptFn
    cases hP : instructions art.artifact.symbolic fnSym [] fnSym.body with
    | error _ => simp [hP, Bind.bind, Except.bind] at hAdaptFn
    | ok calleeProg =>
        simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptFn
        exact ⟨calleeProg, rfl, by rw [← hAdaptFn]⟩
  obtain ⟨calleeProg, hEmitted, hBodyEq⟩ := hProgEq
  have hNumParams : fWasm.numParams = d.params.size := by
    have hFParams : fWasm.numParams = fnSym.params.size := by
      unfold FirTalos.function at hAdaptFn
      cases hP : instructions art.artifact.symbolic fnSym [] fnSym.body with
      | error _ => simp [hP, Bind.bind, Except.bind] at hAdaptFn
      | ok _ =>
          simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptFn
          rw [← hAdaptFn]; simp [Wasm.Function.numParams]
    have hLen := congrArg List.length hParamOrder
    simp at hLen
    omega
  have hResLen : fWasm.results.length = 1 := by
    rcases fragment d hMem with ⟨_, ⟨ty, hTy, hNeE, hNeV⟩, _, _, _⟩ | ⟨_, hExt⟩
    · have hSymRes : fnSym.results.size = 1 := lowerDecl_results_size_one isCode hTy hNeV hLowerD
      unfold FirTalos.function at hAdaptFn
      cases hP : instructions art.artifact.symbolic fnSym [] fnSym.body with
      | error _ => simp [hP, Bind.bind, Except.bind] at hAdaptFn
      | ok _ =>
          simp only [hP, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdaptFn
          rw [← hAdaptFn]; simp [hSymRes]
    · rw [isCode] at hExt; cases hExt
  have hValidated := validateFunction_checked (adapt_source_valid adapted) hFnMem
  exact ⟨{
    idx := idx, fnSym := fnSym, fWasm := fWasm, calleeProg := calleeProg
    nameEq := hNameEq, symAt := hSymAt, findIdx := hFindIdx, noImport := hNoImport
    callId := hCallId, noWasmImport := hNoWasmImp, funcAt := hFuncAt
    lowered := hLowerD, adaptedFn := hAdaptFn, compiled := hCompiled
    emitted := hEmitted, bodyEq := hBodyEq, paramOrder := hParamOrder
    numParams := hNumParams, resultsLen := hResLen, validated := hValidated
  }⟩

/-! ## 4. Zero-Obligation Instantiation for `GeneralDirectProgram` -/

/-- For any `GeneralDirectProgram`, EVERY ONE of the 9 open step fields in
`OpenStepObligations` discharges unconditionally to `False`! -/
noncomputable def GeneralDirectProgram.openObligations
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) :
    OpenStepObligations mod entry art.artifact tables hosts services oracle tgt
      #[] none (fun _ _ _ _ => False) budgetGuard input init am0 initial := by
  have hBodyOf : ∀ (st : SimStateRel mod entry art.artifact tables hosts services oracle tgt
      #[] none (fun _ _ _ _ => False) budgetGuard input init am0 initial),
      GeneralDirectBody mod.program st.decl.name st.body := by
    intro st
    rcases fragment st.decl st.declMem with ⟨_, _, b, hC, hB⟩ | ⟨_, hExt⟩
    · rw [st.declCode] at hC; cases hC
      exact hB.of_subCode st.bodySub
    · rw [st.declCode] at hExt; cases hExt
  refine
    { customFrameMono := fun h _ => False.elim h
      internalFunc? := fun d body hMem hCode =>
        some (Classical.choice (fragment.internalFuncEntry art accepted hMem hCode))
      runtimeLiteral := fun st d lit tail p hBody hVal hRt => by
        have hB := hBodyOf st; rw [hBody] at hB
        cases hB with
        | literal v sc _ => rw [hVal] at v; cases v; exact False.elim (sc ⟨p, hRt⟩)
        | erased v _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ | directCall v _ _ _ _ _ _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      partialApply := fun st d callee args tail hBody hVal => by
        have hB := hBodyOf st; rw [hBody] at hB
        cases hB with
        | erased v _ | literal v _ _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ | directCall v _ _ _ _ _ _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      closureApply := fun st d fnVar args tail hBody hVal _ => by
        have hB := hBodyOf st; rw [hBody] at hB
        cases hB with
        | erased v _ | literal v _ _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ | directCall v _ _ _ _ _ _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      cachedCall := fun st d callee tail hBody hVal => by
        have hB := hBodyOf st; rw [hBody] at hB
        cases hB with
        | directCall v hNe _ _ _ _ _ _ =>
            rw [hVal] at v; cases v; simp at hNe
        | erased v _ | literal v _ _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      externalCall := fun st d callee args tail calleeDecl attr hBody hVal _ hFind hExt => by
        have hB := hBodyOf st; rw [hBody] at hB
        cases hB with
        | directCall v _ hFound hCode _ _ _ _ =>
            rw [hVal] at v; cases v; rw [hFind] at hFound; cases hFound
            rw [hExt] at hCode; cases hCode
        | erased v _ | literal v _ _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      internalCallFallback := fun st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal _ hFind hGuard => by
        have hB := hBodyOf st; rw [hBody] at hB
        have hCalleeName : calleeDecl.name = callee := by
          have hP := Array.find?_some hFind; simpa using hP
        cases hB with
        | directCall v _ hFound _ hKept hErArgs _ _ =>
            rw [hVal] at v; cases v; rw [hFind] at hFound; cases hFound
            rcases hGuard with hNone | hNotReg | ⟨t, hTy, hBad⟩ | ⟨t, hTy, hBad⟩ | ⟨i, p, a, hP, hA, hPTy, hArgNe⟩
            · cases hNone
            · rcases fragment calleeDecl hMem with ⟨hReg, _, _, _, _⟩ | ⟨_, hExt⟩
              · rw [hCalleeName] at hReg; exact False.elim (hNotReg hReg)
              · rw [hCode] at hExt; cases hExt
            · obtain ⟨hE, hV⟩ := hKept t hTy
              rcases hBad with rfl | rfl <;> contradiction
            · rcases fragment calleeDecl hMem with ⟨_, ⟨t', hTy', hE', hV'⟩, _, _, _⟩ | ⟨_, hExt⟩
              · rw [hTy] at hTy'; cases hTy'
                rcases hBad with rfl | rfl <;> contradiction
              · rw [hCode] at hExt; cases hExt
            · have hAIsEr : a = .erased := hErArgs i p a hP hA hPTy
              subst a
              exact False.elim (hArgNe rfl)
        | erased v _ | literal v _ _ | enumCtor v _ _ _ | refCtor v _ _ | box v _ _ =>
            rw [hVal] at v; cases v
        | read k _ => cases k <;> (rw [hVal] at *; cases ‹_ = _›)
        | persistent skip _ => cases skip
      erasedCoercion := fun st hGuard => by
        have hB := hBodyOf st
        rcases hGuard with ⟨d, tail, hBody, hTy, hForm⟩ | ⟨j, args, jc, i, p, a, hBody, _, hP, hA, hPTy, hArgNe⟩
        · rw [hBody] at hB
          cases hB with
          | enumCtor v _ hKept _ =>
              exact False.elim ((hKept .erased hTy).1 rfl)
          | box v hKept _ =>
              exact False.elim ((hKept .erased hTy).1 rfl)
          | read k _ =>
              cases k with
              | object _ _ rhs hKept => exact False.elim ((hKept .erased hTy).1 rfl)
              | usize _ _ rhs | scalar _ _ _ rhs _ | unbox _ rhs _ | shared _ rhs =>
                  rcases hForm with ⟨_, _, v, _⟩ | ⟨_, _, v⟩ | ⟨_, _, v⟩ <;> (rw [rhs] at v; cases v)
          | refCtor v hRef _ =>
              rcases hForm with ⟨_, _, v2, hNotRef⟩ | ⟨_, _, v2⟩ | ⟨_, _, v2⟩
              · rw [v] at v2; cases v2; rw [hRef] at hNotRef; cases hNotRef
              · rw [v] at v2; cases v2
              · rw [v] at v2; cases v2
          | erased v _ | literal v _ _ | directCall v _ _ _ _ _ _ _ =>
              rcases hForm with ⟨_, _, v2, _⟩ | ⟨_, _, v2⟩ | ⟨_, _, v2⟩ <;> (rw [v] at v2; cases v2)
          | persistent skip _ => cases skip
        · obtain ⟨k, hJpSub⟩ := st.labelStack.join_subCode ‹st.sc.joins.lookup j = some jc›
          rcases fragment st.decl st.declMem with ⟨_, _, b, hC, hBRoot⟩ | ⟨_, hExt⟩
          · rw [st.declCode] at hC; cases hC
            have hJpB := hBRoot.of_subCode hJpSub
            cases hJpB with
            | jp hNoEr _ _ =>
                have hPMem : p ∈ jc.decl.params.toList := by
                  simpa using Array.mem_of_getElem? hP
                exact False.elim (hNoEr p hPMem hPTy)
            | persistent skip _ => cases skip
          · rw [st.declCode] at hExt; cases hExt
      customFrameReturn := fun _ _ _ hCF => False.elim hCF
      erasedOrVoidReturn := fun st _ _ hBad => by
        rcases fragment st.decl st.declMem with ⟨_, ⟨ty, hTy, hE, hV⟩, _, _, _⟩ | ⟨_, hExt⟩
        · rw [st.declTy] at hTy; cases hTy
          rcases hBad with hEqE | hEqV
          · exact False.elim (hE hEqE)
          · exact False.elim (hV hEqV)
        · rw [st.declCode] at hExt; cases hExt }

private theorem generalDirect_initAndObs
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {tgt : TargetOracle}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void) :
    ∀ (srcOracle : Spec.ExternalOracle .bits32)
      (input : SourceInput) (init : TargetInit) (am0 : AddrMap) (f : Wasm.Function),
      Spec.ExternalOracle.Admissible mod srcOracle →
      art.artifact.adapted.wasmModule.funcs[art.exportSymbol.sourceIndex]? = some f →
      input.rt.trace = #[] →
      Spec.EntryArgs mod entry input.args input.base →
      Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base →
      init.world = input.rt.world →
      StateRel (HeapRel (ClosureTables.ofModule art.artifact.symbolic))
        am0 input.rt init.state input.base init.hostAddrs →
      TraceRel (SpecValueRel am0) init.args input.args →
      (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none ∧
      Nonempty (SimStateRel mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
        hosts services srcOracle tgt #[] none (fun _ _ _ _ => False) True input init am0
        (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) ∧
      Nonempty (OpenStepObligations mod entry art.artifact (ClosureTables.ofModule art.artifact.symbolic)
        hosts services srcOracle tgt #[] none (fun _ _ _ _ => False) True input init am0
        (entryFrame (initializeInstance art.artifact init (services.externals tgt)) f init)) := by
  have hNoInit : art.artifact.symbolic.initializers = #[] := fragment.no_initializers art
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨hEntry⟩ := fragment.internalFuncEntry art accepted hDeclMem isCode
  obtain ⟨_, _, f0, hSel0, hTrans0⟩ := compiled_function art
  have hSameSym : art.exportSymbol.symbolicFunction = hEntry.fnSym := by
    have hNoCache : cachedDeclarationNames mod.program = #[] := fragment.no_cache
    obtain ⟨_, d', raw, hFound', hLow', hRew⟩ :=
      hostedCompiled_origin art (accepted_start accepted).1
    rw [found] at hFound'; cases hFound'
    rw [hNoCache] at hLow' hRew
    have hRawEq : raw = hEntry.fnSym := Option.some.inj (Except.ok.inj (hLow'.symm.trans hEntry.lowered))
    subst raw
    have hEqRew := hRew (by simp)
    rcases fragment decl hDeclMem with ⟨_, _, b', hC', hB'⟩ | ⟨_, hExt⟩
    · rw [isCode] at hC'; cases hC'
      rw [← hEntry.nameEq] at hB'
      exact hEqRew.trans (hB'.unchanged hEntry.compiled)
    · rw [isCode] at hExt; cases hExt
  intro srcOracle input init am0 f _ hSel hTrace hEntryArgs hOwned hWorld related hArgs
  have hFeq : f = f0 := Option.some.inj (hSel.symm.trans hSel0)
  subst hFeq
  have hInitReady : (initializeInstance art.artifact init (services.externals tgt)).host.failure? = none := by
    rw [initializeInstance_empty hNoInit]; rfl
  exact ⟨hInitReady,
    mkInitialSimState art accepted found regular isCode repr kept hNoInit hEntry hSameSym
      hTrans0 rfl hTrace hEntryArgs hOwned hWorld related hArgs,
    ⟨fragment.openObligations art accepted⟩⟩

/-- **Tier-1 `ArtifactRefines` for `GeneralDirectProgram` (NO `checkOwnership`, NO `ownedReturn`, ZERO open obligations!):**
Instantiates `general_artifactRefines` on any `GeneralDirectProgram`. -/
theorem GeneralDirectProgram.artifactRefines
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt)) :
    ArtifactRefines art Eq
      (ResultRel mod oracle ((hostedModel services).HeapRel art.artifact))
      ((hostedModel services).ValidCut tgt art.artifact art.exportSymbol)
      (LegalInput mod entry ((hostedModel services).slots art.artifact) oracle
        ((hostedModel services).HeapRel art.artifact) (hostedModel services).AbiMatches)
      (RelatedStart ((hostedModel services).HeapRel art.artifact))
      (SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry)
      ((hostedModel services).Behaves tgt) :=
  general_artifactRefines art accepted admissible resolved
    services tgt ordinary trapTrace
    (fun input init am0 f hSel hTr hArgs hOwn hW hRel hAR =>
      generalDirect_initAndObs fragment art accepted found regular isCode repr kept
        oracle input init am0 f admissible hSel hTr hArgs hOwn hW hRel hAR)

/-- **Full `MeetsContract` for `GeneralDirectProgram` under `Spec.checkOwnership`
(ZERO open obligations, ZERO `OrdinaryTraps`, ZERO `TrapPreservesTrace`!):** -/
theorem GeneralDirectProgram.meetsContract
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (fragment : GeneralDirectProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt :=
  general_meetsContract_of_checkOwnership art accepted strict admissible resolved services tgt
    (generalDirect_initAndObs fragment art accepted found regular isCode repr kept)

/-! ## 5. Subsumption of `DirectCallProgram` via `HostedGeneralSimulation` -/

private theorem NotDirectReturn.toGeneral {x : FVarId} {code : Spec.Code}
    (h : NotDirectReturn x code) : GeneralNotDirectReturn x code := by
  cases h with
  | otherReturn ne => exact .otherReturn ne
  | letBind => exact .letBind
  | inc => exact .inc
  | dec => exact .dec
  | cases hasCtor => exact .cases hasCtor

mutual

theorem DirectCallBody.toGeneralDirectBody {program : ImpureProgram} {selfName : Name} :
    ∀ {body : Spec.Code}, DirectCallBody program selfName body →
      GeneralDirectBody program selfName body
  | _, .done x => .done x
  | _, .literal v sc r => .literal v sc r.toGeneralDirectBody
  | _, .enumCtor v t _ k r => .enumCtor v t k r.toGeneralDirectBody
  | _, .refCtor v ref r => .refCtor v ref r.toGeneralDirectBody
  | _, .read k r => .read k r.toGeneralDirectBody
  | _, .inc r => .inc r.toGeneralDirectBody
  | _, .dec r => .dec r.toGeneralDirectBody
  | _, .persistent s r => .persistent s r.toGeneralDirectBody
  | _, .directCall v ne tf tc k ea nst r =>
      .directCall v ne tf tc k ea (nst.imp id NotDirectReturn.toGeneral) r.toGeneralDirectBody
  | _, .cases altsOk => .cases fun alt hMem => (altsOk alt hMem).toGeneralDirectAlt

theorem DirectCallAlt.toGeneralDirectAlt {program : ImpureProgram} {selfName : Name} :
    ∀ {alt : LCNF.Alt .impure}, DirectCallAlt program selfName alt →
      GeneralDirectAlt program selfName alt
  | _, .ctor b => .ctor b.toGeneralDirectBody
  | _, .default b => .default b.toGeneralDirectBody

end

theorem DirectCallProgram.toGeneralDirectProgram {mod : Spec.Module}
    (fragment : DirectCallProgram mod) : GeneralDirectProgram mod := by
  intro d hMem
  rcases fragment d hMem with ⟨hReg, hTy, body, hCode, hBody⟩ | hExt
  · exact .inl ⟨hReg, hTy, body, hCode, hBody.toGeneralDirectBody⟩
  · exact .inr hExt

/-- **Strict Subsumption Theorem (`DirectCallProgram.meetsContract_via_general`):**
Every `DirectCallProgram` satisfies `MeetsContract (hostedModel services) art oracle tgt`
directly through `general_meetsContract_of_checkOwnership` with ZERO open obligations! -/
theorem DirectCallProgram.meetsContract_via_general
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (fragment : DirectCallProgram mod)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (strict : Spec.checkOwnership .bits32 mod entry = .ok ())
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (kept : ty ≠ .erased ∧ ty ≠ .void)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  obtain ⟨hosts, resolved⟩ := fragment.resolved_hosts art accepted
  exact fragment.toGeneralDirectProgram.meetsContract art accepted strict oracle admissible
    resolved found regular isCode repr kept services tgt

end FirTalos.HostedSteps

/-! ## 6. Concrete Non-Vacuity Witnesses Strictly Beyond `DirectCallProgram` -/

namespace FirTalos.GeneralSimulationWitness

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.HostedSteps
open private Fir.LeanIR.Spec.RC.checkLet Fir.LeanIR.Spec.RC.checkFields
  Fir.LeanIR.Spec.RC.continueFields Fir.LeanIR.Spec.RC.loanStep
  Fir.LeanIR.Spec.RC.attempt Fir.LeanIR.Spec.RC.scopedJoin Fir.LeanIR.Spec.RC.hit
  Fir.LeanIR.Spec.RC.checkUpdate Fir.LeanIR.Spec.RC.stores Fir.LeanIR.Spec.RC.takeFields
  Fir.LeanIR.Spec.RC.demand Fir.LeanIR.Spec.RC.reserved
  from Fir.LeanIR.Spec.OwnershipCheck

private def param (id : FVarId) (type : Expr) (borrow := false) : LCNF.Param .impure :=
  { fvarId := id, binderName := id.name, type, borrow }

private def letDecl (id : FVarId) (type : Expr) (value : LCNF.LetValue .impure) :
    LCNF.LetDecl .impure :=
  { fvarId := id, binderName := id.name, type, value }

private def funDecl (id : FVarId) (params : Array (LCNF.Param .impure)) (type : Expr)
    (value : LCNF.Code .impure) : LCNF.FunDecl .impure :=
  .mk id id.name params type value

mutual

private def codeSsetVars : Spec.Code → List FVarId
  | .let _ tail | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail
  | .oset _ _ _ tail | .uset _ _ _ tail | .setTag _ _ tail | .del _ tail => codeSsetVars tail
  | .sset _ _ _ y _ tail => y :: codeSsetVars tail
  | .jp d k => codeSsetVars d.value ++ codeSsetVars k
  | .cases cs => altsSsetVars cs.alts.toList
  | .jmp _ _ | .return _ | .unreach _ => []
termination_by c => sizeOf c
decreasing_by
  all_goals simp_all; try omega
  all_goals first
    | cases d; simp_all [LCNF.FunDecl.value]; omega
    | rcases cs with ⟨_,_,_,⟨alts⟩⟩; simp_all [LCNF.Cases.alts]; omega

private def altsSsetVars : List (LCNF.Alt .impure) → List FVarId
  | [] => []
  | a :: as => codeSsetVars a.getCode ++ altsSsetVars as
termination_by xs => sizeOf xs
decreasing_by
  all_goals first | omega | cases a <;> simp [LCNF.Alt.getCode] <;> omega

end

private theorem mem_altsSsetVars_of_mem {a : LCNF.Alt .impure} {alts : List (LCNF.Alt .impure)}
    {y : FVarId} (hMem : a ∈ alts) (hy : y ∈ codeSsetVars a.getCode) :
    y ∈ altsSsetVars alts := by
  induction alts with
  | nil => cases hMem
  | cons hd tl ih =>
      rw [altsSsetVars]
      rcases List.mem_cons.mp hMem with rfl | hT
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (ih hT)

private theorem subCode_sset_mem {sub root : Spec.Code} {y : FVarId}
    (hSub : SubCode sub root) (hy : y ∈ codeSsetVars sub) :
    y ∈ codeSsetVars root := by
  induction hSub with
  | refl => exact hy
  | letTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | incTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | decTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | osetTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | usetTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | ssetTail _ ih => exact ih (by simpa [codeSsetVars] using List.mem_cons_of_mem _ hy)
  | setTagTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | delTail _ ih => exact ih (by simpa [codeSsetVars] using hy)
  | casesAlt hMem _ ih => exact ih (by simpa [codeSsetVars] using mem_altsSsetVars_of_mem hMem hy)
  | jpBody _ ih => exact ih (by simpa [codeSsetVars] using List.mem_append_left _ hy)
  | jpCont _ ih => exact ih (by simpa [codeSsetVars] using List.mem_append_right _ hy)

private def decl (name : Name) (params : Array (LCNF.Param .impure)) (type : Expr)
    (body : LCNF.Code .impure) : LCNF.Decl .impure :=
  { name, levelParams := [], type, params, value := .code body, inlineAttr? := none }

private def p0 : FVarId := { name := `p0 }
private def p1 : FVarId := { name := `p1 }
private def p2 : FVarId := { name := `p2 }
private def r0 : FVarId := { name := `r0 }
private def r1 : FVarId := { name := `r1 }
private def r2 : FVarId := { name := `r2 }
private def r3 : FVarId := { name := `r3 }
private def r4 : FVarId := { name := `r4 }
private def r5 : FVarId := { name := `r5 }
private def r6 : FVarId := { name := `r6 }
private def r7 : FVarId := { name := `r7 }
private def r8 : FVarId := { name := `r8 }
private def r9 : FVarId := { name := `r9 }
private def r10 : FVarId := { name := `r10 }
private def j0 : FVarId := { name := `j0 }
private def jp0 : FVarId := { name := `jp0 }

private def enum0Info : LCNF.CtorInfo :=
  { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }

private def pairObjInfo : LCNF.CtorInfo :=
  { name := `Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

private def boxCellInfo : LCNF.CtorInfo :=
  { name := `BoxCell.mk, cidx := 0, size := 1, usize := 1, ssize := 1 }

private def emptyHeapInfo : LCNF.CtorInfo :=
  { name := `EmptyHeap.mk, cidx := 0, size := 0, usize := 0, ssize := 1 }

/-! ### Witness 1: Multi-function `.jp`/`.jmp` + `.box` (tagged & heap) + `.erased` + `.fap` + `.cases` + `.ctor` + `.inc`/`.dec` (`MeetsContract`!) -/

/-- Helper function exercising `.erased`, tagged `.box UInt8`, heap `.box UInt64`,
heap `.ctor`, and non-persistent `.inc`/`.dec`. -/
def jpBoxHelperDecl : LCNF.Decl .impure :=
  decl `jpBoxHelper
    #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.uint64]
    LCNF.ImpureType.object
    (.let (letDecl r0 LCNF.ImpureType.erased .erased)
      (.let (letDecl r1 LCNF.ImpureType.tobject (.box LCNF.ImpureType.uint8 p0))
        (.let (letDecl r2 LCNF.ImpureType.object (.box LCNF.ImpureType.uint64 p1))
          (.let (letDecl r3 LCNF.ImpureType.object (.ctor pairObjInfo #[.fvar r2, .fvar r1]))
            (.inc r3 1 true false
              (.dec r3 1 true false none
                (.return r3)))))))

/-- Entry function exercising parameterized `.jp`/`.jmp`, `scalarUInt8` `.cases`,
multi-function `.fap`, scalar `.lit`, and immediate enum `.ctor`. -/
def jpBoxEntryDecl : LCNF.Decl .impure :=
  decl `jpBoxEntry
    #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.uint64]
    LCNF.ImpureType.tobject
    (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
      (.cases ⟨`Bool, LCNF.ImpureType.tobject, p0, #[
          .ctorAlt enum0Info
            (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 7)))
              (.let (letDecl r1 LCNF.ImpureType.object (.fap `jpBoxHelper #[.fvar r0, .fvar p1]))
                (.jmp j0 #[.fvar r1]))),
          .default
            (.let (letDecl r2 LCNF.ImpureType.tobject (.ctor enum0Info #[]))
              (.jmp j0 #[.fvar r2]))
        ]⟩))

def jpBoxProgram : ImpureProgram :=
  { decls := #[jpBoxHelperDecl, jpBoxEntryDecl] }

def jpBoxModule : Spec.Module :=
  Spec.Module.ofProgram jpBoxProgram

#guard Spec.checkModule .bits32 jpBoxModule == true
#guard (Spec.checkOwnership .bits32 jpBoxModule `jpBoxEntry).isOk == true
#guard (Spec.checkTier1Ownership .bits32 jpBoxModule `jpBoxEntry).isOk == true
#guard (FirTalos.hostedBackend.compile jpBoxProgram #[`jpBoxEntry, `jpBoxHelper]).isOk == true

private theorem jpBoxProgram_in_fragment : GeneralDirectProgram jpBoxModule := by
  intro d hMem
  have hList : d ∈ [jpBoxHelperDecl, jpBoxEntryDecl] := by
    simpa [jpBoxModule, Spec.Module.ofProgram, jpBoxProgram] using hMem
  rcases List.mem_cons.mp hList with rfl | hTail
  · left
    refine ⟨rfl, ⟨.object, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .erased rfl (.box rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
      (.box rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
        (.refCtor rfl rfl (.inc (.dec (.done _))))))
  · rcases List.mem_cons.mp hTail with rfl | hNil
    · left
      refine ⟨rfl, ⟨.tobject, rfl, by decide, by decide⟩, _, rfl, ?_⟩
      refine .jp (by intro p hp; simp [funDecl, LCNF.FunDecl.params, param] at hp; subst p; decide)
        (.done _) (.cases ?_)
      intro alt hAlt
      rcases List.mem_cons.mp hAlt with rfl | hAlt2
      · refine .ctor (.literal rfl (fun ⟨_, h⟩ => nomatch h)
          (.directCall (calleeDecl := jpBoxHelperDecl) (calleeBody := _)
            rfl rfl rfl rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
            (by intro i p a hP _ hPTy
                cases i with
                | zero => simp [jpBoxHelperDecl, decl, param] at hP; subst hP; cases hPTy
                | succ i' =>
                    cases i' with
                    | zero => simp [jpBoxHelperDecl, decl, param] at hP; subst hP; cases hPTy
                    | succ _ => simp [jpBoxHelperDecl, decl, param] at hP)
            (.inl (by decide))
            .jmp))
      · rcases List.mem_cons.mp hAlt2 with rfl | hNil2
        · refine .default (.enumCtor rfl rfl
            (by intro t h; cases h; exact ⟨by decide, by decide⟩)
            .jmp)
        · cases hNil2
    · cases hNil

private theorem fvarId_beq_def (a b : FVarId) : (a == b) = (a.name == b.name) := rfl

private theorem jpBoxModule_wf : Spec.checkModule .bits32 jpBoxModule = true := by
  have hyg1 : ImpureHygiene.declHygienic jpBoxHelperDecl = true := by
    simp [ImpureHygiene.declHygienic, jpBoxHelperDecl, decl, param, letDecl, pairObjInfo,
      p0, p1, r0, r1, r2, r3, LCNF.ImpureType.uint8, LCNF.ImpureType.uint64,
      LCNF.ImpureType.erased, LCNF.ImpureType.tobject, LCNF.ImpureType.object,
      ImpureHygiene.codeScoped, ImpureHygiene.codeBinders, ImpureHygiene.paramIds,
      ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped, fvarId_beq_def]
  have hyg2 : ImpureHygiene.declHygienic jpBoxEntryDecl = true := by
    simp [ImpureHygiene.declHygienic, jpBoxEntryDecl, decl, param, letDecl, funDecl, enum0Info,
      p0, p1, r0, r1, r2, j0, jp0, LCNF.ImpureType.uint8, LCNF.ImpureType.uint64,
      LCNF.ImpureType.tobject, LCNF.ImpureType.object, LCNF.Cases.alts, LCNF.Cases.discr,
      LCNF.Cases.resultType, LCNF.Alt.getCode, LCNF.FunDecl.fvarId, LCNF.FunDecl.params,
      LCNF.FunDecl.type, LCNF.FunDecl.value, ImpureHygiene.codeScoped, ImpureHygiene.codeBinders,
      ImpureHygiene.paramIds, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
      ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
      ImpureHygiene.altsScoped, ImpureHygiene.altsBinders, fvarId_beq_def]
  have dec1 : (Spec.Check.declaration .bits32 .leanC jpBoxModule.program jpBoxHelperDecl).isOk := by
    simp [Spec.Check.declaration, jpBoxHelperDecl, jpBoxModule, Spec.Module.ofProgram,
      jpBoxProgram, Program.findDecl?, decl, param, letDecl, pairObjInfo,
      p0, p1, r0, r1, r2, r3, LCNF.ImpureType.uint8, LCNF.ImpureType.uint64,
      LCNF.ImpureType.erased, LCNF.ImpureType.tobject, LCNF.ImpureType.object,
      ImpureType.ofExpr?, Spec.Check.classify, Spec.Check.Context.addParams,
      Spec.Check.Context.get, Spec.Check.letDecl, Spec.Check.code,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have dec2 : (Spec.Check.declaration .bits32 .leanC jpBoxModule.program jpBoxEntryDecl).isOk := by
    simp [Spec.Check.declaration, jpBoxEntryDecl, jpBoxHelperDecl, jpBoxModule,
      Spec.Module.ofProgram, jpBoxProgram, Program.findDecl?, decl, param, letDecl, funDecl,
      enum0Info, p0, p1, r0, r1, r2, j0, jp0, LCNF.ImpureType.uint8, LCNF.ImpureType.uint64,
      LCNF.ImpureType.tobject, LCNF.ImpureType.object, ImpureType.ofExpr?,
      LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      LCNF.FunDecl.fvarId, LCNF.FunDecl.params, LCNF.FunDecl.type, LCNF.FunDecl.value,
      Spec.Check.classify, Spec.Check.Context.addParams, Spec.Check.Context.branch,
      Spec.Check.Context.get, Spec.Check.letDecl, Spec.Check.code, Spec.Check.alternatives,
      Spec.Check.normalized, Spec.Check.normalized.go, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have md1 : jpBoxModule.validDecl jpBoxHelperDecl = true := by
    simp [Spec.Module.validDecl, jpBoxModule, Spec.Module.ofProgram, jpBoxProgram,
      Program.findDecl?, Spec.boxedABI, jpBoxHelperDecl, decl, param, letDecl, pairObjInfo,
      p0, p1, r0, r1, r2, r3]
    rfl
  have md2 : jpBoxModule.validDecl jpBoxEntryDecl = true := by
    simp [Spec.Module.validDecl, jpBoxModule, Spec.Module.ofProgram, jpBoxProgram,
      Program.findDecl?, Spec.boxedABI, jpBoxHelperDecl, jpBoxEntryDecl, decl, param, letDecl,
      funDecl, enum0Info, p0, p1, r0, r1, r2, j0, jp0]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show jpBoxModule.program.decls = #[jpBoxHelperDecl, jpBoxEntryDecl] from rfl,
    hyg1, hyg2, dec1, dec2, md1, md2, show jpBoxModule.initOrder = [] from rfl]
  decide

private theorem exists_ok_of_isOk {ε α : Type _} {x : Except ε α} (h : x.isOk = true) :
    ∃ q, x = .ok q := by
  cases x with
  | ok q => exact ⟨q, rfl⟩
  | error e => simp [Except.isOk, Except.toBool] at h

private theorem rc_get_eq {α : Type} {opt : Option α} {u : α}
    (h : opt = some u) (msg : String) :
    Spec.RC.get opt msg = .ok ⟨u, h⟩ := by
  cases h; rfl

private theorem exists_checkAll_pair_regular
    {tier : Bool} {m : Spec.Module} {f1 f2 : Name} {d1 d2 : LCNF.Decl .impure}
    {t1 t2 : ImpureType} {k1 k2 : LCNF.Code .impure} {Γ1 Γ2 : Spec.RC.Context}
    (hFind1 : m.program.findDecl? f1 = some d1)
    (hFind2 : m.program.findDecl? f2 = some d2)
    (hTy1 : ImpureType.ofExpr? d1.type = some t1)
    (hTy2 : ImpureType.ofExpr? d2.type = some t2)
    (hInit1 : (m.metaOf f1).initClass = .regular)
    (hInit2 : (m.metaOf f2).initClass = .regular)
    (hNonEmpty1 : d1.params.isEmpty = false)
    (hNonEmpty2 : d2.params.isEmpty = false)
    (hVal1 : d1.value = .code k1)
    (hVal2 : d2.value = .code k2)
    (hNotAllBorrow1 : d1.params.toList.all (·.borrow) = false)
    (hNotAllBorrow2 : d2.params.toList.all (·.borrow) = false)
    (hParams1 : Spec.RC.parameters d1.params.toList = Γ1)
    (hParams2 : Spec.RC.parameters d2.params.toList = Γ2)
    (hRun1 : ∃ q, Spec.RC.runCodeCheck tier .bits32 m [f1, f2] t1 Γ1 k1 = .ok q)
    (hRun2 : ∃ q, Spec.RC.runCodeCheck tier .bits32 m [f1, f2] t2 Γ2 k2 = .ok q) :
    ∃ q, Spec.RC.checkAll tier .bits32 m [f1, f2] [f1, f2] = .ok q := by
  subst hParams1; subst hParams2
  obtain ⟨q1, hq1⟩ := hRun1
  obtain ⟨q2, hq2⟩ := hRun2
  rcases d1 with ⟨sig1, val1, inl1⟩
  rcases d2 with ⟨sig2, val2, inl2⟩
  dsimp at hTy1 hTy2 hNonEmpty1 hNonEmpty2 hVal1 hVal2 hNotAllBorrow1 hNotAllBorrow2 hq1 hq2
  subst hVal1; subst hVal2
  apply exists_ok_of_isOk
  cases tier
  all_goals
    simp only [Spec.RC.checkAll, Spec.RC.checkDecl, rc_get_eq hFind1, rc_get_eq hFind2,
      rc_get_eq hTy1, rc_get_eq hTy2, Spec.RC.require, hInit1, hInit2,
      hNonEmpty1, hNonEmpty2, hNotAllBorrow1, hNotAllBorrow2, hq1, hq2,
      Bool.false_eq_true, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure,
      Except.isOk, Except.toBool]

private theorem rc_require_eq {P : Prop} {inst : Decidable P} (h : P) (msg : String) :
    @Spec.RC.require P inst msg = .ok ⟨h⟩ := by
  simp [Spec.RC.require, h]

private theorem rc_bind_eq (Γ : Spec.RC.Context) (d : LCNF.LetDecl .impure) (t : ImpureType) :
    Spec.RC.bind Γ d t = ⟨d.fvarId, t, .own⟩ :: Γ := rfl

private theorem rc_addPlan_miss
    {tier : Bool} {m : Spec.Module} {names : List Name} {result : ImpureType} {J : Spec.RC.Sites}
    {plans : Spec.RC.Plans tier .bits32 m names result J} {f : LCNF.FunDecl .impure} {len : Nat}
    {j : FVarId} (hId : j = f.fvarId)
    {ev : Spec.RC.site j ((f, len) :: J) = some (f, len, J)}
    {Γ : Spec.RC.Context} {s s' : Spec.RC.Cache tier .bits32 m names result J}
    {proof : Spec.RC.Cert (Spec.RC.Checked tier .bits32 m names result J Γ f.value)}
    (hBody : Spec.RC.checkCode tier .bits32 m names result J plans Γ f.value s = .ok (proof, s')) :
    Spec.RC.addPlan plans f len
        (fun Δ => Spec.RC.checkCode tier .bits32 m names result J plans Δ f.value)
        j f len J ev Γ ([], s) =
      .ok (proof, [⟨Γ, proof.down⟩], s') := by
  subst hId
  simp [Spec.RC.addPlan, Fir.LeanIR.Spec.RC.hit, hBody, Bind.bind, Except.bind, pure, Except.pure]

private theorem rc_addPlan_hit
    {tier : Bool} {m : Spec.Module} {names : List Name} {result : ImpureType} {J : Spec.RC.Sites}
    {plans : Spec.RC.Plans tier .bits32 m names result J} {f : LCNF.FunDecl .impure} {len : Nat}
    {j : FVarId} (hId : j = f.fvarId)
    {ev : Spec.RC.site j ((f, len) :: J) = some (f, len, J)}
    {Γ₁ Γ₂ : Spec.RC.Context} (hCtx : Γ₁ = Γ₂)
    {s : Spec.RC.Cache tier .bits32 m names result J}
    {hC : Spec.RC.Checked tier .bits32 m names result J Γ₂ f.value} :
    Spec.RC.addPlan plans f len
        (fun Δ => Spec.RC.checkCode tier .bits32 m names result J plans Δ f.value)
        j f len J ev Γ₁ ([⟨Γ₂, hC⟩], s) =
      .ok (⟨hCtx ▸ hC⟩, [⟨Γ₂, hC⟩], s) := by
  subst hId; subst hCtx
  simp [Spec.RC.addPlan, Fir.LeanIR.Spec.RC.hit, pure, Except.pure]

private theorem rc_checkCode_jmp {tier : Bool} {m : Spec.Module} {names : List Name}
    {result : ImpureType} {J : Spec.RC.Sites}
    {plans : Spec.RC.Plans tier .bits32 m names result J} {Γ : Spec.RC.Context}
    {j : FVarId} {args : Array (LCNF.Arg .impure)} :
    Spec.RC.checkCode tier .bits32 m names result J plans Γ (.jmp j args) =
      (StateT.lift (Spec.RC.get (Spec.RC.site j J) "jump target") >>= fun ⟨(d,n,L),ev⟩ =>
        let ps := Spec.RC.specializeParams d.params.toList args.toList
        StateT.lift (Spec.RC.require (Spec.RC.unborrowed ps) "borrowed join parameter") >>= fun owned =>
        StateT.lift (Spec.RC.get (Spec.RC.arguments Γ (Spec.RC.callSignature tier ps) args.toList) "jump arguments") >>= fun ⟨Δ,pass⟩ =>
        StateT.lift (Spec.RC.require (Spec.RC.spent (Δ.take (Δ.length - n))) "leaked jump locals") >>= fun drop =>
        plans j d n L ev (Spec.RC.parameters ps (Δ.drop (Δ.length - n))) >>= fun proof =>
        pure ⟨fun R calls => Spec.RC.jump ev owned.down pass drop.down (proof.down R calls)⟩) := by
  rw [Spec.RC.checkCode]; rfl

private theorem rc_checkCode_let_ctor {tier : Bool} {m : Spec.Module} {names : List Name}
    {result : ImpureType} {J : Spec.RC.Sites}
    {plans : Spec.RC.Plans tier .bits32 m names result J} {Γ : Spec.RC.Context}
    {id : FVarId} {bn : Name} {ty : Expr} {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    {k : LCNF.Code .impure} :
    Spec.RC.checkCode tier .bits32 m names result J plans Γ
        (.let ⟨id, bn, ty, .ctor info args⟩ k) =
      Fir.LeanIR.Spec.RC.checkLet tier .bits32 m names result J Γ ⟨id, bn, ty, .ctor info args⟩ k
        (fun Δ rest _ => Spec.RC.checkCode tier .bits32 m names result J plans Δ rest) := by
  rw [Spec.RC.checkCode]; rfl

private theorem rc_let_step {tier : Bool} {m : Spec.Module} {names : List Name}
    {result : ImpureType} {J : Spec.RC.Sites}
    {plans : Spec.RC.Plans tier .bits32 m names result J} {Γ : Spec.RC.Context}
    {d : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    (hNotOproj : ∀ i x, d.value ≠ .oproj i x) :
    Spec.RC.checkCode tier .bits32 m names result J plans Γ (.let d k) =
      Fir.LeanIR.Spec.RC.checkLet tier .bits32 m names result J Γ d k
        (fun Δ rest _ => Spec.RC.checkCode tier .bits32 m names result J plans Δ rest) := by
  rw [Spec.RC.checkCode]
  cases hv : d.value with
  | oproj i x => exact False.elim (hNotOproj i x hv)
  | _ => rfl

local notation "bt8" => Spec.RC.boxType WordSize.bits32 ScalarType.uint8
local notation "bt64" => Spec.RC.boxType WordSize.bits32 ScalarType.uint64
local notation "lt8" => Spec.RC.literalType WordSize.bits32 (LCNF.LitValue.uint8 7)
local notation "bOO" => Spec.RC.boundType ImpureType.object ImpureType.object
local notation "bTT" => Spec.RC.boundType ImpureType.tobject ImpureType.tobject
local notation "jd0" => funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (LCNF.Code.return jp0)

private theorem rc_runCodeCheck_of_isOk
    {tier : Bool} {m : Spec.Module} {names : List Name} {result : ImpureType}
    {Γ : Spec.RC.Context} {k : Spec.Code}
    (h : ∀ s : Spec.RC.Cache tier .bits32 m names result [],
      (Spec.RC.checkCode tier .bits32 m names result [] Spec.RC.noPlans Γ k s).isOk = true) :
    ∃ q, Spec.RC.runCodeCheck tier .bits32 m names result Γ k = .ok q := by
  obtain ⟨⟨q, _⟩, hq⟩ := exists_ok_of_isOk (h ())
  exact ⟨q, by simp [Spec.RC.runCodeCheck, StateT.run', hq]⟩

private theorem rc_runCodeCheck_of_checkCode
    {tier : Bool} {m : Spec.Module} {names : List Name} {result : ImpureType}
    {Γ : Spec.RC.Context} {k : Spec.Code}
    (h : ∀ s : Spec.RC.Cache tier .bits32 m names result [],
      ∃ q, (Spec.RC.checkCode tier .bits32 m names result [] Spec.RC.noPlans Γ k s).map Prod.fst = .ok q) :
    ∃ q, Spec.RC.runCodeCheck tier .bits32 m names result Γ k = .ok q :=
  h ()

private theorem jpBoxHelper_runCodeCheck (tier1 : Bool) :
    ∃ q, Spec.RC.runCodeCheck tier1 .bits32 jpBoxModule [`jpBoxHelper, `jpBoxEntry] .object
      [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (.let (letDecl r0 LCNF.ImpureType.erased .erased)
        (.let (letDecl r1 LCNF.ImpureType.tobject (.box LCNF.ImpureType.uint8 p0))
          (.let (letDecl r2 LCNF.ImpureType.object (.box LCNF.ImpureType.uint64 p1))
            (.let (letDecl r3 LCNF.ImpureType.object (.ctor pairObjInfo #[.fvar r2, .fvar r1]))
              (.inc r3 1 true false
                (.dec r3 1 true false none
                  (.return r3))))))) = .ok q := by
  have tyE : ImpureType.ofExpr? LCNF.ImpureType.erased = some .erased := rfl
  have tyT : ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject := rfl
  have tyO : ImpureType.ofExpr? LCNF.ImpureType.object = some .object := rfl
  apply rc_runCodeCheck_of_checkCode; intro s
  -- Step 1: let r0 := .erased
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, letDecl, rc_get_eq tyE, rc_bind_eq,
    rc_require_eq (show Spec.RC.fits .erased .erased = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 2: let r1 := .box uint8 p0
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyT,
    rc_get_eq (show Spec.RC.access .read p0 [⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint8, [⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show ImpureType.ofExpr? LCNF.ImpureType.uint8 = some (.scalar .uint8) from rfl),
    rc_require_eq (show Spec.RC.fits bt8 .tobject = true from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 3: let r2 := .box uint64 p1
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyO,
    rc_get_eq (show Spec.RC.access .read p1 [⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint64, [⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show ImpureType.ofExpr? LCNF.ImpureType.uint64 = some (.scalar .uint64) from rfl),
    rc_require_eq (show Spec.RC.fits bt64 .object = true from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 4: let r3 := .ctor pairObjInfo #[.fvar r2, .fvar r1]
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, pairObjInfo, rc_get_eq tyO,
    rc_require_eq (show Spec.RC.layoutFits .bits32 .leanC ⟨`Prod.mk, 0, 2, 0, 0⟩ = true from rfl),
    show (LCNF.CtorInfo.mk `Prod.mk 0 2 0 0).isRef = true from rfl, ↓reduceDIte,
    rc_require_eq tyO,
    rc_get_eq (show Spec.RC.arguments [⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        (Spec.RC.fields [LCNF.Arg.fvar r2, LCNF.Arg.fvar r1]) [LCNF.Arg.fvar r2, LCNF.Arg.fvar r1] =
      some [⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] from rfl),
    rc_bind_eq, Spec.RC.checkPrefix,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 5: inc r3 1 true false
  rw [Spec.RC.checkCode]
  simp only [
    rc_get_eq (show Spec.RC.access (.inc 0) r3 [⟨r3, .object, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r3, .object, .own 1⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show Spec.RC.rcType .object true = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 6: dec r3 1 true false none
  rw [Spec.RC.checkCode]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r3 [⟨r3, .object, .own 1⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r3, .object, .own 0⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show Spec.RC.rcType .object true = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 7: return r3
  rw [Spec.RC.checkCode]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r3 [⟨r3, .object, .own 0⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r3, .object, .moved⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show Spec.RC.edgeFits tier1 .object .object = true from by cases tier1 <;> rfl),
    rc_require_eq (show Spec.RC.spent [⟨r3, .object, .moved⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] = true from rfl),
    StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure, Except.map]
  exact ⟨_, rfl⟩

private theorem jpBoxEntry_runCodeCheck (tier1 : Bool) :
    ∃ q, Spec.RC.runCodeCheck tier1 .bits32 jpBoxModule [`jpBoxHelper, `jpBoxEntry] .tobject
      [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
        (.cases ⟨`Bool, LCNF.ImpureType.tobject, p0, #[
            .ctorAlt enum0Info
              (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 7)))
                (.let (letDecl r1 LCNF.ImpureType.object (.fap `jpBoxHelper #[.fvar r0, .fvar p1]))
                  (.jmp j0 #[.fvar r1]))),
            .default
              (.let (letDecl r2 LCNF.ImpureType.tobject (.ctor enum0Info #[]))
                (.jmp j0 #[.fvar r2]))
          ]⟩)) = .ok q := by
  have ty8 : ImpureType.ofExpr? LCNF.ImpureType.uint8 = some (.scalar .uint8) := rfl
  have tyO : ImpureType.ofExpr? LCNF.ImpureType.object = some .object := rfl
  have tyT : ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject := rfl
  have lHlp : jpBoxModule.program.findDecl? `jpBoxHelper = some jpBoxHelperDecl := rfl
  have tyHlp : ImpureType.ofExpr? jpBoxHelperDecl.type = some .object := rfl
  apply rc_runCodeCheck_of_isOk; intro s
  -- Step 1: jp j0
  rw [Spec.RC.checkCode]
  have hAttempt : Fir.LeanIR.Spec.RC.attempt
      (Fir.LeanIR.Spec.RC.checkFields tier1 .bits32 jpBoxModule [`jpBoxHelper, `jpBoxEntry] .tobject []
        [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] {}
        (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
          (.cases ⟨`Bool, LCNF.ImpureType.tobject, p0, #[
              .ctorAlt enum0Info
                (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 7)))
                  (.let (letDecl r1 LCNF.ImpureType.object (.fap `jpBoxHelper #[.fvar r0, .fvar p1]))
                    (.jmp j0 #[.fvar r1]))),
              .default
                (.let (letDecl r2 LCNF.ImpureType.tobject (.ctor enum0Info #[]))
                  (.jmp j0 #[.fvar r2]))
            ]⟩))
        (fun Δ rest _ => Spec.RC.checkCode tier1 .bits32 jpBoxModule [`jpBoxHelper, `jpBoxEntry] .tobject [] Spec.RC.noPlans Δ rest))
      s = .ok (none, s) := by
    simp only [Fir.LeanIR.Spec.RC.attempt]
    rw [Fir.LeanIR.Spec.RC.checkFields]
    cases tier1 <;> rfl
  simp only [StateT.bind, StateT.pure, hAttempt, Except.bind, Fir.LeanIR.Spec.RC.scopedJoin,
    Bind.bind, pure, Except.pure]
  -- Step 2: cases p0
  rw [Spec.RC.checkCode]
  have hAccP0 : Spec.RC.access .read p0 [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint8, [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) := rfl
  have hCov : Spec.RC.covers (.scalar .uint8)
      #[.ctorAlt enum0Info
          (.let (letDecl r0 LCNF.ImpureType.uint8 (.lit (.uint8 7)))
            (.let (letDecl r1 LCNF.ImpureType.object (.fap `jpBoxHelper #[.fvar r0, .fvar p1]))
              (.jmp j0 #[.fvar r1]))),
        .default
          (.let (letDecl r2 LCNF.ImpureType.tobject (.ctor enum0Info #[]))
            (.jmp j0 #[.fvar r2]))] = true := by
    simp [Spec.RC.covers, enum0Info, LCNF.CtorInfo.isRef]
  simp only [LCNF.Cases.discr, LCNF.Cases.alts, rc_get_eq hAccP0, hCov, Spec.RC.require,
    or_true, ↓reduceDIte, StateT.bind, StateT.pure, StateT.lift,
    liftM, monadLift, MonadLift.monadLift, Bind.bind, Except.bind, pure, Except.pure]
  -- Step 3: two arms
  rw [Spec.RC.checkArms, Spec.RC.checkArms, Spec.RC.checkArms]
  simp only [LCNF.Alt.getCode, StateT.bind, StateT.pure, Bind.bind, Except.bind, pure, Except.pure]
  -- Arm 1: let r0 := lit 7
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, letDecl, rc_get_eq ty8, rc_bind_eq,
    rc_require_eq (show Spec.RC.fits lt8 (.scalar .uint8) = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Arm 1: let r1 := fap jpBoxHelper
  rw [rc_let_step (by intro _ _ h; cases h)]
  have hArgs1 : Spec.RC.arguments
      [⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (Spec.RC.callSignature tier1 jpBoxHelperDecl.params.toList) [.fvar r0, .fvar p1] =
      some [⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] := by
    cases tier1 <;> rfl
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyO,
    rc_get_eq lHlp, rc_get_eq tyHlp, rc_get_eq hArgs1, rc_bind_eq,
    rc_require_eq (show `jpBoxHelper ∈ [`jpBoxHelper, `jpBoxEntry] from List.mem_cons_self),
    show jpBoxHelperDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    rc_require_eq (show Spec.RC.edgeFits tier1 .object .object = true from by cases tier1 <;> rfl),
    rc_require_eq (show Spec.RC.held [⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        jpBoxHelperDecl.params.toList [.fvar r0, .fvar p1] = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Arm 1: jmp j0 #[r1] + Arm 2: let r2 := ctor enum0 #[]; jmp j0 #[r2]
  have hJoinOk : (Spec.RC.checkCode tier1 .bits32 jpBoxModule [`jpBoxHelper, `jpBoxEntry] .tobject [] Spec.RC.noPlans
      (Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r1])
        ([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
          (([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
            ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)))
      (jd0).value s).isOk = true := by
    have hVal : (jd0).value = .return jp0 := rfl
    rw [hVal, Spec.RC.checkCode]
    simp only [
      rc_get_eq (show Spec.RC.access .spend jp0
          (Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r1])
            ([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
              (([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
                ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length))) =
        some (.tobject, [⟨jp0, .tobject, .moved⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
      rc_require_eq (show Spec.RC.edgeFits tier1 .tobject .tobject = true from by cases tier1 <;> rfl),
      rc_require_eq (show Spec.RC.spent [⟨jp0, .tobject, .moved⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] = true from rfl),
      StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
      Bind.bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]
  obtain ⟨⟨qJoin, sJoin⟩, hqJoin⟩ := exists_ok_of_isOk hJoinOk
  have hSite : Spec.RC.site j0
      [(jd0, ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)] =
      some (jd0, ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length, []) := rfl
  have hJmp1Args : Spec.RC.arguments
      [⟨r1, bOO, .own⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (Spec.RC.callSignature tier1 (Spec.RC.specializeParams (jd0).params.toList [.fvar r1]))
      [.fvar r1] =
      some [⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] := by
    cases tier1 <;> rfl
  have hJmp2Args : Spec.RC.arguments
      [⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (Spec.RC.callSignature tier1 (Spec.RC.specializeParams (jd0).params.toList [.fvar r2]))
      [.fvar r2] =
      some [⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] := by
    cases tier1 <;> rfl
  have hJoinCtxEq :
      Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r2])
        ([⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
          (([⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
            ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)) =
      Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r1])
        ([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
          (([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
            ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)) := rfl
  simp only [rc_checkCode_jmp, rc_get_eq hSite, rc_get_eq hJmp1Args,
    rc_require_eq (show Spec.RC.unborrowed (Spec.RC.specializeParams (jd0).params.toList [.fvar r1]) = true from rfl),
    rc_require_eq (show Spec.RC.spent ([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].take
        (([⟨r1, bOO, .moved⟩, ⟨r0, lt8, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
          ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)) = true from rfl),
    rc_addPlan_miss (j := j0) rfl hqJoin,
    rc_checkCode_let_ctor,
    Fir.LeanIR.Spec.RC.checkLet, enum0Info, rc_get_eq tyT,
    rc_require_eq (show Spec.layoutFits .bits32 .leanC ⟨`Bool.false, 0, 0, 0, 0⟩ = true from rfl),
    rc_require_eq (show (#[] : Array (LCNF.Arg .impure)).size = 0 from rfl),
    show (LCNF.CtorInfo.mk `Bool.false 0 0 0 0).isRef = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    rc_require_eq (show Spec.RC.fits .tagged .tobject = true from rfl),
    rc_bind_eq, rc_get_eq hJmp2Args,
    rc_require_eq (show Spec.RC.unborrowed (Spec.RC.specializeParams (jd0).params.toList [.fvar r2]) = true from rfl),
    rc_require_eq (show Spec.RC.spent ([⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩].take
        (([⟨r2, .tagged, .own⟩, ⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
          ([⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)) = true from rfl),
    rc_addPlan_hit (f := jd0) (j := j0) rfl hJoinCtxEq,
    StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem jpBox_checkWith (tier1 : Bool) :
    Spec.checkWith tier1 .bits32 jpBoxModule `jpBoxEntry = .ok () := by
  rw [Spec.checkWith, jpBoxModule_wf]
  have lEnt : jpBoxModule.program.findDecl? `jpBoxEntry = some jpBoxEntryDecl := rfl
  have tyEnt : ImpureType.ofExpr? jpBoxEntryDecl.type = some .tobject := rfl
  have fEnt : Spec.RC.bodyCallees jpBoxModule `jpBoxEntry = [`jpBoxHelper] := by
    simp [Spec.RC.bodyCallees, lEnt, jpBoxEntryDecl, decl, param, letDecl, funDecl,
      LCNF.FunDecl.value, LCNF.Cases.alts, LCNF.Alt.getCode, Spec.RC.callees, Spec.RC.armCallees]
  have fHlp : Spec.RC.bodyCallees jpBoxModule `jpBoxHelper = [] := by
    simp [Spec.RC.bodyCallees, show jpBoxModule.program.findDecl? `jpBoxHelper = some jpBoxHelperDecl from rfl,
      jpBoxHelperDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach jpBoxModule (jpBoxModule.program.decls.size + 1)
      [`jpBoxEntry] [`jpBoxEntry] = [`jpBoxHelper, `jpBoxEntry] := by
    rw [show jpBoxModule.program.decls.size = 2 from rfl]
    rw [Spec.RC.reach]; simp [fEnt]
    rw [Spec.RC.reach]; simp [fHlp]; rfl
  have all : ∃ q, Spec.RC.checkAll tier1 .bits32 jpBoxModule
      (Spec.RC.reach jpBoxModule (jpBoxModule.program.decls.size + 1)
        [`jpBoxEntry] [`jpBoxEntry])
      (Spec.RC.reach jpBoxModule (jpBoxModule.program.decls.size + 1)
        [`jpBoxEntry] [`jpBoxEntry]) = .ok q := by
    rw [names]
    exact exists_checkAll_pair_regular (d1 := jpBoxHelperDecl) (d2 := jpBoxEntryDecl)
      (t1 := .object) (t2 := .tobject)
      (Γ1 := [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩])
      (Γ2 := [⟨p1, .scalar .uint64, .own⟩, ⟨p0, .scalar .uint8, .own⟩])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (jpBoxHelper_runCodeCheck tier1) (jpBoxEntry_runCodeCheck tier1)
  have mem : `jpBoxEntry ∈ Spec.RC.reach jpBoxModule
      (jpBoxModule.program.decls.size + 1) [`jpBoxEntry] [`jpBoxEntry] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, rc_get_eq lEnt, rc_get_eq tyEnt, Spec.RC.require,
    show jpBoxModule.initOrder = [] from rfl,
    show jpBoxEntryDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- **Non-Vacuity Witness 1 (`generalDirectJpBox_meetsContract`):**
Full `MeetsContract (hostedModel services) art oracle tgt` for a multi-function
program using `.jp`/`.jmp` (with parameters), `.box` (tagged `UInt8` & heap `UInt64`),
`.erased`, `.fap`, `scalarUInt8` `.cases`, `.ctor` (enum & heap), `.inc`/`.dec`,
and scalar `.lit` — proved with ZERO open obligations via `HostedGeneralSimulation`! -/
theorem generalDirectJpBox_meetsContract
    (art : CompiledArtifact FirTalos.hostedBackend jpBoxModule.program
      #[`jpBoxEntry, `jpBoxHelper] `jpBoxEntry)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible jpBoxModule oracle)
    (services : HostServices) (tgt : TargetOracle) :
    MeetsContract (hostedModel services) art oracle tgt := by
  have hNoSset : ∀ (d : Spec.Decl) (body : Spec.Code) (fn : Fir.Wasm.Function),
      d ∈ jpBoxModule.program.decls → d.value = .code body →
      lowerDecl jpBoxModule.program #[] d = .ok (some fn) →
      ∀ x w off y ty tail, SubCode (.sset x w off y ty tail) body →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) y ≠ some .usize := by
    intro d body _ hMem hCode _ x w off y ty tail hSub
    have hyIn : y ∈ codeSsetVars body := subCode_sset_mem hSub (by simp [codeSsetVars])
    have hList : d ∈ [jpBoxHelperDecl, jpBoxEntryDecl] := by
      simpa [jpBoxModule, Spec.Module.ofProgram, jpBoxProgram] using hMem
    rcases List.mem_cons.mp hList with rfl | hT
    · rw [show jpBoxHelperDecl.value = .code _ from rfl] at hCode; cases hCode
      simp [codeSsetVars] at hyIn
    · rcases List.mem_cons.mp hT with rfl | hNil
      · rw [show jpBoxEntryDecl.value = .code _ from rfl] at hCode; cases hCode
        simp [codeSsetVars, altsSsetVars, funDecl, LCNF.FunDecl.value, LCNF.Cases.alts, LCNF.Alt.getCode] at hyIn
      · cases hNil
  obtain ⟨hosts, resolved⟩ :=
    jpBoxProgram_in_fragment.resolved_hosts art (jpBox_checkWith true) hNoSset
  exact jpBoxProgram_in_fragment.meetsContract art (jpBox_checkWith true) (jpBox_checkWith false)
    oracle admissible resolved rfl rfl rfl rfl ⟨by decide, by decide⟩ services tgt

/-! ### Witness 2: Tier-1 Kitchen-Sink Multi-Function Program (`.oset`, `.uset`, `.sset`, `.setTag`, `.del`, `.oproj`, `.uproj`, `.sproj`, `.unbox`, `.isShared`, `.box`, `.erased`, `.jp`/`.jmp`, `.fap`, `objectTag` `.cases`) -/

/-- Helper function exercising ALL destructive updates (`.uset`, `.sset`, `.setTag`,
`.oset` via `oproj`-exchange, `.del`), ALL read bindings (`.oproj`, `.uproj`, `.sproj`,
`.unbox`, `.isShared`), `.box` (tagged & heap), and `.erased` under Tier-1 `Accepted`! -/
def kitchenHelperDecl : LCNF.Decl .impure :=
  decl `kitchenHelper
    #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.usize, param p2 LCNF.ImpureType.uint64]
    LCNF.ImpureType.tobject
    (.let (letDecl r0 LCNF.ImpureType.erased .erased)
      (.let (letDecl r1 LCNF.ImpureType.tobject (.box LCNF.ImpureType.uint8 p0))
        (.let (letDecl r2 LCNF.ImpureType.object (.box LCNF.ImpureType.uint64 p2))
          (.let (letDecl r3 LCNF.ImpureType.uint64 (.unbox r2))
            (.let (letDecl r4 LCNF.ImpureType.uint8 (.isShared r2))
              (.let (letDecl r5 LCNF.ImpureType.object (.ctor boxCellInfo #[.fvar r2]))
                (.uset r5 1 p1
                  (.sset r5 2 0 p0 LCNF.ImpureType.uint8
                    (.setTag r5 1
                      (.let (letDecl r6 LCNF.ImpureType.tobject (.oproj 0 r5))
                        (.oset r5 0 (.fvar r1)
                          (.let (letDecl r7 LCNF.ImpureType.usize (.uproj 1 r5))
                            (.let (letDecl r8 LCNF.ImpureType.uint8 (.sproj 2 0 r5))
                              (.let (letDecl r9 LCNF.ImpureType.object (.ctor emptyHeapInfo #[]))
                                (.del r9
                                  (.dec r5 1 true false (some 1)
                                    (.return r6)))))))))))))))))

/-- Entry function combining parameterized `.jp`/`.jmp`, multi-function `.fap`,
`objectTag` `.cases` (via `getTag`), and enum `.ctor`. -/
def kitchenEntryDecl : LCNF.Decl .impure :=
  decl `kitchenEntry
    #[param p0 LCNF.ImpureType.uint8, param p1 LCNF.ImpureType.usize, param p2 LCNF.ImpureType.uint64]
    LCNF.ImpureType.tobject
    (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
      (.let (letDecl r0 LCNF.ImpureType.tobject (.fap `kitchenHelper #[.fvar p0, .fvar p1, .fvar p2]))
        (.cases ⟨`Bool, LCNF.ImpureType.tobject, r0, #[
            .ctorAlt enum0Info (.jmp j0 #[.fvar r0]),
            .default (.jmp j0 #[.fvar r0])
          ]⟩)))

def kitchenSinkProgram : ImpureProgram :=
  { decls := #[kitchenHelperDecl, kitchenEntryDecl] }

def kitchenSinkModule : Spec.Module :=
  Spec.Module.ofProgram kitchenSinkProgram

#guard Spec.checkModule .bits32 kitchenSinkModule == true
#guard (Spec.checkTier1Ownership .bits32 kitchenSinkModule `kitchenEntry).isOk == true
#guard (FirTalos.hostedBackend.compile kitchenSinkProgram #[`kitchenEntry, `kitchenHelper]).isOk == true

private theorem kitchenSinkProgram_in_fragment : GeneralDirectProgram kitchenSinkModule := by
  intro d hMem
  have hList : d ∈ [kitchenHelperDecl, kitchenEntryDecl] := by
    simpa [kitchenSinkModule, Spec.Module.ofProgram, kitchenSinkProgram] using hMem
  rcases List.mem_cons.mp hList with rfl | hTail
  · left
    refine ⟨rfl, ⟨.tobject, rfl, by decide, by decide⟩, _, rfl, ?_⟩
    exact .erased rfl
      (.box rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
        (.box rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
          (.read (.unbox _ rfl ⟨.uint64, rfl⟩)
            (.read (.shared _ rfl)
              (.refCtor rfl rfl
                (.uset (.sset (.setTag
                  (.read (.object 0 _ rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩))
                    (.oset
                      (.read (.usize 1 _ rfl)
                        (.read (.scalar 2 0 _ rfl ⟨.uint8, rfl⟩)
                          (.refCtor rfl rfl (.del (.dec (.done _))))))))))))))))
  · rcases List.mem_cons.mp hTail with rfl | hNil
    · left
      refine ⟨rfl, ⟨.tobject, rfl, by decide, by decide⟩, _, rfl, ?_⟩
      refine .jp (by intro p hp; simp [funDecl, LCNF.FunDecl.params, param] at hp; subst p; decide)
        (.done _)
        (.directCall (calleeDecl := kitchenHelperDecl) (calleeBody := _)
          rfl rfl rfl rfl (by intro t h; cases h; exact ⟨by decide, by decide⟩)
          (by intro i p a hP _ hPTy
              cases i with
              | zero => simp [kitchenHelperDecl, decl, param] at hP; subst hP; cases hPTy
              | succ i' =>
                  cases i' with
                  | zero => simp [kitchenHelperDecl, decl, param] at hP; subst hP; cases hPTy
                  | succ i'' =>
                      cases i'' with
                      | zero => simp [kitchenHelperDecl, decl, param] at hP; subst hP; cases hPTy
                      | succ _ => simp [kitchenHelperDecl, decl, param] at hP)
          (.inl (by decide))
          (.cases ?_))
      intro alt hAlt
      rcases List.mem_cons.mp hAlt with rfl | hAlt2
      · exact .ctor .jmp
      · rcases List.mem_cons.mp hAlt2 with rfl | hNil2
        · exact .default .jmp
        · cases hNil2
    · cases hNil

private theorem kitchenSinkModule_wf : Spec.checkModule .bits32 kitchenSinkModule = true := by
  have hyg1 : ImpureHygiene.declHygienic kitchenHelperDecl = true := by
    simp [ImpureHygiene.declHygienic, kitchenHelperDecl, decl, param, letDecl, boxCellInfo,
      emptyHeapInfo, p0, p1, p2, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9,
      LCNF.ImpureType.uint8, LCNF.ImpureType.usize, LCNF.ImpureType.uint64,
      LCNF.ImpureType.erased, LCNF.ImpureType.tobject, LCNF.ImpureType.object,
      ImpureHygiene.codeScoped, ImpureHygiene.codeBinders, ImpureHygiene.paramIds,
      ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, ImpureHygiene.argScoped, fvarId_beq_def]
  have hyg2 : ImpureHygiene.declHygienic kitchenEntryDecl = true := by
    simp [ImpureHygiene.declHygienic, kitchenEntryDecl, decl, param, letDecl, funDecl, enum0Info,
      p0, p1, p2, r0, j0, jp0, LCNF.ImpureType.uint8, LCNF.ImpureType.usize,
      LCNF.ImpureType.uint64, LCNF.ImpureType.tobject, LCNF.Cases.alts, LCNF.Cases.discr,
      LCNF.Cases.resultType, LCNF.Alt.getCode, LCNF.FunDecl.fvarId, LCNF.FunDecl.params,
      LCNF.FunDecl.type, LCNF.FunDecl.value, ImpureHygiene.codeScoped, ImpureHygiene.codeBinders,
      ImpureHygiene.paramIds, ImpureHygiene.bindersUnique, ImpureHygiene.bindersUnique.go,
      ImpureHygiene.letValueScoped, ImpureHygiene.argsScoped, ImpureHygiene.argScoped,
      ImpureHygiene.altsScoped, ImpureHygiene.altsBinders, fvarId_beq_def]
  have dec1 : (Spec.Check.declaration .bits32 .leanC kitchenSinkModule.program kitchenHelperDecl).isOk := by
    simp [Spec.Check.declaration, kitchenHelperDecl, kitchenSinkModule, Spec.Module.ofProgram,
      kitchenSinkProgram, Program.findDecl?, decl, param, letDecl, boxCellInfo, emptyHeapInfo,
      p0, p1, p2, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9,
      LCNF.ImpureType.uint8, LCNF.ImpureType.usize, LCNF.ImpureType.uint64,
      LCNF.ImpureType.erased, LCNF.ImpureType.tobject, LCNF.ImpureType.object,
      ImpureType.ofExpr?, Spec.Check.classify, Spec.Check.Context.addParams,
      Spec.Check.Context.get, Spec.Check.letDecl, Spec.Check.code,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have dec2 : (Spec.Check.declaration .bits32 .leanC kitchenSinkModule.program kitchenEntryDecl).isOk := by
    simp [Spec.Check.declaration, kitchenEntryDecl, kitchenHelperDecl, kitchenSinkModule,
      Spec.Module.ofProgram, kitchenSinkProgram, Program.findDecl?, decl, param, letDecl, funDecl,
      enum0Info, p0, p1, p2, r0, j0, jp0, LCNF.ImpureType.uint8, LCNF.ImpureType.usize,
      LCNF.ImpureType.uint64, LCNF.ImpureType.tobject, ImpureType.ofExpr?,
      LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      LCNF.FunDecl.fvarId, LCNF.FunDecl.params, LCNF.FunDecl.type, LCNF.FunDecl.value,
      Spec.Check.classify, Spec.Check.Context.addParams, Spec.Check.Context.branch,
      Spec.Check.Context.get, Spec.Check.letDecl, Spec.Check.code, Spec.Check.alternatives,
      Spec.Check.normalized, Spec.Check.normalized.go, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have md1 : kitchenSinkModule.validDecl kitchenHelperDecl = true := by
    simp [Spec.Module.validDecl, kitchenSinkModule, Spec.Module.ofProgram, kitchenSinkProgram,
      Program.findDecl?, Spec.boxedABI, kitchenHelperDecl, decl, param, letDecl, boxCellInfo,
      emptyHeapInfo, p0, p1, p2, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
    rfl
  have md2 : kitchenSinkModule.validDecl kitchenEntryDecl = true := by
    simp [Spec.Module.validDecl, kitchenSinkModule, Spec.Module.ofProgram, kitchenSinkProgram,
      Program.findDecl?, Spec.boxedABI, kitchenHelperDecl, kitchenEntryDecl, decl, param, letDecl,
      funDecl, enum0Info, p0, p1, p2, r0, j0, jp0]
    rfl
  simp [Spec.checkModule, Spec.checkTypedImpureProgram,
    show kitchenSinkModule.program.decls = #[kitchenHelperDecl, kitchenEntryDecl] from rfl,
    hyg1, hyg2, dec1, dec2, md1, md2, show kitchenSinkModule.initOrder = [] from rfl]
  decide

private theorem kitchenHelper_runCodeCheck :
    ∃ q, Spec.RC.runCodeCheck true .bits32 kitchenSinkModule [`kitchenHelper, `kitchenEntry] .tobject
      [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (.let (letDecl r0 LCNF.ImpureType.erased .erased)
        (.let (letDecl r1 LCNF.ImpureType.tobject (.box LCNF.ImpureType.uint8 p0))
          (.let (letDecl r2 LCNF.ImpureType.object (.box LCNF.ImpureType.uint64 p2))
            (.let (letDecl r3 LCNF.ImpureType.uint64 (.unbox r2))
              (.let (letDecl r4 LCNF.ImpureType.uint8 (.isShared r2))
                (.let (letDecl r5 LCNF.ImpureType.object (.ctor boxCellInfo #[.fvar r2]))
                  (.uset r5 1 p1
                    (.sset r5 2 0 p0 LCNF.ImpureType.uint8
                      (.setTag r5 1
                        (.let (letDecl r6 LCNF.ImpureType.tobject (.oproj 0 r5))
                          (.oset r5 0 (.fvar r1)
                            (.let (letDecl r7 LCNF.ImpureType.usize (.uproj 1 r5))
                              (.let (letDecl r8 LCNF.ImpureType.uint8 (.sproj 2 0 r5))
                                (.let (letDecl r9 LCNF.ImpureType.object (.ctor emptyHeapInfo #[]))
                                  (.del r9
                                    (.dec r5 1 true false (some 1)
                                      (.return r6))))))))))))))))) = .ok q := by
  have tyE : ImpureType.ofExpr? LCNF.ImpureType.erased = some .erased := rfl
  have tyT : ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject := rfl
  have tyO : ImpureType.ofExpr? LCNF.ImpureType.object = some .object := rfl
  have ty8 : ImpureType.ofExpr? LCNF.ImpureType.uint8 = some (.scalar .uint8) := rfl
  have tyU : ImpureType.ofExpr? LCNF.ImpureType.usize = some (.scalar .usize) := rfl
  have ty64 : ImpureType.ofExpr? LCNF.ImpureType.uint64 = some (.scalar .uint64) := rfl
  apply rc_runCodeCheck_of_checkCode; intro s
  -- 1. r0 := erased
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, letDecl, rc_get_eq tyE, rc_bind_eq,
    rc_require_eq (show Spec.RC.fits .erased .erased = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 2. r1 := box uint8 p0
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyT,
    rc_get_eq (show Spec.RC.access .read p0 [⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint8, [⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq ty8,
    rc_require_eq (show Spec.RC.fits bt8 .tobject = true from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 3. r2 := box uint64 p2
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyO,
    rc_get_eq (show Spec.RC.access .read p2 [⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint64, [⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq ty64,
    rc_require_eq (show Spec.RC.fits bt64 .object = true from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 4. r3 := unbox r2
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq ty64,
    rc_require_eq (rfl : true = true),
    rc_get_eq (show Spec.RC.access .read r2 [⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (bt64, [⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 5. r4 := isShared r2
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq ty8,
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : ImpureType.scalar .uint8 = .scalar .uint8),
    rc_get_eq (show Spec.RC.access .read r2 [⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (bt64, [⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 6. r5 := ctor boxCellInfo #[r2] + uset + sset + setTag + oproj/oset exchange
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, boxCellInfo, rc_get_eq tyO,
    rc_require_eq (show Spec.RC.layoutFits .bits32 .leanC ⟨`BoxCell.mk, 0, 1, 1, 1⟩ = true from rfl),
    show (LCNF.CtorInfo.mk `BoxCell.mk 0 1 1 1).isRef = true from rfl, ↓reduceDIte,
    rc_require_eq tyO,
    rc_get_eq (show Spec.RC.arguments
        [⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .own⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        (Spec.RC.fields [LCNF.Arg.fvar r2]) [LCNF.Arg.fvar r2] =
      some [⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Unfold checkPrefix 4 times (uset, sset, setTag, let oproj + oset)
  rw [Spec.RC.checkPrefix]
  simp only [
    rc_get_eq (show Spec.RC.access .read p1
        [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .usize, [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : r5 = r5),
    rc_require_eq (rfl : ImpureType.scalar .usize = .scalar .usize),
    rc_require_eq (show 1 ≤ 1 ∧ 1 < 1 + 1 from by omega),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.RC.checkPrefix]
  simp only [
    rc_get_eq (show Spec.RC.access .read p0
        [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.scalar .uint8, [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : r5 = r5),
    rc_require_eq ty8,
    rc_require_eq (show ScalarType.uint8 ≠ .usize ∧ 2 = 1 + 1 ∧ 0 + ScalarType.uint8.byteWidth .bits32 ≤ 1 from by decide),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.RC.checkPrefix]
  simp only [
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : r5 = r5),
    rc_require_eq (show 1 ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag from by decide),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.RC.checkPrefix]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r1
        [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (bt8, [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_get_eq (show Spec.RC.access .read r5
        [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_get_eq tyT,
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : r5 = r5),
    rc_require_eq (show r5 ≠ r6 from fun h => by have := congrArg (fun x => x.name == `r5) h; simp [r5, r6] at this),
    rc_require_eq (show r1 ≠ r6 from fun h => by have := congrArg (fun x => x.name == `r1) h; simp [r1, r6] at this),
    rc_require_eq (show bt8.isObjectField = true from rfl),
    rc_require_eq (show ImpureType.tobject ≠ .erased ∧ ImpureType.tobject ≠ .void from by decide),
    rc_require_eq (rfl : (0 : Nat) = 0),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 7. r7 := uproj 1 r5
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq tyU,
    rc_require_eq (rfl : true = true),
    rc_get_eq (show Spec.RC.access .read r5
        [⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 8. r8 := sproj 2 0 r5
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, rc_get_eq ty8,
    rc_require_eq (rfl : true = true),
    rc_get_eq (show Spec.RC.access .read r5
        [⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 9. r9 := ctor emptyHeapInfo #[] + del r9
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, emptyHeapInfo, rc_get_eq tyO,
    rc_require_eq (show Spec.RC.layoutFits .bits32 .leanC ⟨`EmptyHeap.mk, 0, 0, 0, 1⟩ = true from rfl),
    show (LCNF.CtorInfo.mk `EmptyHeap.mk 0 0 0 1).isRef = true from rfl, ↓reduceDIte,
    rc_require_eq tyO,
    rc_get_eq (show Spec.RC.arguments
        [⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        (Spec.RC.fields []) [] =
      some [⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.RC.checkPrefix]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r9
        [⟨r9, .object, .own⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (rfl : true = true),
    rc_require_eq (rfl : r9 = r9),
    rc_require_eq (rfl : (0 : Nat) = 0),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- 10. dec r5 1 true false (some 1) + return r6
  rw [Spec.RC.checkCode]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r5
        [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .own⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.object, [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .moved⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (rfl : true = true),
    rc_require_eq (show Spec.RC.rcType .object true = true from rfl),
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.RC.checkCode]
  simp only [
    rc_get_eq (show Spec.RC.access .spend r6
        [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .own 0⟩, ⟨r5, .object, .moved⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (.tobject, [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .moved⟩, ⟨r5, .object, .moved⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
    rc_require_eq (show Spec.RC.edgeFits true .tobject .tobject = true from rfl),
    rc_require_eq (show Spec.RC.spent [⟨r9, .object, .moved⟩, ⟨r8, .scalar .uint8, .own⟩, ⟨r7, .scalar .usize, .own⟩, ⟨r6, .tobject, .moved⟩, ⟨r5, .object, .moved⟩, ⟨r4, .scalar .uint8, .own⟩, ⟨r3, .scalar .uint64, .own⟩, ⟨r2, bt64, .moved⟩, ⟨r1, bt8, .own⟩, ⟨r0, .erased, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] = true from rfl),
    StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure, Except.map]
  exact ⟨_, rfl⟩

private theorem kitchenEntry_runCodeCheck :
    ∃ q, Spec.RC.runCodeCheck true .bits32 kitchenSinkModule [`kitchenHelper, `kitchenEntry] .tobject
      [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
        (.let (letDecl r0 LCNF.ImpureType.tobject (.fap `kitchenHelper #[.fvar p0, .fvar p1, .fvar p2]))
          (.cases ⟨`Bool, LCNF.ImpureType.tobject, r0, #[
              .ctorAlt enum0Info (.jmp j0 #[.fvar r0]),
              .default (.jmp j0 #[.fvar r0])
            ]⟩))) = .ok q := by
  have tyT : ImpureType.ofExpr? LCNF.ImpureType.tobject = some .tobject := rfl
  have lHlp : kitchenSinkModule.program.findDecl? `kitchenHelper = some kitchenHelperDecl := rfl
  have tyHlp : ImpureType.ofExpr? kitchenHelperDecl.type = some .tobject := rfl
  apply rc_runCodeCheck_of_isOk; intro s
  -- Step 1: jp j0
  rw [Spec.RC.checkCode]
  have hAttempt : Fir.LeanIR.Spec.RC.attempt
      (Fir.LeanIR.Spec.RC.checkFields true .bits32 kitchenSinkModule [`kitchenHelper, `kitchenEntry] .tobject []
        [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] {}
        (.jp (funDecl j0 #[param jp0 LCNF.ImpureType.tobject] LCNF.ImpureType.tobject (.return jp0))
          (.let (letDecl r0 LCNF.ImpureType.tobject (.fap `kitchenHelper #[.fvar p0, .fvar p1, .fvar p2]))
            (.cases ⟨`Bool, LCNF.ImpureType.tobject, r0, #[
                .ctorAlt enum0Info (.jmp j0 #[.fvar r0]),
                .default (.jmp j0 #[.fvar r0])
              ]⟩)))
        (fun Δ rest _ => Spec.RC.checkCode true .bits32 kitchenSinkModule [`kitchenHelper, `kitchenEntry] .tobject [] Spec.RC.noPlans Δ rest))
      s = .ok (none, s) := by
    simp only [Fir.LeanIR.Spec.RC.attempt]
    rw [Fir.LeanIR.Spec.RC.checkFields]
    rfl
  simp only [StateT.bind, StateT.pure, hAttempt, Except.bind, Fir.LeanIR.Spec.RC.scopedJoin,
    Bind.bind, pure, Except.pure]
  -- Step 2: let r0 := fap kitchenHelper
  rw [rc_let_step (by intro _ _ h; cases h)]
  simp only [Fir.LeanIR.Spec.RC.checkLet, letDecl, rc_get_eq tyT,
    rc_get_eq lHlp, rc_get_eq tyHlp,
    rc_get_eq (show Spec.RC.arguments
        [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        (Spec.RC.callSignature true kitchenHelperDecl.params.toList) [.fvar p0, .fvar p1, .fvar p2] =
      some [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] from rfl),
    rc_require_eq (show `kitchenHelper ∈ [`kitchenHelper, `kitchenEntry] from List.mem_cons_self),
    show kitchenHelperDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    rc_require_eq (show Spec.RC.edgeFits true .tobject .tobject = true from rfl),
    rc_require_eq (show Spec.RC.held [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
        kitchenHelperDecl.params.toList [.fvar p0, .fvar p1, .fvar p2] = true from rfl),
    rc_bind_eq,
    StateT.bind, StateT.lift, liftM, monadLift, MonadLift.monadLift,
    Bind.bind, Except.bind, pure, Except.pure]
  -- Step 3: cases r0
  rw [Spec.RC.checkCode]
  have hAccR0 : Spec.RC.access .read r0
      [⟨r0, bTT, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] =
      some (bTT, [⟨r0, bTT, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) := rfl
  simp only [LCNF.Cases.discr, LCNF.Cases.alts, rc_get_eq hAccR0, Spec.RC.require,
    true_or, ↓reduceDIte, StateT.bind, StateT.pure, StateT.lift,
    liftM, monadLift, MonadLift.monadLift, Bind.bind, Except.bind, pure, Except.pure]
  -- Step 4: both arms jmp j0 #[r0]
  rw [Spec.RC.checkArms, Spec.RC.checkArms, Spec.RC.checkArms]
  simp only [LCNF.Alt.getCode, StateT.bind, StateT.pure, Bind.bind, Except.bind, pure, Except.pure]
  have hJoinOk : (Spec.RC.checkCode true .bits32 kitchenSinkModule [`kitchenHelper, `kitchenEntry] .tobject [] Spec.RC.noPlans
      (Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r0])
        ([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
          (([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
            ([⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)))
      (jd0).value s).isOk = true := by
    have hVal : (jd0).value = .return jp0 := rfl
    rw [hVal, Spec.RC.checkCode]
    simp only [
      rc_get_eq (show Spec.RC.access .spend jp0
          (Spec.RC.parameters (Spec.RC.specializeParams (jd0).params.toList [.fvar r0])
            ([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩].drop
              (([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
                ([⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length))) =
        some (.tobject, [⟨jp0, .tobject, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]) from rfl),
      rc_require_eq (show Spec.RC.edgeFits true .tobject .tobject = true from rfl),
      rc_require_eq (show Spec.RC.spent [⟨jp0, .tobject, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] = true from rfl),
      StateT.bind, StateT.pure, StateT.lift, liftM, monadLift, MonadLift.monadLift,
      Bind.bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]
  obtain ⟨⟨qJoin, sJoin⟩, hqJoin⟩ := exists_ok_of_isOk hJoinOk
  have hSite : Spec.RC.site j0
      [(jd0, ([⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)] =
      some (jd0, ([⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length, []) := rfl
  have hJmpArgs : Spec.RC.arguments
      [⟨r0, bTT, .own⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩]
      (Spec.RC.callSignature true (Spec.RC.specializeParams (jd0).params.toList [.fvar r0]))
      [.fvar r0] =
      some [⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] := rfl
  simp only [rc_checkCode_jmp, rc_get_eq hSite, rc_get_eq hJmpArgs,
    rc_require_eq (show Spec.RC.unborrowed (Spec.RC.specializeParams (jd0).params.toList [.fvar r0]) = true from rfl),
    rc_require_eq (show Spec.RC.spent ([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩].take
        (([⟨r0, bTT, .moved⟩, ⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length -
          ([⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩] : Spec.RC.Context).length)) = true from rfl),
    rc_addPlan_miss (j := j0) rfl hqJoin, rc_addPlan_hit (f := jd0) (j := j0) rfl rfl,
    StateT.bind, StateT.pure, StateT.lift,
    Bind.bind, Except.bind, pure, Except.pure, Except.isOk, Except.toBool]

private theorem kitchenSink_accepted : Accepted kitchenSinkModule `kitchenEntry := by
  unfold Accepted Spec.checkTier1Ownership Spec.checkWith
  rw [kitchenSinkModule_wf]
  have lEnt : kitchenSinkModule.program.findDecl? `kitchenEntry = some kitchenEntryDecl := rfl
  have tyEnt : ImpureType.ofExpr? kitchenEntryDecl.type = some .tobject := rfl
  have fEnt : Spec.RC.bodyCallees kitchenSinkModule `kitchenEntry = [`kitchenHelper] := by
    simp [Spec.RC.bodyCallees, lEnt, kitchenEntryDecl, decl, param, letDecl, funDecl,
      LCNF.FunDecl.value, LCNF.Cases.alts, LCNF.Alt.getCode, Spec.RC.callees, Spec.RC.armCallees]
  have fHlp : Spec.RC.bodyCallees kitchenSinkModule `kitchenHelper = [] := by
    simp [Spec.RC.bodyCallees, show kitchenSinkModule.program.findDecl? `kitchenHelper = some kitchenHelperDecl from rfl,
      kitchenHelperDecl, decl, param, letDecl, Spec.RC.callees]
  have names : Spec.RC.reach kitchenSinkModule (kitchenSinkModule.program.decls.size + 1)
      [`kitchenEntry] [`kitchenEntry] = [`kitchenHelper, `kitchenEntry] := by
    rw [show kitchenSinkModule.program.decls.size = 2 from rfl]
    rw [Spec.RC.reach]; simp [fEnt]
    rw [Spec.RC.reach]; simp [fHlp]; rfl
  have all : ∃ q, Spec.RC.checkAll true .bits32 kitchenSinkModule
      (Spec.RC.reach kitchenSinkModule (kitchenSinkModule.program.decls.size + 1)
        [`kitchenEntry] [`kitchenEntry])
      (Spec.RC.reach kitchenSinkModule (kitchenSinkModule.program.decls.size + 1)
        [`kitchenEntry] [`kitchenEntry]) = .ok q := by
    rw [names]
    exact exists_checkAll_pair_regular (d1 := kitchenHelperDecl) (d2 := kitchenEntryDecl)
      (t1 := .tobject) (t2 := .tobject)
      (Γ1 := [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩])
      (Γ2 := [⟨p2, .scalar .uint64, .own⟩, ⟨p1, .scalar .usize, .own⟩, ⟨p0, .scalar .uint8, .own⟩])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      kitchenHelper_runCodeCheck kitchenEntry_runCodeCheck
  have mem : `kitchenEntry ∈ Spec.RC.reach kitchenSinkModule
      (kitchenSinkModule.program.decls.size + 1) [`kitchenEntry] [`kitchenEntry] := by
    rw [names]; simp
  obtain ⟨q, ok⟩ := all
  simp only [Spec.RC.certify, rc_get_eq lEnt, rc_get_eq tyEnt, Spec.RC.require,
    show kitchenSinkModule.initOrder = [] from rfl,
    show kitchenEntryDecl.params.isEmpty = false from rfl, Bool.false_eq_true, ↓reduceDIte,
    Bind.bind, Except.bind, pure, Except.pure, ok, mem]
  rfl

/-- **Non-Vacuity Witness 2 (`generalKitchenSink_artifactRefines`):**
Tier-1 `ArtifactRefines` (under `Accepted` ALONE — ZERO `checkOwnership`/`NoFault`!)
for the kitchen-sink 2-function program exercising `.oset`, `.uset`, `.sset`, `.setTag`,
`.del`, `.oproj`, `.uproj`, `.sproj`, `.unbox`, `.isShared`, `.box` (tagged & heap),
`.erased`, parameterized `.jp`/`.jmp`, multi-function `.fap`, `objectTag` `.cases`
(via `getTag`), `.ctor` (enum & heap), and `.dec` — with ZERO open obligations! -/
theorem generalKitchenSink_artifactRefines
    (art : CompiledArtifact FirTalos.hostedBackend kitchenSinkModule.program
      #[`kitchenEntry, `kitchenHelper] `kitchenEntry)
    (oracle : Spec.ExternalOracle .bits32)
    (admissible : Spec.ExternalOracle.Admissible kitchenSinkModule oracle)
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt))
    (trapTrace : TrapPreservesTrace (services.trap tgt)) :
    ArtifactRefines art Eq
      (ResultRel kitchenSinkModule oracle ((hostedModel services).HeapRel art.artifact))
      ((hostedModel services).ValidCut tgt art.artifact art.exportSymbol)
      (LegalInput kitchenSinkModule `kitchenEntry ((hostedModel services).slots art.artifact) oracle
        ((hostedModel services).HeapRel art.artifact) (hostedModel services).AbiMatches)
      (RelatedStart ((hostedModel services).HeapRel art.artifact))
      (SourceBehaves kitchenSinkModule (Spec.stickyRcPolicy .bits32) oracle `kitchenEntry)
      ((hostedModel services).Behaves tgt) := by
  have hNoUsizeSset : ∀ (d : Spec.Decl) (body : Spec.Code) (fn : Fir.Wasm.Function),
      d ∈ kitchenSinkModule.program.decls → d.value = .code body →
      lowerDecl kitchenSinkModule.program #[] d = .ok (some fn) →
      ∀ x w off y ty tail, SubCode (.sset x w off y ty tail) body →
        findLocalKind? (fn.params.toList ++ fn.locals.toList) y ≠ some .usize := by
    intro d body fn hMem hCode hLow x w off y ty tail hSub
    have hyIn : y ∈ codeSsetVars body := subCode_sset_mem hSub (by simp [codeSsetVars])
    have hList : d ∈ [kitchenHelperDecl, kitchenEntryDecl] := by
      simpa [kitchenSinkModule, Spec.Module.ofProgram, kitchenSinkProgram] using hMem
    rcases List.mem_cons.mp hList with rfl | hT
    · rw [show kitchenHelperDecl.value = .code _ from rfl] at hCode; cases hCode
      have hy : y = p0 := by
        simpa [codeSsetVars] using hyIn
      subst y
      obtain ⟨params, _, _, _, _, hAddP, _, _, _, _, _, hFnParams, _, _, _⟩ :=
        Fir.Compiler.Coverage.lowerDecl_code_success_fields (closureCandidates? := none)
          (show kitchenHelperDecl.value = .code _ from rfl) hLow
      have hAddEval : Fir.Wasm.addDeclarationParams kitchenSinkModule.program kitchenHelperDecl =
          .ok [(p2, .uint64), (p1, .usize), (p0, .uint8)] := rfl
      have hParamsEq : params = [(p2, .uint64), (p1, .usize), (p0, .uint8)] :=
        Except.ok.inj (hAddP.symm.trans hAddEval)
      rw [hFnParams, hParamsEq]
      simp [findLocalKind?]
    · rcases List.mem_cons.mp hT with rfl | hNil
      · rw [show kitchenEntryDecl.value = .code _ from rfl] at hCode; cases hCode
        simp [codeSsetVars, altsSsetVars, funDecl, LCNF.FunDecl.value, LCNF.Cases.alts, LCNF.Alt.getCode] at hyIn
      · cases hNil
  obtain ⟨hosts, resolved⟩ :=
    kitchenSinkProgram_in_fragment.resolved_hosts art kitchenSink_accepted hNoUsizeSset
  exact kitchenSinkProgram_in_fragment.artifactRefines art kitchenSink_accepted
    oracle admissible resolved rfl rfl rfl rfl ⟨by decide, by decide⟩
    services tgt ordinary trapTrace

end FirTalos.GeneralSimulationWitness
