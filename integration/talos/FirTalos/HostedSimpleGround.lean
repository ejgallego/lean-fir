import Batteries.Tactic.OpenPrivate
import FirTalos.HostedUnslottedLazy

/-!
# `.simpleGround` public exports and unified hosted contract under `noGround`

Eliminates `notGround : (mod.metaOf entry).initClass ≠ .simpleGround` from
`HostedUnslottedLazy.compiled_meetsContract_of_all_nonGround`.

Given `noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround`:
- Every `.simpleGround` public export `entry` is automatically uncached
  (`entry ∉ cachedDeclarationNames mod.program`) and unslotted
  (`entry ∉ instanceSlots art.artifact`), so `CachedExport.route` leaves `entry`
  as `.original` (no cache wrapper, no `cacheSet`, no global cache lookup).
- `Spec.start` enters the body with bottom frame `[.ground]` (via `Spec.GroundFrame.ground`),
  and on return executes `Spec.persistAt` without modifying `globals`.
- Meanwhile Wasm executes `directCall_return_top` in the pre-persist runtime `st.rt`
  (`rc = 1`), which satisfies `Contract.ResultRel` via `UnslottedTopReturnOutcome`,
  `owned_groundReturn_of_accepted`, `genuineCaches_of_atTime`, and `same_of_persistAt`.

Why `noGround` itself cannot be removed under current `Accepted`:
- `bugs/FIR-BUG-wasm-none-ground-repeat-io.md` (`bugs/repro/GroundRepeatIO.lean`)
  witnesses a Tier-1 `Accepted` program calling a `.simpleGround` constant twice
  whose body invokes a public I/O echo import: `Spec` runs the import twice
  (world 2, 2 events) while `Fir.Wasm.Lower` caches every internal nullary callee
  without consulting `metaOf` (world 1, 1 event), falsifying `MeetsContract`.

Main public theorems:
1. `owned_groundReturn_of_accepted`: pre-persist ownership at `⟨.ret v, [.ground], rtMid⟩`.
2. `mkInitialSimState_of_simpleGround`: initial `SimStateRel` at `(n = 2, time = 0)`
   with `GroundExportFrame.groundTop` for both non-void and `.void` `.simpleGround` entries.
3. `compiled_meetsContract_of_simpleGround`: `MeetsContract` for every `.simpleGround`
   export under `noGround`, across export routing, tail elimination, and both `Hosting` modes.
4. `compiled_meetsContract_of_noInternalGround`: unifies `.regular`, `.closedLazy`, AND
   `.simpleGround` exports (void or non-void, slotted or unslotted, warm or cold, with or
   without self-tail rewrites, both `Hosting` modes) with `noGround` as the sole remaining
   side-condition beyond `Contract.Correct`.
-/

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
open private return_compiled return_adapted from FirTalos.HostedReturn
open private progress_of_runCode_or_fault owned_nullary_cold_mid from FirTalos.HostedGeneralSimulation
open private step_strip_bottom from FirTalos.HostedGeneralResultType
open private noFail_bind noFail_need noFail_pure noFail_checkedValue from FirTalos.HostedBalancedRC
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private cache_atomic_get from FirTalos.HostedCacheStep
open private regular_row from FirTalos.HostedProtocolRegular
open private compiled_code_entry value_eq_erased_of_matchesType_void from FirTalos.HostedVoidEntry
open private routed_artN_facts routed_artN_protocolBehaves_iff routed_artN_cacheRows
  routed_artN_instanceImage routed_artN_externalImportMap routed_internalFunc?
  routed_internalFuncEntry_of_nonNullary routed_voidCallee_impossible_at_let
  lowered_function_in_m checkInstructions_transport_of_image
  nullary_nonempty_fap_sourceFault from FirTalos.HostedProtocolCold
open private erased_type_iff_of_entry from FirTalos.HostedGeneralInternalFallback
open private instructions_transport functionTerminal_transport from FirTalos.ExportRoutingRefinementTransport
open private bind_success from FirTalos.HostedEntry

variable {mod : Spec.Module} {entries : Array Name} {entry : Name}
  {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
  {reuse : FirTalos.Concrete.Hosting}

/-! ## 1. Pre-Persist Ownership for `.simpleGround` Returns -/

/-- Pre-persist ownership at the top-level `.ground` return frame for any
Tier-1 `Accepted` `.simpleGround` entry: when `Spec.atTime` reaches
`⟨.ret v, [.ground], rtMid⟩`, the pre-persist runtime `{ rtMid with trace := #[] }`
already satisfies closed-return ownership `Spec.Owned mod ⟨.ret v, [], ...⟩ [] Spec.noSlots input.base`. -/
theorem owned_groundReturn_of_accepted
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {v : Spec.Value .bits32} {rtMid : Spec.Runtime .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initial : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.ret v, [.ground], rtMid⟩) :
    Spec.Owned mod ⟨.ret v, [], { rtMid with trace := #[] }⟩ [] Spec.noSlots input.base := by
  have hMod : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have wf : mod.WF .bits32 := Spec.checkModule_sound hMod
  have hCert : ∃ p, Spec.RC.certify true .bits32 mod entry = .ok p := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    simp only [hMod, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at accepted
    cases hC : Spec.RC.certify true .bits32 mod entry with
    | error _ => simp [hC] at accepted
    | ok p => exact ⟨p, rfl⟩
  obtain ⟨_, hCert⟩ := hCert
  unfold Spec.RC.certify at hCert
  cases hInit : Spec.RC.require (mod.initOrder = []) "initialization" with
  | error _ => simp [hInit, bind, Except.bind] at hCert
  | ok pInit =>
      simp only [hInit, bind, Except.bind] at hCert
      have hInitOrd : mod.initOrder = [] := pInit.down
      cases hGetD : Spec.RC.get (mod.program.findDecl? entry) "unknown entry" with
      | error _ => simp [hGetD] at hCert
      | ok pD =>
          simp only [hGetD] at hCert
          obtain ⟨decl, found⟩ := pD
          cases hGetT : Spec.RC.get (ImpureType.ofExpr? decl.type) "entry type" with
          | error _ => simp [hGetT] at hCert
          | ok pT =>
              simp only [hGetT] at hCert
              obtain ⟨ty, repr⟩ := pT
              have hStartEq : Spec.start mod entry input.args input.rt =
                  ⟨.initialize [] entry input.args, [], input.rt⟩ := by
                simp [Spec.start, hInitOrd]
              have hReached0 := reached
              rw [hStartEq] at hReached0
              cases n with
              | zero => cases hReached0
              | succ k =>
                  have hShiftInit : ∀ j, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.initialize [] entry input.args, [], input.rt⟩ (j + 1) =
                      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                      ⟨.call entry input.args, [], input.rt⟩ j := by
                    intro j; induction j with
                    | zero => rfl
                    | succ j ih => rw [Spec.atTime, ih, Spec.atTime]
                  rw [hShiftInit k] at hReached0
                  cases k with
                  | zero => cases hReached0
                  | succ k' =>
                      have hArgsLen : input.args.size = decl.params.size := by
                        obtain ⟨d', hFD', hInp⟩ := entryArgs.params
                        rw [found] at hFD'; cases hFD'
                        simpa using hInp.length.symm
                      have hEmpty : decl.params.isEmpty = true := by
                        have hMem : decl ∈ mod.program.decls := by
                          simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
                        have hNm : decl.name = entry := by
                          simpa [Program.findDecl?] using Array.find?_some found
                        have hValid := wf.metadata decl hMem
                        simp [Spec.Module.validDecl, hNm, ground] at hValid
                        cases hE : decl.params.isEmpty with
                        | true => rfl
                        | false => simp [hE] at hValid
                      have hArgsEmpty : input.args = #[] := by
                        have h0 : decl.params.size = 0 := by simpa [Array.isEmpty] using hEmpty
                        exact Array.eq_empty_of_size_eq_zero (by omega)
                      have hParamsEmpty : decl.params = #[] :=
                        Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using hEmpty)
                      have hOwn0 : Spec.Owned mod ⟨.call entry input.args, [], input.rt⟩
                          [] Spec.noSlots input.base := by
                        rw [hStartEq] at initial; exact ⟨rfl, initial.heap⟩
                      simp only [hEmpty, ↓reduceDIte] at hCert
                      rcases input with ⟨inArgs, inBase, inRt⟩
                      dsimp only at hArgsEmpty hReached0 hOwn0
                      subst hArgsEmpty
                      cases hKindReq : Spec.RC.require ((mod.metaOf entry).initClass = .simpleGround ∨
                          (mod.metaOf entry).initClass = .closedLazy ∧ (mod.metaOf entry).eager = false)
                          "initializer" with
                      | error _ => simp [hKindReq] at hCert
                      | ok pKind =>
                          simp only [hKindReq] at hCert
                          split at hCert
                          · cases hCert
                          next body hVal =>
                              let first := (Spec.RC.callees body).eraseDups
                              let names := Spec.RC.reach mod (mod.program.decls.size + 1) first first
                              cases hAll : Spec.RC.checkAll true .bits32 mod names names with
                              | error _ => simp [first, names, hAll] at hCert
                              | ok pGood =>
                                  simp only [first, names, hAll] at hCert
                                  cases hBodyProof : Spec.RC.runCodeCheck true .bits32 mod names ty [] body with
                                  | error _ => simp [first, names, hBodyProof] at hCert
                                  | ok pBody =>
                                      have hGood : ∀ f ∈ names, Spec.RC.Good true .bits32 mod names f := pGood.down
                                      have hChecked : Spec.RC.Checked true .bits32 mod names ty [] [] body := pBody.down
                                      have plan : Spec.GroundFrame mod inRt entry .ground :=
                                        .ground ground
                                      have hEnterAdv := plan.enter (p := Spec.stickyRcPolicy .bits32) (o := oracle)
                                        (fr := []) found hParamsEmpty repr hVal
                                      have hS1 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                                          ⟨.call entry #[], [], inRt⟩ =
                                          .inr ⟨.code { result := some ty } body, [.ground], inRt⟩ := by
                                        simp [Spec.step, hEnterAdv]
                                      have hShiftEq : ∀ j,
                                          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                            ⟨.call entry #[], [], inRt⟩ (j + 1) =
                                          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                            ⟨.code { result := some ty } body, [.ground], inRt⟩ j := by
                                        intro j; induction j with
                                        | zero => simp [Spec.atTime, hS1]
                                        | succ j ih =>
                                            rw [Spec.atTime, ih, ← Spec.atTime]
                                      have hAt1K : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                          ⟨.code { result := some ty } body, [.ground], inRt⟩ k' =
                                          .inr ⟨.ret v, [.ground], rtMid⟩ := by
                                        rw [← hShiftEq k']; exact hReached0
                                      have hDecomp : ∀ j sJ,
                                          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                            ⟨.code { result := some ty } body, [.ground], inRt⟩ j = .inr sJ →
                                          (∃ sBase, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                              ⟨.code { result := some ty } body, [], inRt⟩ j = .inr sBase ∧
                                            sJ = ⟨sBase.control, sBase.frames ++ [.ground], sBase.rt⟩) ∨
                                          (∃ m vMid modeMid rt', j = m + 1 ∧
                                            sJ = ⟨.ret vMid modeMid, [], rt'⟩) := by
                                        intro j; induction j with
                                        | zero =>
                                            intro sJ h0; cases h0
                                            exact .inl ⟨⟨.code { result := some ty } body, [], inRt⟩, rfl, rfl⟩
                                        | succ j ih =>
                                            intro sJ hAtJ1
                                            rw [Spec.atTime] at hAtJ1
                                            cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                                                ⟨.code { result := some ty } body, [.ground], inRt⟩ j with
                                            | inl _ => rw [hPrev] at hAtJ1; cases hAtJ1
                                            | inr sPrev =>
                                                rw [hPrev] at hAtJ1
                                                rcases ih sPrev hPrev with ⟨sBase, hBaseAt, rfl⟩ | ⟨_, vMid', _, rt', _, rfl⟩
                                                · by_cases hIsTopRet : sBase.frames = [] ∧ ∃ vM mM, sBase.control = .ret vM mM
                                                  · obtain ⟨hFrNil, vM, mM, hCtrlRet⟩ := hIsTopRet
                                                    rcases sBase with ⟨cB, fB, rtB⟩
                                                    dsimp only at hFrNil hCtrlRet; subst hFrNil; subst hCtrlRet
                                                    dsimp only [List.nil_append] at hAtJ1
                                                    have hAdvP : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                                                        ⟨.ret vM mM, [.ground], rtB⟩ = .ok (.inr sJ) := by
                                                      unfold Spec.step at hAtJ1; split at hAtJ1 <;> cases hAtJ1; assumption
                                                    simp only [Spec.advance] at hAdvP
                                                    obtain ⟨h', _, hDone⟩ := bind_success hAdvP; cases hDone
                                                    exact .inr ⟨j, vM, mM, { rtB with heap := h' }, rfl, rfl⟩
                                                  · have hNotRet : sBase.frames ≠ [] ∨ ∀ vM mM, sBase.control ≠ .ret vM mM := by
                                                      by_cases hN : sBase.frames = []
                                                      · right; intro vM mM hC; exact hIsTopRet ⟨hN, vM, mM, hC⟩
                                                      · exact .inl hN
                                                    rcases sBase with ⟨cB, fB, rtB⟩
                                                    dsimp only at hNotRet hAtJ1
                                                    obtain ⟨c', fr', rt', rfl, hBaseStep⟩ :=
                                                      step_strip_bottom trivial hNotRet hAtJ1
                                                    exact .inl ⟨⟨c', fr', rt'⟩,
                                                      by rw [Spec.atTime, hBaseAt]; exact hBaseStep, rfl⟩
                                                · unfold Spec.step Spec.advance at hAtJ1
                                                  cases hObs : Spec.observe rt'.heap vMid' with
                                                  | error e => cases e <;> simp [hObs, bind, Except.bind] at hAtJ1
                                                  | ok _ => simp [hObs, bind, Except.bind, pure, Except.pure] at hAtJ1
                                      rcases hDecomp k' ⟨.ret v, [.ground], rtMid⟩ hAt1K with
                                        ⟨sBase, hBaseM, hEqS⟩ | ⟨_, _, _, _, _, hEqNil⟩
                                      · rcases sBase with ⟨cB, fB, rtB⟩
                                        injection hEqS with hC hF hRt
                                        subst hC; subst hRt
                                        have hFNil : fB = [] := by
                                          cases fB with
                                          | nil => rfl
                                          | cons a as => simp at hF
                                        subst hFNil
                                        have hOwnMid := owned_nullary_cold_mid wf admissible found hParamsEmpty repr
                                          hVal hGood hChecked hOwn0 plan hBaseM
                                        exact ⟨rfl, { hOwnMid.heap with }⟩
                                      · injection hEqNil with _ hFrNil
                                        cases hFrNil

/-! ## 2. `GroundExportFrame` Stack Relation & Initial `SimStateRel` -/

set_option inductive.autoPromoteIndices false in
/-- Unified custom frame relation for an unslotted `.simpleGround` public entry:
- `groundTop`: the bottom `Spec.Frame.ground` frame with empty Wasm rest stack `[]`
  (no cache wrapper exists because `entry ∉ instanceSlots` under `noGround`).
- `erasedBind`: internal call returning `.erased`.
- `cacheBind`: internal unrouted cold lazy call.
- `cacheNested`: internal routed cold lazy call. -/
inductive GroundExportFrame
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop
  | groundTop
      {am : AddrMap} {kind : AbiKind} :
      GroundExportFrame mod art caches closureCands [.ground] [] am kind
  | erasedBind
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : AbiKind.erased.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GroundExportFrame mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GroundExportFrame mod art caches closureCands
        (.bind callerSc y .erased tail :: sRest)
        (.call 1 [] callerLs (.localSet yIdx :: (restProg ++ callerOuter)) ::
          (callerCurLabels ++ wRest))
        am .erased
  | cacheBind
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {name : Name} {slot setId : Nat} {kind : AbiKind}
      {decl : Spec.Decl} {evalTy : ImpureType}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {letTy callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (slotRef : CacheSlotRef art name slot kind setId)
      (declMem : decl ∈ mod.program.decls)
      (declName : decl.name = name)
      (declLazy : (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : kind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerEmpty : callerLs.values = [])
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GroundExportFrame mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GroundExportFrame mod art caches closureCands
        (.cache name :: .bind callerSc y letTy tail :: sRest)
        (.call 1 [] callerLs (cachePublishProg setId slot) ::
         .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
         (callerCurLabels ++ wRest))
        am kind
  | cacheNested
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {name : Name} {slot setId : Nat} {kind : AbiKind}
      {decl : Spec.Decl} {evalTy : ImpureType}
      {guardLs : Wasm.Locals}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {letTy callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (slotRef : CacheSlotRef art name slot kind setId)
      (declMem : decl ∈ mod.program.decls)
      (declName : decl.name = name)
      (declLazy : (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (guardEmpty : guardLs.values = [])
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : kind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerEmpty : callerLs.values = [])
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GroundExportFrame mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GroundExportFrame mod art caches closureCands
        (.cache name :: .bind callerSc y letTy tail :: sRest)
        (.call 1 [] guardLs (cachePublishProg setId slot) ::
         .label 0 [] (cacheReadRetProg slot) ::
         .call 1 [] callerLs (cachePublishProg setId slot) ::
         .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
         (callerCurLabels ++ wRest))
        am kind

/-- `AddrMap` monotonicity for `GroundExportFrame`. -/
theorem GroundExportFrame.mono
    {mod : Spec.Module} {art : HostedArtifact}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame}
    {am am' : AddrMap} {rk : AbiKind}
    (h : GroundExportFrame mod art caches closureCands sf wf am rk)
    (hExt : am.Extends am') :
    GroundExportFrame mod art caches closureCands sf wf am' rk := by
  cases h with
  | groundTop => exact .groundTop
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
        (amExt.trans hExt) tailStack
  | cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack
  | cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack

/-- `PushesErasedBind` instantiation for `GroundExportFrame`. -/
private theorem groundExportFrame_pushesErasedBind
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    PushesErasedBind mod art caches closureCands
      (GroundExportFrame mod art caches closureCands) := by
  intro sf wf am rk hData
  cases hData with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack

/-- Initial `SimStateRel` at `(n = 2, time = 0)` for ANY `.simpleGround` export
(both non-`.void` and `.void` return types!), with `sFrames = [.ground]`,
`restWasm = []`, and `stackRel = .custom .groundTop`. -/
theorem mkInitialSimState_of_simpleGround {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name}
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    {art : HostedArtifact} {fnSym : Fir.Wasm.Function}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {f : Wasm.Function}
    (accepted : Accepted mod entry)
    (found : mod.program.findDecl? entry = some decl)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (nullary : decl.params = #[])
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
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
      caches closureCands (GroundExportFrame mod art caches closureCands) budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) := by
  obtain ⟨hCheckedMod, hNoInit⟩ := accepted_start accepted
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨d', lookup, inputs⟩ := hEntryArgs.params
  rw [found] at lookup; cases lookup
  have hArgsEmpty : input.args = #[] := by
    have hLen := inputs.length
    have hZ : input.args.size = 0 := by simpa [nullary] using hLen.symm
    exact Array.eq_empty_of_size_eq_zero hZ
  have hEntered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code (entryScope decl input ty) body, [.ground], input.rt⟩ := by
    have hStart : Spec.start mod entry input.args input.rt =
        ⟨.initialize [] entry input.args, [], input.rt⟩ := by
      simp [Spec.start, hNoInit]
    have hS1 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.initialize [] entry input.args, [], input.rt⟩ =
        .inr ⟨.call entry input.args, [], input.rt⟩ := rfl
    have plan : Spec.GroundFrame mod input.rt entry .ground :=
      .ground ground
    have hEnterAdv := plan.enter (p := Spec.stickyRcPolicy .bits32) (o := oracle)
      (fr := []) found nullary repr isCode
    have hS2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.call entry input.args, [], input.rt⟩ =
        .inr ⟨.code (entryScope decl input ty) body, [.ground], input.rt⟩ := by
      have hScEq : entryScope decl input ty = { env := [], result := some ty } := by
        simp [entryScope, nullary, hArgsEmpty, Spec.RC.pairs]
      rw [hArgsEmpty, hScEq]
      simp [Spec.step, hEnterAdv]
    rw [hStart]
    simp [Spec.atTime, hS1, hS2]
  have hUnique := checkedModule_declarationParams_nodup hCheckedMod found
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have hNodup := validateFunction_localsNodup hValidatedMod hFnMem
  have hRetInfo : ∃ retKind : AbiKind,
      (ty ≠ .void → fnSym.results = #[retKind]) ∧
      ∀ ky v, retKind.leanCompatible ky = true →
        v.matchesType ty = true → ValueMatchesKind ky v := by
    by_cases hVoid : ty = .void
    · subst ty
      refine ⟨.erased, fun h => absurd rfl h, fun ky v hCompat hMatch => ?_⟩
      rw [value_eq_erased_of_matchesType_void hMatch]
      exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp (.inr rfl)
    · obtain ⟨kRet, hRes, hRS⟩ :=
        lowerDeclWithClosureCandidates_resultKind_sound_not_void isCode repr hVoid hLower
      exact ⟨kRet, fun _ => hRes, hRS⟩
  obtain ⟨retKind, hResults, hRetSound⟩ := hRetInfo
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
  have hCharge0 : budgetGuard → ∀ {extra}, WithinReserve extra init.state.mem input.rt →
      WithinReserve extra store0.host.runtime.heap input.rt := by
    intro _ extra; rw [hHeapEq]; exact id
  exact ⟨
    { n := 2, time := 0
      decl := decl, declBody := body, fn := fnSym
      labels := [], joinsCtx := [], checkLabels := [], curFlow := initFlow
      sc := entryScope decl input ty, body := body, sFrames := [.ground], rt := input.rt
      am := am0, store := store0, ls := entryLocals f init
      code := fnSym.body, prog := codeProg
      outer := functionTerminal art.symbolic fnSym
      curLabels := [], restWasm := []
      resTy := ty, retKind := retKind
      declMem := hDeclMem, declCode := isCode, lowered := hLower
      results := hResults
      bodySub := .refl body, checkCode := ⟨g0, hChk0⟩
      declTy := repr, resEq := rfl, retSound := hRetSound
      compiled := compiled, emitted := hEmitted, validated := hValFlow, nodup := hNodup
      image := locImage, emptyStack := rfl, kindSound := hKS, hygiene := hEntryHyg
      labelStack := .nil, stackRel := .custom .groundTop
      sourceAt := hEntered
      traceRel := hTrace0, worldEq := hWorld0, hiddenWorld := hHiddenWorld0, cachesRel := image
      cacheLayout := layout
      genuineLift := fun hGen hP => genuineCaches_of_persistentPreserved hOwned.heap hGen rfl hP
      amExt := .refl am0, heapRel := hHeap0, descriptors := hDescEq
      ready := hReady0, chargeKeep := hCharge0, targetAt := hTarget0 }⟩

/-! ## 3. Routed Open Step Obligations & `.ground` Top-Return Handler -/

/-- Polymorphic erased-call entry helper for `GroundExportFrame`. -/
private theorem ground_erasedCall_fallback
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code} {tDecl calleeTy : ImpureType}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program) none
      (GroundExportFrame mod art (cachedDeclarationNames mod.program) none)
      budgetGuard input init am0 initial reuse)
    (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody)
    (hEntry : GeneralInternalFuncEntry mod art (cachedDeclarationNames mod.program) none calleeDecl calleeBody)
    (hBody : st.body = .let d tail) (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hReg : (mod.metaOf callee).initClass = .regular)
    (hTyDecl : ImpureType.ofExpr? d.type = some tDecl)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (_hLetVoid : tDecl ≠ .void) (hCalleeVoid : calleeTy ≠ .void)
    (hEv : tDecl = .erased ∨ calleeTy = .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have hValidA : validateModule art.symbolic = .ok () := adapt_source_valid art.adaptedFromSource
  have hAlign : ∀ ky,
      findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
      (tDecl = .erased ↔ ky = .erased) := fun ky hKy =>
    callerLetErasedAlign_of_lowerDecl hChecked st.declMem st.declCode st.lowered
      (hBody ▸ st.bodySub) hVal hTyDecl hKy
  have hIff := erased_type_iff_of_entry hValidA st hCode hEntry hBody hVal hEmptyArgs
    hFind hTyDecl hCalleeTy hCalleeVoid hAlign
  have hBothEr : tDecl = .erased ∧ calleeTy = .erased := by
    rcases hEv with hE | hE
    · exact ⟨hE, hIff.mp hE⟩
    · exact ⟨hIff.mpr hE, hE⟩
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hProducer : Spec.RC.KeptProducer mod st.sc d :=
    checked_representation accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  exact erasedCall_enter_obligation hChecked hValidA
    (groundExportFrame_pushesErasedBind mod art (cachedDeclarationNames mod.program) none)
    st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg
    (hBothEr.1 ▸ hTyDecl) (hBothEr.2 ▸ hCalleeTy)
    (fun i p a hP hA hEr => named_erased_argument hProducer.1 hFind hP hA hEr)

/-- Discharges `OpenStepCore.internalCallFallback` for `GroundExportFrame`. -/
private theorem ground_internalCallFallback_obligation
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {pre mid : AdaptedModule}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN tables hosts services oracle tgt
        (cachedDeclarationNames mod.program) none
        (GroundExportFrame mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (calleeBody : Spec.Code)
      (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl →
      (routed_internalFunc? (accepted_start accepted).1 hLower hValid hRouted layout hAdaptN
          calleeDecl calleeBody hMem hCode = none ∨
        (mod.metaOf callee).initClass ≠ .regular ∨
        (∃ t, ImpureType.ofExpr? d.type = some t ∧ (t = .erased ∨ t = .void)) ∨
        (∃ t, ImpureType.ofExpr? calleeDecl.type = some t ∧ (t = .erased ∨ t = .void))) →
      Nonempty (GeneralStepOutcome st) := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  intro st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hEmptyArgs hFind hFall
  by_cases hReg : (mod.metaOf callee).initClass = .regular
  · by_cases hNullary : calleeDecl.params = #[]
    · exact nullary_nonempty_fap_sourceFault st hBody hVal hEmptyArgs hFind hNullary
    · obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
      obtain ⟨tDecl, _, hTyDecl, _, _⟩ := check_let_tail_dc' hChk0
      obtain ⟨calleeTy, _, hCalleeTy, _, _⟩ :=
        (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hMem
      by_cases hLetVoid : tDecl = .void
      · exact False.elim (voidLet_fap_impossible st hBody hVal (hLetVoid ▸ hTyDecl))
      · by_cases hCalleeVoid : calleeTy = .void
        · exact False.elim (routed_voidCallee_impossible_at_let hChecked hLower hValid hRouted
            hAdaptN st hBody hVal hEmptyArgs hFind hCode (hCalleeVoid ▸ hCalleeTy))
        · obtain ⟨hEntry⟩ := routed_internalFuncEntry_of_nonNullary hChecked hLower hValid
            hRouted layout hAdaptN hMem hCode hNullary hCalleeTy hCalleeVoid
          have hEv : tDecl = .erased ∨ calleeTy = .erased := by
            rcases hFall with hNone | hNR | ⟨t, ht, hE⟩ | ⟨t, ht, hE⟩
            · exfalso
              have hNotNone : routed_internalFunc? hChecked hLower hValid hRouted layout hAdaptN
                  calleeDecl calleeBody hMem hCode ≠ none := by
                unfold routed_internalFunc?
                simp [hNullary, hCalleeTy, hCalleeVoid]
              exact hNotNone hNone
            · exact False.elim (hNR hReg)
            · have hEq : t = tDecl := Option.some.inj (ht.symm.trans hTyDecl)
              subst t
              exact hE.elim .inl (fun hV => False.elim (hLetVoid hV))
            · have hEq : t = calleeTy := Option.some.inj (ht.symm.trans hCalleeTy)
              subst t
              exact hE.elim .inr (fun hV => False.elim (hCalleeVoid hV))
          exact ground_erasedCall_fallback (art := artN) accepted admissible entryArgs owned
            st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg hTyDecl hCalleeTy
            hLetVoid hCalleeVoid hEv
  · exact nonRegular_fap_sourceFault st hBody hVal hEmptyArgs hFind hReg

/-- Discharges `OpenStepCore.cachedCall` on the routed pre-tail artifact `artN`
for `GroundExportFrame`. -/
private theorem ground_coldCall_obligation
    {mod : Spec.Module} {entry : Name} {entries : Array Name}
    {m n : Fir.Wasm.Module} {pre mid : AdaptedModule}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (hRouted : route m entries = .ok n)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN tables hosts services oracle tgt
        (cachedDeclarationNames mod.program) none
        (GroundExportFrame mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none →
      Nonempty (GeneralStepOutcome st) := by
  classical
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  have hValidN : validateModule n = .ok () := adapt_source_valid hAdaptN
  have img := (route_image hValid hRouted).1
  have hDisp := route_dispatch hRouted (Tables.of_layout hValid layout) (Tables.of_adapt hAdaptN)
  have hShallow := shallowPlan_plan m entries
  intro st d callee tail hBody hVal hMiss
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp := st.compiled; rw [hBody] at hComp
  have hHyg := st.hygiene; rw [hBody] at hHyg
  simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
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
  obtain ⟨constantBody, kept⟩ := hProducer.2 trivial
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
  have hCalleeName : calleeDecl.name = callee := by simpa using Array.find?_some found
  have hNullary : calleeDecl.params = #[] :=
    Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty] using nullary)
  obtain ⟨calleeTy, gCallee, hCalleeTy, _, hCalleeCheck⟩ :=
    (Spec.checkModule_sound hChecked).typed.declarations calleeDecl hCalleeMem
  rw [calleeCode] at hCalleeCheck
  obtain ⟨cIdx, fnSym, hSymAtM, hFindIdxM, hFnName, hLowerDecl⟩ :=
    lowered_function_in_m hChecked hLower hValid hCalleeMem calleeCode
  have hCIdxLtM : cIdx < m.functions.size := (Array.getElem?_eq_some_iff.mp hSymAtM).1
  have hBangM : m.functions[cIdx]! = fnSym := by
    rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hSymAtM]; rfl
  obtain ⟨fOrig, hFuncAtM, hAdaptedM⟩ := (Tables.of_layout hValid layout).atIndex hCIdxLtM
  rw [hBangM] at hAdaptedM
  have hAdaptedN : FirTalos.function n fnSym = .ok fOrig := by
    have hTr := function_transport fnSym.name
      (by rw [img.data]) (img.globalKinds hValid)
      (fun t i hi => img.stable.call t i hi) hAdaptedM
    simpa using hTr
  obtain ⟨hResults, hRetSound⟩ :=
    lowerCode_effective_result_kind_sound calleeCode hCalleeTy result hLowerDecl
  have hUniqueP := checkedModule_declarationParams_nodup hChecked found
  obtain ⟨hParamOrder, hEvalCompiledRaw⟩ := regular_lower hUniqueP calleeCode hLowerDecl
  have hEvalCompiled : compileCode
      { program := mod.program, localKinds := fnSym.params.toList ++ fnSym.locals.toList,
        joins := [], cachedDeclarations := cachedDeclarationNames mod.program,
        closureCandidates? := none } calleeBody = .ok fnSym.body := by
    simpa [entryContext] using hEvalCompiledRaw
  obtain ⟨calleeProg, hEmitM, hEmitN, hWasmParams, hWasmRes, hBodyEqN⟩ :
      ∃ calleeProg,
        instructions m fnSym [] fnSym.body = .ok calleeProg ∧
        instructions n fnSym [] fnSym.body = .ok calleeProg ∧
        fOrig.params = [] ∧
        fOrig.results = [abiKind kind] ∧
        fOrig.body = calleeProg ++ functionTerminal n fnSym := by
    have hAdM := hAdaptedM
    unfold FirTalos.function at hAdM
    cases hPM : instructions m fnSym [] fnSym.body with
    | error _ => simp [hPM, Bind.bind, Except.bind] at hAdM
    | ok prog =>
        have hPN : instructions n fnSym [] fnSym.body = .ok prog := by
          simpa using instructions_transport fnSym.name
            (fun t i hi => img.stable.call t i hi) [] fnSym.body hPM
        have hTermEq : functionTerminal m fnSym = functionTerminal n fnSym := by
          simpa using functionTerminal_transport fnSym.name
            (by rw [img.data]) (img.globalKinds hValid)
            (fun t i hi => img.stable.call t i hi) hPM
        simp only [hPM, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hAdM
        have hParamsNil : fnSym.params.toList = [] := by
          have hMapNil : fnSym.params.toList.map Prod.fst = [] := by
            simpa [hNullary] using hParamOrder
          cases hP : fnSym.params.toList with
          | nil => rfl
          | cons _ _ => simp [hP] at hMapNil
        refine ⟨prog, rfl, hPN, ?_, ?_, ?_⟩
        · rw [← hAdM]; simp [hParamsNil]
        · rw [← hAdM]; simp [hResults]
        · rw [← hAdM, hTermEq]
  have hNodupC : ((fnSym.params.toList ++ fnSym.locals.toList).map fun r => r.fst.name).Nodup :=
    validateFunction_localsNodup hValid (Array.mem_of_getElem? hSymAtM)
  obtain ⟨calleeFlow, hValM⟩ := validateFunction_checked hValid (Array.mem_of_getElem? hSymAtM)
  have hValN : checkInstructions (fnCheckContextWithLabels n fnSym []) (some []) fnSym.body =
      .ok calleeFlow :=
    checkInstructions_transport_of_image img hValid fnSym [] hEmitM hValM
  have hArgsRelEmpty : TraceRel (SpecValueRel st.am)
      (#[] : Array ConcreteValue) (#[] : Array (Spec.Value .bits32)) :=
    ⟨rfl, fun i hi _ => by simp at hi⟩
  have hLocalsImg : Nonempty (LocalImage st.am ({ env := [], result := some calleeTy } : Spec.Scope .bits32)
      (fun _ => True) fnSym (fOrig.toLocals [])) := by
    have hImg := callee_entry_locals (am := st.am) (ty := calleeTy) (cs := []) (bs := [])
      hParamOrder hUniqueP (by simp [hNullary]) hArgsRelEmpty hAdaptedN
    simpa [hNullary, Fir.LeanIR.Spec.RC.pairs] using hImg
  obtain ⟨localsImage⟩ := hLocalsImg
  have hLocalsKS : KindSound (fnSym.params.toList ++ fnSym.locals.toList)
      ({ env := [], result := some calleeTy } : Spec.Scope .bits32) := by
    intro x v k hGet _; simp [Spec.Scope.get, Spec.need] at hGet
  have hCalleeHyg : ImpureHygiene.BinderNamesUnique
      (([] : List FVarId) ++ ([] : List FVarId) ++ ImpureHygiene.codeBinders calleeBody) := by
    have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
      (Spec.checkModule_sound hChecked).typed.hygiene calleeDecl hCalleeMem
    have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
    simpa [ImpureHygiene.declBinders, ImpureHygiene.paramIds, hNullary, calleeCode] using hBNU
  let slotRef : CacheSlotRef artN callee slot kind setId := ⟨selected, setCall⟩
  have emptySlot := st.cachesRel.slot_miss selected hMiss
  have hAtColdGuard : atTime (returnMachine (readInstance artN init) (services.trap tgt)
      artN.adapted.wasmModule hosts.env) initial st.time =
      .inr ⟨st.store, .running st.ls
        ((cacheGuardProgram slot evalId setId ++ [.localSet dest] ++ last) ++ st.outer),
        st.curLabels ++ st.restWasm⟩ := by
    have hAt := st.targetAt
    rw [shape] at hAt
    simpa [List.append_assoc] using hAt
  have hFindIdxN : n.functions.findIdx? (·.name == callee) = some cIdx := by
    rw [← hCalleeName]; exact img.stable.index hFindIdxM
  have hEvalIdEq : evalId = n.imports.size + cIdx := by
    unfold callIndex? at evalCall
    cases hImp : findImportTarget? n (.declaration callee) with
    | some impIdx =>
        exfalso
        have hDeclNd := declarationNames_nodup hValidN
        rw [Array.toList_append, Array.toList_filterMap, Array.toList_map, List.nodup_append] at hDeclNd
        have hIdxLtN : cIdx < n.functions.size := Nat.lt_of_lt_of_le hCIdxLtM img.stable.size
        have hNameN : n.functions[cIdx]!.name = callee := by
          rw [img.stable.names cIdx hCIdxLtM, hBangM, hFnName, hCalleeName]
        have hInFn : callee ∈ n.functions.toList.map (·.name) := by
          refine List.mem_map.mpr ⟨n.functions[cIdx]!, ?_, hNameN⟩
          exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? (Array.getElem?_eq_some_getElem! _ _ hIdxLtN))
        obtain ⟨hImpLt, hImpEq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hImp
        have hInImp : callee ∈ n.imports.toList.filterMap (·.declaration?) :=
          List.mem_filterMap.mpr ⟨n.imports[impIdx], Array.mem_toList_iff.mpr (Array.getElem_mem hImpLt),
            by simpa [findImportTarget?] using hImpEq⟩
        exact hDeclNd.2.2 callee hInImp callee hInFn rfl
    | none =>
        simpa [hImp, findFunctionTarget?, hFindIdxN] using evalCall.symm
  have hImpCountN : mid.wasmModule.imports.length = n.imports.size :=
    adapt_preserves_import_count hAdaptN
  have hNoWasmImp : mid.wasmModule.imports[evalId]? = none :=
    List.getElem?_eq_none (by omega)
  have hSubIdx : evalId - mid.wasmModule.imports.length = cIdx := by omega
  have hAfterGuard2 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
      artN.adapted.wasmModule hosts.env) initial (st.time + 2) =
      .inr ⟨st.store, .running st.ls (.call evalId :: cachePublishProg setId slot),
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
        (st.curLabels ++ st.restWasm)⟩ := by
    have hGuardShape : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial st.time =
        .inr ⟨st.store, .running st.ls
          (.globalGet (2 * slot) ::
            .iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)),
          st.curLabels ++ st.restWasm⟩ := by
      simpa [cacheGuardProgram, cachePublishProg, List.append_assoc] using hAtColdGuard
    have hStep1 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 1) =
        .inr ⟨st.store, .running { st.ls with values := [.i32 0] }
          (.iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)),
          st.curLabels ++ st.restWasm⟩ := by
      rw [atTime_succ, hGuardShape]
      simpa [st.emptyStack] using
        (cache_atomic_get (isAtomic := hostedAtomic)
          (fun s : Wasm.Store Host => s.host.runtime.trace)
          (readReturn (readInstance artN init))
          (classifyHeapTrap (viewEvents id) (services.trap tgt))
          artN.adapted.wasmModule hosts.env (locals := st.ls)
          (rest := .iff 0 0 [] (.call evalId :: cachePublishProg setId slot) ::
            .globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer))
          (frames := st.curLabels ++ st.restWasm) (n := st.time) rfl emptySlot.flag)
    rw [show st.time + 2 = (st.time + 1) + 1 by omega, atTime_succ, hStep1]
    cases hLs : st.ls with
    | mk ps ls vals =>
        have hValsNil : vals = [] := by simpa [hLs] using st.emptyStack
        subst vals
        rfl
  let call : NullaryCallFacts mod callee d calleeDecl tDecl calleeTy :=
    ⟨hVal, hTyDecl, found, hNullary, hCalleeTy⟩
  have hSourceLater := call.cold_code hSrcAt lazyAndNotEager.1 lazyAndNotEager.2 hMiss calleeCode
  rcases hShallow.2 cIdx hCIdxLtM with hOrigC | ⟨s_c, alias_c, hCachedC, hEvalOrigC, _, _, hSCName, hSCSlot, hSCKind, hSCMark⟩
  · have hFuncAtC : mid.wasmModule.funcs[cIdx]? = some fOrig := by
      rw [hDisp.lookup, Plan.lookup, hOrigC]
      exact hFuncAtM
    have hTarget3 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 3) =
        .inr ⟨st.store, .running (fOrig.toLocals []) (calleeProg ++ functionTerminal n fnSym),
          [] ++ (.call 1 [] st.ls (cachePublishProg setId slot) ::
            .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
            (st.curLabels ++ st.restWasm))⟩ := by
      rw [show st.time + 3 = (st.time + 2) + 1 by omega, atTime_succ, hAfterGuard2]
      have hResLen : fOrig.results.length = 1 := by simp [hWasmRes]
      simp [artN, returnMachine, targetStepWithTerminal, hNoWasmImp, hSubIdx, hFuncAtC,
        Wasm.Function.numParams, hWasmParams, hResLen, hBodyEqN, st.emptyStack]
    have hCustom : GroundExportFrame mod artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheBind slotRef hCalleeMem hCalleeName lazyAndNotEager.1 hCalleeTy
        st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
        ⟨g', hChkRest⟩ st.declTy st.resEq (kept tDecl hTyDecl) restCompiled restEmitted tailValid
        localLookup findKind compatible st.nodup st.retSound st.emptyStack st.image st.kindSound
        hHyg (st.labelStack.weakenFlow branches) (.refl st.am) st.stackRel
    exact ⟨.next
      { st with
        n := st.n + 2, time := st.time + 3
        decl := calleeDecl, declBody := calleeBody, fn := fnSym
        labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
        sc := { env := [], result := some calleeTy }, body := calleeBody
        sFrames := .cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames
        ls := fOrig.toLocals [], code := fnSym.body, prog := calleeProg
        outer := functionTerminal n fnSym, curLabels := []
        restWasm := .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)
        resTy := calleeTy, retKind := kind
        declMem := hCalleeMem, declCode := calleeCode, lowered := hLowerDecl, results := fun _ => hResults
        bodySub := .refl calleeBody, checkCode := ⟨gCallee, hCalleeCheck⟩
        declTy := hCalleeTy, resEq := rfl, retSound := hRetSound
        compiled := hEvalCompiled, emitted := hEmitN, validated := hValN
        nodup := hNodupC, image := localsImage, emptyStack := by simp [Wasm.Function.toLocals]
        kindSound := hLocalsKS, hygiene := by simpa using hCalleeHyg
        labelStack := .nil, stackRel := .custom hCustom
        sourceAt := hSourceLater, targetAt := hTarget3 }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
  · have hSCNameEq : s_c.name = callee := by rw [hSCName, hBangM, hFnName, hCalleeName]
    have hInitsM : m.initializers = cachedDeclarationNames mod.program :=
      (Fir.Compiler.Coverage.lower_success_field_equations hLower).2.1
    have hSCSlotEq : s_c.slot = slot := by
      rw [hSCNameEq, hInitsM] at hSCSlot
      exact Option.some.inj (hSCSlot.symm.trans index)
    have hSCKindEq : s_c.kind = kind := by
      rw [hBangM, hResults] at hSCKind
      simp at hSCKind
      exact hSCKind.symm
    have hSCMarkEq : s_c.mark = setId := by
      rw [hSCNameEq, hSCKindEq] at hSCMark
      have hCallN := (img.stable.call (.runtime (.cacheSet callee kind)) s_c.mark hSCMark).1
      exact Option.some.inj (hCallN.symm.trans setCall)
    let guardFn := s_c.entry mid.wasmModule.imports.length
    have hFuncAtGuard : mid.wasmModule.funcs[cIdx]? = some guardFn := by
      rw [hDisp.lookup, Plan.lookup, hCachedC]
      simp [guardFn, hDisp.imports]
    have hFuncAtEval : mid.wasmModule.funcs[s_c.evaluator]? = some fOrig := by
      rw [hDisp.lookup, Plan.lookup, hEvalOrigC]
      exact hFuncAtM
    have hAtGuard3 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 3) =
        .inr ⟨st.store, .running (guardFn.toLocals []) guardFn.body,
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)⟩ := by
      rw [show st.time + 3 = (st.time + 2) + 1 by omega, atTime_succ, hAfterGuard2]
      simp [artN, returnMachine, targetStepWithTerminal, hNoWasmImp, hSubIdx, hFuncAtGuard,
        guardFn, Slot.entry, Wasm.Function.numParams, st.emptyStack]
    have hTarget6 : atTime (returnMachine (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env) initial (st.time + 6) =
        .inr ⟨st.store, .running (fOrig.toLocals []) (calleeProg ++ functionTerminal n fnSym),
          [] ++ (.call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
            .label 0 [] (cacheReadRetProg slot) ::
            .call 1 [] st.ls (cachePublishProg setId slot) ::
            .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
            (st.curLabels ++ st.restWasm))⟩ := by
      have hStep6 := s_c.entry_miss_to_evaluator (readInstance artN init) (services.trap tgt)
        artN.adapted.wasmModule hosts.env
        (start := initial) (store := st.store) (locals := guardFn.toLocals [])
        (rest := [])
        (frames := .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm))
        (time := st.time + 3) (f := fOrig)
        hFuncAtEval hWasmParams (by rw [hSCKindEq]; exact hWasmRes)
        (by rw [hSCSlotEq]; exact emptySlot.flag)
        (by simpa [guardFn, Slot.entry, Slot.read] using hAtGuard3)
      have hTimeEq : st.time + 6 = st.time + 3 + 3 := by omega
      rw [hTimeEq]
      simpa [hBodyEqN, hSCSlotEq, hSCMarkEq, Slot.publish, Slot.read,
        cachePublishProg, cacheReadRetProg, Wasm.Function.toLocals] using hStep6
    have hCustom : GroundExportFrame mod artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
          .label 0 [] (cacheReadRetProg slot) ::
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheNested slotRef hCalleeMem hCalleeName lazyAndNotEager.1 hCalleeTy
        (by simp [Wasm.Function.toLocals])
        st.declMem st.declCode st.lowered st.results (.letTail (hBody ▸ st.bodySub))
        ⟨g', hChkRest⟩ st.declTy st.resEq (kept tDecl hTyDecl) restCompiled restEmitted tailValid
        localLookup findKind compatible st.nodup st.retSound st.emptyStack st.image st.kindSound
        hHyg (st.labelStack.weakenFlow branches) (.refl st.am) st.stackRel
    exact ⟨.next
      { st with
        n := st.n + 2, time := st.time + 6
        decl := calleeDecl, declBody := calleeBody, fn := fnSym
        labels := [], joinsCtx := [], checkLabels := [], curFlow := calleeFlow
        sc := { env := [], result := some calleeTy }, body := calleeBody
        sFrames := .cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames
        ls := fOrig.toLocals [], code := fnSym.body, prog := calleeProg
        outer := functionTerminal n fnSym, curLabels := []
        restWasm := .call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
          .label 0 [] (cacheReadRetProg slot) ::
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)
        resTy := calleeTy, retKind := kind
        declMem := hCalleeMem, declCode := calleeCode, lowered := hLowerDecl, results := fun _ => hResults
        bodySub := .refl calleeBody, checkCode := ⟨gCallee, hCalleeCheck⟩
        declTy := hCalleeTy, resEq := rfl, retSound := hRetSound
        compiled := hEvalCompiled, emitted := hEmitN, validated := hValN
        nodup := hNodupC, image := localsImage, emptyStack := by simp [Wasm.Function.toLocals]
        kindSound := hLocalsKS, hygiene := by simpa using hCalleeHyg
        labelStack := .nil, stackRel := .custom hCustom
        sourceAt := hSourceLater, targetAt := hTarget6 }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩

/-- Return obligation for all non-top `GroundExportFrame` constructors
(`erasedBind`, `cacheBind`, `cacheNested`). -/
private theorem ground_customFrameReturn_nonTop
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entry : Name}
    {art : HostedArtifact} {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (GroundExportFrame mod art caches closureCands)
      budgetGuard input init am0 initial reuse)
    (x : FVarId)
    (hBody : st.body = .return x)
    (hNotTop : ¬ (st.sFrames = [.ground] ∧ st.restWasm = []))
    (hFrame : GroundExportFrame mod art caches closureCands st.sFrames st.restWasm st.am st.retKind)
    (hReturn : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) :
    Nonempty (GeneralStepOutcome st) := by
  generalize hS : st.sFrames = sf at hFrame hNotTop
  generalize hW : st.restWasm = wf at hFrame hNotTop
  generalize hA : st.am = am at hFrame
  generalize hR : st.retKind = rk at hFrame
  cases hFrame with
  | groundTop =>
      exact False.elim (hNotTop ⟨rfl, rfl⟩)
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      have hData : ErasedBindFrameData mod art caches closureCands
          (GroundExportFrame mod art caches closureCands)
          st.sFrames st.restWasm st.am st.retKind := by
        rw [hS, hW, hA, hR]
        exact .mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack
      have hResultsEr : st.fn.results = #[.erased] := by
        rw [st.results (st.return_not_void hBody), hR]
      have hResEr : st.resTy = .erased :=
        sourceErased_of_loweredErasedResult st.declCode st.declTy st.lowered hResultsEr
      have hValErased : ∀ v, st.sc.get x = .ok v → v = .erased := by
        intro v hGet
        obtain ⟨v', hGet', hMatches⟩ := hReturn
        have hEq : v = v' := Except.ok.inj (hGet.symm.trans hGet')
        subst v'
        rw [hResEr] at hMatches
        cases v with
        | erased => rfl
        | object ref =>
            cases ref with
            | heap _ =>
                simp only [Spec.Value.matchesType] at hMatches
                have h1 : (ImpureType.erased == ImpureType.object) = false := rfl
                have h2 : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [h1, h2] at hMatches
            | tagged _ _ =>
                simp only [Spec.Value.matchesType] at hMatches
                have h1 : (ImpureType.erased == ImpureType.tagged) = false := rfl
                have h2 : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [h1, h2] at hMatches
        | scalar value =>
            simp only [Spec.Value.matchesType] at hMatches
            have h1 : (ImpureType.erased == ImpureType.scalar value.type) = false := by
              cases value.type <;> rfl
            simp [h1] at hMatches
      exact erasedBind_return_obligation
        (CustomFrame := GroundExportFrame mod art caches closureCands)
        (fun h hExt => GroundExportFrame.mono h hExt) (st := st) hBody hResEr hData hValErased
  | cacheBind slotRef _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      exact generalFrameV2_cacheBind_return (fun h hExt => GroundExportFrame.mono h hExt)
        resolved accepted entryArgs owned admissible hBody hS hW
        (hR ▸ slotRef) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
        (hR ▸ a15) a16 a17 a19 a20 a21 a22 (hA ▸ amExt) tailStack hReturn
  | cacheNested slotRef _ _ _ _ gEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      exact generalFrameV2_cacheNested_return (fun h hExt => GroundExportFrame.mono h hExt)
        resolved accepted entryArgs owned admissible hBody hS hW
        (hR ▸ slotRef) gEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
        (hR ▸ a15) a16 a17 a19 a20 a21 a22 (hA ▸ amExt) tailStack hReturn

/-- Top-level return handler for a `.simpleGround` export:
when `st.body = .return x`, `st.sFrames = [.ground]`, and `st.restWasm = []`,
the target executes `directCall_return_top` in `st.store` (pre-persist runtime
`st.rt`), while `Spec` persists `v` via `Spec.persistAt` leaving `globals`
unchanged. Either `Spec` faults (`.inl (.sourceFault ...)`) or `st.rt`
satisfies `UnslottedTopReturnOutcome` via `owned_groundReturn_of_accepted`,
`genuineCaches_of_atTime`, and `same_of_persistAt`. -/
private theorem ground_top_return
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entry : Name}
    {art : HostedArtifact} {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (GroundExportFrame mod art caches closureCands)
      budgetGuard input init am0 initial reuse)
    {x : FVarId}
    (hBody : st.body = .return x)
    (hSFrames : st.sFrames = [.ground])
    (hWFrames : st.restWasm = []) :
    Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)) := by
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hFixed : Spec.RC.ReturnFixed st.sc x :=
    checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
  have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
    apply progress_of_runCode_or_fault hSrcAt
    dsimp only [Spec.runCode]
    refine noFail_bind (noFail_need _) fun v => ?_
    cases st.sc.result with
    | none => exact noFail_pure _
    | some t => exact noFail_bind (noFail_checkedValue v t) fun _ => noFail_pure _
  rcases hProg with ⟨next, hStep⟩ | hFault
  · have hRetInfo : ∃ v, st.sc.get x = .ok v ∧
        v.matchesType st.resTy = true ∧
        next = ⟨.ret v, st.sFrames, st.rt⟩ := by
      have hRun : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code st.sc (.return x), st.sFrames, st.rt⟩ = .ok (.inr next) := by
        unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
      simp only [Spec.advance, Spec.runCode] at hRun
      obtain ⟨_, hRun, hDone⟩ := bind_success hRun; cases hDone
      obtain ⟨v, hGet, hRun⟩ := bind_success hRun
      rw [st.resEq] at hRun
      obtain ⟨w, hCheck, hNext⟩ := bind_success hRun
      have same : w = v := hFixed st.resTy v w st.resEq hGet hCheck
      subst w
      cases hNext
      exact ⟨v, hGet, Spec.RC.HasType.matches hCheck, rfl⟩
    obtain ⟨v, hGet, _, hNextEq⟩ := hRetInfo
    have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.ret v, [.ground], st.rt⟩ := by
      rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq, hSFrames]
    cases hPers : Spec.persistAt st.rt.heap.size st.rt.heap v with
    | error err =>
        have hInv : err = .invalid := persistAt_error_invalid _ _ _ err hPers
        subst err
        have hFault2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inl (.goesWrong st.rt.trace) := by
          rw [show st.n + 2 = (st.n + 1) + 1 by omega, Spec.atTime, hAtRet1]
          simp [Spec.step, Spec.advance, hPers, Bind.bind, Except.bind]
        exact ⟨.inl (.sourceFault (st.n + 2) st.rt.trace hFault2 rfl)⟩
    | ok persisted =>
        let srcRt : Spec.Runtime .bits32 := { st.rt with heap := persisted }
        have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inr ⟨.ret v, [], srcRt⟩ := by
          rw [show st.n + 2 = (st.n + 1) + 1 by omega, Spec.atTime, hAtRet1]
          simp [Spec.step, Spec.advance, hPers, srcRt,
            Bind.bind, Except.bind, pure, Except.pure]
        obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
        obtain ⟨xIdx, hXSlot, hXPhys⟩ := st.image.physical hLocC
        have hCompRet := st.compiled; rw [hBody] at hCompRet
        have hCodeRet : st.code = [.localGet x, .ret] := return_compiled hCompRet
        have hProgRet : st.prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ st.emitted) hXSlot
        have hTargetAt := st.targetAt
        rw [hProgRet, hWFrames] at hTargetAt
        simp only [List.append_nil] at hTargetAt
        have hTerm := directCall_return_top (c := c) st.labelStack.allLabels hTargetAt hXPhys st.emptyStack
        have hOwnedTarget :=
          owned_groundReturn_of_accepted accepted entryArgs owned admissible ground hAtRet1
        have hGenuine : GenuineCaches mod oracle input.rt → GenuineCaches mod oracle st.rt :=
          fun hGen0 => genuineCaches_of_atTime accepted entryArgs owned admissible hGen0 hAtRet1
        obtain ⟨hSameVal, hSameBase⟩ := same_of_persistAt hPers hOwnedTarget
        exact ⟨.inr
          { finalN := st.n + 2
            finalTime := st.time + st.curLabels.length + 4
            srcRt := srcRt
            targetRt := st.rt
            v := v
            c := c
            am' := st.am
            finalStore := st.store
            hSrc := hAtRet2
            hTr := st.traceRel
            hW := st.worldEq
            hTargetW := rfl
            hCaches := st.cachesRel.view
            hGenuine := hGenuine
            hExt := st.amExt
            hHeap := st.heapRel
            hVal := hValRel
            hOwnedTarget := hOwnedTarget
            hSameVal := hSameVal
            hSameBase := hSameBase
            hTerm := hTerm
            hCursor := rfl }⟩
  · exact ⟨.inl (.sourceFault (st.n + 1) st.rt.trace hFault rfl)⟩

/-- Complete step function for a `.simpleGround` entry on the routed pre-tail
artifact `artN`. -/
private theorem ground_step
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {m n : Fir.Wasm.Module} {r : Fir.Wasm.Emit.TailCall.Result}
    {pre mid : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {entryFn : Wasm.Function}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (reord : Reordered art m n r)
    (hLower : Fir.Wasm.lower mod.program = .ok m)
    (hValid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (hAdaptN : FirTalos.adapt n Fir.Wasm.Symbol.spelling = .ok mid)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolvedN : FirTalos.Concrete.resolveHostsIn reuse n = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (oracleRel : OracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (frugalOfGuard : budgetGuard → Frugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt) :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN (ClosureTables.ofModule n) hosts hostedServices oracle tgt
        (cachedDeclarationNames mod.program) none
        (GroundExportFrame mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)) := by
  classical
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  intro st
  by_cases hTop : (∃ x, st.body = .return x) ∧ st.sFrames = [.ground] ∧ st.restWasm = []
  · obtain ⟨⟨x, hBody⟩, hSF, hWF⟩ := hTop
    exact ground_top_return accepted admissible entryArgs owned ground st hBody hSF hWF
  · let ctxExt : HostedExternalCallContext mod entry artN (ClosureTables.ofModule n) hosts
        hostedServices oracle tgt (cachedDeclarationNames mod.program) none
        (GroundExportFrame mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse := {
      externalImports := routed_artN_externalImportMap art reord hAdaptN
      initialExternals := initializeInstance_externals artN init (hostedServices.externals tgt)
      entryArgs := entryArgs
      initialOwned := owned
      oracleRel := oracleRel
      frugalOfGuard := frugalOfGuard
      ordinaryService := hostedServices_ordinaryExternalServiceLaw mod tgt
    }
    have hNotTopOfRet : ∀ x, st.body = .return x → ¬ (st.sFrames = [.ground] ∧ st.restWasm = []) := by
      intro x hBody hPair
      exact hTop ⟨⟨x, hBody⟩, hPair.1, hPair.2⟩
    let openCore : OpenStepCore mod entry artN (ClosureTables.ofModule n) hosts hostedServices oracle tgt
        (cachedDeclarationNames mod.program) none
        (GroundExportFrame mod artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse := {
      customFrameMono := fun h hExt => GroundExportFrame.mono h hExt
      internalFunc? := routed_internalFunc? hChecked hLower hValid reord.routed layout hAdaptN
      cachedCall := ground_coldCall_obligation hLower hValid reord.routed layout hAdaptN
        accepted admissible entryArgs owned
      externalCall := externalCall_obligation accepted admissible resolvedN
        (fun h hExt => GroundExportFrame.mono h hExt) ctxExt
      internalCallFallback := ground_internalCallFallback_obligation hLower hValid reord.routed
        layout hAdaptN accepted admissible entryArgs owned
    }
    exact ⟨.inl (Classical.choice (general_step_with_customReturn artN accepted admissible resolvedN
      entryArgs owned openCore st (fun x hBody hFrame hRet =>
        ground_customFrameReturn_nonTop (art := artN) accepted admissible resolvedN
          entryArgs owned st x hBody (hNotTopOfRet x hBody) hFrame hRet)))⟩

/-! ## 4. `.simpleGround` Protocol Contract & Unified Consumer Theorem -/

/-- Prepare the lowered row and restored instance once for both simulation runs
of a `.simpleGround` export under `noGround` (which forces `entry` to be uncached). -/
private theorem simpleGround_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (m : Fir.Wasm.Module) (pre : AdaptedModule)
    (lower : Fir.Wasm.lower mod.program = .ok m)
    (valid : validateModule m = .ok ())
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (input : SourceInput) (init : TargetInit)
    (legal : LegalInput mod entry ((hostedModelIn reuse hostedServices).slots art.artifact) src
      ((hostedModelIn reuse hostedServices).HeapRel art.artifact) HostedAbiMatches art.abi input)
    (start : RelatedStart ((hostedModelIn reuse hostedServices).HeapRel art.artifact) art input init) :
    (∀ b, ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init b →
      ∃ s, SourceBehaves mod (Spec.stickyRcPolicy .bits32) src entry input s ∧
        Behavior.Refines Eq (ResultRel mod src ((hostedModelIn reuse hostedServices).HeapRel art.artifact))
          (fun _ _ _ => True) b s) ∧
    ((hostedModelIn reuse hostedServices).FitsHeadroom art.artifact tgt mod entry input init →
      ∀ tr w ev, ¬ ProtocolBehaves reuse hostedServices tgt m entries pre art.exportSymbol init
        (.exhausted tr w ev)) := by
  have uncached : entry ∉ cachedDeclarationNames mod.program :=
    fun hMem => noGround entry hMem ground
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lower
  obtain ⟨mid, adapted⟩ :=
    adapt_routed_of_compiled art (accepted_start accepted).1 m n lower order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
  obtain ⟨sym, mem, f, lowered, translated, selected⟩ :=
    regular_row art order adapted accepted uncached found code
  let exp : HostedExport := { art.exportSymbol with symbolicFunction := sym }
  obtain ⟨_, tables, _, slots, resolveEq, _⟩ :=
    routed_artN_facts (reuse := reuse) art order layout adapted init (hostedServices.externals tgt)
  obtain ⟨hosts, resolvedM⟩ := resolveHostsIn_of_lowerProgram reuse
    (Spec.checkModule_sound (accepted_start accepted).1).typed lower valid
  have resolved : FirTalos.Concrete.resolveHostsIn reuse before.symbolic = .ok hosts :=
    resolveEq.trans resolvedM
  obtain ⟨world, am, rel, args⟩ := start
  obtain ⟨rows, image⟩ := compiledCacheStart art accepted legal.caches rel.caches
    (hostedServices.externals tgt)
  have rowsN := routed_artN_cacheRows art order layout adapted rows
  have cache := rowsN.withSlotPolicy noGround
  have imageN := routed_artN_instanceImage art order layout adapted image
  have relN : StateRel (MemRel reuse (ClosureTables.ofModule before.symbolic))
      am input.rt init.state input.base init.hostAddrs := by
    rw [tables]
    exact rel
  have runs (b : TargetBehavior) :=
    (routed_artN_protocolBehaves_iff (reuse := reuse) art order layout adapted
      hostedServices tgt init exp rfl b).mp
  have ready (oracle : Spec.ExternalOracle .bits32) (guard : Prop) :=
    mkInitialSimState_of_simpleGround (art := before) (hosts := hosts) (services := hostedServices)
      (oracle := oracle) (tgt := tgt) (budgetGuard := guard)
      accepted found ground nullary code repr mem lowered translated rfl
      legal.trace legal.args legal.owned world relN args cache imageN
  constructor
  · intro b run
    have hostN : OracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using relatedHost
    have legalN : LegalInput mod entry (instanceSlots before) src
        (MemRel reuse (ClosureTables.ofModule before.symbolic)) HostedAbiMatches art.abi input := by
      rw [slots, tables]
      exact legal
    obtain ⟨st⟩ := ready src False
    let stepFn := ground_step (reuse := reuse) (budgetGuard := False)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted admissible resolved legal.args legal.owned ground hostN (fun h => h.elim)
    obtain ⟨s, source, refines⟩ := general_refines_artifact_with_step before exp art.abi
      accepted admissible resolved selected hostedServices tgt
      (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
      legalN relN imageN.initialReady st stepFn (runs b run)
    refine ⟨s, source, ?_⟩
    rw [tables] at refines
    cases b <;> cases s <;> first | exact refines | exact ⟨trivial, refines.2⟩
  · rintro ⟨within, _, oracle, host, frugal, small⟩ tr w ev run
    have hostN : OracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt := by
      simpa [tables] using host.related
    have budgetN : Frugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt := by
      simpa [tables] using frugal
    obtain ⟨st⟩ := ready oracle True
    let stepFn := ground_step (reuse := reuse) (budgetGuard := True)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted host.admissible resolved legal.args legal.owned ground hostN (fun _ => budgetN)
    exact general_noExhaustion_with_step before exp accepted host.admissible resolved selected
      hostedServices tgt legal.trace legal.args legal.owned trivial within small
      imageN.initialReady st stepFn (runs _ run)

/-- **`.simpleGround` hosted contract (`compiled_meetsContract_of_simpleGround`):**
Covers EVERY `.simpleGround` export under `noGround` (both void and non-void,
across export routing, self-tail elimination, and BOTH `Hosting` modes). -/
theorem compiled_meetsContract_of_simpleGround
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (ground : (mod.metaOf entry).initClass = .simpleGround)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  have both := simpleGround_protocol art src tgt accepted noGround admissible relatedHost
    found nullary ground code repr
  exact FirTalos.ExportRoutingRefinement.compiled_meetsContract_of_protocol
    art src tgt (fun _ _ _ _ => True)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).1)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).2)

/-- **Unified hosted protocol contract (`compiled_meetsContract_of_noInternalGround`):**
Covers EVERY `Accepted` compiled export of `FirTalos.hostedBackend` — `.regular`,
`.closedLazy`, AND `.simpleGround`; void and non-void; slotted and unslotted;
warm and cold; with or without self-tail rewrites; across BOTH `Hosting` modes
(`.frontier` and `.lists guard`).

The sole remaining side-condition beyond `Contract.Correct` is
`noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround`,
which is provably necessary under current `Accepted` (`bugs/FIR-BUG-wasm-none-ground-repeat-io.md`). -/
theorem compiled_meetsContract_of_noInternalGround
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry)
    (request : entry ∈ entries)
    (noGround : ∀ n ∈ cachedDeclarationNames mod.program, (mod.metaOf n).initClass ≠ .simpleGround)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : OracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt) :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  by_cases hGround : (mod.metaOf entry).initClass = .simpleGround
  · obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
    cases empty : d.params.isEmpty with
    | false =>
        have hReg := regular_of_nonempty_params accepted found empty
        rw [hGround] at hReg; cases hReg
    | true =>
        have nullary : d.params = #[] := by simpa using empty
        exact compiled_meetsContract_of_simpleGround art src tgt accepted noGround
          admissible relatedHost found nullary hGround code repr
  · exact compiled_meetsContract_of_all_nonGround art src tgt accepted request
      noGround hGround admissible relatedHost

end FirTalos.HostedSteps
