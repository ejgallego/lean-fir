module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedVoidEntry
import all FirTalos.HostedGeneralInternalFallback
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedProtocolCold
import all FirTalos.HostedProtocolRegular
import all FirTalos.HostedScalarNullary
import all FirTalos.HostedVoidEntry
import all FirTalos.HostedGeneralEntry
import all FirTalos.HostedDirectCall
import all FirTalos.HostedBalancedRC
import all Fir.Wasm.Validate
import all FirTalos.HostedDirectCallContract
import all FirTalos.HostedCacheStep
import all FirTalos.ExportRoutingRefinementTransport
import all FirTalos.HostedEntry
import all FirTalos.HostedReturn

/-!
# Unslotted `closedLazy` public exports and unified non-ground hosted contract

Eliminates the `entry ∈ instanceSlots art.artifact` (`slotted`) premise from
`HostedVoidEntry.compiled_meetsContract_of_protocol`, closing
`bugs/FIR-BUG-wasm-none-unslotted-closed-lazy-persist.md`.

When a nullary `closedLazy` export `entry` is never called internally,
`Fir.Wasm.Lower.cachedDeclarationNames` omits it from `instanceSlots art.artifact`.
By `LegalInput.entrySlot`, the source slot starts cold (`input.rt.globals.lookup entry = none`).
The compiled Wasm module leaves `entry` unrouted (`.original`), so the target returns
a non-persistent heap value (`rc = 1`) in the pre-persist runtime `st.rt`, while
`Spec.step` persists the returned graph via `Spec.persistAt` (`rc = 0`) and publishes
`(entry, v)` into `globals`. Because `Spec.persistAt` preserves cell liveness and
object contents (`persistAt_preserves_content`), `Same persisted st.rt.heap` holds
for the returned value and every host root in `input.base`, satisfying `Contract.ResultRel`
via `HostedGeneralSimulation.UnslottedTopReturnOutcome` and `owned_cacheReturn_of_accepted`.

Main public theorems:
1. `persistAt_preserves_content` / `same_of_persistAt`: `Spec.persistAt` preserves
   liveness and object contents, yielding `Same` on the return value and host roots.
2. `mkInitialSimState_of_unslotted_lazy`: initial `SimStateRel` at `(n = 2, time = 0)`
   with `UnslottedFrame.unslottedCacheTop` for both non-void and `.void` unslotted
   `closedLazy` entries.
3. `compiled_meetsContract_of_closedLazy_unslotted`: `MeetsContract` for every
   unslotted `closedLazy` export across export routing, tail elimination, and both
   `Hosting` modes.
4. `compiled_meetsContract_of_all_nonGround`: unifies regular and ALL `closedLazy`
   exports (void or non-void, slotted or unslotted, warm or cold) under one theorem
   with NO `(art.abi : HostedAbi).results ≠ []` and NO `entry ∈ instanceSlots` premise.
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
open private return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open private progress_of_runCode_or_fault from FirTalos.HostedGeneralSimulation
open private noFail_bind noFail_need noFail_pure noFail_checkedValue from FirTalos.HostedBalancedRC
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private cache_atomic_get from FirTalos.HostedCacheStep
open private nullary_init_kind from FirTalos.HostedScalarNullary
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

/-! ## 1. `Spec.persistAt` Content Preservation & `Same` -/

/-- `Spec.persistAt` can only fail with `.invalid` (never a `DefinedFailure`). -/
theorem persistAt_error_invalid :
    ∀ (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32) (err : Spec.Fault),
      Spec.persistAt depth h v = .error err → err = .invalid := by
  intro depth
  induction depth with
  | zero =>
      intro h v err hErr
      cases v with
      | erased => cases hErr
      | scalar _ => cases hErr
      | object ref =>
          cases ref with
          | tagged _ _ => cases hErr
          | heap _ =>
              simp [Spec.persistAt] at hErr
              exact hErr.symm
  | succ d ih =>
      intro h v err hErr
      cases v with
      | erased => cases hErr
      | scalar _ => cases hErr
      | object ref =>
          cases ref with
          | tagged _ _ => cases hErr
          | heap l =>
              simp only [Spec.persistAt, Bind.bind, Except.bind] at hErr
              cases hLive : Spec.live h l with
              | error e =>
                  rw [hLive] at hErr
                  cases hErr
                  unfold Spec.live Spec.need Spec.ensure at hLive
                  cases hAt : h[l]? with
                  | none =>
                      simp [hAt, Bind.bind, Except.bind] at hLive
                      exact hLive.symm
                  | some c =>
                      simp only [hAt, Bind.bind, Except.bind] at hLive
                      cases hL : c.live <;> simp [hL, pure, Except.pure] at hLive
                      exact hLive.symm
              | ok c =>
                  rw [hLive] at hErr
                  dsimp only at hErr
                  cases hPers : c.persistent with
                  | true => simp [hPers, pure, Except.pure] at hErr
                  | false =>
                      simp only [hPers, Bool.false_eq_true, ↓reduceIte] at hErr
                      rw [← Array.foldlM_toList] at hErr
                      have go : ∀ (xs : List (Spec.Value .bits32)) (acc : Spec.Heap .bits32),
                          xs.foldlM (Spec.persistAt d) acc = .error err → err = .invalid := by
                        intro xs
                        induction xs with
                        | nil => intro acc hF; simp [pure, Except.pure] at hF
                        | cons x xs ihXs =>
                            intro acc hF
                            simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
                            cases hX : Spec.persistAt d acc x with
                            | error e =>
                                rw [hX] at hF; cases hF
                                exact ih acc x err hX
                            | ok acc' =>
                                rw [hX] at hF
                                exact ihXs acc' hF
                      exact go c.object.fields.toList _ hErr

/-- `Spec.persistAt` only flips metadata (`persistent`, `rc`, `frozen`),
preserving the liveness and object payload of every existing heap cell. -/
theorem persistAt_preserves_content :
    ∀ (depth : Nat) (h h' : Spec.Heap .bits32) (v : Spec.Value .bits32),
      Spec.persistAt depth h v = .ok h' →
      ∀ (i : Nat) (c : Spec.HeapCell .bits32), h[i]? = some c →
        ∃ (e : Spec.HeapCell .bits32), h'[i]? = some e ∧ e.live = c.live ∧ e.object = c.object := by
  intro depth
  induction depth with
  | zero =>
      intro h h' v hOk i c hAt
      cases v with
      | erased => cases hOk; exact ⟨c, hAt, rfl, rfl⟩
      | scalar _ => cases hOk; exact ⟨c, hAt, rfl, rfl⟩
      | object ref =>
          cases ref with
          | tagged _ _ => cases hOk; exact ⟨c, hAt, rfl, rfl⟩
          | heap _ => cases hOk
  | succ d ih =>
      intro h h' v hOk
      cases v with
      | erased =>
          cases hOk; intro i c hAt; exact ⟨c, hAt, rfl, rfl⟩
      | scalar _ =>
          cases hOk; intro i c hAt; exact ⟨c, hAt, rfl, rfl⟩
      | object ref =>
          cases ref with
          | tagged _ _ =>
              cases hOk; intro i c hAt; exact ⟨c, hAt, rfl, rfl⟩
          | heap l =>
              simp only [Spec.persistAt, Bind.bind, Except.bind] at hOk
              cases hLive : Spec.live h l with
              | error _ => rw [hLive] at hOk; cases hOk
              | ok cell =>
                  rw [hLive] at hOk
                  dsimp only at hOk
                  have hAtL : h[l]? = some cell := by
                    unfold Spec.live Spec.need Spec.ensure at hLive
                    cases hG : h[l]? with
                    | none => simp [hG, Bind.bind, Except.bind] at hLive
                    | some c0 =>
                        simp only [hG, Bind.bind, Except.bind] at hLive
                        cases hCL : c0.live <;> simp [hCL, pure, Except.pure] at hLive
                        rw [hLive]
                  cases hPers : cell.persistent with
                  | true =>
                      simp only [hPers, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOk
                      subst h'
                      intro i c hAt; exact ⟨c, hAt, rfl, rfl⟩
                  | false =>
                      simp only [hPers, Bool.false_eq_true, ↓reduceIte] at hOk
                      rw [← Array.foldlM_toList] at hOk
                      let h1 := h.setIfInBounds l { cell with persistent := true, rc := 0, frozen := false }
                      have hStep1 : ∀ (i : Nat) (c : Spec.HeapCell .bits32), h[i]? = some c →
                          ∃ (e : Spec.HeapCell .bits32), h1[i]? = some e ∧ e.live = c.live ∧ e.object = c.object := by
                        intro i c hAt
                        by_cases hEq : i = l
                        · subst i
                          rw [hAtL] at hAt; cases hAt
                          have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAtL).1
                          refine ⟨{ cell with persistent := true, rc := 0, frozen := false }, ?_, rfl, rfl⟩
                          simp [h1, hLt]
                        · refine ⟨c, ?_, rfl, rfl⟩
                          have hNe : l ≠ i := Ne.symm hEq
                          simp [h1, hNe, hAt]
                      have go : ∀ (xs : List (Spec.Value .bits32)) (acc out : Spec.Heap .bits32),
                          xs.foldlM (Spec.persistAt d) acc = .ok out →
                          ∀ (i : Nat) (c : Spec.HeapCell .bits32), acc[i]? = some c →
                            ∃ (e : Spec.HeapCell .bits32), out[i]? = some e ∧ e.live = c.live ∧ e.object = c.object := by
                        intro xs
                        induction xs with
                        | nil =>
                            intro acc out hF i c hAt
                            simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                            subst out
                            exact ⟨c, hAt, rfl, rfl⟩
                        | cons x xs ihXs =>
                            intro acc out hF i c hAt
                            simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
                            cases hX : Spec.persistAt d acc x with
                            | error _ => rw [hX] at hF; cases hF
                            | ok acc' =>
                                rw [hX] at hF
                                obtain ⟨e1, hAt1, hL1, hO1⟩ := ih acc acc' x hX i c hAt
                                obtain ⟨e2, hAt2, hL2, hO2⟩ := ihXs acc' out hF i e1 hAt1
                                exact ⟨e2, hAt2, hL2.trans hL1, hO2.trans hO1⟩
                      intro i c hAt
                      obtain ⟨e1, hAt1, hL1, hO1⟩ := hStep1 i c hAt
                      obtain ⟨e2, hAt2, hL2, hO2⟩ := go cell.object.fields.toList h1 h' hOk i e1 hAt1
                      exact ⟨e2, hAt2, hL2.trans hL1, hO2.trans hO1⟩

/-- If `hPers` preserves liveness and object payloads of every cell in `rt.heap`,
then every live location in an owned graph is `Same` between `hPers` and `rt.heap`. -/
private theorem same_of_live_sameContent
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {hPers : Spec.Heap .bits32}
    (owned : Spec.Ownership mod rt roots Spec.noSlots)
    (pres : ∀ (i : Nat) (c : Spec.HeapCell .bits32), rt.heap[i]? = some c →
      ∃ (d : Spec.HeapCell .bits32), hPers[i]? = some d ∧ d.live = c.live ∧ d.object = c.object)
    {l : Spec.Location} (live : Spec.LiveAt rt.heap l) :
    Same hPers rt.heap (.object (.heap l)) (.object (.heap l)) := by
  obtain ⟨rank, graph⟩ := owned.graph
  suffices aux : ∀ n i, rank i < n → Spec.LiveAt rt.heap i →
      Same hPers rt.heap (.object (.heap i)) (.object (.heap i)) from
    aux _ l (Nat.lt_succ_self _) live
  intro n
  induction n with
  | zero => intro i lt; exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
      rintro i bound ⟨c, found, alive⟩
      obtain ⟨d, foundP, aliveP, objEq⟩ := pres i c found
      refine .heap foundP found (aliveP.trans alive) alive (by rw [objEq]) ?_
      intro j w u getP get
      rw [objEq, get] at getP
      cases getP
      cases w with
      | erased => exact .erased
      | scalar s => exact .scalar s
      | object o =>
          cases o with
          | tagged a p => exact .tagged a p p
          | heap child =>
              obtain ⟨cChild, atChild, childLive, less, _⟩ :=
                graph i c j _ child found alive get rfl rfl
              exact ih child (by omega) ⟨cChild, atChild, childLive⟩

/-- Persisting a pre-persist owned return yields `Same` between the persisted
source heap and the pre-persist target heap on both the returned value `v` and
every caller-held location in `base`. -/
theorem same_of_persistAt
    {rt : Spec.Runtime .bits32} {v : Spec.Value .bits32} {base : List Spec.Location}
    {persisted : Spec.Heap .bits32}
    (hPers : Spec.persistAt rt.heap.size rt.heap v = .ok persisted)
    (hOwned : Spec.Owned mod ⟨.ret v, [], { rt with trace := #[] }⟩ [] Spec.noSlots base) :
    Same persisted rt.heap v v ∧
      Contract.ListRel
        (fun l k => Same persisted rt.heap (.object (.heap l)) (.object (.heap k)))
        base base := by
  have pres := persistAt_preserves_content rt.heap.size rt.heap persisted v hPers
  have ok : Spec.Ownership mod { rt with trace := #[] }
      (Spec.Roots.add { owned := base } v false) Spec.noSlots := hOwned.heap
  constructor
  · cases v with
    | erased => exact .erased
    | scalar s => exact .scalar s
    | object o =>
        cases o with
        | tagged a p => exact .tagged a p p
        | heap l =>
            exact same_of_live_sameContent ok pres
              (ok.rootsLive l (Spec.Roots.add_live rfl))
  · refine ⟨rfl, fun i hi _ => ?_⟩
    apply same_of_live_sameContent ok pres
    apply ok.rootsLive
    have mem := List.getElem_mem (l := base) hi
    unfold Spec.Roots.add
    split <;> simp [mem]

/-! ## 2. `UnslottedFrame` Stack Relation & Initial `SimStateRel` -/

set_option inductive.autoPromoteIndices false in
/-- Unified custom frame relation for an unslotted `closedLazy` public entry:
- `unslottedCacheTop`: the bottom `Spec.Frame.cache entry` frame with empty
  Wasm rest stack `[]` (no cache wrapper exists because `entry ∉ instanceSlots`).
- `erasedBind`: internal call returning `.erased` (identical to `GeneralFrameV2.erasedBind`).
- `cacheBind`: internal unrouted cold lazy call (identical to `GeneralFrameV2.cacheBind`).
- `cacheNested`: internal routed cold lazy call (identical to `GeneralFrameV2.cacheNested`).
- `apply`: a closure call (identical to `GeneralFrameV2.apply`). -/
inductive UnslottedFrame
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop
  | unslottedCacheTop
      {am : AddrMap} {kind : AbiKind} :
      UnslottedFrame mod entry art caches closureCands [.cache entry] [] am kind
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
        (UnslottedFrame mod entry art caches closureCands) sRest wRest amSaved callerRetKind) :
      UnslottedFrame mod entry art caches closureCands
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
      (declLazy : (mod.metaOf name).initClass = .simpleGround ∨
        (mod.metaOf name).initClass = .closedLazy)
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
        (UnslottedFrame mod entry art caches closureCands) sRest wRest amSaved callerRetKind) :
      UnslottedFrame mod entry art caches closureCands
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
      (declLazy : (mod.metaOf name).initClass = .simpleGround ∨
        (mod.metaOf name).initClass = .closedLazy)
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
        (UnslottedFrame mod entry art caches closureCands) sRest wRest amSaved callerRetKind) :
      UnslottedFrame mod entry art caches closureCands
        (.cache name :: .bind callerSc y letTy tail :: sRest)
        (.call 1 [] guardLs (cachePublishProg setId slot) ::
         .label 0 [] (cacheReadRetProg slot) ::
         .call 1 [] callerLs (cachePublishProg setId slot) ::
         .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
         (callerCurLabels ++ wRest))
        am kind

  | apply
      {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {kind : AbiKind}
      (facts : ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls))
      (frame : ApplyFrame mod art caches closureCands
        (GeneralFrameStackRel mod art caches closureCands (UnslottedFrame mod entry art caches closureCands)) sf wf am kind) :
      UnslottedFrame mod entry art caches closureCands sf wf am kind

/-- `AddrMap` monotonicity for `UnslottedFrame`. -/
theorem UnslottedFrame.mono
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame}
    {am am' : AddrMap} {rk : AbiKind}
    (h : UnslottedFrame mod entry art caches closureCands sf wf am rk)
    (hExt : am.Extends am') :
    UnslottedFrame mod entry art caches closureCands sf wf am' rk := by
  cases h with
  | unslottedCacheTop => exact .unslottedCacheTop
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
        (amExt.trans hExt) tailStack
  | cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack
  | cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack
  | apply facts frame => exact .apply facts (frame.mono hExt)

/-- `PushesErasedBind` instantiation for `UnslottedFrame`. -/
private theorem unslottedFrame_pushesErasedBind
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    PushesErasedBind mod art caches closureCands
      (UnslottedFrame mod entry art caches closureCands) := by
  intro sf wf am rk hData
  cases hData with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack

/-- Initial `SimStateRel` at `(n = 2, time = 0)` for ANY unslotted `closedLazy`
entry (both non-`.void` and `.void` return types!), with `sFrames = [.cache entry]`,
`restWasm = []`, and `stackRel = .custom .unslottedCacheTop`. -/
theorem mkInitialSimState_of_unslotted_lazy {reuse : FirTalos.Concrete.Hosting}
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
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (nullary : decl.params = #[])
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    (miss : input.rt.globals.lookup entry = none)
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
      caches closureCands (UnslottedFrame mod entry art caches closureCands) budgetGuard input init am0
      (entryFrame (initializeInstance art init (services.externals tgt)) f init) reuse) := by
  obtain ⟨hCheckedMod, hNoInit⟩ := accepted.start
  have hDeclMem : decl ∈ mod.program.decls := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some found
  obtain ⟨d', lookup, inputs⟩ := hEntryArgs.params
  rw [found] at lookup; cases lookup
  have hArgsEmpty : input.args = #[] := by
    have hLen := inputs.length
    have hZ : input.args.size = 0 := by simpa [nullary] using hLen.symm
    exact Array.eq_empty_of_size_eq_zero hZ
  have hKind := nullary_init_kind accepted found (by simp [nullary])
  have hEntered : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) 2 =
      .inr ⟨.code (entryScope decl input ty) body, [.cache entry], input.rt⟩ := by
    have hStart : Spec.start mod entry input.args input.rt =
        ⟨.initialize [] entry input.args, [], input.rt⟩ := by
      simp [Spec.start, hNoInit]
    have hS1 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.initialize [] entry input.args, [], input.rt⟩ =
        .inr ⟨.call entry input.args, [], input.rt⟩ := rfl
    have plan : Spec.GroundFrame mod input.rt entry (.cache entry) :=
      hKind.elim (.ground · miss) (fun h => .load h.1 h.2 miss)
    have hEnterAdv := plan.enter (p := Spec.stickyRcPolicy .bits32) (o := oracle)
      (fr := []) found nullary repr isCode
    have hS2 : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.call entry input.args, [], input.rt⟩ =
        .inr ⟨.code (entryScope decl input ty) body, [.cache entry], input.rt⟩ := by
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
      exact (valueMatchesKind_of_leanCompatible_iff hCompat).mp rfl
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
      sc := entryScope decl input ty, body := body, sFrames := [.cache entry], rt := input.rt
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
      labelStack := .nil, stackRel := .custom .unslottedCacheTop
      sourceAt := hEntered
      traceRel := hTrace0, worldEq := hWorld0, hiddenWorld := hHiddenWorld0, cachesRel := image
      cacheLayout := layout
      genuineLift := fun hGen hP => genuineCaches_of_persistentPreserved hOwned.heap hGen rfl hP
      amExt := .refl am0, heapRel := hHeap0, descriptors := hDescEq
      ready := hReady0
      idle := (initializeInstance_closures art init _).1
      dispatch := (initializeInstance_closures art init _).2.trans (congrArg _ tablesEq.symm)
      chargeKeep := hCharge0, targetAt := hTarget0 }⟩

/-! ## 3. Routed Open Step Obligations & Unslotted Top-Return Step -/

/-- Polymorphic erased-call entry helper for `UnslottedFrame`. -/
private theorem unslotted_erasedCall_fallback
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
      (UnslottedFrame mod entry art (cachedDeclarationNames mod.program) none)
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
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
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
  have hProducer : Spec.RC.KeptProducer mod st.sc d true :=
    checked_representation accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  exact erasedCall_enter_obligation accepted hChecked hValidA
    (unslottedFrame_pushesErasedBind mod entry art (cachedDeclarationNames mod.program) none)
    st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg
    (hBothEr.1 ▸ hTyDecl) (hBothEr.2 ▸ hCalleeTy)
    (fun i p a hP hA hEr => named_erased_argument hProducer.1 hFind hP hA hEr)

/-- Discharges `OpenStepObligations.internalCallFallback` for `UnslottedFrame`. -/
private theorem unslotted_internalCallFallback_obligation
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
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (calleeBody : Spec.Code)
      (hMem : calleeDecl ∈ mod.program.decls) (hCode : calleeDecl.value = .code calleeBody),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl →
      (routed_internalFunc? accepted.start.1 hLower hValid hRouted layout hAdaptN
          calleeDecl calleeBody hMem hCode = none ∨
        (mod.metaOf callee).initClass ≠ .regular ∨
        (∃ t, ImpureType.ofExpr? d.type = some t ∧ (t = .erased ∨ t = .void)) ∨
        (∃ t, ImpureType.ofExpr? calleeDecl.type = some t ∧ (t = .erased ∨ t = .void))) →
      Nonempty (GeneralStepOutcome st) := by
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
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
          exact unslotted_erasedCall_fallback (art := artN) accepted admissible entryArgs owned
            st hMem hCode hEntry hBody hVal hEmptyArgs hFind hReg hTyDecl hCalleeTy
            hLetVoid hCalleeVoid hEv
  · exact nonRegular_fap_sourceFault accepted.start st hBody hVal hEmptyArgs hFind hReg

/-- Discharges `OpenStepObligations.cachedCall` on the routed pre-tail artifact `artN`
for `UnslottedFrame` (pushing `UnslottedFrame.cacheBind` or `UnslottedFrame.cacheNested`). -/
private theorem unslotted_coldCall_obligation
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
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none →
      Nonempty (GeneralStepOutcome st) := by
  classical
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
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
  have hProducer : Spec.RC.KeptProducer mod st.sc d true :=
    checked_representation (input := input) accepted entryArgs owned admissible hSrcAt
  simp only [Spec.RC.KeptProducer, hVal] at hProducer
  obtain ⟨constantBody, kept⟩ := hProducer.2 trivial
  obtain ⟨constantDecl, calleeBody, constantFound, calleeCode, classCase⟩ := constantBody
  have sameDecl : constantDecl = calleeDecl := Option.some.inj (constantFound.symm.trans found)
  subst constantDecl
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
  have hSourceLater := call.cold_code hSrcAt classCase hMiss calleeCode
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
    have hCustom : UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheBind slotRef hCalleeMem hCalleeName (classCase.imp_right (·.1)) hCalleeTy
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
    have hCustom : UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none
        (.cache callee :: .bind st.sc d.fvarId tDecl tail :: st.sFrames)
        (.call 1 [] (guardFn.toLocals []) (cachePublishProg setId slot) ::
          .label 0 [] (cacheReadRetProg slot) ::
          .call 1 [] st.ls (cachePublishProg setId slot) ::
          .label 0 [] (.globalGet (2 * slot + 1) :: .localSet dest :: (last ++ st.outer)) ::
          (st.curLabels ++ st.restWasm)) st.am kind :=
      .cacheNested slotRef hCalleeMem hCalleeName (classCase.imp_right (·.1)) hCalleeTy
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

/-- Return obligation for all non-top `UnslottedFrame` constructors
(`erasedBind`, `cacheBind`, `cacheNested`). -/
private theorem unslotted_customFrameReturn_nonTop
    {reuse : FirTalos.Concrete.Hosting} {mod : Spec.Module} {entry : Name}
    {art : HostedArtifact} {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)} {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (tablesEq : tables = .ofModule art.symbolic)
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (UnslottedFrame mod entry art caches closureCands)
      budgetGuard input init am0 initial reuse)
    (x : FVarId)
    (hBody : st.body = .return x)
    (hNotTop : ¬ (st.sFrames = [.cache entry] ∧ st.restWasm = []))
    (hFrame : UnslottedFrame mod entry art caches closureCands st.sFrames st.restWasm st.am st.retKind)
    (hReturn : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    Nonempty (GeneralStepOutcome st) := by
  generalize hS : st.sFrames = sf at hFrame hNotTop
  generalize hW : st.restWasm = wf at hFrame hNotTop
  generalize hA : st.am = am at hFrame
  generalize hR : st.retKind = rk at hFrame
  cases hFrame with
  | unslottedCacheTop =>
      exact False.elim (hNotTop ⟨rfl, rfl⟩)
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      have hData : ErasedBindFrameData mod art caches closureCands
          (UnslottedFrame mod entry art caches closureCands)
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
        (CustomFrame := UnslottedFrame mod entry art caches closureCands)
        (fun h hExt => UnslottedFrame.mono h hExt) (st := st) hBody hResEr hData hValErased
  | cacheBind slotRef _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      exact generalFrameV2_cacheBind_return (fun h hExt => UnslottedFrame.mono h hExt)
        resolved accepted entryArgs owned admissible hBody hS hW
        (hR ▸ slotRef) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
        (hR ▸ a15) a16 a17 a19 a20 a21 a22 (hA ▸ amExt) tailStack hReturn
  | cacheNested slotRef _ _ _ _ gEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      exact generalFrameV2_cacheNested_return (fun h hExt => UnslottedFrame.mono h hExt)
        resolved accepted entryArgs owned admissible hBody hS hW
        (hR ▸ slotRef) gEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
        (hR ▸ a15) a16 a17 a19 a20 a21 a22 (hA ▸ amExt) tailStack hReturn
  | apply facts frame =>
      subst hS hW hA hR
      exact apply_frame_return (CustomFrame := UnslottedFrame mod entry art caches closureCands) accepted resolved
        tablesEq (fun facts _ _ _ _ frame => .apply facts frame) (fun h hExt => UnslottedFrame.mono h hExt)
        entryArgs owned admissible facts st hBody frame

/-- Top-level return handler for an unslotted `closedLazy` export:
when `st.body = .return x`, `st.sFrames = [.cache entry]`, and `st.restWasm = []`,
the target executes `directCall_return_top` returning `c` in `st.store` (pre-persist
runtime `st.rt`), while `Spec` persists `v` via `Spec.persistAt`. Either `Spec`
faults (`.inl (.sourceFault ...)`) or `Spec` completes in `srcRt` and `st.rt`
satisfies `UnslottedTopReturnOutcome` via `owned_cacheReturn_of_accepted`,
`genuineCaches_of_atTime`, and `same_of_persistAt`. -/
private theorem unslotted_cacheTop_return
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
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (miss : input.rt.globals.lookup entry = none)
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (UnslottedFrame mod entry art caches closureCands)
      budgetGuard input init am0 initial reuse)
    {x : FVarId}
    (hBody : st.body = .return x)
    (hSFrames : st.sFrames = [.cache entry])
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
        .inr ⟨.ret v, [.cache entry], st.rt⟩ := by
      rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, hNextEq, hSFrames]
    cases hWhole : Spec.deepLive st.rt.heap.size st.rt.heap v with
    | false =>
        have hFault2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inl (.goesWrong st.rt.trace) := by
          rw [show st.n + 2 = (st.n + 1) + 1 by omega, Spec.atTime, hAtRet1]
          simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, Bind.bind, Except.bind]
        exact ⟨.inl (.sourceFault (st.n + 2) st.rt.trace hFault2 rfl (.other hAtRet1 trivial))⟩
    | true =>
    cases hPers : Spec.persistAt st.rt.heap.size st.rt.heap v with
    | error err =>
        have hInv : err = .invalid := persistAt_error_invalid _ _ _ err hPers
        subst err
        have hFault2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inl (.goesWrong st.rt.trace) := by
          rw [show st.n + 2 = (st.n + 1) + 1 by omega, Spec.atTime, hAtRet1]
          simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, Bind.bind, Except.bind]
        exact ⟨.inl (.sourceFault (st.n + 2) st.rt.trace hFault2 rfl (.other hAtRet1 trivial))⟩
    | ok persisted =>
        let srcRt : Spec.Runtime .bits32 :=
          { st.rt with heap := persisted, globals := (entry, v) :: st.rt.globals }
        have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inr ⟨.ret v, [], srcRt⟩ := by
          rw [show st.n + 2 = (st.n + 1) + 1 by omega, Spec.atTime, hAtRet1]
          simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, srcRt,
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
          owned_cacheReturn_of_accepted accepted entryArgs owned admissible lazy miss hAtRet1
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
  · exact ⟨.inl (.sourceFault (st.n + 1) st.rt.trace hFault rfl .here)⟩

set_option maxHeartbeats 600000 in
/-- Complete step function for an unslotted `closedLazy` entry on the routed
pre-tail artifact `artN`: handles top-level `.cache entry` returns via
`unslotted_cacheTop_return`, and delegates every other step to `general_step`. -/
private theorem unslotted_step_observed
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
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolvedN : FirTalos.Concrete.resolveHostsIn reuse n = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (miss : input.rt.globals.lookup entry = none)
    (oracleRel : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (frugalOfGuard : budgetGuard → PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (o : DispatchObserver hostedServices mod (ClosureTables.ofModule n) reuse)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN (ClosureTables.ofModule n) hosts o.watched oracle tgt
        (cachedDeclarationNames mod.program) none
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)) := by
  classical
  dsimp only
  let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
  have hChecked : Spec.checkModule .bits32 mod = true := accepted.start.1
  intro st
  by_cases hTop : (∃ x, st.body = .return x) ∧ st.sFrames = [.cache entry] ∧ st.restWasm = []
  · obtain ⟨⟨x, hBody⟩, hSF, hWF⟩ := hTop
    exact unslotted_cacheTop_return accepted admissible entryArgs owned lazy miss st hBody hSF hWF
  · let ctxExt : HostedExternalCallContext mod entry artN (ClosureTables.ofModule n) hosts
        hostedServices oracle tgt (cachedDeclarationNames mod.program) none
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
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
      panicService := hostedServices_panicCoreReporterLaw mod _ tgt _
    }
    have hNotTopOfRet : ∀ x, st.body = .return x → ¬ (st.sFrames = [.cache entry] ∧ st.restWasm = []) := by
      intro x hBody hPair
      exact hTop ⟨⟨x, hBody⟩, hPair.1, hPair.2⟩
    let openCore : OpenStepCore mod entry artN (ClosureTables.ofModule n) hosts o.watched oracle tgt
        (cachedDeclarationNames mod.program) none
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse := {
      customFrameMono := fun h hExt => UnslottedFrame.mono h hExt
      internalFunc? := routed_internalFunc? hChecked hLower hValid reord.routed layout hAdaptN
      cachedCall := unslotted_coldCall_obligation hLower hValid reord.routed layout hAdaptN
        accepted admissible entryArgs owned
      externalCall := @externalCall_obligation_observed reuse mod entry artN (ClosureTables.ofModule n)
        hosts hostedServices oracle tgt (cachedDeclarationNames mod.program) none
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none) budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        accepted admissible resolvedN
        (fun h hExt => UnslottedFrame.mono h hExt) ctxExt o
      closureStep := closureSteps_of_ready
        (CustomFrame := UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none) accepted resolvedN
        rfl (fun facts _ _ _ _ frame => .apply facts frame)
        (fun h hExt => UnslottedFrame.mono h hExt) entryArgs owned admissible closures
        (applyFacts_of_routed hChecked hLower hValid reord.routed hAdaptN fun _ _ mem code some_ _ type kept =>
          routed_internalFuncEntry_of_nonNullary hChecked hLower hValid reord.routed layout hAdaptN mem code some_ type
            kept)
      internalCallFallback := unslotted_internalCallFallback_obligation hLower hValid reord.routed
        layout hAdaptN accepted admissible entryArgs owned
    }
    exact ⟨.inl (Classical.choice (general_step_with_customReturn artN accepted admissible resolvedN
      entryArgs owned openCore st (fun x hBody hFrame hRet =>
        unslotted_customFrameReturn_nonTop (art := artN) rfl accepted admissible resolvedN
          entryArgs owned st x hBody (hNotTopOfRet x hBody) hFrame hRet)))⟩

private theorem unslotted_step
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
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolvedN : FirTalos.Concrete.resolveHostsIn reuse n = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (miss : input.rt.globals.lookup entry = none)
    (oracleRel : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    (frugalOfGuard : budgetGuard → PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) oracle tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    let artN : HostedArtifact := ⟨n, mid, hAdaptN⟩
    ∀ (st : SimStateRel mod entry artN (ClosureTables.ofModule n) hosts hostedServices oracle tgt
        (cachedDeclarationNames mod.program) none
        (UnslottedFrame mod entry artN (cachedDeclarationNames mod.program) none)
        budgetGuard input init am0
        (entryFrame (initializeInstance artN init (hostedServices.externals tgt)) entryFn init)
        reuse),
      Nonempty (Sum (GeneralStepOutcome st) (UnslottedTopReturnOutcome st)) := by
  exact unslotted_step_observed (init := init) (am0 := am0) (entryFn := entryFn) art reord hLower hValid layout hAdaptN
    accepted closures admissible resolvedN entryArgs owned lazy miss oracleRel frugalOfGuard .original

/-! ## 4. Unslotted `closedLazy` Protocol Contract & Unified Non-Ground Consumer -/

/-- Prepare the lowered row and restored instance once for both simulation runs
of an unslotted `closedLazy` export (`entry ∉ instanceSlots art.artifact`). -/
private theorem unslotted_lazy_protocol
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (unslotted : entry ∉ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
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
  have uncached : entry ∉ cachedDeclarationNames mod.program := by
    intro hMem
    apply unslotted
    unfold instanceSlots
    rw [cacheDeclarationNames art.artifact, hostedArtifact_initializers_eq art.compiled,
      Array.mem_toList_iff]
    exact hMem
  have miss : input.rt.globals.lookup entry = none :=
    legal.entrySlot.resolve_right unslotted
  obtain ⟨n, r, order⟩ := reordered_of_compile_eq art lower
  obtain ⟨mid, adapted⟩ :=
    adapt_routed_of_compiled art accepted.start.1 m n lower order.routed
  let before : HostedArtifact := ⟨n, mid, adapted⟩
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
  have ready (oracle : Spec.ExternalOracle .bits32) (guard : Prop) :=
    mkInitialSimState_of_unslotted_lazy (art := before) (hosts := hosts) (services := hostedServices)
      (oracle := oracle) (tgt := tgt) (budgetGuard := guard)
      accepted found lazy nullary code repr miss mem lowered translated rfl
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
    let stepFn := unslotted_step (reuse := reuse) (budgetGuard := False)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted closures admissible resolved legal.args legal.owned lazy miss hostN (fun h => h.elim)
    obtain ⟨s, source, refines⟩ := general_refines_artifact_with_step before exp art.abi
      accepted admissible resolved selected hostedServices tgt
      (hostedServices_ordinaryTraps tgt) (hostedServices_trapPreservesTrace tgt)
      legalN relN imageN.initialReady st stepFn (runs b run)
    refine ⟨s, source, ?_⟩
    rw [tables] at refines
    cases b <;> cases s <;> first | exact refines | exact ⟨trivial, refines.2⟩
  · rintro ⟨within, _, host, frugal, small⟩ tr w ev run
    have hostN : PaidOracleRel mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using host.related.paid
    have budgetN : PaidFrugal mod (MemRel reuse (ClosureTables.ofModule n)) src tgt := by
      simpa [tables] using frugal.paid
    obtain ⟨st⟩ := ready src True
    let stepFn := unslotted_step (reuse := reuse) (budgetGuard := True)
      (init := init) (am0 := am) (entryFn := f) art order lower valid layout adapted
      accepted closures host.admissible resolved legal.args legal.owned lazy miss hostN (fun _ => budgetN)
    exact general_noExhaustion_with_step before exp accepted host.admissible resolved selected
      hostedServices tgt legal.trace legal.args legal.owned trivial within small
      imageN.initialReady st stepFn (runs _ run)

/-- **Unslotted nullary hosted contract (`compiled_meetsContract_of_closedLazy_unslotted`):**
Covers EVERY unslotted nullary export (`.simpleGround` or `.closedLazy`,
`entry ∉ instanceSlots art.artifact`), both void and non-void, across export
routing, self-tail elimination, and BOTH `Hosting` modes (`.frontier` and `.lists guard`). -/
theorem compiled_meetsContract_of_closedLazy_unslotted
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    (unslotted : entry ∉ instanceSlots art.artifact)
    (found : mod.program.findDecl? entry = some decl)
    (nullary : decl.params = #[])
    (lazy : (mod.metaOf entry).initClass = .simpleGround ∨
      (mod.metaOf entry).initClass = .closedLazy)
    (code : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  have both := unslotted_lazy_protocol art src tgt accepted closures admissible relatedHost
    unslotted found nullary lazy code repr
  exact FirTalos.ExportRoutingRefinement.compiled_meetsContract_of_protocol
    art src tgt (fun _ _ _ _ => True)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).1)
    (fun m pre lower valid layout input init legal start =>
      (both m pre lower valid layout input init legal start).2)

/-- **Unified hosted protocol contract (`compiled_meetsContract_of_all_nonGround`):**
Covers EVERY `Accepted` compiled export — regular, `closedLazy`, AND `simpleGround`;
void or non-void, slotted or unslotted, warm or cold, with or without self-tail
rewrites, across BOTH `Hosting` modes (`.frontier` and `.lists guard`) — with ZERO
extra side-conditions beyond `Contract.Correct`. -/
theorem compiled_meetsContract_of_all_nonGround
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (accepted : Accepted mod entry) (closures : ClosuresReady mod)
    (request : entry ∈ entries)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (relatedHost : PaidOracleRel mod
      (MemRel reuse (ClosureTables.ofModule art.artifact.symbolic)) src tgt)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    MeetsContract (hostedModelIn reuse hostedServices) art src tgt := by
  by_cases hReg : (mod.metaOf entry).initClass = .regular
  · exact compiled_meetsContract_of_protocol art src tgt accepted closures admissible
      relatedHost (.inl hReg)
  · by_cases hSlotted : entry ∈ instanceSlots art.artifact
    · exact compiled_meetsContract_of_protocol art src tgt accepted closures admissible
        relatedHost (.inr ⟨request, hSlotted⟩)
    · obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry art accepted
      cases empty : d.params.isEmpty with
      | false =>
          exact False.elim (hReg (regular_of_nonempty_params accepted found empty))
      | true =>
          have nullary : d.params = #[] := by simpa using empty
          obtain ⟨_, kind, _⟩ := accepted_nullary_entry_facts accepted found nullary
          exact compiled_meetsContract_of_closedLazy_unslotted art src tgt accepted closures
            admissible relatedHost hSlotted found nullary (kind.imp_right (·.1)) code repr

end FirTalos.HostedSteps
