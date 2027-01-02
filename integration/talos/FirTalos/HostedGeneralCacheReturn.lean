module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedGeneralClosureSteps
public import FirTalos.HostedGeneralFrameRelV2
public import FirTalos.HostedMemRel
public import FirTalos.HostedInstanceImage
public import FirTalos.HostedCacheRepublish
public import FirTalos.HostedCacheStep
import all FirTalos.HostedEntry
import all FirTalos.HostedReturn
import all FirTalos.HostedGeneralSimulation
import all FirTalos.HostedCacheRepublish
import all FirTalos.HostedCacheValues
import all FirTalos.HostedCacheStep
import all FirTalos.HostedCachePersist
import all Fir.Wasm.Lower

/-!
# General Hosted Simulation: Lazy Cache Return Obligations (`HostedGeneralCacheReturn.lean`)

Proves pure source-level `GenuineCaches` preservation along `Spec.atTime`
(`genuineCaches_of_atTime` / `genuineLift_of_atTime`) and discharges
`OpenStepObligations.customFrameReturn` for ALL THREE cache return shapes in
`GeneralFrameV2` (`cacheTop`, `cacheBind`, `cacheNested`), polymorphically over
`{reuse : FirTalos.Concrete.Hosting}` (both bump and free-list reuse hosts) directly against
`st.cachesRel : InstanceImage` and `st.heapRel : MemRel reuse`.

## Main Public Exports

1. **Pure Source `GenuineCaches` Preservation Along `Spec.atTime`:**
   - `genuineCaches_of_atTime`: for ANY `Accepted` program, `Admissible` oracle,
     and reachable step `n`, `GenuineCaches mod oracle s.rt` holds automatically
     (even across arbitrary nested `closedLazy` misses and external calls).
   - `genuineLift_of_atTime`: builds `SimStateRel.genuineLift` at any reached state
     for arbitrary `OpenSlots` (not restricted to `noSlots`).

2. **Real Cache Return Proofs (`{reuse : FirTalos.Concrete.Hosting}`, preserving `InstanceImage`, `MemRel reuse`, `WithinBudget`):**
   - `generalFrameV2_cacheTop_return`: top-level routed `closedLazy` export miss
     (`cachePublishProg` + `cacheReadRetProg` → `.topReturn`)
   - `generalFrameV2_cacheBind_return`: direct inline `closedLazy` call miss
     (`cachePublishProg` + `.globalGet` + `.localSet` → `.next`)
   - `generalFrameV2_cacheNested_return`: double-publication routed inline `closedLazy` call miss
     (inner wrapper `cachePublishProg` + `cacheReadRetProg`, then outer caller `cachePublishProg`
     via `persistAt_idempotent` + `.localSet` → `.next`)
   - `generalFrameV2_cacheFrame_return`: unified 3-way dispatcher discharging
     `OpenStepObligations.customFrameReturn` on all non-`erasedBind` `GeneralFrameV2` frames.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private bind_success from FirTalos.HostedEntry
open private return_adapted from FirTalos.HostedReturn
open private return_compiled from FirTalos.HostedReturn
open FirTalos.HostedSteps (PersistentPreserved)
open private return_frame_progress_or_fault binderNamesUnique_let_step
  from FirTalos.HostedGeneralSimulation
open private cacheSetStep_persistedLane from FirTalos.HostedCacheRepublish
open private cacheKey_eq_of_nodup lookup_cons_other from FirTalos.HostedCacheValues
open private cache_atTime_step cacheSetStep_preserves_globals
  cache_atomic_get cache_atomic_set cache_atomic_const_one from FirTalos.HostedCacheStep
open private persistAt_sameObjects heapBytes_persistAt from FirTalos.HostedCachePersist
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower

/-! ## 1. Pure Source `GenuineCaches` Preservation Along `Spec.atTime` -/

/-- Live persistent cells keep their liveness, persistence, and object payload.
Strictly weaker than `PersistentPreserved` (which requires identical `HeapCell`),
and satisfied by every `Spec.step` including admissible external calls. -/
private def WeakPersistentPreserved (h h' : Spec.Heap .bits32) : Prop :=
  ∀ (l : Spec.Location) (c : Spec.HeapCell .bits32),
    h[l]? = some c → c.live = true → c.persistent = true →
    ∃ d, h'[l]? = some d ∧ d.live = true ∧ d.persistent = true ∧ d.object = c.object

private theorem weakPersistentPreserved_refl (h : Spec.Heap .bits32) :
    WeakPersistentPreserved h h :=
  fun _ c hl live pers => ⟨c, hl, live, pers, rfl⟩

private theorem weakPersistentPreserved_of_persistentPreserved {h h' : Spec.Heap .bits32}
    (hP : PersistentPreserved h h') : WeakPersistentPreserved h h' :=
  fun l c hl live pers => ⟨c, hP l c hl live pers, live, pers, rfl⟩

private theorem weakPersistentPreserved_of_subgraph {h h' : Spec.Heap .bits32}
    (sg : Spec.Subgraph h h') : WeakPersistentPreserved h h' := by
  intro l c hl live pers
  obtain ⟨d, hd, liveD, persD⟩ := sg.perm l ⟨c, hl, live, pers⟩
  obtain ⟨c', hc', _, objEq, _⟩ := sg.back l d hd liveD
  rw [hl] at hc'; cases hc'
  exact ⟨d, hd, liveD, persD, objEq⟩

private theorem weakPersistentPreserved_of_marked {h h' : Spec.Heap .bits32}
    (mk : Spec.Marked h h') : WeakPersistentPreserved h h' := by
  intro l c hl live pers
  obtain ⟨d, hd, liveD, persD⟩ := mk.perm l ⟨c, hl, live, pers⟩
  obtain ⟨c', hc', _, objEq, _⟩ := mk.back l d hd liveD
  rw [hl] at hc'; cases hc'
  exact ⟨d, hd, liveD, persD, objEq⟩

private theorem weakPersistentPreserved_of_grows {h h' : Spec.Heap .bits32}
    (gr : Spec.Grows h h') : WeakPersistentPreserved h h' := by
  rcases gr with rfl | ⟨obj, rfl⟩
  · exact weakPersistentPreserved_refl _
  · intro l c hl live pers
    have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hl).1
    refine ⟨c, ?_, live, pers, rfl⟩
    simpa [Spec.alloc, Array.getElem?_push, hLt, Nat.ne_of_lt hLt] using hl

private theorem weakPersistentPreserved_setIfInBounds_of_nonPersistent
    {h : Spec.Heap .bits32} {l0 : Spec.Location} {c0 c1 : Spec.HeapCell .bits32}
    (at0 : h[l0]? = some c0) (nonPers : c0.persistent = false) :
    WeakPersistentPreserved h (h.setIfInBounds l0 c1) := by
  intro l c hl live pers
  have hNe : l0 ≠ l := by
    intro hEq; subst hEq; rw [at0] at hl; cases hl; rw [nonPers] at pers; cases pers
  refine ⟨c, ?_, live, pers, rfl⟩
  rw [Array.getElem?_setIfInBounds]
  simpa [hNe] using hl

private theorem persistent_not_opened {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} {o : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots o)
    {l : Spec.Location} {c : Spec.HeapCell .bits32}
    (hl : rt.heap[l]? = some c) (pers : c.persistent = true) (j : Nat) :
    o l j = false := by
  cases hO : o l j with
  | false => rfl
  | true =>
      obtain ⟨c', _, hc', hEx, _, _, _, _⟩ := own.opened l j hO
      rw [hl] at hc'; cases hc'
      simp [Spec.HeapCell.exclusive, pers] at hEx

private theorem same_of_weakPersistentPreserved
    {m : Spec.Module} {rt : Spec.Runtime .bits32}
    {roots : Spec.Roots} {o : Spec.OpenSlots}
    {h0 h2 : Spec.Heap .bits32} {v1 v2 : Spec.Value .bits32}
    (own : Spec.Ownership m rt roots o)
    (same : Same h0 rt.heap v1 v2)
    (rootPers : ∀ l, Spec.pointsTo v2 l → ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true)
    (pres : WeakPersistentPreserved rt.heap h2) :
    Same h0 h2 v1 v2 := by
  induction same with
  | erased => exact .erased
  | scalar s => exact .scalar s
  | tagged n p q => exact .tagged n p q
  | @heap i j c d hi hj livei livej shp children ih =>
      obtain ⟨c', hc', _, pers'⟩ := rootPers j rfl
      rw [hj] at hc'; cases hc'
      obtain ⟨d2, hd2, live2, _, objEq⟩ := pres j d hj livej pers'
      refine .heap hi hd2 livei live2 (by rw [objEq]; exact shp) ?_
      intro idx u w hu hw
      rw [objEq] at hw
      refine ih idx u w hu hw ?_
      intro child pt
      obtain ⟨rank, hGraph⟩ := own.graph
      have hClosed := persistent_not_opened own hj pers' idx
      obtain ⟨d', hd', liveD', _, persImp⟩ := hGraph j d idx w child hj livej hw hClosed pt
      exact ⟨d', hd', liveD', persImp pers'⟩

private theorem genuineCaches_of_weakPersistentPreserved
    {m : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {rt finalRt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots o)
    (caches : GenuineCaches m oracle rt)
    (globalsEq : finalRt.globals = rt.globals)
    (pres : WeakPersistentPreserved rt.heap finalRt.heap) :
    GenuineCaches m oracle finalRt := by
  intro g mem
  rw [globalsEq] at mem
  cases caches g mem with
  | run hNone hWF hSub hBeh hSame =>
      exact .run hNone hWF hSub hBeh
        (same_of_weakPersistentPreserved own hSame (own.global g mem) pres)

/-- Generalization of `genuineCaches_of_persistentPreserved` to arbitrary `OpenSlots`. -/
private theorem genuineCaches_of_persistentPreserved_any
    {m : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {rt finalRt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots o)
    (caches : GenuineCaches m oracle rt)
    (globalsEq : finalRt.globals = rt.globals)
    (pres : PersistentPreserved rt.heap finalRt.heap) :
    GenuineCaches m oracle finalRt :=
  genuineCaches_of_weakPersistentPreserved own caches globalsEq
    (weakPersistentPreserved_of_persistentPreserved pres)

private theorem observeAt_of_persistent
    {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots o) :
    ∀ (depth : Nat) (v : Spec.Value .bits32) (rank : Spec.Location → Nat),
      (∀ l c j u child, rt.heap[l]? = some c → c.live →
        c.object.fields[j]? = some u → o l j = false → Spec.pointsTo u child →
        ∃ d, rt.heap[child]? = some d ∧ d.live ∧ rank child < rank l ∧
          (c.persistent → d.persistent)) →
      (∀ l, Spec.pointsTo v l →
        ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true ∧ rank l < depth) →
      ∃ obs, Spec.observeAt depth rt.heap v = .ok obs := by
  intro depth
  induction depth with
  | zero =>
      intro v rank _ hP
      cases v with
      | erased => exact ⟨.erased, rfl⟩
      | scalar s => exact ⟨.scalar s, rfl⟩
      | object ref =>
          cases ref with
          | tagged n _ => exact ⟨.tagged n, rfl⟩
          | heap l =>
              obtain ⟨_, _, _, _, hLt⟩ := hP l rfl
              omega
  | succ d ih =>
      intro v rank hGraph hP
      cases v with
      | erased => exact ⟨.erased, rfl⟩
      | scalar s => exact ⟨.scalar s, rfl⟩
      | object ref =>
          cases ref with
          | tagged n _ => exact ⟨.tagged n, rfl⟩
          | heap l =>
              obtain ⟨c, hc, hLive, hPers, hRank⟩ := hP l rfl
              have hLiveOk : Spec.live rt.heap l = .ok c := by
                simp [Spec.live, Spec.need, Spec.ensure, hc, hLive,
                  Bind.bind, Except.bind, pure, Except.pure]
              have hFieldsOk : ∀ (xs : List (Spec.Value .bits32)),
                  (∀ u ∈ xs, ∃ j : Nat, c.object.fields[j]? = some u) →
                  ∃ ys, xs.mapM (Spec.observeAt d rt.heap) = .ok ys := by
                intro xs hSub
                induction xs with
                | nil => exact ⟨[], rfl⟩
                | cons u rest ihL =>
                    obtain ⟨j, hj⟩ := hSub u List.mem_cons_self
                    obtain ⟨y, hy⟩ := ih u rank hGraph (fun child pt => by
                      have hCl := persistent_not_opened own hc hPers j
                      obtain ⟨dc, hdc, hLiveD, hLtD, hPersD⟩ := hGraph l c j u child hc hLive hj hCl pt
                      exact ⟨dc, hdc, hLiveD, hPersD hPers, by omega⟩)
                    obtain ⟨ys, hys⟩ := ihL (fun u' hu' => hSub u' (List.mem_cons_of_mem _ hu'))
                    exact ⟨y :: ys, by simp [hy, hys, Bind.bind, Except.bind, pure, Except.pure]⟩
              rw [Spec.observeAt, hLiveOk]
              simp only [Bind.bind, Except.bind]
              cases hObj : c.object with
              | ctor ct =>
                  obtain ⟨ys, hys⟩ := hFieldsOk ct.objectFields.toList (fun u hu => by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                    have hj' : j < ct.objectFields.size := by simpa using hj
                    exact ⟨j, by simp [hObj, Spec.HeapObject.fields, Array.getElem?_eq_getElem hj']⟩)
                  exact ⟨.ctor ct.tag ys ct.usizeFields ct.scalarBytes,
                    by simp [hys, pure, Except.pure]⟩
              | array arr =>
                  obtain ⟨ys, hys⟩ := hFieldsOk arr.toList (fun u hu => by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
                    have hj' : j < arr.size := by simpa using hj
                    exact ⟨j, by simp [hObj, Spec.HeapObject.fields, Array.getElem?_eq_getElem hj']⟩)
                  exact ⟨.array ys, by simp [hys, pure, Except.pure]⟩
              | boxed s => exact ⟨_, rfl⟩
              | closure f _ _ => exact ⟨_, rfl⟩
              | string s => exact ⟨_, rfl⟩
              | natural n => exact ⟨_, rfl⟩
              | integer n => exact ⟨_, rfl⟩
              | byteArray bs => exact ⟨_, rfl⟩
              | «opaque» _ => exact ⟨_, rfl⟩

private theorem rank_lt_size_of_persistent
    {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    (own : Spec.Ownership m rt roots o) :
    ∃ rank : Spec.Location → Nat,
      (∀ l c j u child, rt.heap[l]? = some c → c.live →
        c.object.fields[j]? = some u → o l j = false → Spec.pointsTo u child →
        ∃ d, rt.heap[child]? = some d ∧ d.live ∧ rank child < rank l ∧
          (c.persistent → d.persistent)) ∧
      (∀ l c, rt.heap[l]? = some c → c.live = true → c.persistent = true → rank l < rt.heap.size) := by
  obtain ⟨rank0, hGraph0⟩ := own.graph
  let rank : Spec.Location → Nat := fun l =>
    (List.range rt.heap.size).countP fun k =>
      decide (k < rt.heap.size ∧ ∃ c, rt.heap[k]? = some c ∧ c.live = true ∧ rank0 k < rank0 l)
  -- Simpler: use `own.maintained.bounded` directly!
  obtain ⟨rank, hOrd, hLt⟩ := own.maintained.bounded
  refine ⟨rank, ?_, ?_⟩
  · intro l c j u child hl hLive hj hClosed pt
    obtain ⟨rank0, hGraph0⟩ := own.graph
    obtain ⟨d, hd, hLiveD, _, hPersImp⟩ := hGraph0 l c j u child hl hLive hj hClosed pt
    have hOrdEdge := hOrd l c j u child hl hLive hj hClosed pt
    exact ⟨d, hd, hLiveD, hOrdEdge.1, hPersImp⟩
  · intro l c hl hLive _
    exact hLt l ⟨c, hl, hLive⟩

private theorem observe_and_same_of_persistent
    {m : Spec.Module} {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {o : Spec.OpenSlots}
    {v : Spec.Value .bits32}
    (own : Spec.Ownership m rt roots o)
    (rootPers : ∀ l, Spec.pointsTo v l → ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true) :
    (∃ obs, Spec.observe rt.heap v = .ok obs) ∧ Same rt.heap rt.heap v v ∧
      Spec.deepLive rt.heap.size rt.heap v = true := by
  obtain ⟨rank, hGraph, hBound⟩ := rank_lt_size_of_persistent own
  have hObs : ∃ obs, Spec.observe rt.heap v = .ok obs := by
    unfold Spec.observe
    exact observeAt_of_persistent own rt.heap.size v rank hGraph (fun l pt => by
      obtain ⟨c, hc, hLive, hPers⟩ := rootPers l pt
      exact ⟨c, hc, hLive, hPers, hBound l c hc hLive hPers⟩)
  have hSame : ∀ (d : Nat) (u : Spec.Value .bits32),
      (∀ l, Spec.pointsTo u l →
        ∃ c, rt.heap[l]? = some c ∧ c.live = true ∧ c.persistent = true ∧ rank l < d) →
      Same rt.heap rt.heap u u := by
    intro d
    induction d with
    | zero =>
        intro u hU
        cases u with
        | erased => exact .erased
        | scalar s => exact .scalar s
        | object ref =>
            cases ref with
            | tagged n p => exact .tagged n p p
            | heap l => obtain ⟨_, _, _, _, hLt⟩ := hU l rfl; omega
    | succ d ih =>
        intro u hU
        cases u with
        | erased => exact .erased
        | scalar s => exact .scalar s
        | object ref =>
            cases ref with
            | tagged n p => exact .tagged n p p
            | heap l =>
                obtain ⟨c, hc, hLive, hPers, hRank⟩ := hU l rfl
                refine .heap hc hc hLive hLive rfl ?_
                intro idx x y hx hy
                rw [hx] at hy; cases hy
                refine ih x (fun child pt => ?_)
                have hCl := persistent_not_opened own hc hPers idx
                obtain ⟨dc, hdc, hLiveD, hLtD, hPersD⟩ := hGraph l c idx x child hc hLive hx hCl pt
                exact ⟨dc, hdc, hLiveD, hPersD hPers, by omega⟩
  exact ⟨hObs, hSame rt.heap.size v (fun l pt => by
    obtain ⟨c, hc, hLive, hPers⟩ := rootPers l pt
    exact ⟨c, hc, hLive, hPers, hBound l c hc hLive hPers⟩), own.deepLive fun l pt => by
      obtain ⟨c, hc, hLive, hPers⟩ := rootPers l pt
      exact ⟨⟨c, hc, hLive⟩, persistent_not_opened own hc hPers⟩⟩

private theorem external_shift_trace
    {oracle : Spec.ExternalOracle .bits32} {req : Spec.Request .bits32}
    {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (hExt : Spec.external oracle req rt = .ok (rt', v)) :
    ∃ trTail, rt'.trace = rt.trace ++ trTail ∧
      rt'.globals = rt.globals ∧
      ∀ baseTr : Array (Spec.Event .bits32),
        Spec.external oracle req { rt with trace := baseTr } =
          .ok ({ rt' with trace := baseTr ++ trTail }, v) := by
  have typed := Spec.external_typed (by rw [hExt]; exact nofun)
  have alive := Spec.external_live (by rw [hExt]; exact nofun)
  have ran : ∀ baseTr : Array (Spec.Event .bits32),
      Spec.external oracle req { rt with trace := baseTr } =
        Spec.ask oracle req { rt with trace := baseTr } := fun _ => Spec.external_ask typed alive
  simp only [ran]
  rw [Spec.external_ask typed alive] at hExt
  unfold Spec.ask at hExt ⊢
  by_cases hP : Spec.isPanicCore req.name req.attr = true
  · simp only [hP, ↓reduceIte] at hExt ⊢
    obtain ⟨reply, hRep, hExt⟩ := bind_success hExt
    have hRep' : ∀ baseTr : Array (Spec.Event .bits32),
        Spec.reportPanic req { rt with trace := baseTr } = .ok reply := fun _ => hRep
    cases reply with
    | refuse _ => simp [throw, throwThe, MonadExceptOf.throw] at hExt
    | panic _ => simp [throw, throwThe, MonadExceptOf.throw] at hExt
    | ok u h w report =>
        obtain ⟨val, hVal, hExt⟩ := bind_success hExt
        obtain ⟨_, hSz, hExt⟩ := bind_success hExt
        by_cases hPub : (!req.publicIO) = true
        · simp only [hPub, ↓reduceIte] at hExt
          obtain ⟨_, hPriv, hExt⟩ := bind_success hExt
          obtain ⟨argsObs, hArgsObs, hExt⟩ := bind_success hExt
          obtain ⟨valObs, hValObs, hExt⟩ := bind_success hExt
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hExt
          obtain ⟨rfl, rfl⟩ := hExt
          let ev : Spec.Event .bits32 := Spec.Event.mk req.name argsObs valObs w report
          refine ⟨#[ev], by simp [ev], rfl, fun baseTr => ?_⟩
          simp only [Bind.bind, Except.bind, hRep' baseTr, hVal, hSz, hPub, ↓reduceIte, hPriv,
            hArgsObs, hValObs, pure, Except.pure, Array.push_eq_append, ev]
        · simp only [hPub, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨argsObs, hArgsObs, hExt⟩ := bind_success hExt
          obtain ⟨valObs, hValObs, hExt⟩ := bind_success hExt
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hExt
          obtain ⟨rfl, rfl⟩ := hExt
          let ev : Spec.Event .bits32 := Spec.Event.mk req.name argsObs valObs w report
          refine ⟨#[ev], by simp [ev], rfl, fun baseTr => ?_⟩
          simp only [Bind.bind, Except.bind, hRep' baseTr, hVal, hSz, hPub, Bool.false_eq_true,
            ↓reduceIte, hArgsObs, hValObs, pure, Except.pure, Array.push_eq_append, ev]
  · simp only [hP, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hExt ⊢
    cases hResp : oracle req rt.heap rt.world with
    | refuse _ => simp [hResp, throw, throwThe, MonadExceptOf.throw] at hExt
    | panic _ => simp [hResp, throw, throwThe, MonadExceptOf.throw] at hExt
    | ok u h w report =>
        simp only [hResp] at hExt ⊢
        obtain ⟨val, hVal, hExt⟩ := bind_success hExt
        obtain ⟨_, hSz, hExt⟩ := bind_success hExt
        by_cases hPub : (!req.publicIO) = true
        · simp only [hPub, ↓reduceIte] at hExt
          obtain ⟨_, hPriv, hExt⟩ := bind_success hExt
          obtain ⟨argsObs, hArgsObs, hExt⟩ := bind_success hExt
          obtain ⟨valObs, hValObs, hExt⟩ := bind_success hExt
          simp only [Except.ok.injEq, Prod.mk.injEq] at hExt
          obtain ⟨rfl, rfl⟩ := hExt
          let ev : Spec.Event .bits32 := Spec.Event.mk req.name argsObs valObs w report
          refine ⟨#[ev], by simp [ev], rfl, fun baseTr => ?_⟩
          simp only [hVal, hSz, hPub, ↓reduceIte, hPriv,
            hArgsObs, hValObs, Array.push_eq_append, ev]
        · simp only [hPub, Bool.false_eq_true, ↓reduceIte] at hExt
          obtain ⟨argsObs, hArgsObs, hExt⟩ := bind_success hExt
          obtain ⟨valObs, hValObs, hExt⟩ := bind_success hExt
          simp only [Except.ok.injEq, Prod.mk.injEq] at hExt
          obtain ⟨rfl, rfl⟩ := hExt
          let ev : Spec.Event .bits32 := Spec.Event.mk req.name argsObs valObs w report
          refine ⟨#[ev], by simp [ev], rfl, fun baseTr => ?_⟩
          simp only [hVal, hSz, hPub, Bool.false_eq_true, ↓reduceIte,
            hArgsObs, hValObs, Array.push_eq_append, ev]

private inductive AdvanceFrameShape (ctrl : Spec.Control .bits32)
    (rt rt' : Spec.Runtime .bits32) (inner inner' : List (Spec.Frame .bits32)) : Prop where
  | same :
      inner' = inner →
      rt'.globals = rt.globals →
      (∀ v mode, ctrl ≠ .ret v mode) →
      AdvanceFrameShape ctrl rt rt' inner inner'
  | push (fr : Spec.Frame .bits32) :
      inner' = fr :: inner →
      rt'.globals = rt.globals →
      (∀ v mode, ctrl ≠ .ret v mode) →
      (∀ n k ns e xs, fr ≠ .init n k ns e xs) →
      (∀ cName, fr = .cache cName → ctrl = .call cName #[] ∧ rt.globals.lookup cName = none) →
      AdvanceFrameShape ctrl rt rt' inner inner'
  | pop (fr : Spec.Frame .bits32) :
      inner = fr :: inner' →
      (∃ v mode, ctrl = .ret v mode) →
      ((∀ cName, fr ≠ .cache cName) → rt'.globals = rt.globals) →
      AdvanceFrameShape ctrl rt rt' inner inner'

private theorem evalLet_strip_frames_trace
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {k : Spec.Code}
    {inner outer frames' : List (Spec.Frame .bits32)}
    {rt rt' : Spec.Runtime .bits32} {ctrl' : Spec.Control .bits32}
    (hRun : Spec.evalLet m policy ⟨.code sc (.let d k), inner ++ outer, rt⟩ sc d k =
      .ok ⟨ctrl', frames', rt'⟩) :
    ∃ inner',
      frames' = inner' ++ outer ∧
      rt'.trace = rt.trace ∧
      AdvanceFrameShape (.code sc (.let d k)) rt rt' inner inner' ∧
      (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
      ∀ baseTr : Array (Spec.Event .bits32),
        Spec.evalLet m policy ⟨.code sc (.let d k), inner, { rt with trace := baseTr }⟩ sc d k =
          .ok ⟨ctrl', inner', { rt' with trace := baseTr }⟩ := by
  unfold Spec.evalLet at hRun
  obtain ⟨t, hT, hRun⟩ := bind_success hRun
  have hCont : ∀ {h1 : Spec.Heap .bits32} {v1 : Spec.Value .bits32},
      Spec.continueLet ⟨.code sc (.let d k), inner ++ outer, { rt with heap := h1 }⟩ sc d.fvarId t k v1 =
        .ok ⟨ctrl', frames', rt'⟩ →
      ∃ inner',
        frames' = inner' ++ outer ∧
        rt'.trace = rt.trace ∧
        AdvanceFrameShape (.code sc (.let d k)) rt rt' inner inner' ∧
        (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
        ∀ baseTr,
          Spec.continueLet ⟨.code sc (.let d k), inner, { rt with heap := h1, trace := baseTr }⟩ sc d.fvarId t k v1 =
            .ok ⟨ctrl', inner', { rt' with trace := baseTr }⟩ := by
    intro h1 v1 hCL
    unfold Spec.continueLet at hCL
    obtain ⟨v', hChk, hCL⟩ := bind_success hCL
    simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hCL
    obtain ⟨rfl, rfl, rfl⟩ := hCL
    refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
      (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
    simp [Spec.continueLet, hChk, Bind.bind, Except.bind, pure, Except.pure]
  cases hV : d.value with
  | fap f args =>
      simp only [hV] at hRun
      obtain ⟨vs, hVs, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
      obtain ⟨rfl, rfl, rfl⟩ := hRun
      refine ⟨.bind sc d.fvarId t k :: inner, rfl, rfl,
        .push _ rfl rfl (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) (fun _ h => nomatch h),
        (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
      simp [Spec.evalLet, hT, hV, hVs, Bind.bind, Except.bind, pure, Except.pure]
  | fvar f args =>
      simp only [hV] at hRun
      obtain ⟨fnVal, hFnV, hRun⟩ := bind_success hRun
      obtain ⟨vs, hVs, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
      obtain ⟨rfl, rfl, rfl⟩ := hRun
      refine ⟨.bind sc d.fvarId t k :: inner, rfl, rfl,
        .push _ rfl rfl (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) (fun _ h => nomatch h),
        (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
      simp [Spec.evalLet, hT, hV, hFnV, hVs, Bind.bind, Except.bind, pure, Except.pure]
  | proj _ _ h => nomatch h
  | const _ _ h => nomatch h
  | reset _ _ | reuse _ _ _ _ =>
      simp [hV, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
  | lit litVal =>
      simp only [hV] at hRun
      obtain ⟨⟨h1, v1⟩, hL, hCL⟩ := bind_success hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hCL
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, hL, Bind.bind, Except.bind]
      exact hCLShift baseTr
  | erased =>
      simp only [hV, pure, Except.pure, Bind.bind, Except.bind] at hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, pure, Except.pure, Bind.bind, Except.bind]
      exact hCLShift baseTr
  | ctor info args =>
      simp only [hV] at hRun
      obtain ⟨_, hEn, hRun⟩ := bind_success hRun
      by_cases hRef : info.isRef = true
      · simp only [hRef, ↓reduceIte] at hRun
        obtain ⟨vs, hVs, hRun⟩ := bind_success hRun
        simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
        obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
        refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
        simp only [Spec.evalLet, hT, hV, hEn, hRef, ↓reduceIte, hVs, pure, Except.pure, Bind.bind, Except.bind]
        exact hCLShift baseTr
      · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hRun
        obtain ⟨tv, hTv, hRun⟩ := bind_success hRun
        simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
        obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
        refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
        simp only [Spec.evalLet, hT, hV, hEn, hRef, Bool.false_eq_true, ↓reduceIte, hTv,
          pure, Except.pure, Bind.bind, Except.bind]
        exact hCLShift baseTr
  | oproj i x =>
      simp only [hV] at hRun
      obtain ⟨v, hX, hRun⟩ := bind_success hRun
      obtain ⟨ct, hCt, hRun⟩ := bind_success hRun
      obtain ⟨v1, hP, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, hX, hCt, hP, pure, Except.pure, Bind.bind, Except.bind]
      exact hCLShift baseTr
  | uproj i x =>
      simp only [hV] at hRun
      obtain ⟨v, hX, hRun⟩ := bind_success hRun
      obtain ⟨ct, hCt, hRun⟩ := bind_success hRun
      obtain ⟨j, hJ, hRun⟩ := bind_success hRun
      obtain ⟨optU, hOpt, hRun⟩ := bind_success hRun
      obtain ⟨u, hU, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, hX, hCt, hJ, hOpt, hU, pure, Except.pure, Bind.bind, Except.bind]
      exact hCLShift baseTr
  | sproj n off x =>
      simp only [hV] at hRun
      cases t with
      | scalar ty =>
          obtain ⟨v, hX, hRun⟩ := bind_success hRun
          obtain ⟨ct, hCt, hRun⟩ := bind_success hRun
          obtain ⟨sv, hRd, hRun⟩ := bind_success hRun
          simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
          obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
          refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
          simp only [Spec.evalLet, hT, hV, hX, hCt, hRd, pure, Except.pure, Bind.bind, Except.bind]
          exact hCLShift baseTr
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
  | box ty x =>
      simp only [hV] at hRun
      obtain ⟨v, hX, hRun⟩ := bind_success hRun
      cases v with
      | scalar sv =>
          obtain ⟨_, hEn, hRun⟩ := bind_success hRun
          by_cases hTag : sv.type.boxIsTagged .bits32 = true
          · simp only [hTag, ↓reduceIte] at hRun
            obtain ⟨tv, hTv, hRun⟩ := bind_success hRun
            simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
            obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
            refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
            simp only [Spec.evalLet, hT, hV, hX, hEn, hTag, ↓reduceIte, hTv,
              pure, Except.pure, Bind.bind, Except.bind]
            exact hCLShift baseTr
          · simp only [hTag, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hRun
            obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
            refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
            simp only [Spec.evalLet, hT, hV, hX, hEn, hTag, Bool.false_eq_true, ↓reduceIte,
              pure, Except.pure, Bind.bind, Except.bind]
            exact hCLShift baseTr
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
  | unbox x =>
      simp only [hV] at hRun
      cases t with
      | scalar ty =>
          obtain ⟨v, hX, hRun⟩ := bind_success hRun
          obtain ⟨sv, hU, hRun⟩ := bind_success hRun
          simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
          obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
          refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
          simp only [Spec.evalLet, hT, hV, hX, hU, pure, Except.pure, Bind.bind, Except.bind]
          exact hCLShift baseTr
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
  | isShared x =>
      simp only [hV] at hRun
      obtain ⟨v, hX, hRun⟩ := bind_success hRun
      obtain ⟨l, hLoc, hRun⟩ := bind_success hRun
      obtain ⟨c, hLive, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, hX, hLoc, hLive, pure, Except.pure, Bind.bind, Except.bind]
      exact hCLShift baseTr
  | pap f args =>
      simp only [hV] at hRun
      obtain ⟨dF, hDF, hRun⟩ := bind_success hRun
      obtain ⟨_, hEn, hRun⟩ := bind_success hRun
      obtain ⟨vs, hVs, hRun⟩ := bind_success hRun
      obtain ⟨_, hBP, hRun⟩ := bind_success hRun
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
      obtain ⟨inner', hFr, hTr, hSh, hNC, hCLShift⟩ := hCont hRun
      refine ⟨inner', hFr, hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.evalLet, hT, hV, hDF, hEn, hVs, hBP, pure, Except.pure, Bind.bind, Except.bind]
      exact hCLShift baseTr

private theorem advance_strip_frames_trace
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {ctrl ctrl' : Spec.Control .bits32}
    {inner outer frames' : List (Spec.Frame .bits32)}
    {rt rt' : Spec.Runtime .bits32}
    (hNonEmpty : ∀ v mode, ctrl = .ret v mode → inner ≠ [])
    (hNoInitCtrl : ∀ n0 rest0 e0 xs0, ctrl ≠ .«initialize» (n0 :: rest0) e0 xs0)
    (hNoInit : ∀ fr ∈ inner ++ outer, ∀ n k ns e xs, fr ≠ .init n k ns e xs)
    (hAdv : Spec.advance m policy oracle ⟨ctrl, inner ++ outer, rt⟩ = .ok (.inr ⟨ctrl', frames', rt'⟩)) :
    ∃ inner' trTail,
      frames' = inner' ++ outer ∧
      rt'.trace = rt.trace ++ trTail ∧
      AdvanceFrameShape ctrl rt rt' inner inner' ∧
      (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
      ∀ baseTr : Array (Spec.Event .bits32),
        Spec.advance m policy oracle ⟨ctrl, inner, { rt with trace := baseTr }⟩ =
          .ok (.inr ⟨ctrl', inner', { rt' with trace := baseTr ++ trTail }⟩) := by
  cases ctrl with
  | «initialize» ns e xs =>
      cases ns with
      | cons n0 rest0 => exact False.elim (hNoInitCtrl n0 rest0 e xs rfl)
      | nil =>
          simp only [Spec.advance, Spec.initNext, pure, Except.pure, Bind.bind, Except.bind,
            Except.ok.injEq, Sum.inr.injEq, Spec.State.mk.injEq] at hAdv
          obtain ⟨rfl, rfl, rfl⟩ := hAdv
          refine ⟨inner, #[], rfl, by simp, .same rfl rfl (fun _ _ h => nomatch h),
            (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
          simp [Spec.advance, Spec.initNext, pure, Except.pure, Bind.bind, Except.bind]
  | call f xs =>
      unfold Spec.advance at hAdv; dsimp only at hAdv
      obtain ⟨sN, hInv, hEq⟩ := bind_success hAdv
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
      subst sN
      unfold Spec.invoke at hInv
      obtain ⟨d, hD, hInv⟩ := bind_success hInv
      obtain ⟨env, hEnv, hInv⟩ := bind_success hInv
      obtain ⟨res, hRes, hInv⟩ := bind_success hInv
      have hBodyStrip : ∀ (inner0 : List (Spec.Frame .bits32)),
          ((match d.value with
           | .code body =>
               pure (Spec.State.mk (.code { env, result := some res } body) (inner0 ++ outer) rt)
           | .extern attr => do
               let args' ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
               let req := Spec.Request.mk f d.params res args' (m.metaOf f).publicIO attr (m.metaOf f).resultMode
               let x ← Spec.external oracle req rt
               return Spec.State.mk (.ret x.2 (m.metaOf f).resultMode) (inner0 ++ outer) x.1) :
            Spec.Exec (Spec.State .bits32)) = .ok ⟨ctrl', frames', rt'⟩ →
          ∃ trTail,
            frames' = inner0 ++ outer ∧
            rt'.trace = rt.trace ++ trTail ∧
            rt'.globals = rt.globals ∧
            (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
            ∀ baseTr,
              ((match d.value with
               | .code body =>
                   pure (Spec.State.mk (.code { env, result := some res } body) inner0 { rt with trace := baseTr })
               | .extern attr => do
                   let args' ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
                   let req := Spec.Request.mk f d.params res args' (m.metaOf f).publicIO attr (m.metaOf f).resultMode
                   let x ← Spec.external oracle req { rt with trace := baseTr }
                   return Spec.State.mk (.ret x.2 (m.metaOf f).resultMode) inner0 x.1) :
                Spec.Exec (Spec.State .bits32)) =
                .ok ⟨ctrl', inner0, { rt' with trace := baseTr ++ trTail }⟩ := by
        intro inner0 hM
        cases hDV : d.value with
        | code body =>
            simp only [hDV, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hM ⊢
            obtain ⟨rfl, rfl, rfl⟩ := hM
            exact ⟨#[], rfl, by simp, rfl, (fun _ _ _ _ h => nomatch h), fun _ => by simp⟩
        | extern attr =>
            simp only [hDV] at hM ⊢
            obtain ⟨args', hArgs', hM⟩ := bind_success hM
            obtain ⟨⟨rt1, v⟩, hExt, hM⟩ := bind_success hM
            simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hM
            obtain ⟨rfl, rfl, rfl⟩ := hM
            obtain ⟨trTail, hTrEq, hGlEq, hExtShift⟩ := external_shift_trace hExt
            refine ⟨trTail, rfl, hTrEq, hGlEq, (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
            simp only [Bind.bind, Except.bind, hArgs', hExtShift baseTr, pure, Except.pure]
      cases hIC : (m.metaOf f).initClass with
      | regular =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, hInv⟩ := bind_success hInv
          obtain ⟨trTail, hFr, hTr, hGl, hNC, hRun⟩ := hBodyStrip inner hInv
          refine ⟨inner, trTail, hFr, hTr, .same rfl hGl (fun _ _ h => nomatch h), hNC, fun baseTr => ?_⟩
          simp only [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, Bind.bind, Except.bind, pure, Except.pure]
          exact congrArg (Except.map Sum.inr) (hRun baseTr)
      | simpleGround =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, hInv⟩ := bind_success hInv
          cases hLook : rt.globals.lookup f with
          | some v =>
              simp only [hLook, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hInv
              obtain ⟨rfl, rfl, rfl⟩ := hInv
              refine ⟨inner, #[], rfl, by simp, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, hLook,
                Bind.bind, Except.bind, pure, Except.pure]
          | none =>
              simp only [hLook] at hInv
              have hXsEmpty : xs = #[] := by
                have hB := Spec.ensure_ok hEn
                exact Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty_iff_size_eq_zero] using hB)
              obtain ⟨trTail, hFr, hTr, hGl, hNC, hRun⟩ := hBodyStrip (.cache f :: inner) hInv
              refine ⟨.cache f :: inner, trTail, hFr, hTr,
                .push (.cache f) rfl hGl (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
                  (fun cName hc => by cases hc; exact ⟨by rw [hXsEmpty], hLook⟩),
                hNC, fun baseTr => ?_⟩
              simp only [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, hLook,
                pure, Except.pure, Bind.bind, Except.bind]
              exact congrArg (Except.map Sum.inr) (hRun baseTr)
      | closedLazy =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, hInv⟩ := bind_success hInv
          cases hLook : rt.globals.lookup f with
          | some v =>
              simp only [hLook, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hInv
              obtain ⟨rfl, rfl, rfl⟩ := hInv
              refine ⟨inner, #[], rfl, by simp, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, hLook,
                Bind.bind, Except.bind, pure, Except.pure]
          | none =>
              have hNotIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := rfl
              simp only [hLook, hNotIo, Bool.false_eq_true, ↓reduceIte] at hInv
              obtain ⟨_, hEn2, hInv⟩ := bind_success hInv
              have hEager : (!(m.metaOf f).eager) = true := by
                have hB := Spec.ensure_ok hEn2
                cases hF1 : inner ++ outer with
                | nil => simpa [hF1] using hB
                | cons fr _ =>
                    cases fr with
                    | init n k ns e xs =>
                        exact False.elim (hNoInit _ (by rw [hF1]; exact List.mem_cons_self) n k ns e xs rfl)
                    | _ => simpa [hF1] using hB
              have hXsEmpty : xs = #[] := by
                have hB := Spec.ensure_ok hEn
                exact Array.eq_empty_of_size_eq_zero (by simpa [Array.isEmpty_iff_size_eq_zero] using hB)
              obtain ⟨trTail, hFr, hTr, hGl, hNC, hRun⟩ := hBodyStrip (.cache f :: inner) hInv
              refine ⟨.cache f :: inner, trTail, hFr, hTr,
                .push (.cache f) rfl hGl (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
                  (fun cName hc => by cases hc; exact ⟨by rw [hXsEmpty], hLook⟩),
                hNC, fun baseTr => ?_⟩
              have hEnT : Spec.ensure .fir true = .ok () := rfl
              simp only [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, hLook, hNotIo,
                Bool.false_eq_true, ↓reduceIte, hEager, Bool.true_or, hEnT,
                pure, Except.pure, Bind.bind, Except.bind]
              have hR := hRun baseTr
              simp only [pure, Except.pure, Bind.bind, Except.bind] at hR
              cases hDV : d.value with
              | code _ => simp only [hDV] at hR ⊢; exact congrArg (Except.map Sum.inr) hR
              | extern _ => simp only [hDV] at hR ⊢; rw [hR]
      | ioInit =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, hInv⟩ := bind_success hInv
          cases hLook : rt.globals.lookup f with
          | some v =>
              simp only [hLook, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hInv
              obtain ⟨rfl, rfl, rfl⟩ := hInv
              refine ⟨inner, #[], rfl, by simp, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hEn, hLook,
                Bind.bind, Except.bind, pure, Except.pure]
          | none =>
              have hIsIo : (DeclInitClass.ioInit == DeclInitClass.ioInit) = true := rfl
              simp [hLook, hIsIo, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hInv
      | initEffect =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, hInv⟩ := bind_success hInv
          have hArgs : (!xs.isEmpty) = true := by
            have hB := Spec.ensure_ok hEn
            cases hF1 : inner ++ outer with
            | nil => simpa [hF1] using hB
            | cons fr _ =>
                cases fr with
                | init n k ns e xs =>
                    exact False.elim (hNoInit _ (by rw [hF1]; exact List.mem_cons_self) n k ns e xs rfl)
                | _ => simpa [hF1] using hB
          obtain ⟨trTail, hFr, hTr, hGl, hNC, hRun⟩ := hBodyStrip inner hInv
          refine ⟨inner, trTail, hFr, hTr, .same rfl hGl (fun _ _ h => nomatch h), hNC, fun baseTr => ?_⟩
          have hEnT : Spec.ensure .fir true = .ok () := rfl
          simp only [Spec.advance, Spec.invoke, hD, hEnv, hRes, hIC, hArgs, Bool.or_true, hEnT,
            Bind.bind, Except.bind, pure, Except.pure]
          exact congrArg (Except.map Sum.inr) (hRun baseTr)
      | moduleInit =>
          simp only [hIC] at hInv
          obtain ⟨_, hEn, _⟩ := bind_success hInv
          cases hF1 : inner ++ outer with
          | nil => simp [hF1, Spec.ensure] at hEn
          | cons fr _ =>
              cases fr with
              | init n k ns e xs =>
                  exact False.elim (hNoInit _ (by rw [hF1]; exact List.mem_cons_self) n k ns e xs rfl)
              | _ => simp [hF1, Spec.ensure] at hEn
  | apply v xs =>
      unfold Spec.advance at hAdv; dsimp only at hAdv
      obtain ⟨sN, hApp, hEq⟩ := bind_success hAdv
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
      subst sN
      unfold Spec.applyClosure at hApp
      obtain ⟨i, hI, hApp⟩ := bind_success hApp
      obtain ⟨c, hC, hApp⟩ := bind_success hApp
      cases hObj : c.object with
      | closure f arity fixed =>
          simp only [hObj] at hApp
          obtain ⟨d1, hE1, hApp⟩ := bind_success hApp
          obtain ⟨_, hE2, hApp⟩ := bind_success hApp
          obtain ⟨_, hE3, hApp⟩ := bind_success hApp
          have hAppTail : ∀ (hH : Spec.Heap .bits32),
              ((if (fixed ++ xs).size < arity then
                  pure (Spec.State.mk (.ret (Spec.alloc hH (.closure f arity (fixed ++ xs))).2) (inner ++ outer)
                    { rt with heap := (Spec.alloc hH (.closure f arity (fixed ++ xs))).1 })
                else
                  let rem := if arity < (fixed ++ xs).size then
                    .apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: (inner ++ outer)
                  else inner ++ outer
                  pure (Spec.State.mk (.call f ((fixed ++ xs).extract 0 arity)) rem { rt with heap := hH })) :
                Spec.Exec (Spec.State .bits32)) = .ok ⟨ctrl', frames', rt'⟩ →
              ∃ inner', frames' = inner' ++ outer ∧ rt'.trace = rt.trace ∧
                AdvanceFrameShape (.apply v xs) rt rt' inner inner' ∧
                (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
                ∀ baseTr : Array (Spec.Event .bits32),
                  ((if (fixed ++ xs).size < arity then
                      pure (Spec.State.mk (.ret (Spec.alloc hH (.closure f arity (fixed ++ xs))).2) inner
                        { rt with heap := (Spec.alloc hH (.closure f arity (fixed ++ xs))).1, trace := baseTr })
                    else
                      let rem := if arity < (fixed ++ xs).size then
                        .apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: inner
                      else inner
                      pure (Spec.State.mk (.call f ((fixed ++ xs).extract 0 arity)) rem
                        { rt with heap := hH, trace := baseTr })) :
                    Spec.Exec (Spec.State .bits32)) = .ok ⟨ctrl', inner', { rt' with trace := baseTr }⟩ := by
            intro hH hB
            by_cases hLt : (fixed ++ xs).size < arity
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hB
              obtain ⟨rfl, rfl, rfl⟩ := hB
              refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp only [hLt, ↓reduceIte]; rfl
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                Spec.State.mk.injEq] at hB
              by_cases hGt : arity < (fixed ++ xs).size
              · simp only [hGt, ↓reduceIte] at hB
                obtain ⟨rfl, rfl, rfl⟩ := hB
                refine ⟨.apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: inner, rfl, rfl,
                  .push _ rfl rfl (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) (fun _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp only [hLt, hGt, ↓reduceIte]; rfl
              · simp only [hGt, ↓reduceIte] at hB
                obtain ⟨rfl, rfl, rfl⟩ := hB
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp only [hLt, hGt, ↓reduceIte]; rfl
          by_cases hExcl : c.exclusive = true
          · simp only [hExcl, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hApp
            obtain ⟨inner', hFr, hTr, hSh, hNC, hShift⟩ := hAppTail _ hApp
            refine ⟨inner', #[], hFr, by simpa using hTr, hSh, hNC, fun baseTr => ?_⟩
            simp only [Spec.advance, Spec.applyClosure, hI, hC, hObj, hE1, hE2, hE3, hExcl,
              ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Array.append_empty]
            have hS := hShift baseTr
            simp only [pure, Except.pure] at hS
            rw [hS]
          · simp only [hExcl, Bool.false_eq_true, ↓reduceIte] at hApp
            obtain ⟨h1, hRet, hApp⟩ := bind_success hApp
            obtain ⟨h2, hRel, hApp⟩ := bind_success hApp
            obtain ⟨inner', hFr, hTr, hSh, hNC, hShift⟩ := hAppTail h2 hApp
            refine ⟨inner', #[], hFr, by simpa using hTr, hSh, hNC, fun baseTr => ?_⟩
            simp only [Spec.advance, Spec.applyClosure, hI, hC, hObj, hE1, hE2, hE3, hExcl,
              Bool.false_eq_true, ↓reduceIte, hRet, hRel, pure, Except.pure, Bind.bind, Except.bind,
              Array.append_empty]
            have hS := hShift baseTr
            simp only [pure, Except.pure] at hS
            rw [hS]
      | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
  | code sc body =>
      unfold Spec.advance at hAdv; dsimp only at hAdv
      obtain ⟨sN, hRun, hEq⟩ := bind_success hAdv
      simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
      subst sN
      have hCodeStep :
          ∃ inner', frames' = inner' ++ outer ∧ rt'.trace = rt.trace ∧
            AdvanceFrameShape (.code sc body) rt rt' inner inner' ∧
            (∀ n0 rest0 e0 xs0, ctrl' ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
            ∀ baseTr,
              Spec.runCode m policy ⟨.code sc body, inner, { rt with trace := baseTr }⟩ sc body =
                .ok ⟨ctrl', inner', { rt' with trace := baseTr }⟩ := by
        cases body with
        | «let» d k =>
            exact evalLet_strip_frames_trace hRun
        | «fun» _ _ h => nomatch h
        | jp d k =>
            unfold Spec.runCode at hRun
            simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
            obtain ⟨rfl, rfl, rfl⟩ := hRun
            exact ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
              (fun _ _ _ _ h => nomatch h), fun _ => rfl⟩
        | jmp j xs =>
            unfold Spec.runCode at hRun
            obtain ⟨jc, hJc, hRun⟩ := bind_success hRun
            obtain ⟨vs, hVs, hRun⟩ := bind_success hRun
            obtain ⟨env, hEnv, hRun⟩ := bind_success hRun
            simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
            obtain ⟨rfl, rfl, rfl⟩ := hRun
            refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
              (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
            simp [Spec.runCode, hJc, hVs, hEnv, Bind.bind, Except.bind, pure, Except.pure]
        | cases cs =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            obtain ⟨tag, hTag, hRun⟩ := bind_success hRun
            obtain ⟨alt, hAlt, hRun⟩ := bind_success hRun
            cases hAltShape : alt with
            | default codeAlt =>
                simp only [hAltShape, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hTag, hAlt, hAltShape, Bind.bind, Except.bind, pure, Except.pure]
            | ctorAlt info codeAlt =>
                simp only [hAltShape] at hRun
                obtain ⟨_, hEn, hRun⟩ := bind_success hRun
                simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hTag, hAlt, hAltShape, hEn,
                  Bind.bind, Except.bind, pure, Except.pure]
            | alt _ _ _ h => nomatch h
        | «return» x =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            cases hR : sc.result with
            | none =>
                simp only [hR, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
                  Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hR, Bind.bind, Except.bind, pure, Except.pure]
            | some ty =>
                simp only [hR] at hRun
                obtain ⟨w, hW, hRun⟩ := bind_success hRun
                simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hR, hW, Bind.bind, Except.bind, pure, Except.pure]
        | unreach _ =>
            simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hRun
        | oset x i y k =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            cases v with
            | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
            | erased | object _ =>
                simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
                obtain ⟨w, hW, hRun⟩ := bind_success hRun
                obtain ⟨h1, hMod, hRun⟩ := bind_success hRun
                simp only [Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hW, hMod, Bind.bind, Except.bind, pure, Except.pure]
        | uset x i y k =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            cases v with
            | scalar sv =>
                cases sv with
                | usize u =>
                    simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
                    obtain ⟨w, hW, hRun⟩ := bind_success hRun
                    obtain ⟨h1, hMod, hRun⟩ := bind_success hRun
                    simp only [Except.ok.injEq, Spec.State.mk.injEq] at hRun
                    obtain ⟨rfl, rfl, rfl⟩ := hRun
                    refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                      (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                    simp [Spec.runCode, hV, hW, hMod, Bind.bind, Except.bind, pure, Except.pure]
                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
            | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
        | sset x i off y ty k =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            cases v with
            | scalar sv =>
                simp only [pure, Except.pure] at hRun
                obtain ⟨_, hEn, hRun⟩ := bind_success hRun
                obtain ⟨w, hW, hRun⟩ := bind_success hRun
                obtain ⟨h1, hMod, hRun⟩ := bind_success hRun
                simp only [Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, hEn, hW, hMod, Bind.bind, Except.bind, pure, Except.pure]
            | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
        | setTag x tag k =>
            unfold Spec.runCode at hRun
            obtain ⟨_, hEn, hRun⟩ := bind_success hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            obtain ⟨h1, hMod, hRun⟩ := bind_success hRun
            simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
            obtain ⟨rfl, rfl, rfl⟩ := hRun
            refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
              (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
            simp [Spec.runCode, hEn, hV, hMod, Bind.bind, Except.bind, pure, Except.pure]
        | del x k =>
            unfold Spec.runCode at hRun
            obtain ⟨v, hV, hRun⟩ := bind_success hRun
            cases v with
            | erased =>
                simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
                obtain ⟨rfl, rfl, rfl⟩ := hRun
                refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                  (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                simp [Spec.runCode, hV, Bind.bind, Except.bind, pure, Except.pure]
            | scalar _ | object _ =>
                obtain ⟨i, hI, hRun⟩ := bind_success hRun
                obtain ⟨c, hC, hRun⟩ := bind_success hRun
                cases hObj : c.object with
                | ctor _ =>
                    simp only [hObj] at hRun
                    obtain ⟨_, hEn, hRun⟩ := bind_success hRun
                    simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
                    obtain ⟨rfl, rfl, rfl⟩ := hRun
                    refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                      (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
                    simp [Spec.runCode, hV, hI, hC, hObj, hEn, Bind.bind, Except.bind, pure, Except.pure]
                | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
        | inc x amount _ persistent k =>
            unfold Spec.runCode at hRun
            by_cases hP : persistent = true
            · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
              obtain ⟨rfl, rfl, rfl⟩ := hRun
              refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.runCode, hP, pure, Except.pure]
            · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun
              obtain ⟨v, hV, hRun⟩ := bind_success hRun
              obtain ⟨h1, hRet, hRun⟩ := bind_success hRun
              simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
              obtain ⟨rfl, rfl, rfl⟩ := hRun
              refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.runCode, hP, hV, hRet, Bind.bind, Except.bind, pure, Except.pure]
        | dec x amount _ persistent _ k =>
            unfold Spec.runCode at hRun
            obtain ⟨_, hEn, hRun⟩ := bind_success hRun
            by_cases hP : persistent = true
            · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
              obtain ⟨rfl, rfl, rfl⟩ := hRun
              refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.runCode, hEn, hP, Bind.bind, Except.bind, pure, Except.pure]
            · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun
              obtain ⟨v, hV, hRun⟩ := bind_success hRun
              obtain ⟨h1, hRel, hRun⟩ := bind_success hRun
              simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hRun
              obtain ⟨rfl, rfl, rfl⟩ := hRun
              refine ⟨inner, rfl, rfl, .same rfl rfl (fun _ _ h => nomatch h),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.runCode, hEn, hP, hV, hRel, Bind.bind, Except.bind, pure, Except.pure]
      obtain ⟨inner', hFr, hTr, hSh, hNC, hRunShift⟩ := hCodeStep
      refine ⟨inner', #[], hFr, by simpa using hTr, hSh, hNC, fun baseTr => ?_⟩
      simp only [Spec.advance, hRunShift baseTr, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
  | ret v mode =>
      cases inner with
      | nil => exact False.elim (hNonEmpty v mode rfl rfl)
      | cons fr rest =>
          simp only [List.cons_append] at hAdv
          unfold Spec.advance at hAdv; dsimp only at hAdv
          cases fr with
          | bind sc x t k =>
              obtain ⟨sN, hCL, hEq⟩ := bind_success hAdv
              simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
              subst sN
              unfold Spec.continueLet at hCL
              obtain ⟨w, hW, hCL⟩ := bind_success hCL
              simp only [pure, Except.pure, Except.ok.injEq, Spec.State.mk.injEq] at hCL
              obtain ⟨rfl, rfl, rfl⟩ := hCL
              refine ⟨rest, #[], rfl, by simp, .pop _ rfl ⟨v, mode, rfl⟩ (fun _ => rfl),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, Spec.continueLet, hW, Bind.bind, Except.bind, pure, Except.pure]
          | apply xs =>
              simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq, Spec.State.mk.injEq] at hAdv
              obtain ⟨rfl, rfl, rfl⟩ := hAdv
              refine ⟨rest, #[], rfl, by simp, .pop _ rfl ⟨v, mode, rfl⟩ (fun _ => rfl),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, pure, Except.pure]
          | cache name =>
              obtain ⟨rt1, hC, hEq⟩ := bind_success hAdv
              simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq, Spec.State.mk.injEq] at hEq
              obtain ⟨rfl, rfl, rfl⟩ := hEq
              unfold Spec.cache at hC
              obtain ⟨_, hD, hC⟩ := bind_success hC
              have hD := Spec.ensure_ok hD
              obtain ⟨h1, hP, hC⟩ := bind_success hC
              simp only [pure, Except.pure, Except.ok.injEq] at hC
              subst rt1
              refine ⟨rest, #[], rfl, by simp,
                .pop _ rfl ⟨v, mode, rfl⟩ (fun h => False.elim (h name rfl)),
                (fun _ _ _ _ h => nomatch h), fun baseTr => ?_⟩
              simp [Spec.advance, Spec.cache, Spec.ensure, hD, hP, Bind.bind, Except.bind, pure, Except.pure]
          | init n kind ns e xs =>
              exact False.elim (hNoInit (.init n kind ns e xs) List.mem_cons_self n kind ns e xs rfl)

private theorem step_weakPersistentPreserved
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32}
    {st next : Spec.State .bits32} {o p : Spec.OpenSlots} {before after : Spec.Roots}
    (_hm : m.WF .bits32)
    (adm : Spec.ExternalOracle.Admissible m oracle)
    (pre : Spec.Ownership m st.rt (st.roots m before) o)
    (legal : Spec.StepUse m st next o p before after)
    (hNoInit : ∀ n kind ns e xs rest, st.frames ≠ .init n kind ns e xs :: rest)
    (hStep : Spec.step m policy oracle st = .inr next) :
    WeakPersistentPreserved st.rt.heap next.rt.heap := by
  have hAdv : Spec.advance m policy oracle st = .ok (.inr next) := by
    unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
  obtain ⟨r1, r2, s1, s2, enter, transfer, leave⟩ := legal.transfer
  cases hCtrl : st.control with
  | «initialize» ns e xs =>
      simp only [Spec.advance, hCtrl] at hAdv
      obtain ⟨_, hIn, hEq⟩ := bind_success hAdv; cases hEq
      unfold Spec.initNext at hIn
      cases ns with
      | nil =>
          simp only [pure, Except.pure, Except.ok.injEq] at hIn; cases hIn
          exact weakPersistentPreserved_refl _
      | cons n rest =>
          dsimp only at hIn
          cases hIC : (m.metaOf n).initClass with
          | regular => simp [hIC, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hIn
          | ioInit =>
              simp only [hIC] at hIn
              obtain ⟨_, _, hIn⟩ := bind_success hIn
              obtain ⟨_, _, hIn⟩ := bind_success hIn
              obtain ⟨_, _, hIn⟩ := bind_success hIn
              simp only [pure, Except.pure, Except.ok.injEq] at hIn; subst next
              exact weakPersistentPreserved_refl _
          | initEffect | moduleInit | simpleGround | closedLazy =>
              simp only [hIC, pure, Except.pure, Bind.bind, Except.bind] at hIn
              obtain ⟨_, _, hIn⟩ := bind_success hIn
              obtain ⟨_, _, hIn⟩ := bind_success hIn
              simp only [Except.ok.injEq] at hIn; subst next
              exact weakPersistentPreserved_refl _
  | call f xs =>
      simp only [Spec.advance, hCtrl] at hAdv
      simp only [Spec.Transfer, hCtrl] at transfer
      obtain ⟨_, hInv, hEq⟩ := bind_success hAdv; cases hEq
      rcases Spec.invoke_effect hInv with idle | ⟨q, v, dispatch, ext, ret⟩
      · rw [idle]; exact weakPersistentPreserved_refl _
      · have args := transfer.2.2 q v dispatch ret
        obtain ⟨rfl, d, found, attr, params, ty, io, mode, _⟩ := dispatch
        by_cases hPanic : Spec.isPanicCore q.name q.attr = true
        · rw [Spec.external_asked (by rw [ext]; exact nofun)] at ext
          unfold Spec.ask at ext
          simp only [hPanic, ↓reduceIte] at ext
          obtain ⟨reply, hRep, ext⟩ := bind_success ext
          unfold Spec.reportPanic at hRep
          cases hArgsL : q.args.toList with
          | nil => simp [hArgsL, throw, throwThe, MonadExceptOf.throw] at hRep
          | cons a0 restA =>
              cases a0 with
              | erased =>
                  cases restA with
                  | nil => simp [hArgsL, throw, throwThe, MonadExceptOf.throw] at hRep
                  | cons val restA2 =>
                      cases restA2 with
                      | nil => simp [hArgsL, throw, throwThe, MonadExceptOf.throw] at hRep
                      | cons msg restA3 =>
                          cases restA3 with
                          | cons _ _ => simp [hArgsL, throw, throwThe, MonadExceptOf.throw] at hRep
                          | nil =>
                              simp only [hArgsL] at hRep
                              cases hPL : q.params.toList with
                              | nil => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hRep
                              | cons _ restP =>
                                  cases restP with
                                  | nil => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hRep
                                  | cons _ restP2 =>
                                      cases restP2 with
                                      | nil => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hRep
                                      | cons _ restP3 =>
                                          cases restP3 with
                                          | cons _ _ => simp [hPL, throw, throwThe, MonadExceptOf.throw] at hRep
                                          | nil =>
                                              simp only [hPL] at hRep
                                              obtain ⟨_, _, hRep⟩ := bind_success hRep
                                              obtain ⟨_, _, hRep⟩ := bind_success hRep
                                              obtain ⟨cMsg, _, hRep⟩ := bind_success hRep
                                              cases hObjM : cMsg.object with
                                              | string _ =>
                                                  simp only [hObjM] at hRep
                                                  obtain ⟨h1, hRet, hRep⟩ := bind_success hRep
                                                  obtain ⟨h2, hRel, hRep⟩ := bind_success hRep
                                                  simp only [pure, Except.pure, Except.ok.injEq] at hRep
                                                  subst reply
                                                  obtain ⟨_, _, ext⟩ := bind_success ext
                                                  obtain ⟨_, _, ext⟩ := bind_success ext
                                                  have hNextH : next.rt.heap = h2 := by
                                                    by_cases hPub : (!q.publicIO) = true
                                                    · simp only [hPub, ↓reduceIte] at ext
                                                      obtain ⟨_, _, ext⟩ := bind_success ext
                                                      obtain ⟨_, _, ext⟩ := bind_success ext
                                                      obtain ⟨_, _, ext⟩ := bind_success ext
                                                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ext
                                                      exact congrArg Spec.Runtime.heap ext.1.symm
                                                    · simp only [hPub, Bool.false_eq_true, ↓reduceIte] at ext
                                                      obtain ⟨_, _, ext⟩ := bind_success ext
                                                      obtain ⟨_, _, ext⟩ := bind_success ext
                                                      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ext
                                                      exact congrArg Spec.Runtime.heap ext.1.symm
                                                  rw [hNextH]
                                                  have hW1 := weakPersistentPreserved_of_subgraph (Spec.Subgraph.retain_run hRet)
                                                  have hW2 := weakPersistentPreserved_of_subgraph (Spec.Subgraph.release_run hRel)
                                                  intro l cl hl hLv hPr
                                                  obtain ⟨d1, hd1, l1, p1, o1⟩ := hW1 l cl hl hLv hPr
                                                  obtain ⟨d2, hd2, l2, p2, o2⟩ := hW2 l d1 hd1 l1 p1
                                                  exact ⟨d2, hd2, l2, p2, o2.trans o1⟩
                                              | _ => simp [hObjM, throw, throwThe, MonadExceptOf.throw] at hRep
              | _ => simp [hArgsL, throw, throwThe, MonadExceptOf.throw] at hRep
        · simp only [hPanic, Bool.false_eq_true, ↓reduceIte] at args
          obtain ⟨bound, closed, caller, hR1, rights, backed, _⟩ := args
          have hWf : q.wellFormed m :=
            ⟨Bool.eq_false_iff.mpr hPanic, d, found, attr, params, ty, io, mode, bound⟩
          have hMaint : Spec.Maintained m st.rt.heap r1 (Spec.requestRoots caller q).shares := by
            rw [← hR1]; exact enter.preserves pre.maintained
          have hOwnQ : Spec.Ownership m st.rt (Spec.requestRoots caller q) r1 :=
            hMaint.ownership rights pre.global
          rw [Spec.external_asked (by rw [ext]; exact nofun)] at ext
          unfold Spec.ask at ext
          simp only [hWf.1, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at ext
          cases hResp : oracle q st.rt.heap st.rt.world with
          | refuse _ => simp [hResp, throw, throwThe, MonadExceptOf.throw] at ext
          | panic _ => simp [hResp, throw, throwThe, MonadExceptOf.throw] at ext
          | ok u h w report =>
              simp only [hResp] at ext
              have hPost := adm.preserves st.rt caller q r1 hWf ⟨hOwnQ, closed, backed⟩ u h w report hResp
              obtain ⟨_, _, ext⟩ := bind_success ext
              obtain ⟨_, _, ext⟩ := bind_success ext
              have hNextHeap : next.rt.heap = h := by
                by_cases hPub : (!q.publicIO) = true
                · simp only [hPub, ↓reduceIte] at ext
                  obtain ⟨_, _, ext⟩ := bind_success ext
                  obtain ⟨_, _, ext⟩ := bind_success ext
                  obtain ⟨_, _, ext⟩ := bind_success ext
                  simp only [Except.ok.injEq, Prod.mk.injEq] at ext
                  exact congrArg Spec.Runtime.heap ext.1.symm
                · simp only [hPub, Bool.false_eq_true, ↓reduceIte] at ext
                  obtain ⟨_, _, ext⟩ := bind_success ext
                  obtain ⟨_, _, ext⟩ := bind_success ext
                  simp only [Except.ok.injEq, Prod.mk.injEq] at ext
                  exact congrArg Spec.Runtime.heap ext.1.symm
              rw [hNextHeap]
              intro l c hl hLive hPers
              have hProt : Spec.Protected st.rt.heap r1 caller q l :=
                .permanent hl hLive (.inl hPers)
              obtain ⟨d', hd', hLiveD, hObjD, hPersD, _⟩ := hPost.immutable l c hl hLive hProt
              exact ⟨d', hd', hLiveD, hPersD hPers, hObjD⟩
  | apply v xs =>
      simp only [Spec.advance, hCtrl] at hAdv
      obtain ⟨_, hApp, hEq⟩ := bind_success hAdv; cases hEq
      unfold Spec.applyClosure at hApp
      obtain ⟨i, hI, hApp⟩ := bind_success hApp
      obtain ⟨c, hC, hApp⟩ := bind_success hApp
      cases hObj : c.object with
      | closure f arity fixed =>
          simp only [hObj] at hApp
          obtain ⟨_, _, hApp⟩ := bind_success hApp
          obtain ⟨_, _, hApp⟩ := bind_success hApp
          obtain ⟨_, _, hApp⟩ := bind_success hApp
          have hFinishApp : ∀ (hH : Spec.Heap .bits32),
              WeakPersistentPreserved st.rt.heap hH →
              ((if (fixed ++ xs).size < arity then
                  pure (Spec.State.mk (.ret (Spec.alloc hH (.closure f arity (fixed ++ xs))).2) st.frames
                    { st.rt with heap := (Spec.alloc hH (.closure f arity (fixed ++ xs))).1 })
                else
                  let rem := if arity < (fixed ++ xs).size then
                    .apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: st.frames
                  else st.frames
                  pure (Spec.State.mk (.call f ((fixed ++ xs).extract 0 arity)) rem { st.rt with heap := hH })) :
                Spec.Exec (Spec.State .bits32)) = .ok next →
              WeakPersistentPreserved st.rt.heap next.rt.heap := by
            intro hH hWH hB
            by_cases hLt : (fixed ++ xs).size < arity
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB
              subst next
              intro l cl hl hLive hPers
              obtain ⟨d, hd, hLiveD, hPersD, hObjD⟩ := hWH l cl hl hLive hPers
              obtain ⟨d2, hd2, hLive2, hPers2, hObj2⟩ :=
                weakPersistentPreserved_of_grows (.inr ⟨_, rfl⟩) l d hd hLiveD hPersD
              exact ⟨d2, hd2, hLive2, hPers2, hObj2.trans hObjD⟩
            · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hB
              subst next; exact hWH
          by_cases hExcl : c.exclusive = true
          · simp only [hExcl, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hApp
            have hNP : c.persistent = false := by
              cases hP : c.persistent
              · rfl
              · simp [Spec.HeapCell.exclusive, hP] at hExcl
            exact hFinishApp _ (weakPersistentPreserved_setIfInBounds_of_nonPersistent (Spec.live_ok hC).1 hNP) hApp
          · simp only [hExcl, Bool.false_eq_true, ↓reduceIte] at hApp
            obtain ⟨h1, hRet, hApp⟩ := bind_success hApp
            obtain ⟨h2, hRel, hApp⟩ := bind_success hApp
            have hW1 : WeakPersistentPreserved st.rt.heap h1 := by
              have hStepRet : ∀ (vs : List (Spec.Value .bits32)) (a b : Spec.Heap .bits32),
                  vs.foldlM (fun acc x => Spec.retains acc x) a = .ok b →
                  WeakPersistentPreserved a b := by
                intro vs
                induction vs with
                | nil => intro a b hF; simp [pure, Except.pure] at hF; cases hF; exact weakPersistentPreserved_refl _
                | cons u us ih =>
                    intro a b hF; rw [List.foldlM_cons] at hF
                    obtain ⟨mid, h1', h2'⟩ := bind_success hF
                    intro l cl hl hLive hPers
                    obtain ⟨d, hd, lD, pD, oD⟩ :=
                      weakPersistentPreserved_of_subgraph (Spec.Subgraph.retain_run h1') l cl hl hLive hPers
                    obtain ⟨d2, hd2, l2, p2, o2⟩ := ih mid b h2' l d hd lD pD
                    exact ⟨d2, hd2, l2, p2, o2.trans oD⟩
              exact hStepRet fixed.toList st.rt.heap h1 (by simpa [← Array.foldlM_toList] using hRet)
            have hW2 := weakPersistentPreserved_of_subgraph (Spec.Subgraph.release_run hRel)
            refine hFinishApp h2 (fun l cl hl hL hP => ?_) hApp
            obtain ⟨d, hd, lD, pD, oD⟩ := hW1 l cl hl hL hP
            obtain ⟨d2, hd2, l2, p2, o2⟩ := hW2 l d hd lD pD
            exact ⟨d2, hd2, l2, p2, o2.trans oD⟩
      | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hApp
  | code sc body =>
      simp only [Spec.advance, hCtrl] at hAdv
      obtain ⟨_, hRun, hEq⟩ := bind_success hAdv; cases hEq
      have hModPres : ∀ {v : Spec.Value .bits32} {f : Spec.Constructor .bits32 → Spec.Exec (Spec.Constructor .bits32)}
          {h1 : Spec.Heap .bits32},
          Spec.modifyCtor st.rt.heap v f = .ok h1 → WeakPersistentPreserved st.rt.heap h1 := by
        intro v f h1 hM
        unfold Spec.modifyCtor at hM
        obtain ⟨i, _, hM⟩ := bind_success hM
        obtain ⟨c, hC, hM⟩ := bind_success hM
        obtain ⟨_, hEx, hM⟩ := bind_success hM
        cases hObj : c.object with
        | ctor obj =>
            simp only [hObj] at hM
            obtain ⟨_, _, hM⟩ := bind_success hM
            cases hM
            have hExT := Spec.ensure_ok hEx
            have hNP : c.persistent = false := by
              cases hP : c.persistent
              · rfl
              · simp [Spec.HeapCell.exclusive, hP] at hExT
            exact weakPersistentPreserved_setIfInBounds_of_nonPersistent (Spec.live_ok hC).1 hNP
        | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hM
      cases body with
      | «let» d k =>
          obtain ⟨gr, _⟩ := Spec.evalLet_grows hRun
          exact weakPersistentPreserved_of_grows gr
      | «fun» _ _ h => nomatch h
      | jp _ _ | jmp _ _ | cases _ | «return» _ | unreach _ =>
          unfold Spec.runCode at hRun
          repeat' first
            | contradiction
            | (cases hRun; exact weakPersistentPreserved_refl _)
            | obtain ⟨_, _, hRun⟩ := bind_success hRun
            | split at hRun
      | inc x amount _ persistent k =>
          unfold Spec.runCode at hRun
          by_cases hP : persistent = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun
            cases hRun; exact weakPersistentPreserved_refl _
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun
            obtain ⟨_, _, hRun⟩ := bind_success hRun
            obtain ⟨_, hRet, hRun⟩ := bind_success hRun
            cases hRun
            exact weakPersistentPreserved_of_subgraph (Spec.Subgraph.retain_run hRet)
      | dec x amount _ persistent _ k =>
          unfold Spec.runCode at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          by_cases hP : persistent = true
          · simp only [hP, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun
            cases hRun; exact weakPersistentPreserved_refl _
          · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hRun
            obtain ⟨_, _, hRun⟩ := bind_success hRun
            obtain ⟨_, hRel, hRun⟩ := bind_success hRun
            cases hRun
            exact weakPersistentPreserved_of_subgraph (Spec.Subgraph.release_run hRel)
      | del x k =>
          unfold Spec.runCode at hRun
          obtain ⟨v, _, hRun⟩ := bind_success hRun
          cases v with
          | erased =>
              simp only [pure, Except.pure, Except.ok.injEq] at hRun
              cases hRun; exact weakPersistentPreserved_refl _
          | scalar _ | object _ =>
              obtain ⟨i, _, hRun⟩ := bind_success hRun
              obtain ⟨c, hC, hRun⟩ := bind_success hRun
              cases hObj : c.object with
              | ctor _ =>
                  simp only [hObj] at hRun
                  obtain ⟨_, hEx, hRun⟩ := bind_success hRun
                  cases hRun
                  have hExT := Spec.ensure_ok hEx
                  have hNP : c.persistent = false := by
                    cases hP : c.persistent
                    · rfl
                    · simp [Spec.HeapCell.exclusive, hP] at hExT
                  exact weakPersistentPreserved_setIfInBounds_of_nonPersistent (Spec.live_ok hC).1 hNP
              | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
      | oset _ _ _ _ =>
          unfold Spec.runCode at hRun
          obtain ⟨v, _, hRun⟩ := bind_success hRun
          cases v with
          | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hRun
          | erased | object _ =>
              simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
              obtain ⟨_, _, hRun⟩ := bind_success hRun
              obtain ⟨_, hM, hRun⟩ := bind_success hRun
              cases hRun; exact hModPres hM
      | uset _ _ _ _ =>
          unfold Spec.runCode at hRun
          obtain ⟨v, _, hRun⟩ := bind_success hRun
          cases v with
          | scalar sv =>
              cases sv with
              | usize _ =>
                  simp only [pure, Except.pure, Bind.bind, Except.bind] at hRun
                  obtain ⟨_, _, hRun⟩ := bind_success hRun
                  obtain ⟨_, hM, hRun⟩ := bind_success hRun
                  cases hRun; exact hModPres hM
              | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | sset _ _ _ _ _ _ =>
          unfold Spec.runCode at hRun
          obtain ⟨v, _, hRun⟩ := bind_success hRun
          cases v with
          | scalar _ =>
              simp only [pure, Except.pure] at hRun
              obtain ⟨_, _, hRun⟩ := bind_success hRun
              obtain ⟨_, _, hRun⟩ := bind_success hRun
              obtain ⟨_, hM, hRun⟩ := bind_success hRun
              cases hRun; exact hModPres hM
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
      | setTag _ _ _ =>
          unfold Spec.runCode at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          obtain ⟨_, hM, hRun⟩ := bind_success hRun
          cases hRun; exact hModPres hM
  | ret v mode =>
      simp only [Spec.advance, hCtrl] at hAdv
      cases hFr : st.frames with
      | nil =>
          cases hWhole : Spec.deepLive st.rt.heap.size st.rt.heap v <;>
            cases hObs : Spec.observe st.rt.heap v <;>
            simp [hFr, Spec.ensure, hWhole, hObs, Bind.bind, Except.bind, pure, Except.pure] at hAdv
      | cons fr rest =>
          simp only [hFr] at hAdv
          cases fr with
          | bind sc x t k =>
              obtain ⟨_, hCL, hEq⟩ := bind_success hAdv; cases hEq
              unfold Spec.continueLet at hCL
              obtain ⟨_, _, hCL⟩ := bind_success hCL
              cases hCL; exact weakPersistentPreserved_refl _
          | apply xs =>
              simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hAdv
              cases hAdv; exact weakPersistentPreserved_refl _
          | cache name =>
              obtain ⟨rt1, hC, hEq⟩ := bind_success hAdv; cases hEq
              unfold Spec.cache at hC
              obtain ⟨_, _, hC⟩ := bind_success hC
              obtain ⟨h1, hP, hC⟩ := bind_success hC; cases hC
              exact weakPersistentPreserved_of_marked (Spec.Marked.persist_at hP).1
          | init n kind ns e xs =>
              exact False.elim (hNoInit n kind ns e xs rest hFr)

/-- Pure source-level invariant: for ANY `Accepted` program, `Admissible` oracle,
initial `GenuineCaches`, and ANY reachable step `n`:
1. `GenuineCaches mod oracle s.rt` holds (every cached global is genuine),
2. `s.control ≠ .initialize (n0 :: rest0) _ _`,
3. No `.init` frame ever appears on `s.frames`, and
4. Every active `.cache name` frame on `s.frames` has a standalone `Spec.start mod name #[] rt0`
   execution prefix matching the current control, inner frames, and runtime (modulo trace prefix)! -/
private theorem genuineCaches_and_frames_of_atTime
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hGen0 : GenuineCaches mod oracle input.rt) :
    ∀ (n : Nat) (s : Spec.State .bits32),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n = .inr s →
      GenuineCaches mod oracle s.rt ∧
      (∀ n0 rest0 e0 xs0, s.control ≠ .«initialize» (n0 :: rest0) e0 xs0) ∧
      (∀ fr ∈ s.frames, ∀ name kind ns e xs, fr ≠ .init name kind ns e xs) ∧
      (∀ inner name outer, s.frames = inner ++ .cache name :: outer →
        ∃ (rt0 : Spec.Runtime .bits32) (roots0 : Spec.Roots) (k : Nat)
          (suffixTr : Array (Spec.Event .bits32)),
          rt0.trace = #[] ∧
          rt0.globals.lookup name = none ∧
          Spec.HeapWF mod rt0 roots0 ∧
          GenuineCaches mod oracle rt0 ∧
          Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod name #[] rt0) k =
            .inr ⟨s.control, inner ++ [.cache name], { s.rt with trace := suffixTr }⟩) := by
  obtain ⟨hChecked, hInitNil⟩ := accepted.start
  have hWF := Spec.checkModule_sound hChecked
  obtain ⟨ev⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 entryArgs owned admissible
  intro n
  induction n with
  | zero =>
      intro s hAt
      simp only [Spec.atTime] at hAt
      have hEq := Sum.inr.inj hAt; subst s
      refine ⟨hGen0, ?_, ?_, ?_⟩
      · intro n0 rest0 e0 xs0 hC
        simp [Spec.start, hInitNil] at hC
      · intro fr hf; simp [Spec.start] at hf
      · intro inner name outer hEqF
        have hEmp : ([] : List (Spec.Frame .bits32)) = inner ++ .cache name :: outer := hEqF
        have hLen := congrArg List.length hEmp
        simp at hLen
  | succ n ih =>
      intro s' hAt'
      rw [Spec.atTime] at hAt'
      cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) n with
      | inl _ => simp [hPrev] at hAt'
      | inr s =>
          rw [hPrev] at hAt'
          obtain ⟨hGenS, hNoInitCtrlS, hNoInitS, hCacheStackS⟩ := ih s hPrev
          have hStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle s = .inr s' := hAt'
          have hOwnS : Spec.Owned mod s (ev.cuts n).vars (ev.cuts n).slots input.base :=
            ev.preserved.owned n s hPrev
          have hStepUse := ev.preserved.stepUse n s hPrev s' hStep
          have hOwnS' : Spec.Owned mod s' (ev.cuts (n + 1)).vars (ev.cuts (n + 1)).slots input.base :=
            ev.preserved.owned (n + 1) s' (by rw [Spec.atTime, hPrev]; exact hStep)
          have hNoInitHead : ∀ name kind ns e xs rest, s.frames ≠ .init name kind ns e xs :: rest := by
            intro name kind ns e xs rest hEq
            exact hNoInitS (.init name kind ns e xs) (by rw [hEq]; exact List.mem_cons_self)
              name kind ns e xs rfl
          have hWPP : WeakPersistentPreserved s.rt.heap s'.rt.heap :=
            step_weakPersistentPreserved hWF admissible hOwnS.heap hStepUse hNoInitHead hStep
          have hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s = .ok (.inr s') := by
            unfold Spec.step at hStep; split at hStep <;> cases hStep; assumption
          -- Apply `advance_strip_frames_trace` with `inner := s.frames, outer := []` to get
          -- `AdvanceFrameShape` and `hNoInitCtrl'` in one shot!
          have hRetNonEmpty : ∀ v mode, s.control = .ret v mode → s.frames ≠ [] := by
            intro v mode hC hEmp
            have hA := hAdv
            simp only [Spec.advance, hC, hEmp, Bind.bind, Except.bind, pure, Except.pure] at hA
            cases hWhole : Spec.deepLive s.rt.heap.size s.rt.heap v <;>
              cases hObs : Spec.observe s.rt.heap v <;> simp [Spec.ensure, hWhole, hObs] at hA
          have hAdvFull : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨s.control, s.frames ++ [], s.rt⟩ = .ok (.inr ⟨s'.control, s'.frames, s'.rt⟩) := by
            simpa using hAdv
          obtain ⟨innerFull, _, hFrFull, _, hShape, hNoInitCtrlS', _⟩ :=
            advance_strip_frames_trace hRetNonEmpty hNoInitCtrlS (by simpa using hNoInitS) hAdvFull
          have hInnerFullEq : innerFull = s'.frames := by simpa using hFrFull.symm
          subst hInnerFullEq
          -- Part 1: `GenuineCaches mod oracle s'.rt`
          have hGenS' : GenuineCaches mod oracle s'.rt := by
            cases hShape with
            | same _ hGlobEq _ =>
                exact genuineCaches_of_weakPersistentPreserved hOwnS.heap hGenS hGlobEq hWPP
            | push _ _ hGlobEq _ _ _ =>
                exact genuineCaches_of_weakPersistentPreserved hOwnS.heap hGenS hGlobEq hWPP
            | pop fr hPop hRetCtrl hGlobNonCache =>
                cases fr with
                | cache name =>
                    obtain ⟨v, mode, hCtrl⟩ := hRetCtrl
                    have hAdv' := hAdv
                    simp only [Spec.advance, hCtrl, hPop] at hAdv'
                    obtain ⟨rt1, hCache, hEq⟩ := bind_success hAdv'
                    simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
                    unfold Spec.cache at hCache
                    obtain ⟨_, hD, hCache⟩ := bind_success hCache
                    have hD := Spec.ensure_ok hD
                    obtain ⟨persisted, hPers, hCache⟩ := bind_success hCache
                    simp only [pure, Except.pure, Except.ok.injEq] at hCache
                    subst rt1
                    have hS'Rt : s'.rt = { s.rt with heap := persisted, globals := (name, v) :: s.rt.globals } :=
                      congrArg Spec.State.rt hEq.symm
                    rw [hS'Rt]
                    intro g hg
                    rcases List.mem_cons.mp hg with rfl | hgOld
                    · obtain ⟨rt0, roots0, k, suffixTr, hTr0, hNone0, hWF0, hGenR0, hAtSub⟩ :=
                        hCacheStackS [] name s'.frames (by simpa using hPop)
                      let rtSub : Spec.Runtime .bits32 :=
                        { heap := persisted, globals := (name, v) :: s.rt.globals,
                          world := s.rt.world, trace := suffixTr }
                      have hSubPop : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                          (Spec.start mod name #[] rt0) (k + 1) =
                          .inr ⟨.ret v mode, [], rtSub⟩ := by
                        rw [Spec.atTime, hAtSub]
                        simp [hCtrl, Spec.step, Spec.advance, Spec.cache, Spec.ensure, hD, hPers, rtSub,
                          Bind.bind, Except.bind, pure, Except.pure]
                      have hOwnPers : Spec.Ownership mod
                          { s.rt with heap := persisted, globals := (name, v) :: s.rt.globals }
                          (s'.roots mod (Spec.locals (ev.cuts (n + 1)).vars input.base))
                          (ev.cuts (n + 1)).slots := by
                        simpa [hS'Rt] using hOwnS'.heap
                      have hRootPers : ∀ l, Spec.pointsTo v l →
                          ∃ c, persisted[l]? = some c ∧ c.live = true ∧ c.persistent = true :=
                        hOwnPers.global (name, v) List.mem_cons_self
                      obtain ⟨⟨obs, hObs⟩, hSameRefl, hWhole⟩ :=
                        observe_and_same_of_persistent hOwnPers hRootPers
                      have hSubDone : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                          ⟨.ret v mode, [], rtSub⟩ =
                          .inl (.terminates suffixTr s.rt.world obs) := by
                        simp [Spec.step, Spec.advance, Spec.ensure, hWhole, hObs, rtSub,
                          Bind.bind, Except.bind, pure, Except.pure]
                      have hSubRuns : Spec.Runs mod (Spec.stickyRcPolicy .bits32) oracle
                          (Spec.start mod name #[] rt0) (.terminates suffixTr s.rt.world obs) :=
                        .finite (n := k + 2) (by rw [Spec.atTime, hSubPop]; exact hSubDone)
                      have hSubBeh : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle name
                          ⟨#[], [], rt0⟩
                          (.terminates ((Spec.publicTrace mod suffixTr).map (observed mod)) s.rt.world
                            ⟨rtSub, v, mode, []⟩) :=
                        ⟨hTr0, .terminates suffixTr s.rt.world obs, hSubRuns,
                          k + 1, v, mode, rtSub, hSubPop, hSubDone, rfl⟩
                      exact .run hNone0 hWF0 hGenR0 hSubBeh hSameRefl
                    · have hWPP' : WeakPersistentPreserved s.rt.heap persisted := by
                        simpa [hS'Rt] using hWPP
                      exact genuineCaches_of_weakPersistentPreserved (finalRt := { s.rt with heap := persisted })
                        hOwnS.heap hGenS rfl hWPP' g hgOld
                | bind _ _ _ _ | apply _ | init _ _ _ _ _ =>
                    have hGlobEq := hGlobNonCache (fun _ h => nomatch h)
                    exact genuineCaches_of_weakPersistentPreserved hOwnS.heap hGenS hGlobEq hWPP
          -- Part 2: `hNoInitS'`
          have hNoInitS' : ∀ fr ∈ s'.frames, ∀ name kind ns e xs, fr ≠ .init name kind ns e xs := by
            cases hShape with
            | same hEq _ _ => rw [hEq]; exact hNoInitS
            | push fr hPush _ _ hFrNoInit _ =>
                rw [hPush]; intro f0 hf0
                rcases List.mem_cons.mp hf0 with rfl | hT
                · exact hFrNoInit
                · exact hNoInitS f0 hT
            | pop fr hPop _ _ =>
                intro f0 hf0
                exact hNoInitS f0 (by rw [hPop]; exact List.mem_cons_of_mem _ hf0)
          -- Helper: transport any existing `.cache name` frame across `s → s'`
          have hTransport : ∀ (inner0 : List (Spec.Frame .bits32)) (name : Name)
              (outer0 : List (Spec.Frame .bits32)),
              s.frames = inner0 ++ .cache name :: outer0 →
              (∀ v mode, s.control = .ret v mode → inner0 ≠ []) →
              ∃ (innerNew : List (Spec.Frame .bits32)) (rt0 : Spec.Runtime .bits32)
                (roots0 : Spec.Roots) (k : Nat) (suffixTr : Array (Spec.Event .bits32)),
                s'.frames = innerNew ++ .cache name :: outer0 ∧
                rt0.trace = #[] ∧
                rt0.globals.lookup name = none ∧
                Spec.HeapWF mod rt0 roots0 ∧
                GenuineCaches mod oracle rt0 ∧
                Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod name #[] rt0) k =
                  .inr ⟨s'.control, innerNew ++ [.cache name], { s'.rt with trace := suffixTr }⟩ := by
            intro inner0 name outer0 hOldSplit hNotRet
            obtain ⟨rt0, roots0, k, suffixTr, hTr0, hNone0, hWF0, hGenR0, hAtSub⟩ :=
              hCacheStackS inner0 name outer0 hOldSplit
            have hAdvSplit : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                ⟨s.control, (inner0 ++ [.cache name]) ++ outer0, s.rt⟩ =
                .ok (.inr ⟨s'.control, s'.frames, s'.rt⟩) := by
              simpa [List.append_assoc, ← hOldSplit] using hAdv
            have hNonEmpty0 : ∀ v mode, s.control = .ret v mode → inner0 ++ [.cache name] ≠ [] := by
              intro v mode hC hEmp; simp at hEmp
            have hNoInitSplit : ∀ fr ∈ (inner0 ++ [.cache name]) ++ outer0,
                ∀ n0 k0 ns0 e0 xs0, fr ≠ .init n0 k0 ns0 e0 xs0 := by
              simpa [List.append_assoc, ← hOldSplit] using hNoInitS
            obtain ⟨innerMid, trTail, hFrMid, _, _, _, hShift⟩ :=
              advance_strip_frames_trace hNonEmpty0 hNoInitCtrlS hNoInitSplit hAdvSplit
            have hAdvInner : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                ⟨s.control, inner0 ++ (.cache name :: outer0), s.rt⟩ =
                .ok (.inr ⟨s'.control, s'.frames, s'.rt⟩) := by
              simpa [← hOldSplit] using hAdv
            obtain ⟨innerNew, trTail2, hFrNew, _, _, _, _⟩ :=
              advance_strip_frames_trace hNotRet hNoInitCtrlS (by simpa [← hOldSplit] using hNoInitS) hAdvInner
            have hMidEq : innerMid = innerNew ++ [.cache name] := by
              have h1 : innerMid ++ outer0 = (innerNew ++ [.cache name]) ++ outer0 := by
                simpa [List.append_assoc] using hFrMid.symm.trans hFrNew
              exact List.append_cancel_right h1
            subst hMidEq
            have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod name #[] rt0) (k + 1) =
                .inr ⟨s'.control, innerNew ++ [.cache name], { s'.rt with trace := suffixTr ++ trTail }⟩ := by
              rw [Spec.atTime, hAtSub]
              simp [Spec.step, hShift suffixTr]
            exact ⟨innerNew, rt0, roots0, k + 1, suffixTr ++ trTail, hFrNew,
              hTr0, hNone0, hWF0, hGenR0, hAtNext⟩
          -- Part 3: `hCacheStackS'`
          have hCacheStackS' : ∀ inner name outer, s'.frames = inner ++ .cache name :: outer →
              ∃ (rt0 : Spec.Runtime .bits32) (roots0 : Spec.Roots) (k : Nat)
                (suffixTr : Array (Spec.Event .bits32)),
                rt0.trace = #[] ∧
                rt0.globals.lookup name = none ∧
                Spec.HeapWF mod rt0 roots0 ∧
                GenuineCaches mod oracle rt0 ∧
                Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                  (Spec.start mod name #[] rt0) k =
                  .inr ⟨s'.control, inner ++ [.cache name], { s'.rt with trace := suffixTr }⟩ := by
            intro inner name outer hSplit'
            cases hShape with
            | same hSame _ hNotRet =>
                obtain ⟨innerNew, rt0, roots0, k, suffixTr, hFrNew, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩ :=
                  hTransport inner name outer (hSame.symm.trans hSplit')
                    (fun v mode hC => False.elim (hNotRet v mode hC))
                have hInEq : innerNew = inner :=
                  List.append_cancel_right (hFrNew.symm.trans hSplit')
                subst hInEq
                exact ⟨rt0, roots0, k, suffixTr, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩
            | push fr hPush _ hNotRet _ hCachePush =>
                cases inner with
                | nil =>
                    simp only [List.nil_append] at hSplit'
                    rw [hPush] at hSplit'
                    cases hSplit'
                    obtain ⟨hCallCtrl, hNone⟩ := hCachePush name rfl
                    have hStep0 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod name #[] { s.rt with trace := #[] }) 1 =
                        .inr ⟨.call name #[], [], { s.rt with trace := #[] }⟩ := by
                      simp [Spec.atTime, Spec.step, Spec.advance, Spec.start, Spec.initNext,
                        hInitNil, Bind.bind, Except.bind, pure, Except.pure]
                    have hAdvCall : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
                        ⟨.call name #[], [] ++ s.frames, s.rt⟩ =
                        .ok (.inr ⟨s'.control, s'.frames, s'.rt⟩) := by
                      simpa [← hCallCtrl] using hAdv
                    obtain ⟨inner', trTail, hFr', _, _, _, hShift⟩ :=
                      advance_strip_frames_trace (fun _ _ h => by cases h)
                        (fun _ _ _ _ h => by cases h) (by simpa using hNoInitS) hAdvCall
                    have hInnerEq : inner' = [.cache name] := by
                      have h1 : inner' ++ s.frames = [.cache name] ++ s.frames := by
                        simpa using hFr'.symm.trans hPush
                      exact List.append_cancel_right h1
                    have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod name #[] { s.rt with trace := #[] }) 2 =
                        .inr ⟨s'.control, [.cache name], { s'.rt with trace := trTail }⟩ := by
                      rw [Spec.atTime, hStep0]
                      have hS1 := hShift #[]
                      rw [hInnerEq] at hS1
                      simp only [Array.empty_append] at hS1
                      simp [Spec.step, hS1]
                    rcases hOwnS.heap with ⟨a1, a2, a3, a4, a5, a6⟩
                    have hOwnNoTr : Spec.Ownership mod { s.rt with trace := #[] }
                        (s.roots mod (Spec.locals (ev.cuts n).vars input.base)) (ev.cuts n).slots :=
                      ⟨a1, a2, a3, a4, a5, a6⟩
                    exact ⟨{ s.rt with trace := #[] }, _, 2, trTail, rfl, hNone,
                      ⟨_, hOwnNoTr⟩, hGenS, hAt2⟩
                | cons f0 rest0 =>
                    simp only [List.cons_append] at hSplit'
                    rw [hPush] at hSplit'
                    obtain ⟨rfl, hTailEq⟩ := List.cons.inj hSplit'
                    obtain ⟨innerNew, rt0, roots0, k, suffixTr, hFrNew, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩ :=
                      hTransport rest0 name outer hTailEq
                        (fun v mode hC => False.elim (hNotRet v mode hC))
                    have hInEq : innerNew = fr :: rest0 := by
                      have h1 : innerNew ++ .cache name :: outer = (fr :: rest0) ++ .cache name :: outer := by
                        simpa [List.cons_append, hPush, hTailEq] using hFrNew.symm
                      exact List.append_cancel_right h1
                    subst hInEq
                    exact ⟨rt0, roots0, k, suffixTr, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩
            | pop fr hPop _ _ =>
                have hOldSplit : s.frames = (fr :: inner) ++ .cache name :: outer := by
                  simpa [List.cons_append, hSplit'] using hPop
                obtain ⟨innerNew, rt0, roots0, k, suffixTr, hFrNew, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩ :=
                  hTransport (fr :: inner) name outer hOldSplit (fun _ _ _ h => nomatch h)
                have hInEq : innerNew = inner :=
                  List.append_cancel_right (hFrNew.symm.trans hSplit')
                subst hInEq
                exact ⟨rt0, roots0, k, suffixTr, hTr0, hNone0, hWF0, hGenR0, hAtNew⟩
          exact ⟨hGenS', hNoInitCtrlS', hNoInitS', hCacheStackS'⟩

/-- **Pure source-level `GenuineCaches` preservation along `Spec.atTime`:**
At ANY reachable step `n` of ANY `Accepted` program under ANY `Admissible` oracle,
`GenuineCaches mod oracle s.rt` holds automatically (even across arbitrary nested
`closedLazy` misses and external calls!). -/
theorem genuineCaches_of_atTime
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {s : Spec.State .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hGen0 : GenuineCaches mod oracle input.rt)
    (hAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr s) :
    GenuineCaches mod oracle s.rt :=
  (genuineCaches_and_frames_of_atTime accepted entryArgs owned admissible hGen0 n s hAt).1

/-- Builds `SimStateRel.genuineLift` directly at any reached step `n` of any
`Accepted` program under any `Admissible` oracle (for arbitrary `OpenSlots`). -/
theorem genuineLift_of_atTime
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {s : Spec.State .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr s) :
    ∀ {h' : Spec.Heap .bits32}, GenuineCaches mod oracle input.rt →
      PersistentPreserved s.rt.heap h' →
      GenuineCaches mod oracle { s.rt with heap := h' } := by
  intro h' hGen0 hPres
  obtain ⟨ev⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 entryArgs owned admissible
  have hOwn := ev.preserved.owned n s hAt
  have hGen := genuineCaches_of_atTime accepted entryArgs owned admissible hGen0 hAt
  exact genuineCaches_of_persistentPreserved_any hOwn.heap hGen rfl hPres

/-! ## 3. Unified Cache Republish & `InstanceImage` Update -/

private theorem lowerDecl_retKind_facts
    {program : ImpureProgram} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {body : Spec.Code} {fn : Fir.Wasm.Function}
    {resTy : ImpureType} {retKind : AbiKind}
    (hCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some resTy)
    (hLow : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn))
    (hRes : fn.results = #[retKind]) :
    retKind ≠ .reuseToken ∧ (retKind = .erased → resTy = .erased) ∧ resTy ≠ .void := by
  unfold lowerDeclWithClosureCandidates at hLow
  rw [hCode] at hLow
  obtain ⟨_, _, hLow⟩ := bind_success hLow
  obtain ⟨_, _, hLow⟩ := bind_success hLow
  obtain ⟨_, _, hLow⟩ := bind_success hLow
  obtain ⟨_, _, hLow⟩ := bind_success hLow
  have hAbi := Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type resTy hTy
  cases hEff : Fir.Wasm.effectiveDeclarationResultKind? decl with
  | none =>
      simp only [hEff] at hLow
      unfold Fir.Wasm.effectiveDeclarationResultKind? at hEff
      rw [hAbi] at hEff
      cases resTy with
      | void =>
          unfold Fir.Wasm.resultKinds at hLow
          rw [hAbi] at hLow
          simp only [Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure, Bind.bind, Except.bind,
            Except.ok.injEq, Option.some.injEq] at hLow
          subst fn; simp at hRes
      | erased =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
      | object =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
      | tagged =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
      | scalar s =>
          cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
      | tobject =>
          simp only [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind, pure,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hCode] at hEff
          cases hLocs : declaredParameterKinds? decl with
          | none => simp [hLocs] at hEff
          | some locals =>
              simp only [hLocs] at hEff
              cases hAct : straightLineResultKind? locals body with
              | none => simp [hAct] at hEff
              | some actual =>
                  simp only [hAct] at hEff
                  by_cases hR : actual.refines .tobject = true <;> simp [hR] at hEff
  | some k =>
      simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
        Option.some.injEq] at hLow
      subst fn; simp only at hRes
      have hK : retKind = k := (Array.mk.inj hRes |> List.cons.inj).1.symm
      subst retKind
      unfold Fir.Wasm.effectiveDeclarationResultKind? at hEff
      rw [hAbi] at hEff
      cases resTy with
      | void => simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
      | erased =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
          subst k; exact ⟨nofun, fun _ => rfl, nofun⟩
      | object =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
          subst k; exact ⟨nofun, (fun h => by cases h), nofun⟩
      | tagged =>
          simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
          subst k; exact ⟨nofun, (fun h => by cases h), nofun⟩
      | scalar s =>
          cases s <;> simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind] at hEff
          all_goals (subst k; exact ⟨nofun, (fun h => by cases h), nofun⟩)
      | tobject =>
          simp only [Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Option.bind, pure,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hCode] at hEff
          cases hLocs : declaredParameterKinds? decl with
          | none =>
              simp only [hLocs, Option.some.injEq] at hEff
              cases hEff; exact ⟨nofun, (fun h => by cases h), nofun⟩
          | some locals =>
              simp only [hLocs] at hEff
              cases hAct : straightLineResultKind? locals body with
              | none =>
                  simp only [hAct, Option.some.injEq] at hEff
                  cases hEff; exact ⟨nofun, (fun h => by cases h), nofun⟩
              | some actual =>
                  simp only [hAct] at hEff
                  by_cases hRef : actual.refines .tobject = true
                  · simp only [hRef, ↓reduceIte, Option.some.injEq] at hEff
                    subst k
                    cases actual <;> simp [AbiKind.refines] at hRef
                    all_goals exact ⟨nofun, (fun h => by cases h), nofun⟩
                  · simp only [hRef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEff
                    cases hEff; exact ⟨nofun, (fun h => by cases h), nofun⟩

private theorem matchesType_erased_eq {v : Spec.Value .bits32}
    (h : v.matchesType .erased = true) : v = .erased := by
  cases v with
  | erased => rfl
  | scalar s =>
      simp only [Spec.Value.matchesType] at h
      cases s <;> cases h
  | object ref =>
      cases ref with
      | tagged _ _ =>
          have hF : (ImpureType.erased == .tagged || ImpureType.erased == .tobject) = false := by decide
          simp [Spec.Value.matchesType] at h
          cases h with | inl h1 => cases h1 | inr h2 => cases h2
      | heap _ =>
          simp [Spec.Value.matchesType] at h
          cases h with | inl h1 => cases h1 | inr h2 => cases h2

private theorem specValueRel_erased_eq {am : AddrMap} {c : ConcreteValue}
    (h : SpecValueRel am c .erased) : c = .word32 Word32.zero := by
  cases h; rfl

private theorem cacheValues_publish_of_matchesKind
    {ds : List (Name × AbiKind)} {gs : List (Name × Spec.Value .bits32)}
    {name : Name} {kind : AbiKind} {value : Spec.Value .bits32}
    (before : CacheValues ds gs)
    (declared : (name, kind) ∈ ds)
    (unique : (ds.map Prod.fst).Nodup)
    (matched : ValueMatchesKind kind value) :
    CacheValues ds ((name, value) :: gs) := by
  intro other otherKind otherValue otherDeclared found
  by_cases same : other = name
  · subst other
    have sameDesc : (name, otherKind) = (name, kind) :=
      cacheKey_eq_of_nodup unique otherDeclared declared rfl
    cases sameDesc
    have foundVal : otherValue = value := by
      have hEq : some value = some otherValue := by simpa [List.lookup_cons_self] using found
      exact (Option.some.inj hEq).symm
    subst otherValue
    exact matched
  · rw [lookup_cons_other same] at found
    exact before other otherKind otherValue otherDeclared found

private theorem instanceImage_dedup_head
    {art : HostedArtifact} {init : TargetInit} {am : AddrMap}
    {name : Name} {v : Spec.Value .bits32} {gs : List (Name × Spec.Value .bits32)}
    {store : Wasm.Store Host}
    (img : InstanceImage art init am ((name, v) :: (name, v) :: gs) store) :
    InstanceImage art init am ((name, v) :: gs) store := by
  have hLook : ∀ n, ((name, v) :: (name, v) :: gs).lookup n = ((name, v) :: gs).lookup n := by
    intro n
    simp only [List.lookup_cons]
    cases n == name <;> rfl
  refine ⟨⟨fun i n k hAt => ?_⟩, fun n k val hMem hL => ?_, ?_⟩
  · simpa only [hLook] using img.slots.atSlot i n k hAt
  · exact img.typed n k val hMem (by rw [hLook]; exact hL)
  · obtain ⟨us, hSub, hOut, hRel⟩ := img.passthrough
    refine ⟨us, fun p hp => ?_, hOut, hRel⟩
    rcases List.mem_cons.mp (hSub hp) with rfl | hT
    · exact List.mem_cons_self
    · exact hT

/-- Lift `HeapRel` preservation across `cacheSetStep` to `MemRel reuse` (both bump
and free-list reuse hosts) via `MemRel.persist`. -/
private theorem cachePayload_republish_memRel
    {reuse : FirTalos.Concrete.Hosting} {tables : ClosureTables} {am : AddrMap}
    {sourceHeap persisted : Spec.Heap .bits32} {store afterCache : Wasm.Store Host}
    {name : Name} {kind : AbiKind} {c : ConcreteValue} {v : Spec.Value .bits32}
    (payload : CachePayload am kind c v)
    (hMemRel : MemRel reuse tables sourceHeap store.host.runtime.heap am)
    (hDesc : store.host.closureDescriptors = tables.descriptors)
    (hPersist : Spec.persistAt sourceHeap.size sourceHeap v = .ok persisted)
    (hOp : cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
      .Return [physicalOfLane c.toLaneValue] afterCache)
    (hHeap' : HeapRel tables persisted afterCache.host.runtime.heap am) :
    MemRel reuse tables persisted afterCache.host.runtime.heap am := by
  have hDec := decodePhysicalLane_physicalOfConcreteValue payload.compatible
  unfold cacheSetStep at hOp
  simp only [hDec] at hOp
  cases hWrite : (clearFailure store).host.runtime.writeGlobal name kind c.toLaneValue
      (clearFailure store).host.closureDescriptors with
  | error err => simp [hWrite, trap] at hOp
  | ok rtAfter =>
      simp only [hWrite] at hOp
      rcases Wasm.HostResult.Return.inj hOp with ⟨_, hAfterEq⟩
      subst afterCache
      unfold ConcreteRuntimeState.writeGlobal at hWrite
      obtain ⟨persMem, hPersG, hWrite⟩ := bind_success hWrite
      obtain ⟨updatedGl, _, hWrite⟩ := bind_success hWrite
      simp only [pure, Except.pure, Except.ok.injEq] at hWrite
      subst rtAfter
      have hHeapEq : (replaceRuntime (clearFailure store)
          { (clearFailure store).host.runtime with heap := persMem, globals := updatedGl }).host.runtime.heap =
          persMem := rfl
      rw [hHeapEq] at hHeap' ⊢
      cases payload with
      | scalar hSc =>
          have hSourceEq : sourceHeap = persisted := by
            simpa [Spec.persistAt] using hPersist
          subst persisted
          have hMemEq : persMem = store.host.runtime.heap := by
            cases hSc <;> simp [persistGlobalValue, ConcreteValue.toLaneValue,
              Spec.ScalarValue.type, scalarKind, BoxedScalarKind.abiKind, clearFailure,
              pure, Except.pure] at hPersG
            all_goals exact hPersG.symm
          rw [hMemEq]; exact hMemRel
      | @object _ addr _ objKind objRel =>
          have hMark : markPersistent store.host.runtime.heap addr tables.descriptors = .ok persMem := by
            rw [← hDesc]
            cases kind <;> simp [AbiKind.isObjectLike] at objKind
            all_goals simpa [persistGlobalValue, ConcreteValue.toLaneValue, clearFailure] using hPersG
          exact hMemRel.persist objRel hPersist hMark hHeap'

/-- Setting a cache slot does not change the state of the closure operations. -/
private theorem cacheSetStep_closures {name : Name} {kind : AbiKind} {store after : Wasm.Store Host}
    {args results : List Wasm.Value} (done : cacheSetStep name kind store args = .Return results after) :
    after.host.closureDispatch = store.host.closureDispatch ∧
      after.host.closureRemaining = store.host.closureRemaining := by
  unfold cacheSetStep at done
  repeat' first
    | (cases done; exact ⟨rfl, rfl⟩)
    | cases done
    | split at done
    | dsimp only at done

/-- Unified single-slot republish step (works for BOTH empty and previously published
slots, for EVERY `AbiKind ≠ .reuseToken` including `.erased`, and for BOTH `reuse = .frontier`
and `reuse = .lists _` hosts!), producing the exact `cacheSetStep` transition, updated
`MemRel reuse`, preserved `heapCursor`/`heapBytes`, `PublishedSlot`, and updated `InstanceImage`! -/
private theorem republish_step_and_image
    {reuse : FirTalos.Concrete.Hosting} {art : HostedArtifact} {tables : ClosureTables} {init : TargetInit}
    {am : AddrMap} {rt : Spec.Runtime .bits32} {persisted : Spec.Heap .bits32}
    {store : Wasm.Store Host}
    {name : Name} {slot setId : Nat} {kind : AbiKind}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    (instImg : InstanceImage art init am rt.globals store)
    (slotRef : CacheSlotRef art name slot kind setId)
    (hValRel : SpecValueRel am c v)
    (hMatchesKind : ValueMatchesKind kind v)
    (hNotReuse : kind ≠ .reuseToken)
    (hErased : kind = .erased → v = .erased)
    (hMemRel : MemRel reuse tables rt.heap store.host.runtime.heap am)
    (hDesc : store.host.closureDescriptors = tables.descriptors)
    (hPersist : Spec.persistAt rt.heap.size rt.heap v = .ok persisted) :
    ∃ (oldFlag oldVal : Wasm.Value) (afterCache : Wasm.Store Host),
      let publishedStore := writeWasmGlobal
        (writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue))
        (2 * slot) (.i32 1)
      store.globals.globals[2 * slot]? = some oldFlag ∧
      store.globals.globals[2 * slot + 1]? = some oldVal ∧
      cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
        .Return [physicalOfLane c.toLaneValue] afterCache ∧
      MemRel reuse tables persisted publishedStore.host.runtime.heap am ∧
      publishedStore.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      heapBytes persisted = heapBytes rt.heap ∧
      PublishedSlot publishedStore name slot kind c ∧
      InstanceImage art init am ((name, v) :: rt.globals) publishedStore ∧
      publishedStore.host.runtime.world = store.host.runtime.world ∧
      publishedStore.host.runtime.trace = store.host.runtime.trace ∧
      publishedStore.host.failure? = none ∧
      (publishedStore.host.closureDescriptors = store.host.closureDescriptors ∧
        publishedStore.host.closureDispatch = store.host.closureDispatch ∧
        publishedStore.host.closureRemaining = store.host.closureRemaining) := by
  -- Recover the existing physical cells and host slot (whether empty or already published).
  have hSlotInfo : ∃ (oldFlag oldVal : Wasm.Value) (prior : Option LaneValue),
      store.globals.globals[2 * slot]? = some oldFlag ∧
      store.globals.globals[2 * slot + 1]? = some oldVal ∧
      store.host.runtime.globals.find? name = some { name, kind, value? := prior } := by
    rcases instImg.slots.atSlot slot name kind slotRef.slotAt with
      ⟨_, cold⟩ | ⟨_, c0, _, _, warm⟩
    · obtain ⟨oldV, hOldV⟩ := cold.value
      exact ⟨.i32 0, oldV, none, cold.flag, hOldV, cold.empty⟩
    · exact ⟨.i32 1, physicalOfLane c0.toLaneValue, some c0.toLaneValue,
        warm.flag, warm.value, warm.runtimeSlot⟩
  obtain ⟨oldFlag, oldVal, prior, hOldFlag, hOldVal, hHostFound⟩ := hSlotInfo
  -- Execute `cacheSetStep` for both `kind ≠ .erased` (via `CachePayload.republish`) and `kind = .erased`.
  have hCacheExec : ∃ afterCache,
      cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
        .Return [physicalOfLane c.toLaneValue] afterCache ∧
      MemRel reuse tables persisted afterCache.host.runtime.heap am ∧
      afterCache.host.runtime.heap.heapCursor = store.host.runtime.heap.heapCursor ∧
      heapBytes persisted = heapBytes rt.heap ∧
      afterCache.host.runtime.globals.read name kind = .ok c.toLaneValue ∧
      afterCache.globals = store.globals ∧
      afterCache.host.runtime.world = store.host.runtime.world ∧
      afterCache.host.runtime.trace = store.host.runtime.trace ∧
      afterCache.host.failure? = none ∧
      afterCache.host.closureDescriptors = store.host.closureDescriptors ∧
      (∀ other, other ≠ name →
        afterCache.host.runtime.globals.find? other = store.host.runtime.globals.find? other) := by
    by_cases hIsEr : kind = .erased
    · subst kind
      have hvEr := hErased rfl
      subst v
      have hc0 := specValueRel_erased_eq hValRel
      subst c
      have hPersEq : persisted = rt.heap := by
        simpa [Spec.persistAt] using hPersist.symm
      subst persisted
      obtain ⟨updatedGlobals, hGWrite, hGUpd, _⟩ :=
        ConcreteGlobals.write_of_find (value := (ConcreteValue.word32 Word32.zero).toLaneValue) hHostFound rfl
      have hPersistG : persistGlobalValue store.host.runtime.heap .erased
          (ConcreteValue.word32 Word32.zero).toLaneValue store.host.closureDescriptors =
          .ok store.host.runtime.heap := rfl
      have hDec : decodePhysicalLane .erased
          (physicalOfLane (ConcreteValue.word32 Word32.zero).toLaneValue) =
          .ok (ConcreteValue.word32 Word32.zero).toLaneValue := rfl
      obtain ⟨afterCache, hOp, _, hCur, hRead, hGl, hW, hTr, hFail, _, _, hDesc'⟩ :=
        cacheSetStep_persistedLane hMemRel.heap rfl hPersistG hGWrite hGUpd hDec rfl
      have hSameHeap : afterCache.host.runtime.heap = store.host.runtime.heap := by
        unfold cacheSetStep at hOp
        simp only [hDec] at hOp
        have hWrite : (clearFailure store).host.runtime.writeGlobal name .erased
            (ConcreteValue.word32 Word32.zero).toLaneValue
            (clearFailure store).host.closureDescriptors =
            .ok { (clearFailure store).host.runtime with globals := updatedGlobals } := by
          simp [ConcreteRuntimeState.writeGlobal, persistGlobalValue, clearFailure, hGWrite,
            Bind.bind, Except.bind, pure, Except.pure]
        simp only [hWrite] at hOp
        rcases Wasm.HostResult.Return.inj hOp with ⟨_, hEq⟩
        subst afterCache; rfl
      have hMemRel' : MemRel reuse tables rt.heap afterCache.host.runtime.heap am := by
        rw [hSameHeap]; exact hMemRel
      refine ⟨afterCache, hOp, hMemRel', hCur, rfl, hRead, hGl, hW, hTr, hFail, hDesc', fun other hNe => ?_⟩
      exact cacheSetStep_preservesOtherHostGlobal hOp hDec hHostFound rfl hNe
    · have hPayload := CachePayload.ofRelatedMatchesKind hValRel hMatchesKind hNotReuse hIsEr
      obtain ⟨afterCache, hOp, hRel', hCur, hBytes, hRead, hGl, hW, hTr, hFail, _, _, hDesc'⟩ :=
        hPayload.republish hMemRel.heap hDesc hPersist hHostFound
      have hMemRel' := cachePayload_republish_memRel hPayload hMemRel hDesc hPersist hOp hRel'
      have hDec := decodePhysicalLane_physicalOfConcreteValue hPayload.compatible
      refine ⟨afterCache, hOp, hMemRel', hCur, hBytes, hRead, hGl, hW, hTr, hFail, hDesc', fun other hNe => ?_⟩
      exact cacheSetStep_preservesOtherHostGlobal hOp hDec hHostFound rfl hNe
  obtain ⟨afterCache, hOp, hRel', hCur, hBytes, hRead, hGl, hW, hTr, hFail, hDesc', hOtherHost⟩ := hCacheExec
  let valueStore := writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue)
  let publishedStore := writeWasmGlobal valueStore (2 * slot) (.i32 1)
  have hPubSlot : PublishedSlot publishedStore name slot kind c := by
    refine ⟨?_, ?_, hRead, hFail⟩
    · apply writeWasmGlobal_get_self (old := oldFlag)
      rw [writeWasmGlobal_get_ne (by omega), hGl]
      exact hOldFlag
    · rw [writeWasmGlobal_get_ne (by omega)]
      apply writeWasmGlobal_get_self (old := oldVal)
      rw [hGl]; exact hOldVal
  have hPhysFrame : ∀ i, i ≠ slot →
      publishedStore.globals.globals[2 * i]? = store.globals.globals[2 * i]? ∧
      publishedStore.globals.globals[2 * i + 1]? = store.globals.globals[2 * i + 1]? := by
    intro i hNe
    constructor
    · change (writeWasmGlobal valueStore (2 * slot) (.i32 1)).globals.globals[2 * i]? = _
      rw [writeWasmGlobal_get_ne (by omega)]
      change (writeWasmGlobal afterCache (2 * slot + 1) _).globals.globals[2 * i]? = _
      rw [writeWasmGlobal_get_ne (by omega), hGl]
    · change (writeWasmGlobal valueStore (2 * slot) (.i32 1)).globals.globals[2 * i + 1]? = _
      rw [writeWasmGlobal_get_ne (by omega)]
      change (writeWasmGlobal afterCache (2 * slot + 1) _).globals.globals[2 * i + 1]? = _
      rw [writeWasmGlobal_get_ne (by omega), hGl]
  have hInstImg' : InstanceImage art init am ((name, v) :: rt.globals) publishedStore := by
    obtain ⟨us, hSub, hOut, hPasRel⟩ := instImg.passthrough
    refine ⟨instImg.slots.publish (.refl am) slotRef.slotAt hValRel hPubSlot hPhysFrame
        hOtherHost hFail,
      cacheValues_publish_of_matchesKind instImg.typed (List.mem_of_getElem? slotRef.slotAt)
        (cacheDeclarationNames_unique art) hMatchesKind,
      ⟨us, fun p hp => List.mem_cons_of_mem _ (hSub hp), hOut, hPasRel⟩⟩
  exact ⟨oldFlag, oldVal, afterCache, hOldFlag, hOldVal, hOp, hRel', hCur, hBytes,
    hPubSlot, hInstImg', hW, hTr, hFail, hDesc', (cacheSetStep_closures hOp :)⟩

/-! ## 4. Target Machine Step Helpers for Cache Returns (Polymorphic `{reuse : FirTalos.Concrete.Hosting}`) -/

private theorem cache_return_to_returning
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {ls : Wasm.Locals} {xIdx : Nat} {c : ConcreteValue}
    {outer : Wasm.Program} {curLabels restFrames : List StructuredWasmFrame} {time : Nat}
    (hLabels : AllLabels curLabels)
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.localGet xIdx :: .ret :: outer), curLabels ++ restFrames⟩)
    (hLoad : ls.get xIdx = some (physicalOfLane c.toLaneValue))
    (hEmpty : ls.values = []) :
    atTime (returnMachine cache trap wm env) initial (time + 2 + curLabels.length) =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue], restFrames⟩ := by
  have hGet : Wasm.execOne 1 wm store ls (.localGet xIdx) env =
      .Fallthrough store { ls with values := [physicalOfLane c.toLaneValue] } := by
    simp only [Wasm.execOne.eq_def, hLoad, hEmpty]
  have hAtRet : atTime (returnMachine cache trap wm env) initial (time + 2) =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue], curLabels ++ restFrames⟩ := by
    rw [atTime_succ, atTime_succ, hAt]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, hGet]
  exact directCall_unwind_labels hLabels hAtRet

private theorem cacheTop_finish_returning
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {initial : StructuredWasmState Host} {store : Wasm.Store Host}
    {c : ConcreteValue} {time : Nat}
    (hAt : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue], []⟩) :
    atTime (returnMachine cache trap wm env) initial (time + 2) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
  rw [atTime_succ, atTime_succ, hAt]
  simp only [returnMachine, targetStepWithTerminal, readReturn, returnedLane_physical]

/-- A constant of an object kind is no scalar. -/
private theorem no_scalar_of_matchesKind {kind : AbiKind} {v : Spec.Value .bits32} (matches_ : ValueMatchesKind kind v)
    (notReuse : kind ≠ .reuseToken) (object : kind.isObjectLike = true) (x : Spec.ScalarValue .bits32) : v ≠ .scalar x := by
  rintro rfl
  cases kind <;> simp_all [ValueMatchesKind, AbiKind.isObjectLike]

/-- 6-step cache publication sequence (`call cacheSet`, `globalSet val`, `const 1`,
`globalSet flag`, label exit, `globalGet val`) polymorphic over `{reuse : FirTalos.Concrete.Hosting}`. -/
private theorem cacheMiss_publishAfterEvaluator_in
    {reuse : FirTalos.Concrete.Hosting} {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {name : Name} {kind : AbiKind} {slot setId : Nat}
    {physical value oldFlag : Wasm.Value}
    {afterEval afterCache : Wasm.Store Host}
    {start : StructuredWasmState Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {callerFrames : List StructuredWasmFrame} {time : Nat}
    {memTables : ClosureTables} {memHeap : Spec.Heap .bits32} {memMap : AddrMap}
    (hMem : MemRel reuse memTables memHeap afterEval.host.runtime.heap memMap)
    (fine : FirTalos.Concrete.Fine memTables memHeap memMap afterEval [physical] (.cacheSet name kind))
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (called : callIndex? art.symbolic (.runtime (.cacheSet name kind)) = some setId)
    (operation : cacheSetStep name kind afterEval [physical] =
      .Return [physical] afterCache)
    (valueCell : afterEval.globals.globals[2 * slot + 1]? = some value)
    (flagCell : afterEval.globals.globals[2 * slot]? = some oldFlag)
    (reached : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) start time =
      .inr ⟨afterEval,
        .running { locals with values := physical :: locals.values }
          (.call setId :: .globalSet (2 * slot + 1) :: .const 1 :: .globalSet (2 * slot) :: []),
        .label 0 locals.values (.globalGet (2 * slot + 1) :: rest) :: callerFrames⟩) :
    atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) start (time + 6) =
      .inr ⟨writeWasmGlobal (writeWasmGlobal afterCache (2 * slot + 1) physical) (2 * slot) (.i32 1),
        .running { locals with values := physical :: locals.values } rest, callerFrames⟩ := by
  let step := returnMachine cache trap art.adapted.wasmModule hosts.env
  let valueIndex := 2 * slot + 1
  let flagIndex := 2 * slot
  let branchFrames := .label 0 locals.values (.globalGet valueIndex :: rest) :: callerFrames
  let afterCacheResult : StructuredWasmState Host :=
    ⟨afterCache,
      .running { locals with values := physical :: locals.values }
        (.globalSet valueIndex :: .const 1 :: .globalSet flagIndex :: []), branchFrames⟩
  let valueStore := writeWasmGlobal afterCache valueIndex physical
  let afterValue : StructuredWasmState Host :=
    ⟨valueStore, .running locals (.const 1 :: .globalSet flagIndex :: []), branchFrames⟩
  let afterConst : StructuredWasmState Host :=
    ⟨valueStore, .running { locals with values := .i32 1 :: locals.values }
      (.globalSet flagIndex :: []), branchFrames⟩
  let publishedStore := writeWasmGlobal valueStore flagIndex (.i32 1)
  let afterPublished : StructuredWasmState Host := ⟨publishedStore, .running locals [], branchFrames⟩
  let afterLoad : StructuredWasmState Host :=
    ⟨publishedStore, .running { locals with values := physical :: locals.values } rest, callerFrames⟩
  have hSel : FirTalos.Concrete.hostFnIn? reuse (.cacheSet name kind) =
      some (reuse.wrap (.cacheSet name kind) (cacheSetFn name kind)) :=
    (hostFnIn?_plain (op := .cacheSet name kind) rfl reuse).trans rfl
  have cacheFacts := return_step
    (isAtomic := hostedAtomic) (trace := fun s => s.host.runtime.trace)
    (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
    (adapted := art.adaptedFromSource) (resolved := resolved) (called := called) (selected := hSel)
    (op := .cacheSet name kind) (id := setId)
    (hf := reuse.wrap (.cacheSet name kind) (cacheSetFn name kind)) (initial := afterEval) (final := afterCache)
    (args := [physical]) (results := [physical])
    (params := by rfl) (output := by rfl)
    (invoke := (FirTalos.Concrete.Hosting.wrap_cacheSet hMem fine).trans operation)
    (ls := locals) (below := locals.values)
    (rest := [.globalSet valueIndex, .const 1, .globalSet flagIndex])
    (frames := branchFrames)
  have cacheAt : atTime step start (time + 1) = .inr afterCacheResult :=
    cache_atTime_step reached (by simpa [step, returnMachine, afterCacheResult, valueIndex, flagIndex] using cacheFacts.2 time)
  have valueFound : afterCache.globals.globals[valueIndex]? = some value := by
    rw [cacheSetStep_preserves_globals operation]; simpa [valueIndex] using valueCell
  have valueAt : atTime step start (time + 2) = .inr afterValue :=
    cache_atTime_step cacheAt (by
      simpa [step, returnMachine, cacheMachine, afterCacheResult, afterValue, valueIndex] using
        (cache_atomic_set (isAtomic := hostedAtomic) (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          art.adapted.wasmModule hosts.env rfl valueFound))
  have constAt : atTime step start (time + 3) = .inr afterConst :=
    cache_atTime_step valueAt (by
      simpa [step, returnMachine, cacheMachine, afterValue, afterConst, flagIndex] using
        (cache_atomic_const_one (isAtomic := hostedAtomic) (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          art.adapted.wasmModule hosts.env rfl))
  have oldFlagAfterValue : valueStore.globals.globals[flagIndex]? = some oldFlag := by
    change (writeWasmGlobal afterCache valueIndex physical).globals.globals[flagIndex]? = some oldFlag
    rw [writeWasmGlobal_get_ne (by omega), cacheSetStep_preserves_globals operation]
    simpa [flagIndex] using flagCell
  have publishedAt : atTime step start (time + 4) = .inr afterPublished :=
    cache_atTime_step constAt (by
      simpa [step, returnMachine, cacheMachine, afterConst, afterPublished, valueStore,
        publishedStore, flagIndex] using
        (cache_atomic_set (isAtomic := hostedAtomic) (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          art.adapted.wasmModule hosts.env rfl oldFlagAfterValue))
  have valuePublished : publishedStore.globals.globals[valueIndex]? = some physical := by
    change (writeWasmGlobal valueStore flagIndex (.i32 1)).globals.globals[valueIndex]? = some physical
    rw [writeWasmGlobal_get_ne (by omega)]
    exact writeWasmGlobal_get_self valueFound
  let afterLabel : StructuredWasmState Host :=
    ⟨publishedStore, .running locals (.globalGet valueIndex :: rest), callerFrames⟩
  have labelAt : atTime step start (time + 5) = .inr afterLabel :=
    cache_atTime_step publishedAt (by simp [step, afterPublished, afterLabel, branchFrames, returnMachine, targetStepWithTerminal])
  have finalAt : atTime step start (time + 6) = .inr afterLoad :=
    cache_atTime_step labelAt (by
      simpa [step, returnMachine, cacheMachine, afterLabel, afterLoad, valueIndex] using
        (cache_atomic_get (isAtomic := hostedAtomic) (fun s => s.host.runtime.trace)
          (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
          art.adapted.wasmModule hosts.env rfl valuePublished))
  simpa [step, valueIndex, flagIndex, afterLoad, publishedStore, valueStore, Nat.add_assoc] using finalAt

/-- 8-step wrapper publication + read-return (`cacheTop` and inner `cacheNested`),
polymorphic over `{reuse : FirTalos.Concrete.Hosting}`. -/
private theorem cacheWrapper_publish_and_ret_in
    {reuse : FirTalos.Concrete.Hosting} {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {store afterCache : Wasm.Store Host}
    {name : Name} {slot setId : Nat} {kind : AbiKind}
    {physical oldFlag oldVal : Wasm.Value}
    {guardLs : Wasm.Locals} {restFrames : List StructuredWasmFrame} {time : Nat}
    {memTables : ClosureTables} {memHeap : Spec.Heap .bits32} {memMap : AddrMap}
    (hMem : MemRel reuse memTables memHeap store.host.runtime.heap memMap)
    (fine : FirTalos.Concrete.Fine memTables memHeap memMap store [physical] (.cacheSet name kind))
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (slotRef : CacheSlotRef art name slot kind setId)
    (hGuardEmpty : guardLs.values = [])
    (hOp : cacheSetStep name kind store [physical] = .Return [physical] afterCache)
    (hOldFlag : store.globals.globals[2 * slot]? = some oldFlag)
    (hOldVal : store.globals.globals[2 * slot + 1]? = some oldVal)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial time =
      .inr ⟨store, .returning [physical],
        .call 1 [] guardLs (cachePublishProg setId slot) ::
        .label 0 [] (cacheReadRetProg slot) :: restFrames⟩) :
    atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 8) =
      .inr ⟨writeWasmGlobal (writeWasmGlobal afterCache (2 * slot + 1) physical) (2 * slot) (.i32 1),
        .returning [physical], restFrames⟩ := by
  have hPopped : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 1) =
      .inr ⟨store, .running { guardLs with values := physical :: guardLs.values }
        (.call setId :: .globalSet (2 * slot + 1) :: .const 1 :: .globalSet (2 * slot) :: []),
        .label 0 guardLs.values (.globalGet (2 * slot + 1) :: [.ret]) :: restFrames⟩ := by
    rw [atTime_succ, hAt]
    simp [returnMachine, targetStepWithTerminal, cachePublishProg, cacheReadRetProg, hGuardEmpty]
  have hPublished := cacheMiss_publishAfterEvaluator_in hMem fine resolved slotRef.setCall hOp hOldVal hOldFlag hPopped
  have hEq8 : time + 8 = (time + 1 + 6) + 1 := by omega
  rw [hEq8, atTime_succ, hPublished]
  simp [returnMachine, targetStepWithTerminal, hGuardEmpty]

private theorem cacheBind_publish_and_set
    {reuse : FirTalos.Concrete.Hosting} {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {initial : StructuredWasmState Host} {store afterCache : Wasm.Store Host}
    {name : Name} {slot setId yIdx : Nat} {kind : AbiKind}
    {c : ConcreteValue} {v : Spec.Value .bits32}
    {amSaved am : AddrMap} {callerSc : Spec.Scope .bits32} {y : FVarId}
    {callerFn : Fir.Wasm.Function} {callerLs : Wasm.Locals}
    {callerRest : Wasm.Program} {restFrames : List StructuredWasmFrame}
    {oldFlag oldVal : Wasm.Value} {time : Nat}
    {memTables : ClosureTables} {memHeap : Spec.Heap .bits32} {memMap : AddrMap}
    (hMem : MemRel reuse memTables memHeap store.host.runtime.heap memMap)
    (fine : FirTalos.Concrete.Fine memTables memHeap memMap store [physicalOfLane c.toLaneValue] (.cacheSet name kind))
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (slotRef : CacheSlotRef art name slot kind setId)
    (hOp : cacheSetStep name kind store [physicalOfLane c.toLaneValue] =
      .Return [physicalOfLane c.toLaneValue] afterCache)
    (hOldFlag : store.globals.globals[2 * slot]? = some oldFlag)
    (hOldVal : store.globals.globals[2 * slot + 1]? = some oldVal)
    (hAt : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial time =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue],
        .call 1 [] callerLs (cachePublishProg setId slot) ::
        .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: callerRest) ::
        restFrames⟩)
    (hExt : amSaved.Extends am)
    (hVal : SpecValueRel am c v)
    (hSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
    (hCallerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs) :
    let publishedStore := writeWasmGlobal
      (writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue))
      (2 * slot) (.i32 1)
    ∃ callerOut : Wasm.Locals,
      Nonempty (LocalImage am (Spec.boundScope callerSc y v) (fun _ => True) callerFn callerOut) ∧
      callerOut.values = [] ∧
      atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 8) =
        .inr ⟨publishedStore, .running callerOut callerRest, restFrames⟩ := by
  let publishedStore := writeWasmGlobal
    (writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue))
    (2 * slot) (.i32 1)
  let baseLs : Wasm.Locals := { callerLs with values := [] }
  -- Step 1: pop `.call 1 [] callerLs (cachePublishProg setId slot)`
  have hPopped : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 1) =
      .inr ⟨store, .running { baseLs with values := physicalOfLane c.toLaneValue :: baseLs.values }
        (.call setId :: .globalSet (2 * slot + 1) :: .const 1 :: .globalSet (2 * slot) :: []),
        .label 0 baseLs.values (.globalGet (2 * slot + 1) :: .localSet yIdx :: callerRest) ::
        restFrames⟩ := by
    rw [atTime_succ, hAt]
    simp [returnMachine, targetStepWithTerminal, baseLs, cachePublishProg]
  -- Steps 2..7: `cacheMiss_publishAfterEvaluator_in`
  have hPublished : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 1 + 6) =
      .inr ⟨publishedStore,
        .running { baseLs with values := [physicalOfLane c.toLaneValue] }
          (.localSet yIdx :: callerRest),
        restFrames⟩ :=
    cacheMiss_publishAfterEvaluator_in hMem fine resolved slotRef.setCall hOp hOldVal hOldFlag hPopped
  -- Step 8: `.localSet yIdx`
  have hValid : yIdx < callerLs.params.length + callerLs.locals.length := by
    have hLt := findFVar?_lt_length hSlot
    simpa [hCallerImage.shape] using hLt
  let inputLs : Wasm.Locals := { baseLs with values := [physicalOfLane c.toLaneValue] }
  have hValidIn : yIdx < inputLs.params.length + inputLs.locals.length := hValid
  obtain ⟨updated, hSetOk⟩ := locals_set?_exists (locals := inputLs)
    (value := physicalOfLane c.toLaneValue) hValidIn
  have hSetExec : Wasm.execOne 1 art.adapted.wasmModule publishedStore inputLs (.localSet yIdx) hosts.env =
      .Fallthrough publishedStore { updated with values := [] } := by
    simp only [Wasm.execOne.eq_def, inputLs, hSetOk]
  have hDone : atTime (returnMachine cache trap art.adapted.wasmModule hosts.env) initial (time + 8) =
      .inr ⟨publishedStore, .running { updated with values := [] } callerRest, restFrames⟩ := by
    have hEq8 : time + 8 = (time + 1 + 6) + 1 := by omega
    rw [hEq8, atTime_succ, hPublished]
    simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, inputLs, baseLs] at hSetExec ⊢
    rw [hSetExec]
  have hLens := locals_lengths_of_set? hSetOk
  have hUpd : LocalUpdate callerLs { updated with values := [] } yIdx (physicalOfLane c.toLaneValue) := by
    have hU := localUpdate_of_set? hSetOk
    exact ⟨hU.1, fun {j} hj => hU.2 hj⟩
  let img' := hCallerImage.assign hSlot hExt hVal hUpd hLens.1 hLens.2
  exact ⟨{ updated with values := [] },
    ⟨{ img' with reads := fun _ get => img'.reads (.inr trivial) get }⟩, rfl, hDone⟩

/-! ## 5. Return Theorems for `cacheTop`, `cacheBind`, `cacheNested` -/

private theorem source_return_to_ret
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat}
    {sc : Spec.Scope .bits32} {x : FVarId} {resTy : ImpureType} {v : Spec.Value .bits32}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (hSrc : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
      .inr ⟨.code sc (.return x), sFrames, rt⟩)
    (hResEq : sc.result = some resTy)
    (hGet : sc.get x = .ok v)
    (hMatch : v.matchesType resTy = true)
    (hNotVoid : resTy ≠ .void) :
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) =
      .inr ⟨.ret v, sFrames, rt⟩ := by
  have hChk : Spec.checkedValue v resTy = .ok v := by
    cases resTy with
    | void => exact False.elim (hNotVoid rfl)
    | erased =>
        have hv := matchesType_erased_eq hMatch
        subst v
        have hCond : (ImpureType.erased == .erased || ImpureType.erased == .void) = true := by decide
        have hLoc : (Spec.Value.erased (a := .bits32)).loc?.isNone = true := rfl
        have hMT : (Spec.Value.erased (a := .bits32)).matchesType .tobject = true := rfl
        simp [Spec.checkedValue, hCond, Spec.ensure, hLoc, hMT,
          Bind.bind, Except.bind, pure, Except.pure]
    | object =>
        have hCond : (ImpureType.object == .erased || ImpureType.object == .void) = false := by decide
        simp [Spec.checkedValue, hCond, Spec.ensure, hMatch, Bind.bind, Except.bind, pure, Except.pure]
    | tagged =>
        have hCond : (ImpureType.tagged == .erased || ImpureType.tagged == .void) = false := by decide
        simp [Spec.checkedValue, hCond, Spec.ensure, hMatch, Bind.bind, Except.bind, pure, Except.pure]
    | tobject =>
        have hCond : (ImpureType.tobject == .erased || ImpureType.tobject == .void) = false := by decide
        simp [Spec.checkedValue, hCond, Spec.ensure, hMatch, Bind.bind, Except.bind, pure, Except.pure]
    | scalar s =>
        have hCond : (ImpureType.scalar s == .erased || ImpureType.scalar s == .void) = false := by
          cases s <;> decide
        simp [Spec.checkedValue, hCond, Spec.ensure, hMatch, Bind.bind, Except.bind, pure, Except.pure]
  rw [Spec.atTime, hSrc]
  simp [Spec.step, Spec.advance, Spec.runCode, hGet, hResEq, hChk,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem clearFailure_of_none (store : Wasm.Store Host)
    (hNone : store.host.failure? = none) : clearFailure store = store := by
  rcases store with
    ⟨globals, globalIds, functionIds, mem, extraMems, memoryCaps, memoryIds,
      dataSegments, tables, tableIds, elementSegments, elementValues, tagIds,
      exns, gcHeap, host⟩
  rcases host with ⟨rt, cd, cdesc, capp, pending, ext, fail⟩
  simp only at hNone; subst fail; rfl

private theorem persistAt_error_eq_invalid (d : Nat) (h : Spec.Heap .bits32)
    (u : Spec.Value .bits32) (e : Spec.Fault)
    (hE : Spec.persistAt d h u = .error e) : e = .invalid := by
  induction d generalizing h u with
  | zero =>
      cases u with
      | erased | scalar _ => simp [Spec.persistAt] at hE
      | object ref =>
          cases ref with
          | tagged _ _ => simp [Spec.persistAt] at hE
          | heap _ => simp [Spec.persistAt] at hE; exact hE.symm
  | succ d ih =>
      cases u with
      | erased | scalar _ => simp [Spec.persistAt] at hE
      | object ref =>
          cases ref with
          | tagged _ _ => simp [Spec.persistAt] at hE
          | heap l =>
              rw [Spec.persistAt] at hE
              cases hL : Spec.live h l with
              | error e1 =>
                  simp only [hL, Bind.bind, Except.bind, Except.error.injEq] at hE
                  subst e
                  unfold Spec.live Spec.need Spec.ensure at hL
                  cases hAt : h[l]? with
                  | none =>
                      simp only [hAt, Bind.bind, Except.bind, Except.error.injEq] at hL
                      exact hL.symm
                  | some c =>
                      simp only [hAt, Bind.bind, Except.bind] at hL
                      by_cases hLv : c.live = true
                      · simp [hLv, pure, Except.pure] at hL
                      · simp only [hLv, Bool.false_eq_true, ↓reduceIte, Except.error.injEq] at hL
                        exact hL.symm
              | ok c =>
                  simp only [hL, Bind.bind, Except.bind] at hE
                  by_cases hP : c.persistent = true
                  · simp [hP, pure, Except.pure] at hE
                  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hE
                    have hFold : ∀ (xs : List (Spec.Value .bits32)) (acc : Spec.Heap .bits32),
                        xs.foldlM (Spec.persistAt d) acc = .error e → e = .invalid := by
                      intro xs
                      induction xs with
                      | nil => intro acc hF; simp [pure, Except.pure] at hF
                      | cons u0 us ihL =>
                          intro acc hF; rw [List.foldlM_cons] at hF
                          cases h1 : Spec.persistAt d acc u0 with
                          | error e1 =>
                              simp only [h1, Bind.bind, Except.bind, Except.error.injEq] at hF
                              subst e; exact ih acc u0 h1
                          | ok mid =>
                              simp only [h1, Bind.bind, Except.bind] at hF
                              exact ihL mid hF
                    exact hFold c.object.fields.toList _ (by simpa [← Array.foldlM_toList] using hE)

/-- **Return theorem for `GeneralFrameV2.cacheTop` (`{reuse : FirTalos.Concrete.Hosting}`):**
Top-level routed `closedLazy` export miss. Executes evaluator return, label unwind,
`cacheWrapper_publish_and_ret_in` (`cacheSetStep` + Wasm value/flag writes + read & return),
and top-level termination, directly against `st.cachesRel : InstanceImage` and
`st.heapRel : MemRel reuse`. -/
theorem generalFrameV2_cacheTop_return
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      CustomFrame budgetGuard input init am0 initial reuse}
    {x : FVarId} {name : Name} {slot setId : Nat}
    {guardLs : Wasm.Locals}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hBody : st.body = .return x)
    (hSFrames : st.sFrames = [.cache name])
    (hWFrames : st.restWasm =
      [.call 1 [] guardLs (cachePublishProg setId slot),
       .label 0 [] (cacheReadRetProg slot)])
    (slotRef : CacheSlotRef art name slot st.retKind setId)
    (hGuardEmpty : guardLs.values = [])
    (hRet : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) :
    Nonempty (GeneralStepOutcome st) := by
  obtain ⟨v, hGet, hVMatches⟩ := hRet
  obtain ⟨hNotReuse, hErTy, hNotVoid⟩ :=
    lowerDecl_retKind_facts st.declCode st.declTy st.lowered (st.results (st.return_not_void hBody))
  have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (st.n + 1) =
      .inr ⟨.ret v, [.cache name], st.rt⟩ := by
    have hS := st.sourceAt; rw [hBody, hSFrames] at hS
    exact source_return_to_ret hS st.resEq hGet hVMatches hNotVoid
  cases hWhole : Spec.deepLive st.rt.heap.size st.rt.heap v with
  | false =>
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | true =>
  cases hPers : Spec.persistAt st.rt.heap.size st.rt.heap v with
  | error err =>
      have hErrInv : err = .invalid := persistAt_error_eq_invalid _ _ _ err hPers
      subst err
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | ok persisted =>
      let finalRt : Spec.Runtime .bits32 :=
        { st.rt with heap := persisted, globals := (name, v) :: st.rt.globals }
      have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inr ⟨.ret v, [], finalRt⟩ := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, finalRt,
          Bind.bind, Except.bind, pure, Except.pure]
      obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
      obtain ⟨xIdx, hXSlot, hXPhys⟩ := st.image.physical hLocC
      have hCodeRet : st.code = [.localGet x, .ret] := return_compiled (hBody ▸ st.compiled)
      have hProgRet : st.prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ st.emitted) hXSlot
      have hVMatchesKind : ValueMatchesKind st.retKind v :=
        st.retSound st.retKind v (by cases st.retKind <;> rfl) hVMatches
      have hErVal : st.retKind = .erased → v = .erased := fun h =>
        matchesType_erased_eq (hErTy h ▸ hVMatches)
      obtain ⟨oldFlag, oldVal, afterCache, hOldFlag, hOldVal, hOp, hMemRel', hCur, _, _, hInstImg',
          hWorld', hTrace', _, _⟩ :=
        republish_step_and_image st.cachesRel slotRef hValRel hVMatchesKind hNotReuse hErVal
          st.heapRel st.descriptors hPers
      let publishedStore := writeWasmGlobal
        (writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue))
        (2 * slot) (.i32 1)
      have hTgt0 := st.targetAt
      rw [hProgRet, hWFrames] at hTgt0
      have hReturning := cache_return_to_returning st.labelStack.allLabels hTgt0 hXPhys st.emptyStack
      have hAfterPub := cacheWrapper_publish_and_ret_in st.heapRel ⟨st.descriptors, c, v, _, rfl, hValRel, hPers, no_scalar_of_matchesKind hVMatchesKind hNotReuse⟩ resolved slotRef hGuardEmpty hOp
        hOldFlag hOldVal hReturning
      have hTerm := cacheTop_finish_returning hAfterPub
      have hGenuineFinal : GenuineCaches mod oracle input.rt → GenuineCaches mod oracle finalRt :=
        fun hGen0 => genuineCaches_of_atTime accepted entryArgs owned admissible hGen0 hAtRet2
      have hTrFinal : TraceRel Eq
          (publishedStore.host.runtime.trace.filterMap (services.observe tgt))
          (publicObservedTrace mod finalRt.trace) := by
        rw [hTrace']; exact st.traceRel
      have hWorldFinal : publishedStore.host.runtime.world = finalRt.world :=
        hWorld'.trans st.worldEq
      exact ⟨.topReturn (st.n + 2) (st.time + 2 + st.curLabels.length + 8 + 2) finalRt v c st.am
          publishedStore hAtRet2 hTrFinal hWorldFinal hInstImg'.view hGenuineFinal st.amExt
          hMemRel' hValRel hCur hTerm⟩

/-- **Return theorem for `GeneralFrameV2.cacheBind` (`{reuse : FirTalos.Concrete.Hosting}`):**
Direct inline `closedLazy` call miss. Executes evaluator return, label unwind,
caller's `cachePublishProg` (`cacheSetStep` + Wasm value/flag writes), guard label exit,
`.globalGet (2 * slot + 1)`, and `.localSet yIdx`, resuming the caller continuation `tail`
with preserved `InstanceImage`, `MemRel reuse`, and `WithinBudget`. -/
theorem generalFrameV2_cacheBind_return
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      CustomFrame budgetGuard input init am0 initial reuse}
    {x : FVarId} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
    {name : Name} {slot setId yIdx : Nat}
    {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
    {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
    {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
    {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
    {letTy callerResTy : ImpureType} {restCode : List Instruction}
    {restProg callerOuter : Wasm.Program}
    {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
    {amSaved : AddrMap} {callerRetKind ky : AbiKind}
    (hCustomMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hBody : st.body = .return x)
    (hSFrames : st.sFrames = .cache name :: .bind callerSc y letTy tail :: sRest)
    (hWFrames : st.restWasm =
      .call 1 [] callerLs (cachePublishProg setId slot) ::
      .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
      (callerCurLabels ++ wRest))
    (slotRef : CacheSlotRef art name slot st.retKind setId)
    (hCMem : callerDecl ∈ mod.program.decls)
    (hCCode : callerDecl.value = .code callerBody)
    (hCLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl = .ok (some callerFn))
    (hCResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
    (hCTailSub : SubCode tail callerBody)
    (hCCheck : ∃ g, Spec.Check.code g tail = .ok ())
    (hCDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
    (hCResEq : callerSc.result = some callerResTy)
    (hCLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
    (hCComp : compileCode
      { program := mod.program
        localKinds := callerFn.params.toList ++ callerFn.locals.toList
        joins := callerJoinsCtx
        cachedDeclarations := caches
        closureCandidates? := closureCands } tail = .ok restCode)
    (hCEmit : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
    (hCRestChk : checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
      (some []) restCode = .ok callerFlow)
    (hCYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
    (hCYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
    (hCCompat : st.retKind.leanCompatible ky = true)
    (hCNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
    (hCRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
      v.matchesType callerResTy = true → ValueMatchesKind ky' v)
    (hCImg : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
    (hCKS : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
    (hCHyg : ImpureHygiene.BinderNamesUnique
      (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
        (y :: ImpureHygiene.codeBinders tail)))
    (hCLblStack : LabelStackRel mod art.symbolic callerFn caches closureCands
      callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
      callerSc.env callerCheckLabels callerFlow)
    (hAmSavedExt : amSaved.Extends st.am)
    (hTailStack : GeneralFrameStackRel mod art caches closureCands CustomFrame
      sRest wRest amSaved callerRetKind)
    (hRet : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) :
    Nonempty (GeneralStepOutcome st) := by
  obtain ⟨v, hGet, hVMatches⟩ := hRet
  obtain ⟨hNotReuse, hErTy, hNotVoid⟩ :=
    lowerDecl_retKind_facts st.declCode st.declTy st.lowered (st.results (st.return_not_void hBody))
  have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (st.n + 1) =
      .inr ⟨.ret v, .cache name :: .bind callerSc y letTy tail :: sRest, st.rt⟩ := by
    have hS := st.sourceAt; rw [hBody, hSFrames] at hS
    exact source_return_to_ret hS st.resEq hGet hVMatches hNotVoid
  cases hWhole : Spec.deepLive st.rt.heap.size st.rt.heap v with
  | false =>
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | true =>
  cases hPers : Spec.persistAt st.rt.heap.size st.rt.heap v with
  | error err =>
      have hErrInv : err = .invalid := persistAt_error_eq_invalid _ _ _ err hPers
      subst err
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | ok persisted =>
      let rt' : Spec.Runtime .bits32 :=
        { st.rt with heap := persisted, globals := (name, v) :: st.rt.globals }
      have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inr ⟨.ret v, .bind callerSc y letTy tail :: sRest, rt'⟩ := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, rt',
          Bind.bind, Except.bind, pure, Except.pure]
      rcases return_frame_progress_or_fault hAtRet2 hCLetKept with ⟨_, hStepPop⟩ | hFaultPop
      · have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 3) =
            .inr ⟨.code (Spec.boundScope callerSc y v) tail, sRest, rt'⟩ := by
          rw [Spec.atTime, hAtRet2]; exact hStepPop oracle
        obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
        obtain ⟨xIdx, hXSlot, hXPhys⟩ := st.image.physical hLocC
        have hCodeRet : st.code = [.localGet x, .ret] := return_compiled (hBody ▸ st.compiled)
        have hProgRet : st.prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ st.emitted) hXSlot
        have hVMatchesKind : ValueMatchesKind st.retKind v :=
          st.retSound st.retKind v (by cases st.retKind <;> rfl) hVMatches
        have hErVal : st.retKind = .erased → v = .erased := fun h =>
          matchesType_erased_eq (hErTy h ▸ hVMatches)
        obtain ⟨oldFlag, oldVal, afterCache, hOldFlag, hOldVal, hOp, hMemRel', hCur', hBytes',
            _, hInstImg', hWorld', hTrace', hFail', hDesc'⟩ :=
          republish_step_and_image st.cachesRel slotRef hValRel hVMatchesKind hNotReuse hErVal
            st.heapRel st.descriptors hPers
        let publishedStore := writeWasmGlobal
          (writeWasmGlobal afterCache (2 * slot + 1) (physicalOfLane c.toLaneValue))
          (2 * slot) (.i32 1)
        have hTgt0 := st.targetAt
        rw [hProgRet, hWFrames] at hTgt0
        have hReturning := cache_return_to_returning st.labelStack.allLabels hTgt0 hXPhys st.emptyStack
        obtain ⟨callerOut, ⟨hCallerImg'⟩, hCallerEmpty, hTargetNext⟩ :=
          cacheBind_publish_and_set st.heapRel ⟨st.descriptors, c, v, _, rfl, hValRel, hPers, no_scalar_of_matchesKind hVMatchesKind hNotReuse⟩ resolved slotRef hOp hOldFlag hOldVal hReturning
            hAmSavedExt hValRel hCYSlot hCImg
        obtain ⟨hFreshY, hNextHyg⟩ := binderNamesUnique_let_step hCHyg
        have hEnvExtY : EnvExtends callerSc.env (Spec.boundScope callerSc y v).env :=
          EnvExtends.cons_fresh fun p hp => hFreshY p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hTr' : TraceRel Eq
            (publishedStore.host.runtime.trace.filterMap (services.observe tgt))
            (publicObservedTrace mod rt'.trace) := by
          rw [hTrace']; exact st.traceRel
        have hHiddenWorld' : ∀ (i : Nat), i ≤ publishedStore.host.runtime.trace.size →
            (∀ j, i ≤ j → (hj : j < publishedStore.host.runtime.trace.size) →
              services.observe tgt publishedStore.host.runtime.trace[j] = none) →
            (match i with
             | 0 => init.world
             | k + 1 =>
               match publishedStore.host.runtime.trace[k]? with
               | some e => e.worldAfter
               | none => init.world) = publishedStore.host.runtime.world := by
          rw [hTrace', hWorld']; exact st.hiddenWorld
        have hCharge' : budgetGuard → ∀ {extra}, WithinReserve extra init.state.mem input.rt →
            WithinReserve extra publishedStore.host.runtime.heap rt' := by
          intro hG extra hInitB
          have hB := st.chargeKeep hG hInitB
          unfold WithinReserve at hB ⊢
          rw [hCur']
          simpa [rt', hBytes'] using hB
        let st' : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
            CustomFrame budgetGuard input init am0 initial reuse :=
          { n := st.n + 3
            time := st.time + 2 + st.curLabels.length + 8
            decl := callerDecl, declBody := callerBody, fn := callerFn
            labels := callerLabels, joinsCtx := callerJoinsCtx
            checkLabels := callerCheckLabels, curFlow := callerFlow
            sc := Spec.boundScope callerSc y v, body := tail, sFrames := sRest, rt := rt'
            am := st.am, store := publishedStore, ls := callerOut
            code := restCode, prog := restProg, outer := callerOuter
            curLabels := callerCurLabels, restWasm := wRest
            resTy := callerResTy, retKind := callerRetKind
            declMem := hCMem, declCode := hCCode, lowered := hCLowered, results := hCResults
            bodySub := hCTailSub, checkCode := hCCheck
            declTy := hCDeclTy, resEq := hCResEq, retSound := hCRetSound
            compiled := hCComp, emitted := hCEmit, validated := hCRestChk, nodup := hCNodup
            image := hCallerImg', emptyStack := hCallerEmpty
            kindSound := KindSound.bind hCKS (fun k' hk' => by
              rw [hCYKind] at hk'; cases hk'; exact st.retSound _ v hCCompat hVMatches)
            hygiene := by simpa [Spec.boundScope] using hNextHyg
            labelStack := hCLblStack.extendEnv hEnvExtY
            stackRel := hTailStack.mono hCustomMono hAmSavedExt
            sourceAt := hAtNext
            traceRel := hTr', worldEq := hWorld'.trans st.worldEq, hiddenWorld := hHiddenWorld'
            cachesRel := hInstImg', cacheLayout := st.cacheLayout
            genuineLift := genuineLift_of_atTime accepted entryArgs owned admissible hAtNext
            amExt := st.amExt, heapRel := hMemRel'
            descriptors := hDesc'.1.trans st.descriptors
            idle := hDesc'.2.2.trans st.idle, dispatch := hDesc'.2.1.trans st.dispatch
            ready := clearFailure_of_none publishedStore hFail'
            chargeKeep := hCharge', targetAt := hTargetNext }
        exact ⟨.next st' (by dsimp only [st']; omega) (by dsimp only [st']; omega)
          (.inl (by dsimp only [st']; omega))⟩
      · exact ⟨.sourceFault (st.n + 3) st.rt.trace hFaultPop rfl (.other hAtRet2 trivial)⟩

/-- **Return theorem for `GeneralFrameV2.cacheNested` (`{reuse : FirTalos.Concrete.Hosting}`):**
Double-publication routed inline miss. Private evaluator returns first to the routed
wrapper's `cachePublishProg` + `cacheReadRetProg` (first publication), then to the caller's
inline `cachePublishProg` + `.globalGet` + `.localSet` (second publication, via
`persistAt_idempotent` + `republish_step_and_image`), resuming the caller continuation `tail`
with preserved `InstanceImage`, `MemRel reuse`, and `WithinBudget`. -/
theorem generalFrameV2_cacheNested_return
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    {st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      CustomFrame budgetGuard input init am0 initial reuse}
    {x : FVarId} {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
    {name : Name} {slot setId yIdx : Nat}
    {guardLs : Wasm.Locals}
    {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
    {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
    {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
    {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
    {letTy callerResTy : ImpureType} {restCode : List Instruction}
    {restProg callerOuter : Wasm.Program}
    {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
    {amSaved : AddrMap} {callerRetKind ky : AbiKind}
    (hCustomMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (hBody : st.body = .return x)
    (hSFrames : st.sFrames = .cache name :: .bind callerSc y letTy tail :: sRest)
    (hWFrames : st.restWasm =
      .call 1 [] guardLs (cachePublishProg setId slot) ::
      .label 0 [] (cacheReadRetProg slot) ::
      .call 1 [] callerLs (cachePublishProg setId slot) ::
      .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
      (callerCurLabels ++ wRest))
    (slotRef : CacheSlotRef art name slot st.retKind setId)
    (hGuardEmpty : guardLs.values = [])
    (hCMem : callerDecl ∈ mod.program.decls)
    (hCCode : callerDecl.value = .code callerBody)
    (hCLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl = .ok (some callerFn))
    (hCResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
    (hCTailSub : SubCode tail callerBody)
    (hCCheck : ∃ g, Spec.Check.code g tail = .ok ())
    (hCDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
    (hCResEq : callerSc.result = some callerResTy)
    (hCLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
    (hCComp : compileCode
      { program := mod.program
        localKinds := callerFn.params.toList ++ callerFn.locals.toList
        joins := callerJoinsCtx
        cachedDeclarations := caches
        closureCandidates? := closureCands } tail = .ok restCode)
    (hCEmit : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
    (hCRestChk : checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
      (some []) restCode = .ok callerFlow)
    (hCYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
    (hCYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
    (hCCompat : st.retKind.leanCompatible ky = true)
    (hCNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
    (hCRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
      v.matchesType callerResTy = true → ValueMatchesKind ky' v)
    (hCImg : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
    (hCKS : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
    (hCHyg : ImpureHygiene.BinderNamesUnique
      (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
        (y :: ImpureHygiene.codeBinders tail)))
    (hCLblStack : LabelStackRel mod art.symbolic callerFn caches closureCands
      callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
      callerSc.env callerCheckLabels callerFlow)
    (hAmSavedExt : amSaved.Extends st.am)
    (hTailStack : GeneralFrameStackRel mod art caches closureCands CustomFrame
      sRest wRest amSaved callerRetKind)
    (hRet : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) :
    Nonempty (GeneralStepOutcome st) := by
  obtain ⟨v, hGet, hVMatches⟩ := hRet
  obtain ⟨hNotReuse, hErTy, hNotVoid⟩ :=
    lowerDecl_retKind_facts st.declCode st.declTy st.lowered (st.results (st.return_not_void hBody))
  have hAtRet1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (st.n + 1) =
      .inr ⟨.ret v, .cache name :: .bind callerSc y letTy tail :: sRest, st.rt⟩ := by
    have hS := st.sourceAt; rw [hBody, hSFrames] at hS
    exact source_return_to_ret hS st.resEq hGet hVMatches hNotVoid
  cases hWhole : Spec.deepLive st.rt.heap.size st.rt.heap v with
  | false =>
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | true =>
  cases hPers : Spec.persistAt st.rt.heap.size st.rt.heap v with
  | error err =>
      have hErrInv : err = .invalid := persistAt_error_eq_invalid _ _ _ err hPers
      subst err
      have hFault : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inl (.goesWrong st.rt.trace) := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, Bind.bind, Except.bind]
      exact ⟨.sourceFault (st.n + 2) st.rt.trace hFault rfl (.other hAtRet1 trivial)⟩
  | ok persisted =>
      let rt' : Spec.Runtime .bits32 :=
        { st.rt with heap := persisted, globals := (name, v) :: st.rt.globals }
      have hAtRet2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          (Spec.start mod entry input.args input.rt) (st.n + 2) =
          .inr ⟨.ret v, .bind callerSc y letTy tail :: sRest, rt'⟩ := by
        rw [Spec.atTime, hAtRet1]
        simp [Spec.step, Spec.advance, Spec.cache, Spec.ensure, hWhole, hPers, rt',
          Bind.bind, Except.bind, pure, Except.pure]
      rcases return_frame_progress_or_fault hAtRet2 hCLetKept with ⟨_, hStepPop⟩ | hFaultPop
      · have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 3) =
            .inr ⟨.code (Spec.boundScope callerSc y v) tail, sRest, rt'⟩ := by
          rw [Spec.atTime, hAtRet2]; exact hStepPop oracle
        obtain ⟨c, hLocC, hValRel⟩ := st.image.reads trivial hGet
        obtain ⟨xIdx, hXSlot, hXPhys⟩ := st.image.physical hLocC
        have hCodeRet : st.code = [.localGet x, .ret] := return_compiled (hBody ▸ st.compiled)
        have hProgRet : st.prog = [.localGet xIdx, .ret] := return_adapted (hCodeRet ▸ st.emitted) hXSlot
        have hVMatchesKind : ValueMatchesKind st.retKind v :=
          st.retSound st.retKind v (by cases st.retKind <;> rfl) hVMatches
        have hErVal : st.retKind = .erased → v = .erased := fun h =>
          matchesType_erased_eq (hErTy h ▸ hVMatches)
        -- First publication (inner routed wrapper)
        obtain ⟨oldFlag1, oldVal1, afterCache1, hOldFlag1, hOldVal1, hOp1, hMemRel1, hCur1, hBytes1,
            _, hInstImg1, hWorld1, hTrace1, _, hDesc1⟩ :=
          republish_step_and_image st.cachesRel slotRef hValRel hVMatchesKind hNotReuse hErVal
            st.heapRel st.descriptors hPers
        -- Second publication (outer caller inline guard, via `persistAt_idempotent`)
        have hPers2 : Spec.persistAt persisted.size persisted v = .ok persisted :=
          persistAt_idempotent hPers
        obtain ⟨oldFlag2, oldVal2, afterCache2, hOldFlag2, hOldVal2, hOp2, hMemRel2, hCur2, _,
            _, hInstImg2Dup, hWorld2, hTrace2, hFail2, hDesc2⟩ :=
          republish_step_and_image (rt := rt') hInstImg1 slotRef hValRel hVMatchesKind hNotReuse hErVal
            hMemRel1 (hDesc1.1.trans st.descriptors) hPers2
        have hInstImg2 : InstanceImage art init st.am rt'.globals
            (writeWasmGlobal (writeWasmGlobal afterCache2 (2 * slot + 1) (physicalOfLane c.toLaneValue))
              (2 * slot) (.i32 1)) :=
          instanceImage_dedup_head hInstImg2Dup
        let store2 := writeWasmGlobal
          (writeWasmGlobal afterCache2 (2 * slot + 1) (physicalOfLane c.toLaneValue))
          (2 * slot) (.i32 1)
        -- Execute target steps: return + unwind → inner wrapper publish+ret → outer caller publish+set
        have hTgt0 := st.targetAt
        rw [hProgRet, hWFrames] at hTgt0
        have hReturning := cache_return_to_returning st.labelStack.allLabels hTgt0 hXPhys st.emptyStack
        have hAfterInner := cacheWrapper_publish_and_ret_in st.heapRel ⟨st.descriptors, c, v, _, rfl, hValRel, hPers, no_scalar_of_matchesKind hVMatchesKind hNotReuse⟩ resolved slotRef hGuardEmpty hOp1
          hOldFlag1 hOldVal1 hReturning
        obtain ⟨callerOut, ⟨hCallerImg'⟩, hCallerEmpty, hTargetNext⟩ :=
          cacheBind_publish_and_set hMemRel1 ⟨hDesc1.1.trans st.descriptors, c, v, _, rfl, hValRel, hPers2, no_scalar_of_matchesKind hVMatchesKind hNotReuse⟩ resolved slotRef hOp2 hOldFlag2 hOldVal2 hAfterInner
            hAmSavedExt hValRel hCYSlot hCImg
        obtain ⟨hFreshY, hNextHyg⟩ := binderNamesUnique_let_step hCHyg
        have hEnvExtY : EnvExtends callerSc.env (Spec.boundScope callerSc y v).env :=
          EnvExtends.cons_fresh fun p hp => hFreshY p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
        have hTraceAll : store2.host.runtime.trace = st.store.host.runtime.trace :=
          hTrace2.trans hTrace1
        have hWorldAll : store2.host.runtime.world = st.store.host.runtime.world :=
          hWorld2.trans hWorld1
        have hCurAll : store2.host.runtime.heap.heapCursor = st.store.host.runtime.heap.heapCursor :=
          hCur2.trans hCur1
        have hTr' : TraceRel Eq
            (store2.host.runtime.trace.filterMap (services.observe tgt))
            (publicObservedTrace mod rt'.trace) := by
          rw [hTraceAll]; exact st.traceRel
        have hHiddenWorld' : ∀ (i : Nat), i ≤ store2.host.runtime.trace.size →
            (∀ j, i ≤ j → (hj : j < store2.host.runtime.trace.size) →
              services.observe tgt store2.host.runtime.trace[j] = none) →
            (match i with
             | 0 => init.world
             | k + 1 =>
               match store2.host.runtime.trace[k]? with
               | some e => e.worldAfter
               | none => init.world) = store2.host.runtime.world := by
          rw [hTraceAll, hWorldAll]; exact st.hiddenWorld
        have hCharge' : budgetGuard → ∀ {extra}, WithinReserve extra init.state.mem input.rt →
            WithinReserve extra store2.host.runtime.heap rt' := by
          intro hG extra hInitB
          have hB := st.chargeKeep hG hInitB
          unfold WithinReserve at hB ⊢
          rw [hCurAll]
          simpa [rt', hBytes1] using hB
        let st' : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
            CustomFrame budgetGuard input init am0 initial reuse :=
          { n := st.n + 3
            time := st.time + 2 + st.curLabels.length + 8 + 8
            decl := callerDecl, declBody := callerBody, fn := callerFn
            labels := callerLabels, joinsCtx := callerJoinsCtx
            checkLabels := callerCheckLabels, curFlow := callerFlow
            sc := Spec.boundScope callerSc y v, body := tail, sFrames := sRest, rt := rt'
            am := st.am, store := store2, ls := callerOut
            code := restCode, prog := restProg, outer := callerOuter
            curLabels := callerCurLabels, restWasm := wRest
            resTy := callerResTy, retKind := callerRetKind
            declMem := hCMem, declCode := hCCode, lowered := hCLowered, results := hCResults
            bodySub := hCTailSub, checkCode := hCCheck
            declTy := hCDeclTy, resEq := hCResEq, retSound := hCRetSound
            compiled := hCComp, emitted := hCEmit, validated := hCRestChk, nodup := hCNodup
            image := hCallerImg', emptyStack := hCallerEmpty
            kindSound := KindSound.bind hCKS (fun k' hk' => by
              rw [hCYKind] at hk'; cases hk'; exact st.retSound _ v hCCompat hVMatches)
            hygiene := by simpa [Spec.boundScope] using hNextHyg
            labelStack := hCLblStack.extendEnv hEnvExtY
            stackRel := hTailStack.mono hCustomMono hAmSavedExt
            sourceAt := hAtNext
            traceRel := hTr', worldEq := hWorldAll.trans st.worldEq, hiddenWorld := hHiddenWorld'
            cachesRel := hInstImg2, cacheLayout := st.cacheLayout
            genuineLift := genuineLift_of_atTime accepted entryArgs owned admissible hAtNext
            amExt := st.amExt, heapRel := hMemRel2
            descriptors := (hDesc2.1.trans hDesc1.1).trans st.descriptors
            idle := (hDesc2.2.2.trans hDesc1.2.2).trans st.idle
            dispatch := (hDesc2.2.1.trans hDesc1.2.1).trans st.dispatch
            ready := clearFailure_of_none store2 hFail2
            chargeKeep := hCharge', targetAt := hTargetNext }
        exact ⟨.next st' (by dsimp only [st']; omega) (by dsimp only [st']; omega)
          (.inl (by dsimp only [st']; omega))⟩
      · exact ⟨.sourceFault (st.n + 3) st.rt.trace hFaultPop rfl (.other hAtRet2 trivial)⟩

/-- **Unified return discharge (`{reuse : FirTalos.Concrete.Hosting}`):**
Discharges ALL non-`erasedBind` `GeneralFrameV2` frames (`cacheTop`, `cacheBind`, `cacheNested`)
directly against `st.cachesRel : InstanceImage` and `st.heapRel : MemRel reuse`, eliminating
the `cacheFrameReturn` obligation from `HostedGeneralCases.lean` completely! -/
theorem generalFrameV2_cacheFrame_return
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (tablesEq : tables = .ofModule art.symbolic)
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      (GeneralFrameV2 mod art caches closureCands) budgetGuard input init am0 initial reuse)
    (x : FVarId)
    (hBody : st.body = .return x)
    (hFrame : GeneralFrameV2 mod art caches closureCands
      st.sFrames st.restWasm st.am st.retKind)
    (hNotErased : ¬ ErasedBindFrameData mod art caches closureCands
      (GeneralFrameV2 mod art caches closureCands) st.sFrames st.restWasm st.am st.retKind)
    (hRet : ∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true)
    [FirTalos.ClosureShapes.Serves mod.program reuse] :
    Nonempty (GeneralStepOutcome st) := by
  generalize hSF : st.sFrames = sf at hFrame hNotErased
  generalize hWF : st.restWasm = wf at hFrame hNotErased
  generalize hAM : st.am = am at hFrame hNotErased
  generalize hRK : st.retKind = rk at hFrame hNotErased
  cases hFrame with
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact False.elim (hNotErased (.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack))
  | cacheTop slotRef _ _ _ _ guardEmpty =>
      subst hAM; subst hRK
      exact generalFrameV2_cacheTop_return resolved accepted entryArgs owned admissible
        hBody hSF hWF slotRef guardEmpty hRet
  | cacheBind slotRef _ _ _ _ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      subst hAM; subst hRK
      exact generalFrameV2_cacheBind_return (fun h hE => GeneralFrameV2.mono h hE)
        resolved accepted entryArgs owned admissible
        hBody hSF hWF slotRef a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
        a19 a20 a21 a22 amExt tailStack hRet
  | cacheNested slotRef _ _ _ _ guardEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 a21 a22 amExt tailStack =>
      subst hAM; subst hRK
      exact generalFrameV2_cacheNested_return (fun h hE => GeneralFrameV2.mono h hE)
        resolved accepted entryArgs owned admissible
        hBody hSF hWF slotRef guardEmpty a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
        a19 a20 a21 a22 amExt tailStack hRet
  | apply facts frame =>
      subst hSF hWF hAM hRK
      exact apply_frame_return (CustomFrame := GeneralFrameV2 mod art caches closureCands) accepted resolved tablesEq
        (fun facts _ _ _ _ frame => .apply facts frame) (fun h hE => GeneralFrameV2.mono h hE)
        entryArgs owned admissible facts st hBody frame

end FirTalos.HostedSteps
