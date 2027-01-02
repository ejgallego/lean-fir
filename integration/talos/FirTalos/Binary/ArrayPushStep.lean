module

public import FirTalos.Binary.ArrayPushRetain
public import FirTalos.Binary.ArrayPushAlloc
public import FirTalos.Binary.ArraySlotRead
public import FirTalos.Binary.ArrayPushIncrement
public import FirTalos.Binary.HostedIncrement
public import FirTalos.ResidentIncrement
public import Fir.Compiler.ArrayWriteHost
import all Fir.Wasm.Emit.ResidentReferenceCount

/-! The inductive step for retaining one more copied `Array.push` element. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushStep

open Wasm Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.ResidentArrayReads
open FirTalos.Binary.ArrayPushRetain FirTalos.Binary.ArrayPushAlloc
open FirTalos.Binary.ArraySlotRead FirTalos.Binary.ArrayPushSlots
open FirTalos.Binary.ArrayPushIncrement FirTalos.ResidentIncrement
open FirTalos.Binary.HelperStays

private theorem target_separated
    {tables : ClosureTables} {h0 h : Spec.Heap .bits32} {raw : MemoryState}
    {am : AddrMap} {values : List (Spec.Value .bits32)}
    {destLoc : Spec.Location} {destCell : Spec.HeapCell .bits32}
    {destAddr : Word32} {destValues : Array (Spec.Value .bits32)}
    {word : Word32} {value : Spec.Value .bits32}
    (mem : MemRel true tables h raw am)
    (runPrefix : retainsList h0 values = .ok h)
    (object : SpecObjectRel am word value)
    (alive : LiveValue h0 value)
    (notDest : value.loc? ≠ some destLoc)
    (destAt : h0[destLoc]? = some destCell)
    (destLive : destCell.live = true)
    (destObject : destCell.object = .array destValues)
    (destMap : am destLoc = some destAddr) :
    word.classify ≠ .heap ∨
      ∃ hdr, ClosureRegion raw word hdr ∧
        (word.value + hdr.allocationBytes.toNat ≤ destAddr.value ∨
          destAddr.value + headerBytes + 4 * destValues.size ≤ word.value) := by
  cases object with
  | tagged payload bound => exact .inl (by simp)
  | erased => exact .inl (by decide)
  | heap loc address mapped isHeap =>
    have locNotDest : loc ≠ destLoc := by
      intro eq
      apply notDest
      subst loc
      simp [Value.loc?]
    have points : pointsTo (Value.object (ObjectRef.heap loc) : Value .bits32) loc := by
      simp [pointsTo, Value.loc?]
    obtain ⟨cell, cellAt, live⟩ := alive loc points
    obtain ⟨hdr, region⟩ := retained_region mem runPrefix cellAt live mapped
    have apart := retained_apart mem.1 runPrefix cellAt live mapped
      destAt destLive destObject destMap locNotDest region.read
    exact .inr ⟨hdr, region, apart⟩

theorem step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {idx start g : Nat}
    {incActual : Fir.Wasm.Function} {wf : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {base : Store Host} {initial : MemoryState}
    {tables : ClosureTables} {h0 : Spec.Heap .bits32} {am : AddrMap}
    {elems : Array (Spec.Value .bits32)} {words : Array Word32}
    {sourceAddr destAddr : Word32} {pushed : Spec.Value .bits32}
    {size k : Nat} {oldLoc destLoc : Spec.Location}
    {oldCell destCell : Spec.HeapCell .bits32}
    {actual : Wasm.Store Unit}
    (writing : Writing R ends start g)
    (closed : n.imports = [])
    (same : Same once incActual)
    (adapted : FirTalos.function sm incActual = .ok wf)
    (found : n.funcs[idx]? = some wf)
    (sizeEq : size = elems.size)
    (oldAt : h0[oldLoc]? = some oldCell)
    (oldLive : oldCell.live = true)
    (oldObject : oldCell.object = .array elems)
    (oldMap : am oldLoc = some sourceAddr)
    (destAt : h0[destLoc]? = some destCell)
    (destLive : destCell.live = true)
    (destObject : destCell.object = .array (elems.push pushed))
    (destMap : am destLoc = some destAddr)
    (distinct : oldLoc ≠ destLoc)
    (oldSlots : ∀ (i : Nat) (w : Word32) (v : Spec.Value .bits32),
      words.toList[i]? = some w → elems.toList[i]? = some v →
      SpecObjectRel am w v ∧ LiveValue h0 v ∧ v.loc? ≠ some destLoc)
    (inv : copyRetainInv R start g base initial tables h0 am elems.toList words.toList
      (UInt32.ofNat sourceAddr.value) (UInt32.ofNat destAddr.value) size k actual)
    (kLt : k < size) :
    let srcK := UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
    let dstK := UInt32.ofNat destAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
    let elem := actual.mem.read32 srcK
    srcK.toNat + 4 ≤ actual.mem.pages * wasmPageBytes ∧
    ∃ s1, Wasm.TerminatesWith {} n idx actual [.i32 elem]
      (fun next vs => next = s1 ∧ vs = []) ∧
      dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
      copyRetainInv R start g base initial tables h0 am elems.toList words.toList
        (UInt32.ofNat sourceAddr.value) (UInt32.ofNat destAddr.value) size (k + 1)
        { s1 with mem := s1.mem.write32 dstK elem } := by
  classical
  let srcK : UInt32 :=
    UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
  let dstK : UInt32 :=
    UInt32.ofNat destAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)
  let elem : UInt32 := actual.mem.read32 srcK
  change srcK.toNat + 4 ≤ actual.mem.pages * wasmPageBytes ∧
    ∃ s1, Wasm.TerminatesWith {} n idx actual [.i32 elem]
      (fun next vs => next = s1 ∧ vs = []) ∧
      dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes ∧
      copyRetainInv R start g base initial tables h0 am elems.toList words.toList
        (UInt32.ofNat sourceAddr.value) (UInt32.ofNat destAddr.value) size (k + 1)
        { s1 with mem := s1.mem.write32 dstK elem }
  obtain ⟨h, raw, complete, valuesLength, wordsLength, retains, increments,
      mem, sv, rel, shell, pages, sourceReads, frame⟩ := inv
  have elemLt : k < elems.size := by omega
  have valuesGet : elems.toList[k]? = some elems[k] := by
    rw [Array.getElem?_toList]
    exact Array.getElem?_eq_getElem elemLt
  have wordLt : k < words.size := by
    have listLen : words.toList.length = words.size := by simp
    omega
  have wordsGet : words.toList[k]? = some words[k] := by
    rw [Array.getElem?_toList]
    exact Array.getElem?_eq_getElem wordLt
  obtain ⟨object, alive, notDest⟩ := oldSlots k words[k] elems[k] wordsGet valuesGet
  obtain ⟨hNext, retainNext, oneRetain⟩ :=
    retainsList_prefix_succ retains (by simpa using elemLt) valuesGet object alive
  obtain ⟨rawNext, hostInc, _, _, _⟩ :=
    mem.1.inc_value_with CountStable.trivial True.intro object oneRetain
  have incNext : incrementMany initial (words.toList.take (k + 1)) = .ok rawNext :=
    incrementMany_prefix_succ increments (by simpa using wordLt) wordsGet hostInc
  have oneList : retainsList h [elems[k]] = .ok hNext := by
    simp [retainsList, oneRetain, Bind.bind, Except.bind]
  obtain ⟨rawModel, oneRun, _, _, postMem, _⟩ :=
    memRel_incrementMany mem (ws := [words[k]]) (vs := [elems[k]]) (h' := hNext) rfl
      (by
        intro (i : Nat) (w : Word32) (v : Spec.Value .bits32) hw hv
        have i0 : i = 0 := by
          have := (List.getElem?_eq_some_iff.mp hw).1
          simp only [List.length_singleton] at this
          omega
        subst i
        have hwEq : words[k] = w := by simpa using hw
        have hvEq : elems[k] = v := by simpa using hv
        subst w
        subst v
        exact object)
      oneList
  have rawModelEq : rawModel = rawNext := by
    simp only [incrementMany, Bind.bind, Except.bind] at oneRun
    rw [hostInc] at oneRun
    exact (Except.ok.inj oneRun).symm
  subst rawModel
  obtain ⟨u, resident, mirrors⟩ := sv.memory
  have fine : Fine tables h am (replaceHeap base raw) [objectArg words[k]] (.inc 1 true) :=
    ⟨words[k], elems[k], hNext, rfl, object, oneRetain⟩
  obtain ⟨_, rawA, uNext, invokeA, invokeU, insideA, insideU, shares, valid⟩ :=
    FirTalos.Linking.mutates_increment (start := start) (amount := 1) (check := true)
      mem.1 (mirrors.heapRel mem.1 mem.2.blocks) mem.2.blocks mirrors fine
  have sourceState : rawA = rawNext := by
    have invocation := invokeA
    simp [incrementFn, incrementStep, objectArg, Word32.ofUInt32_ofNat_value,
      clearFailure, replaceHeap, hostInc] at invocation
    have stores := invocation.2
    exact stores.symm
  subst rawA
  have targetRun : incrementReference u words[k] 1 true = .ok uNext := by
    simp [incrementFn, incrementStep, objectArg, Word32.ofUInt32_ofNat_value,
      replaceHeap] at invokeU
    split at invokeU
    · next result ran =>
      have stores : replaceHeap (replaceHeap base u) result =
          replaceHeap (replaceHeap base u) uNext := by
        injection invokeU
      have heaps := congrArg (fun store : Store Host => store.host.runtime.heap) stores
      have resultEq : result = uNext := by simpa [replaceHeap] using heaps
      rw [resultEq] at ran
      exact ran
    · cases invokeU
  have canonical : ∀ hdr, u.readLiveHeader words[k] = .ok hdr → hdr.ExactWords u.memory words[k] := by
    intro hdr read
    exact mirrors.exactWords mem.2 (retains_live object oneRetain) mem.1 read
  have notImport : n.imports[idx]? = none := by
    rw [closed]
    simp
  have found' : n.funcs[idx - n.imports.length]? = some wf := by
    simpa [closed] using found
  obtain ⟨helperFn, emitted, helperParams, helperResults, helperLocals, helperBody⟩ :
      ∃ helperFn,
        Fir.Wasm.Emit.ResidentReferenceCount.incrementFunction 0 1 true = .ok helperFn ∧
        helperFn.params = once.params ∧ helperFn.results = once.results ∧
        helperFn.locals.toList.map (fun x => (x.1, x.2.valueType)) =
          once.locals.toList.map (fun x => (x.1, x.2.valueType)) ∧
        helperFn.body = once.body :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  have completeRuns := FirTalos.ResidentIncrement.increment_copy_runs
    (module := n) (env := {}) (st := complete) (sm := sm) (f := helperFn)
    (e := incActual) (tf := wf) (idx := idx) (ordinal := 0) (s := u) (t := uNext)
    (a := words[k]) (tail := []) emitted
    (same.params.trans helperParams.symm) (same.results.trans helperResults.symm)
    (same.locals.trans helperLocals.symm) (same.body.trans helperBody.symm)
    adapted notImport found' resident canonical targetRun
  obtain ⟨fuel, completeRuns⟩ := completeRuns
  obtain ⟨out, final, ran, post⟩ := completeRuns fuel (Nat.le_refl fuel)
  rcases post with ⟨outNil, nextMem, finalEq, memoryAfter, sameTail⟩
  have completeRun : Wasm.TerminatesWith {} n idx complete [objectArg words[k]]
      (fun st out => st = { complete with mem := nextMem } ∧ out = []) :=
    Wasm.TerminatesWith.of_run fuel out final ran ⟨finalEq, outNil⟩
  have elemEq : elem = UInt32.ofNat words[k].value := by
    obtain ⟨w, wAt, read⟩ := sourceReads k (by omega)
    have wEq : w = words[k] := Option.some.inj (wAt.symm.trans wordsGet)
    subst w
    exact read
  have regionRaw := target_separated mem retains object alive notDest
    destAt destLive destObject destMap
  have destToNat : (UInt32.ofNat destAddr.value).toNat = destAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size, wordModulus] using destAddr.isLt)
  have regionTarget : words[k].classify ≠ .heap ∨
      ∃ hdr, ClosureRegion raw words[k] hdr ∧
        (words[k].value + hdr.allocationBytes.toNat ≤ (UInt32.ofNat destAddr.value).toNat ∨
          (UInt32.ofNat destAddr.value).toNat + headerBytes + 4 * (size + 1) ≤ words[k].value) := by
    simpa [destToNat, Array.size_push, sizeEq] using regionRaw
  obtain ⟨s1, actualRun, s1Shell, pagesNext, frameNext⟩ :=
    FirTalos.Binary.ArrayPushIncrement.framed
      (n := n) (idx := idx) (sm := sm) (incActual := incActual) (wf := wf)
      (a := replaceHeap base raw) (complete := complete) (actual := actual)
      (w := words[k]) (start := start) (g := g)
      (size := size) (k := k) (dst := UInt32.ofNat destAddr.value) (next := nextMem)
      closed same adapted found sv pages frame (by simpa [replaceHeap] using regionTarget) hostInc completeRun
  have noAlloc := insideA.quiet insideU mirrors mem.1 mem.2.blocks resident memoryAfter sameTail
  have viewNext := sv.write resident mirrors mem.1 mem.2.blocks insideA insideU shares
    memoryAfter valid writing.base
  have relNext := writing.replace rel noAlloc viewNext
  let completeNext : Store Unit := { complete with mem := nextMem }
  let actualNextMem : Wasm.Mem := s1.mem.write32 dstK elem
  let actualNext : Store Unit := { s1 with mem := actualNextMem }
  have completeShell : completeNext = { actualNext with mem := completeNext.mem } := by
    calc
      completeNext = { actual with mem := nextMem } := by
        change { complete with mem := nextMem } = { actual with mem := nextMem }
        rw [shell]
      _ = { actualNext with mem := completeNext.mem } := by
        change { actual with mem := nextMem } =
          { { s1 with mem := s1.mem.write32 dstK elem } with mem := nextMem }
        rw [s1Shell]
  have completePages : completeNext.mem.pages = actualNext.mem.pages := by
    simp [completeNext, actualNext, actualNextMem, pagesNext, Wasm.Mem.write32]
  have destSlotEq :
      UInt32.ofNat destAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k) =
        UInt32.ofNat (destAddr.value + headerBytes + 4 * k) := by
    rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]
  have sourceSlotEq :
      UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k) =
        UInt32.ofNat (sourceAddr.value + headerBytes + 4 * k) := by
    rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]
  have sourceSlotEqAt (i : Nat) :
      UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i) =
        UInt32.ofNat (sourceAddr.value + headerBytes + 4 * i) := by
    rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]
  obtain ⟨oldCellNow, oldAtNow, oldLiveNow, oldObjectNow, _, _⟩ :=
    retainsList_preserveCell retains oldAt
  have oldLiveNow : oldCellNow.live = true := oldLiveNow.trans oldLive
  have oldObjectNow : oldCellNow.object = .array elems := oldObjectNow.trans oldObject
  obtain ⟨sourceHdr, sourceRegion⟩ :=
    FirTalos.Binary.ArrayPushAlloc.retained_region mem retains oldAt oldLive oldMap
  have sourceUsed := FirTalos.Binary.ArrayPushAlloc.used_bound mem.1
    oldAtNow oldLiveNow oldObjectNow oldMap sourceRegion.read
  obtain ⟨u0, resident0, mirrors0⟩ := sv.memory
  have sourceExtent : sourceAddr.value + headerBytes + 4 * elems.size ≤
      complete.mem.pages * wasmPageBytes := by
    calc
      sourceAddr.value + headerBytes + 4 * elems.size ≤
          sourceAddr.value + sourceHdr.allocationBytes.toNat := by omega
      _ ≤ (replaceHeap base raw).host.runtime.heap.heapCursor := by
        simpa [replaceHeap] using sourceRegion.limit
      _ = u0.heapCursor := mirrors0.cursor.symm
      _ ≤ u0.memory.size := mirrors0.frontier.cursorInBounds
      _ = complete.mem.pages * wasmPageBytes := resident0.size_eq
  have sourceSlotBound : sourceAddr.value + headerBytes + 4 * k < UInt32.size := by
    have sizeBound : complete.mem.pages * wasmPageBytes ≤ UInt32.size := by
      rw [← resident0.size_eq]
      exact resident0.size_le
    have slotEnd : sourceAddr.value + headerBytes + 4 * (k + 1) ≤
        complete.mem.pages * wasmPageBytes := by
      have kSize : k < elems.size := by omega
      omega
    omega
  have sourceSlotNat : srcK.toNat = sourceAddr.value + headerBytes + 4 * k := by
    dsimp [srcK]
    rw [sourceSlotEq, UInt32.toNat_ofNat_of_lt' sourceSlotBound]
  have destRead : completeNext.mem.read32
      (UInt32.ofNat destAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)) = elem := by
    have read := retained_slot viewNext postMem retainNext
      destAt destLive destObject destMap (Array.getElem?_push_lt elemLt) object
    rw [← destSlotEq] at read
    simpa [completeNext] using read.trans elemEq.symm
  have destAtNowData :
      ∃ d, hNext[destLoc]? = some d ∧ d.live = true ∧ d.object = .array (elems.push pushed) := by
    obtain ⟨d, at_, live_, obj_, _, _⟩ := retainsList_preserveCell retainNext destAt
    exact ⟨d, at_, live_.trans destLive, obj_.trans destObject⟩
  have destAtNow := destAtNowData.choose_spec.1
  have destLiveNow := destAtNowData.choose_spec.2.1
  have destObjectNow := destAtNowData.choose_spec.2.2
  obtain ⟨destHdr, destRegion⟩ := FirTalos.Binary.ArrayPushAlloc.retained_region
    postMem retainNext destAt destLive destMap
  have destUsed := FirTalos.Binary.ArrayPushAlloc.used_bound postMem.1
    destAtNow destLiveNow destObjectNow destMap destRegion.read
  obtain ⟨uNext, residentNext, mirrorsNext⟩ := viewNext.memory
  have destExtent : destAddr.value + headerBytes + 4 * (size + 1) ≤
      nextMem.pages * wasmPageBytes := by
    calc
      destAddr.value + headerBytes + 4 * (size + 1) ≤
          destAddr.value + destHdr.allocationBytes.toNat := by
        have sizePush : (elems.push pushed).size = size + 1 := by
          simp [sizeEq]
        omega
      _ ≤ (replaceHeap (replaceHeap base raw) rawNext).host.runtime.heap.heapCursor := by
        simpa [replaceHeap] using destRegion.limit
      _ = uNext.heapCursor := mirrorsNext.cursor.symm
      _ ≤ uNext.memory.size := mirrorsNext.frontier.cursorInBounds
      _ = nextMem.pages * wasmPageBytes := residentNext.size_eq
  have destSlotNat : dstK.toNat = destAddr.value + headerBytes + 4 * k := by
    have slotBound : destAddr.value + headerBytes + 4 * k < UInt32.size := by
      have sizeBound : nextMem.pages * wasmPageBytes ≤ UInt32.size := by
        rw [← residentNext.size_eq]
        exact residentNext.size_le
      omega
    dsimp [dstK]
    rw [destSlotEq, UInt32.toNat_ofNat_of_lt' slotBound]
  have frameInv : ∀ x, ¬ deferredSlotBytes (UInt32.ofNat destAddr.value) (k + 1) size x →
      completeNext.mem.bytes x = actualNext.mem.bytes x := by
    have atSlot : dstK.toNat = (UInt32.ofNat destAddr.value).toNat + headerBytes + 4 * k := by
      rw [destSlotNat, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size, wordModulus] using destAddr.isLt)]
    apply advance atSlot
    · exact destRead
    · exact frameNext
  obtain ⟨sourceHdrNext, sourceRegionNext⟩ := FirTalos.Binary.ArrayPushAlloc.retained_region
    postMem retainNext oldAt oldLive oldMap
  have sourceDestApart := FirTalos.Binary.ArrayPushAlloc.retained_apart postMem.1
    retainNext oldAt oldLive oldMap destAt destLive destObject destMap distinct sourceRegionNext.read
  have sourceDestApart : sourceAddr.value + sourceHdrNext.allocationBytes.toNat ≤ destAddr.value ∨
      destAddr.value + headerBytes + 4 * (size + 1) ≤ sourceAddr.value := by
    simpa [Array.size_push, sizeEq] using sourceDestApart
  obtain ⟨sourceCellNext, sourceAtNext, sourceLiveNext, sourceObjectNext, _, _⟩ :=
    retainsList_preserveCell retainNext oldAt
  have sourceLiveNext : sourceCellNext.live = true := sourceLiveNext.trans oldLive
  have sourceObjectNext : sourceCellNext.object = .array elems := sourceObjectNext.trans oldObject
  have sourceUsedNext := FirTalos.Binary.ArrayPushAlloc.used_bound postMem.1
    sourceAtNext sourceLiveNext sourceObjectNext oldMap sourceRegionNext.read
  have sourceBound :
      (UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + 4 ≤
        actual.mem.pages * wasmPageBytes := by
    change srcK.toNat + 4 ≤ actual.mem.pages * wasmPageBytes
    rw [sourceSlotNat, ← pages]
    have kSize : k < elems.size := by omega
    omega
  have destBound :
      (UInt32.ofNat destAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat + 4 ≤
        s1.mem.pages * wasmPageBytes := by
    change dstK.toNat + 4 ≤ s1.mem.pages * wasmPageBytes
    rw [destSlotNat, ← pagesNext]
    have kSize : k < size := kLt
    omega
  have actualRunElem : Wasm.TerminatesWith {} n idx actual [.i32 elem]
      (fun next vs => next = s1 ∧ vs = []) := by
    simpa [objectArg, elemEq] using actualRun
  refine ⟨sourceBound, ?_⟩
  refine ⟨s1, ?_⟩
  refine ⟨actualRunElem, ?_⟩
  refine ⟨destBound, ?_⟩
  · refine ⟨hNext, rawNext, completeNext, ?_, ?_, retainNext, incNext,
      postMem, ?_, relNext, completeShell, completePages, ?_, frameInv⟩
    · simpa using valuesLength
    · simpa using wordsLength
    · exact viewNext
    · intro i iLt
      have iElemLt : i < elems.size := by omega
      have elemsListLen : elems.toList.length = elems.size := by simp
      have wordsListLen : words.toList.length = words.size := by simp
      have iWordLt : i < words.size := by omega
      have elemsGetI : elems.toList[i]? = some elems[i] := by
        rw [Array.getElem?_toList]
        exact Array.getElem?_eq_getElem iElemLt
      have wordsGetI : words.toList[i]? = some words[i] := by
        rw [Array.getElem?_toList]
        exact Array.getElem?_eq_getElem iWordLt
      obtain ⟨objectI, _, _⟩ := oldSlots i words[i] elems[i] wordsGetI elemsGetI
      have slotNatI :
          (UInt32.ofNat sourceAddr.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)).toNat =
            sourceAddr.value + headerBytes + 4 * i := by
        rw [sourceSlotEqAt i]
        apply UInt32.toNat_ofNat_of_lt'
        have sizeBound : complete.mem.pages * wasmPageBytes ≤ UInt32.size := by
          rw [← resident0.size_eq]
          exact resident0.size_le
        have iEnd : sourceAddr.value + headerBytes + 4 * (i + 1) ≤
            complete.mem.pages * wasmPageBytes := by omega
        omega
      have bytesOutside : ∀ x, sourceAddr.value + headerBytes + 4 * i ≤ x →
          x < sourceAddr.value + headerBytes + 4 * i + 4 →
          ¬ deferredSlotBytes (UInt32.ofNat destAddr.value) (k + 1) size x := by
        intro x lo hi deferred
        have dstNat : (UInt32.ofNat destAddr.value).toNat = destAddr.value := destToNat
        unfold deferredSlotBytes at deferred
        rw [dstNat] at deferred
        rcases sourceDestApart with before | after
        · have used : sourceAddr.value + headerBytes + 4 * i + 4 ≤
              sourceAddr.value + headerBytes + 4 * elems.size := by omega
          have allocation : sourceAddr.value + headerBytes + 4 * elems.size ≤
              sourceAddr.value + sourceHdrNext.allocationBytes.toNat := by omega
          omega
        · omega
      have readEq : completeNext.mem.read32
          (UInt32.ofNat (sourceAddr.value + headerBytes + 4 * i)) =
          actualNext.mem.read32 (UInt32.ofNat (sourceAddr.value + headerBytes + 4 * i)) := by
        apply FirTalos.Resident.Reuse.read32_congr (by
          have sizeBound : complete.mem.pages * wasmPageBytes ≤ UInt32.size := by
            rw [← resident0.size_eq]
            exact resident0.size_le
          have iEnd : sourceAddr.value + headerBytes + 4 * (i + 1) ≤
              complete.mem.pages * wasmPageBytes := by omega
          omega)
        intro x lo hi
        apply frameInv x
        exact bytesOutside x (by omega) (by omega)
      have elemAtI : elems[i]? = some elems[i] := Array.getElem?_eq_getElem iElemLt
      have linkedRead := retained_slot viewNext postMem retainNext
        oldAt oldLive oldObject oldMap elemAtI objectI
      have completeRead : completeNext.mem.read32
          (UInt32.ofNat (sourceAddr.value + headerBytes + 4 * i)) = UInt32.ofNat words[i].value := by
        simpa [completeNext] using linkedRead
      refine ⟨words[i], wordsGetI, ?_⟩
      rw [sourceSlotEqAt i]
      exact readEq.symm.trans completeRead

end FirTalos.Binary.ArrayPushStep
