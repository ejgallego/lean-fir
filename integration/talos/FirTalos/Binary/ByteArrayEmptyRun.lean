import FirTalos.Binary.ArrayCall
import FirTalos.Binary.ByteArrayEmptyFrame
import FirTalos.Binary.LinkerNatAddSubAlloc
import FirTalos.Binary.StringPosRawContract

/-!
# Executing `ByteArray.emptyWithCapacity` against `emptyBytesReply`

Connects the linked Wasm helper `ResidentByteArray.emptyWithCapacityFunction`
to `emptyBytesReply cap`:
- Immediate capacities (`cap ≤ maxImmediatePayload`) and small heap-backed
  capacities (`maxImmediatePayload < cap`) both match: capacities `≤ maxImmediatePayload`
  dispatch through `byteArrayEmpty_allocBlock_dispatch` (reuse, bump, or marked OOM
  on page cap / address overflow); capacities `> maxImmediatePayload` (1-limb or
  multi-limb) exhaust `emptyBytesReply` and take the marked OOM path in Wasm.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayEmptyRun

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.ResidentArrayReads (HeaderAt LiveHeader wp_field wp_when)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction oomTrapName oomTrapFunction
  oomFrontierMark)
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.StringPosRawContract
open FirTalos.Binary.ByteArrayEmptyFrame

/-- Decoded call indices and Wasm functions for `ByteArray.emptyWithCapacity`. -/
structure Decoded (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (g idx oomIdx expIdx baAllocIdx allocIdx retypeIdx : Nat)
    (gf gBaAlloc gExp gRetype gAlloc gOom : Wasm.Function) : Prop where
  closed : n.imports = []
  mem32 : n.memIs64 = false
  oom : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  exp : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx
  baAlloc : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx
  alloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  retype : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx
  adapted : FirTalos.function sm ResidentByteArray.emptyWithCapacityFunction = .ok gf
  found : n.funcs[idx]? = some gf
  baAllocAdapted : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc
  baAllocFound : n.funcs[baAllocIdx]? = some gBaAlloc
  expAdapted : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp
  expFound : n.funcs[expIdx]? = some gExp
  retypeAdapted : FirTalos.function sm ResidentByteArray.retypeObjectFunction = .ok gRetype
  retypeFound : n.funcs[retypeIdx]? = some gRetype
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc
  allocFound : n.funcs[allocIdx]? = some gAlloc
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok gOom
  oomFound : n.funcs[oomIdx]? = some gOom

/-- When `cap ≤ maxImmediatePayload` (hence immediate-tagged) and the underlying
bump allocator traps with marked OOM, `ResidentByteArray.emptyWithCapacityFunction`
propagates the exact same marked OOM trap. -/
theorem byteArrayEmptyWithCapacity_oom_immediate_runs
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx baAllocIdx allocIdx retypeIdx : Nat}
    {gf gBaAlloc gExp : Wasm.Function}
    {b bOom : Wasm.Store Unit} {cap : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hBaAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.emptyWithCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hBaAllocA : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc)
    (hBaAllocF : n.funcs[baAllocIdx]? = some gBaAlloc)
    (hExpA : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hLe : cap ≤ maxImmediatePayload)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat (Word32.encodeImmediate cap hLe).value) :: tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 0, .const 1, .and, .iff 0 0
        [.localGet 0, .const 1, .shrU, .localSet 1]
        [.localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
         .localGet 0, .const (UInt32.ofNat (target.heapAlignment - 1)), .and, .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const liveFlag, .eq, .iff 0 0
           [.localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .const 0, .eq, .iff 0 0 [.unreachable] []]
           [.localGet 0, .load32 (UInt32.ofNat headerFlagsOffset), .const (persistentFlag + liveFlag), .eq,
             .const 0, .eq, .iff 0 0 [.unreachable] [],
            .localGet 0, .load32 (UInt32.ofNat headerRefCountOffset), .iff 0 0 [.unreachable] []],
         .localGet 0, .load32 (UInt32.ofNat headerKindOffset), .const ObjectKind.natural.code, .eq,
           .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerAux0Offset), .const bigNaturalMarker, .eq,
           .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerAux3Offset), .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 0, .eq, .iff 0 0 [.unreachable] [],
         .localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .const 1, .eq, .iff 0 0
           [.localGet 0, .load32 (UInt32.ofNat headerAllocationBytesOffset),
             .const (UInt32.ofNat (headerBytes + naturalLimbBytes)), .eq,
             .const 0, .eq, .iff 0 0 [.unreachable] [],
            .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq, .iff 0 0
              [.const (UInt32.ofNat maxImmediatePayload),
               .localGet 0, .load32 (UInt32.ofNat headerBytes), .ltU,
               .const 0, .eq, .iff 0 0 [.unreachable] [],
               .localGet 0, .load32 (UInt32.ofNat headerBytes), .localSet 1]
              [.call oomIdx]]
           [.call oomIdx]],
      .const 0, .localGet 1, .call baAllocIdx, .call retypeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentByteArray.emptyWithCapacityFunction :=
    adapted_body_of_map [
      (oomTrapName, oomIdx),
      (ResidentByteArray.allocateName, baAllocIdx),
      (ResidentByteArray.retypeObjectName, retypeIdx)] hAdapt
      (by simp [hOomCall, hBaAllocCall, hRetypeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.emptyWithCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hOdd : (1 &&& UInt32.ofNat (Word32.encodeImmediate cap hLe).value) ≠ 0 := by
    rw [UInt32.and_comm, Word32.encodeImmediate_and_one]; decide
  have hShr : UInt32.ofNat (Word32.encodeImmediate cap hLe).value >>> (1 % 32) = UInt32.ofNat cap := by
    rw [show (1 : UInt32) % 32 = 1 by decide]
    exact Word32.encodeImmediate_shr_one cap hLe
  have hBaOom := byteArrayAllocate_oom_alloc_runs (tail := []) (size := 0) (cap := cap)
    hClosed hOomCall hExpCall hAllocCall hBaAllocA hBaAllocF hExpA hExpF
    (Nat.zero_le cap) hLe hAllocOom
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat (Word32.encodeImmediate cap hLe).value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat (Word32.encodeImmediate cap hLe).value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left hOdd]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show 0 < 1 by decide,
    show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.set_cons_zero, hShr]
  simp only [Wasm.wp_nil]
  simp only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide,
    show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero]
  exact wp_call_trap (by simpa using hBaOom) rfl

/-- Observed capacity argument from a typed `ByteArray.emptyWithCapacity` call. -/
def ObservedCap (tables : ClosureTables) (s : MemoryState) (wc : Word32) (cap : Nat) : Prop :=
  (∃ small : cap ≤ maxImmediatePayload, wc = Word32.encodeImmediate cap small) ∨
    ∃ (h : Spec.Heap .bits32) (am : AddrMap) (l : Spec.Location) (c : Spec.HeapCell .bits32),
      MemRel true tables h s am ∧ h[l]? = some c ∧ c.live = true ∧
        c.object = .natural cap ∧ am l = some wc ∧ maxImmediatePayload < cap

/-- Recover the decoded capacity and its representation from a typed host call. -/
theorem observe_cap_of_typed {m : Spec.Module} {tables : ClosureTables}
    {wc : Word32} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (typed : TypedCall m tables ``ByteArray.emptyWithCapacity #[.word32 wc] s)
    (host : byteArrayEmptyHostIn m ``ByteArray.emptyWithCapacity #[.word32 wc] s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    ∃ cap, ObservedCap tables s wc cap ∧ emptyBytesReply cap s w = reply := by
  obtain ⟨_, dHost, cHost, cap, foundHost, _, _, hContAt, hNatHost, _, hReply⟩ :=
    byteArrayEmptyHostIn_inv host nonrefuse
  obtain ⟨q, h, am, hQName, wf, _, live, _, mem, vals⟩ := typed
  obtain ⟨_, d, found, _, params, _, _, _, _, bound⟩ := wf
  rw [← hQName] at found
  cases Option.some.inj (foundHost.symm.trans found)
  obtain ⟨same, _⟩ := arguments_eq mem.1 (fun _ m => LiveArgs.value live m) bound vals
  have hQSize : q.args.size = 1 := by simpa using vals.1.symm
  obtain ⟨v0, hArgs⟩ : ∃ v0, q.args = #[v0] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hQSize
    | cons v0 tl =>
      cases tl with
      | nil => exact ⟨v0, Array.toList_inj.mp (by simpa using hL)⟩
      | cons _ _ => simp [Array.size_eq_length_toList, hL] at hQSize
  have hContents : contents h q.args = some [cHost] := by
    rw [← same, params]; exact hContAt
  have hCont0 : content h v0 = some cHost := by
    rw [hArgs] at hContents
    change ([v0]).mapM (content h) = some [cHost] at hContents
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at hContents
    obtain ⟨y, hy, _, _, rfl, _⟩ := hContents
    exact hy
  have hVal0 : SpecValueRel am (.word32 wc) v0 := by
    have hAt := vals.2 0 (by simp) (by rw [hArgs]; simp)
    simpa [hArgs] using hAt
  have hLive0 : LiveValue h v0 := LiveArgs.value live (by rw [hArgs]; simp)
  refine ⟨cap, ?_, hReply⟩
  cases hVal0 with
  | tagged n fits =>
    simp [content] at hCont0; subst hCont0
    simp [Leaf.read] at hNatHost; subst hNatHost
    exact .inl ⟨fits, rfl⟩
  | heap l addr map _ =>
    obtain ⟨cell, cellAt, alive⟩ := hLive0 l rfl
    simp only [content, cellAt, Option.bind_eq_bind, Option.bind_some, alive, Bool.true_and] at hCont0
    cases hObj : cell.object with
    | natural n =>
      simp [hObj, isLeaf] at hCont0; subst hCont0
      simp [Leaf.read] at hNatHost; subst hNatHost
      obtain ⟨hdr, readHdr, _⟩ := mem.1.at_live cellAt alive map
      have hNum := mem.2.numbers l cell wc hdr cellAt alive map readHdr
      rw [hObj] at hNum
      exact .inr ⟨h, am, l, cell, mem, cellAt, alive, hObj, map, hNum.1⟩
    | _ =>
      simp [hObj, isLeaf] at hCont0
      try (subst hCont0; simp [Leaf.read] at hNatHost)
  | erased =>
    simp [content] at hCont0; subst hCont0; simp [Leaf.read] at hNatHost
  | uint8 _ | uint16 _ | uint32 _ | usize _ =>
    simp [content] at hCont0; subst hCont0; simp [Leaf.read] at hNatHost

/-- Complete `CallStep` for `ByteArray.emptyWithCapacity`: matches `emptyBytesReply cap`
across reuse, bump allocation, cut-mode OOM, and oversized capacity OOM. -/
theorem step {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx expIdx baAllocIdx allocIdx retypeIdx : Nat}
    {gf gBaAlloc gExp gRetype gAlloc gOom : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit} {wc : Word32} {tail : List Wasm.Value}
    {tables : ClosureTables} {cap : Nat}
    (code : Decoded sm n g idx oomIdx expIdx baAllocIdx allocIdx retypeIdx
      gf gBaAlloc gExp gRetype gAlloc gOom)
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (obs : ObservedCap tables a.host.runtime.heap wc cap)
    (accepted : ∀ reason,
      emptyBytesReply cap a.host.runtime.heap a.host.runtime.world ≠ .refuse reason) :
    CallStep n idx g R view cut a b
      (.i32 (UInt32.ofNat wc.value) :: tail) tail
      (emptyBytesReply cap a.host.runtime.heap a.host.runtime.world) := by
  rcases obs with ⟨hSmall, rfl⟩ | ⟨h, am, l, cell, mem, hCell, hLive, hObj, hMap, hBig⟩
  · -- Small immediate capacity `cap ≤ maxImmediatePayload`
    have hCapMax : cap ≤ maxContainerBytes := hSmall
    have hExt : containerExtent cap = cap := containerExtent_eq hSmall
    have hReserve : byteArrayReserveBytes cap = align8 (headerBytes + cap) := by
      simp [byteArrayReserveBytes, hExt]
    rcases byteArrayEmpty_allocBlock_dispatch alloc rel code.closed code.allocAdapted code.allocFound
        code.mem32 hSmall with
      ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndPages, hPosPages, hAligned, hAllocRun, hR'⟩ |
      ⟨hTakeNone, hOom, hAllocTrap, _, hView⟩
    · -- Allocator succeeded (reused or bumped)
      have hReply : emptyBytesReply cap a.host.runtime.heap a.host.runtime.world =
          .ok (.word32 addr) { s' with released := rest } a.host.runtime.world none := by
        unfold emptyBytesReply Primitives.place
        rw [hAllocIn]
      rw [hReply]
      have hWasmRun : Wasm.TerminatesWith {} n idx b
          (.i32 (UInt32.ofNat (Word32.encodeImmediate cap hSmall).value) :: tail)
          (fun b' out =>
            b' = { b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat addr.value) } ∧
            out = .i32 (UInt32.ofNat addr.value) :: tail) := by
        have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
          UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
        have hRun := byteArrayEmptyWithCapacity_runs (tail := tail)
          code.closed code.oom code.exp code.baAlloc code.alloc code.retype
          code.adapted code.found code.baAllocAdapted code.baAllocFound
          code.expAdapted code.expFound code.retypeAdapted code.retypeFound
          (nat64At_of_immediate b.mem hSmall) hCapMax
          (by
            obtain ⟨N, hAll⟩ := hAllocRun
            exact ⟨N, fun fuel hF => by
              obtain ⟨st', vs, hEv, hSt', hVs⟩ := hAll fuel hF
              exact ⟨st', vs, hEv, hSt', hVs,
                by rw [hAddrNat]; exact hAligned,
                by rw [hAddrNat]; exact Nat.le_of_lt hEndLt,
                by rw [hAddrNat]; exact hEndPages⟩⟩)
          hPosPages
        simpa only [writeEmptyByteArrayWasm_eq_containerAllocationStore] using hRun
      have hR'' : R (replaceHeap a { s' with released := rest })
          { b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat addr.value) } := by
        have hEq : setHeap (clearFailure a) s' rest = replaceHeap a { s' with released := rest } := by
          cases a with | mk hst g m => rfl
        rw [← hEq]; exact hR'
      exact .inl ⟨.word32 addr, { s' with released := rest },
        { b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat addr.value) },
        rfl, hR'', hWasmRun⟩
    · -- Allocator trapped with marked OOM (address-space or page-cap exhaustion)
      have hTrap := byteArrayEmptyWithCapacity_oom_immediate_runs (tail := tail)
        code.closed code.oom code.exp code.baAlloc code.alloc code.retype
        code.adapted code.found code.baAllocAdapted code.baAllocFound
        code.expAdapted code.expFound hSmall hAllocTrap
      refine .inr ⟨hTrap, hView, ?_⟩
      intro x t w ev hOk hMode
      unfold emptyBytesReply Primitives.place at hOk
      cases hAlloc : allocateIn (allocateEmptyBytes cap) a.host.runtime.heap.released
          a.host.runtime.heap with
      | error e =>
        rw [hAlloc] at hOk; dsimp only at hOk
        split at hOk <;> cases hOk
      | ok pair =>
        obtain ⟨s', rest, addr⟩ := pair
        rw [hAlloc] at hOk; cases hOk
        have hS := alloc.frontier rel
        have hSpec := emptyBytes_objectWriteSpec hSmall
        have hInitOk : ∃ u a0, allocateEmptyBytes cap .initial = .ok (u, a0) := by
          have hInitFit : MemoryState.initial.heapCursor + align8 (headerBytes + cap) ≤ UInt32.size := by
            have hHB : MemoryState.initial.heapCursor = heapBase := rfl
            have hMax : maxImmediatePayload = 2147483647 := rfl
            have hB : headerBytes = 32 := rfl
            have hU : UInt32.size = 4294967296 := rfl
            unfold align8 heapBase at *; omega
          obtain ⟨u, hU, _⟩ := hSpec.alloc_ok .initial MemoryState.initial_frontierInvariant (le_rfl) hInitFit
          exact ⟨u, _, hU⟩
        obtain ⟨u, a0, hU⟩ := hInitOk
        have hSpentU : u.heapCursor - MemoryState.initial.heapCursor = align8 (headerBytes + cap) := by
          rw [hSpec.cursor .initial MemoryState.initial_frontierInvariant hU, Nat.add_sub_cancel_left]
        unfold allocateIn at hAlloc
        dsimp only at hAlloc
        rw [hU] at hAlloc
        dsimp only at hAlloc
        rw [hSpentU, hTakeNone] at hAlloc
        have hDirect : allocateEmptyBytes cap a.host.runtime.heap = .ok (s', addr) := by
          cases hD : allocateEmptyBytes cap a.host.runtime.heap with
          | error _ => rw [hD] at hAlloc; cases hAlloc
          | ok p => rw [hD] at hAlloc; cases hAlloc; rfl
        have hCurEq : s'.heapCursor = a.host.runtime.heap.heapCursor + align8 (headerBytes + cap) :=
          hSpec.cursor a.host.runtime.heap hS hDirect
        apply hMode.resolve_left
        rintro ⟨hStrict, hFullCap⟩
        change s'.heapCursor < UInt32.size at hStrict
        rw [hCurEq] at hStrict
        rcases hOom with hEnd | ⟨_, hPages⟩
        · omega
        · rw [hFullCap] at hPages
          unfold FirTalos.Resident.Reuse.pagesFor wasmPageBytes at hPages
          have hU32 : UInt32.size = 4294967296 := rfl
          omega
  · -- Oversized heap-backed Nat capacity `maxImmediatePayload < cap`
    have hOversizedRes : wordModulus ≤ byteArrayReserveBytes cap := by
      have hGe : wordModulus ≤ containerExtent cap := by
        by_contra hLt
        exact Nat.not_le_of_gt hBig (containerExtent_small (Nat.lt_of_not_ge hLt))
      have hRoom := align8_ge (headerBytes + containerExtent cap)
      unfold byteArrayReserveBytes; omega
    have hExhaust : ∃ e, emptyBytesReply cap a.host.runtime.heap a.host.runtime.world = .exhausted e := by
      unfold emptyBytesReply Primitives.place
      have hFail : ∀ r, allocateIn (allocateEmptyBytes cap) a.host.runtime.heap.released
          a.host.runtime.heap ≠ .ok r := by
        rintro ⟨t, rest, addr⟩ hOk
        have hS := alloc.frontier rel
        have hPos : 0 < a.host.runtime.heap.heapCursor := by
          have := Nat.le_trans alloc.startBase (alloc.startLe rel)
          unfold heapBase at this; omega
        unfold allocateIn at hOk
        cases hInit : allocateEmptyBytes cap .initial with
        | ok pair =>
          obtain ⟨_, _, _, _, _, _, hLe, _, _⟩ :=
            allocateEmptyBytes_header MemoryState.initial_frontierInvariant
              (by decide : 0 < MemoryState.initial.heapCursor) hInit
          omega
        | error _ =>
          rw [hInit] at hOk
          cases hDirect : allocateEmptyBytes cap a.host.runtime.heap with
          | error _ => rw [hDirect] at hOk; cases hOk
          | ok pair =>
            obtain ⟨_, _, _, _, _, _, hLe, _, _⟩ :=
              allocateEmptyBytes_header hS hPos hDirect
            omega
      cases hAlloc : allocateIn (allocateEmptyBytes cap) a.host.runtime.heap.released
          a.host.runtime.heap with
      | ok r => exact (hFail r hAlloc).elim
      | error _ =>
        have hLack : wordModulus - a.host.runtime.heap.heapCursor < byteArrayReserveBytes cap := by
          have hPos : 0 < a.host.runtime.heap.heapCursor := by
            have := Nat.le_trans alloc.startBase (alloc.startLe rel)
            unfold heapBase at this; omega
          have hCurLt : a.host.runtime.heap.heapCursor < wordModulus := by
            have := (alloc.store rel).lists.fits
            simpa [wordModulus] using this
          omega
        exact ⟨_, by simp only [hLack, ↓reduceDIte]; rfl⟩
    obtain ⟨e, hEx⟩ := hExhaust
    rw [hEx]
    have sv := alloc.store rel
    obtain ⟨tM, hMemT, hMir⟩ := sv.memory
    have hGlobal : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp sv.frontier).1
    have hOversizedWasm :
        (∃ c0, Nat64At b.mem wc c0 ∧ maxContainerBytes < c0) ∨
        (wc.value % 2 = 0 ∧ ∃ hdr : Header,
          HeaderAt b.mem (UInt32.ofNat wc.value) hdr ∧ LiveHeader (UInt32.ofNat wc.value) hdr ∧
          hdr.kind = .natural ∧ hdr.aux0 = bigNaturalMarker ∧ hdr.aux3 = 0 ∧ 2 ≤ hdr.aux1.toNat) := by
      by_cases hLt64 : cap < UInt64.size
      · left
        obtain ⟨hdr, hReadS, _⟩ := mem.1.at_live hCell hLive hMap
        have hNum := mem.2.numbers l cell wc hdr hCell hLive hMap hReadS
        rw [hObj] at hNum
        obtain ⟨_, hLimbsLen, _, hAux3, hAllocB⟩ := hNum
        have hLen1 : (naturalLimbs cap).length = 1 :=
          (FirTalos.Binary.LinkerNatAddSubAlloc.naturalLimbs_length_eq_one_iff cap).mpr hLt64
        have hAux1 : hdr.aux1 = 1 := by
          apply UInt32.toNat_inj.mp; rw [hLimbsLen, hLen1]; rfl
        have hAlloc40 : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) := by
          apply UInt32.toNat_inj.mp
          rw [hAllocB, hLen1, Nat.mul_one,
            UInt32.toNat_ofNat_of_lt' (by decide : headerBytes + naturalLimbBytes < UInt32.size)]
        exact ⟨cap, nat64At_of_canonical_one_limb alloc.startBase hMemT hMir mem.2 mem.1
          hCell hLive hObj hMap hReadS hBig hLt64 hAlloc40 hAux1 hAux3, hBig⟩
      · right
        have hGe64 : UInt64.size ≤ cap := Nat.le_of_not_lt hLt64
        obtain ⟨hEven, hdr, hAt, hLiveHdr, hKind, hGe2⟩ :=
          natMultiLimbAt_of_heapRel alloc.startBase hMemT hMir mem.2 mem.1 hCell hLive hObj hMap hGe64
        obtain ⟨hdrS, hReadS, _, _, hObjS⟩ := mem.1.at_live hCell hLive hMap
        have hReadT := hMir.sameHeader mem.2.blocks hCell hLive hMap hReadS
        have hExactT := hMir.exactWords mem.2 (.inr ⟨l, cell, hCell, hLive, hMap⟩) mem.1 hReadT
        have hFactsT := MemoryState.PrefixExtension.readLiveHeader_facts tM wc hdrS hReadT
        have hHdrBound : wc.value + headerBytes ≤ tM.memory.size :=
          Nat.le_trans (Nat.add_le_add_left hFactsT.2.2.2.1 _) hFactsT.2.2.2.2.2
        have hAtS : HeaderAt b.mem (UInt32.ofNat wc.value) hdrS :=
          FirTalos.ResidentArrayReads.headerAt hMemT hExactT hHdrBound
        have hHdrEq : hdr = hdrS := by
          have hW : hdr.words = hdrS.words := by
            apply List.ext_getElem (by simp [Header.words])
            intro i hi _
            have h1 := hAt.word i (hdr.words[i]'hi) (List.getElem?_eq_getElem hi)
            have h2 := hAtS.word i (hdrS.words[i]'(by simpa [Header.words] using hi))
              (List.getElem?_eq_getElem (by simpa [Header.words] using hi))
            exact h1.symm.trans h2
          cases hdr; cases hdrS
          simp [Header.words] at hW
          rcases hW with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
          have hKindEq : ∀ a b : ObjectKind, a.code = b.code → a = b := by
            intro a b h; cases a <;> cases b <;> first | rfl | cases h
          have hFlagsEq : ∀ p1 p2 l1 l2 : Bool,
              (UInt32.ofNat (if p1 then 1 else 0) + UInt32.ofNat (if l1 then 2 else 0)) =
              (UInt32.ofNat (if p2 then 1 else 0) + UInt32.ofNat (if l2 then 2 else 0)) →
              p1 = p2 ∧ l1 = l2 := by
            intro p1 p2 l1 l2 h; cases p1 <;> cases p2 <;> cases l1 <;> cases l2 <;>
              first | exact ⟨rfl, rfl⟩ | cases h
          have hK' := hKindEq _ _ h0
          have hFL := hFlagsEq _ _ _ _ (by simpa [Header.flags] using h1)
          subst hK'; rcases hFL with ⟨rfl, rfl⟩; subst h2 h3 h4 h5 h6 h7; rfl
        subst hHdrEq
        simp only [ObjectRel, hObj] at hObjS
        have hNum := mem.2.numbers l cell wc hdr hCell hLive hMap hReadS
        rw [hObj] at hNum
        exact ⟨hEven, hdr, hAt, hLiveHdr, hKind, hObjS.2.1, hNum.2.2.2.1, hGe2⟩
    have hTrap := byteArrayEmptyWithCapacity_oom_large_runs (tail := tail)
      code.closed code.oom code.exp code.baAlloc code.alloc code.retype
      code.adapted code.found code.baAllocAdapted code.baAllocFound
      code.oomAdapted code.oomFound hGlobal hOversizedWasm
    exact .inr ⟨hTrap, (alloc.oom rel).2, by intro _ _ _ _ hOk; cases hOk⟩

end FirTalos.Binary.ByteArrayEmptyRun
