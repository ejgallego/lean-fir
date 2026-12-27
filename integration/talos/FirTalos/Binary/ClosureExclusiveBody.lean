import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerSameMemory
import FirTalos.Binary.HostedClosureMatches
import FirTalos.Binary.LinkerClosureRead
import FirTalos.ResidentUnbox
import FirTalos.ConcreteResidentMemory
import FirTalos.Binary.ClosureRecycleCall
import FirTalos.Binary.ClosureReleaseCode
import FirTalos.Binary.ClosureSharedBody

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.HelperStays (Rewriter)
open FirTalos.Concrete
open FirTalos.ResidentUnbox
open FirTalos.Concrete.ResidentRelease
open Fir.Wasm.Concrete.SpecHeap hiding offset
open Fir.Wasm.Emit.ResidentRuntime

open private ClosureApplicationGlobals ClosureApplicationGlobals.mk
  offset equalsConst loadFlags requireFlag
  liveClosureBody closureHeapBody clearClosureApplication
  projectedCaptureCount checkedClosureWord beginClosureApplication
  retainClosureCaptures closureDescriptorApplicationBody
  from Fir.Wasm.Emit.ResidentRuntime

open private instructions_append_eq instructions_ifElse_eq rewriter_noncall_fixed
  from FirTalos.Binary.HostedClosureMatches
open private wp_weaken from FirTalos.Binary.LinkerClosureRead
open private wp_closureReleaseStore releaseLocals_withValues_eq_self
  u32_wrap_extend_release from FirTalos.Binary.ClosureReleaseCode
open private closureSharedBodySource closureSharedCountSource closureSharedTailSource
  closureSharedClearSource from FirTalos.Binary.ClosureSharedBody

private theorem wp_closureRelease_then
    {n : Wasm.Module} {b : Wasm.Store Unit} {mem : Wasm.Mem}
    {bits : UInt32} {idx : Nat} {l : Wasm.Locals}
    {Q : Wasm.Assertion Unit} {rest : Wasm.Program}
    (obj : l.get 0 = some (.i32 bits))
    (empty : l.values = [])
    (inside : bits.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (call : TerminatesWith {} n idx
      { b with mem := releaseHeaderMemory b.mem bits } [.i32 bits]
      (fun st out => st = { b with mem := mem } ∧ out = []))
    (tail : Wasm.wp n rest Q { b with mem := mem } l {}) :
    Wasm.wp n (closureReleaseProgram idx ++ rest) Q b l {} := by
  let s1 := ResidentMemoryRel.write32Store b
    (bits + UInt32.ofNat headerKindOffset) ObjectKind.freed.code
  let s2 := ResidentMemoryRel.write32Store s1
    (bits + UInt32.ofNat headerFlagsOffset) 0
  let s3 := ResidentMemoryRel.write32Store s2
    (bits + UInt32.ofNat headerRefCountOffset) 0
  let s4 := ResidentMemoryRel.write32Store s3
    (bits + UInt32.ofNat headerAux0Offset) 0
  let s5 := ResidentMemoryRel.write32Store s4
    (bits + UInt32.ofNat headerAux1Offset) 0
  let s6 := ResidentMemoryRel.write32Store s5
    (bits + UInt32.ofNat headerAux2Offset) 0
  let s7 := ResidentMemoryRel.write32Store s6
    (bits + UInt32.ofNat headerAux3Offset) 0
  have obj' : ({ l with values := [] } : Wasm.Locals).get 0 = some (.i32 bits) := by
    simpa [Wasm.Locals.get] using obj
  have releaseState : s7 = { b with mem := releaseHeaderMemory b.mem bits } := by
    simp [s7, s6, s5, s4, s3, s2, s1, ResidentMemoryRel.write32Store,
      releaseHeaderMemory, UInt32.zero_add]
  have tail' : Wasm.wp n
      ([.localGet 0, .extendUI32, .wrapI64, .call idx] ++ rest) Q s7
        ({ l with values := [] }) {} := by
    rw [releaseState]
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, obj', Wasm.wp_extendUI32_cons,
      Wasm.wp_wrapI64_cons, u32_wrap_extend_release]
    refine Wasm.wp_call_tw call ?_
    intro final values complete
    rcases complete with ⟨rfl, rfl⟩
    simpa [releaseLocals_withValues_eq_self empty] using tail
  unfold closureReleaseProgram
  refine wp_closureReleaseStore empty obj ?_ ?_
  · simp [headerBytes, headerKindOffset] at inside ⊢
    omega
  · refine wp_closureReleaseStore rfl obj' ?_ ?_
    · simp [headerBytes, headerFlagsOffset, ResidentMemoryRel.write32Store_pages] at inside ⊢
      omega
    · refine wp_closureReleaseStore rfl obj' ?_ ?_
      · simp [headerBytes, headerRefCountOffset, ResidentMemoryRel.write32Store_pages] at inside ⊢
        omega
      · refine wp_closureReleaseStore rfl obj' ?_ ?_
        · simp [headerBytes, headerAux0Offset, ResidentMemoryRel.write32Store_pages] at inside ⊢
          omega
        · refine wp_closureReleaseStore rfl obj' ?_ ?_
          · simp [headerBytes, headerAux1Offset, ResidentMemoryRel.write32Store_pages] at inside ⊢
            omega
          · refine wp_closureReleaseStore rfl obj' ?_ ?_
            · simp [headerBytes, headerAux2Offset, ResidentMemoryRel.write32Store_pages] at inside ⊢
              omega
            · refine wp_closureReleaseStore rfl obj' ?_ ?_
              · simp [headerBytes, headerAux3Offset, ResidentMemoryRel.write32Store_pages] at inside ⊢
                omega
              · simpa [s1, s2, s3, s4, s5, s6, s7] using tail'

theorem wp_closureDescriptorBody_ordinary
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    (rewrite : Rewriter φ)
    {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    {descriptors : Array (Array AbiKind)} {objGlobal remGlobal : Nat}
    {index : Nat}
    {lbls : List (Option FVarId)}
    {symBody : List Fir.Wasm.Instruction} {prog : Wasm.Program}
    (hParams : f.params = #[(objectParam, .tobject)])
    (hLocals : f.locals = #[(closureRefCountLocal, .uint32)])
    (hDescBody : closureDescriptorApplicationBody descriptors
      (ClosureApplicationGlobals.mk objGlobal remGlobal) index true = .ok symBody)
    (hAdapt : FirTalos.instructions sm f lbls (symBody.map φ) = .ok prog)
    {n : Wasm.Module} {Q : Wasm.Assertion Unit} {b : Store Unit}
    {a : UInt32} {hdr : Header} {captureKinds : Array AbiKind} {rest : Wasm.Program}
    (hLe : index ≤ hdr.aux3.toNat)
    (hAt : descriptors[hdr.aux3.toNat]? = some captureKinds)
    (hw : LiveHeaderWords b.mem a hdr)
    (hm : LiveHeaderMem b.mem a hdr)
    (hPers : hdr.persistent = false)
    (hRef : hdr.refCount ≠ 0)
    (hAux2 : hdr.aux2.toNat = captureKinds.size)
    (hObjZ : b.globals.globals[objGlobal]? = some (.i32 0))
    (hRemB : ∃ v, b.globals.globals[remGlobal]? = some v)
    (hNe : objGlobal ≠ remGlobal)
    {front : Nat} {mem : Mem}
    (hObjFront : objGlobal ≠ front)
    (hRemFront : remGlobal ≠ front)
    (hRecycleFixed : φ (.call (.declaration ResidentAllocator.recycleName)) =
      .call (.declaration ResidentAllocator.recycleName))
    (hRecycle : hdr.refCount = 1 → UInt32.ofNat (projectedCaptureCount captureKinds) = 0 →
      ClosureRecycleCall sm n front b a mem)
    (hMem : hdr.refCount = 1 → UInt32.ofNat (projectedCaptureCount captureKinds) ≠ 0 →
      mem = b.mem.write32 (a + UInt32.ofNat headerRefCountOffset) 0)
    (hShared : hdr.refCount ≠ 1 → ∀ gs : List Wasm.Value,
      ClosureRetainPlan sm n φ a mem captureKinds.toList 0
        (closureSharedCountStore { b with globals := { globals := gs } } a hdr.refCount))
    (hCont : ∀ (projCount : UInt32),
      projCount = UInt32.ofNat (projectedCaptureCount captureKinds) →
      let b' : Store Unit :=
        if projCount == 0 then
          { b with globals := { globals := (b.globals.globals.set objGlobal (.i32 0)).set remGlobal (.i32 0) }, mem := mem }
        else
          { b with globals := { globals := (b.globals.globals.set objGlobal (.i32 a)).set remGlobal (.i32 projCount) }, mem := mem }
      Wasm.wp n rest Q b' ⟨[.i32 a], [.i32 hdr.refCount], []⟩ {}) :
    Wasm.wp n (prog ++ rest) Q b ⟨[.i32 a], [.i32 0], []⟩ {} := by
  have hObj : FirTalos.findFVar? (f.params.toList ++ f.locals.toList) objectParam = some 0 := by
    rw [hParams, hLocals]; decide
  have hRefLocal : FirTalos.findFVar? (f.params.toList ++ f.locals.toList)
      closureRefCountLocal = some 1 := by
    rw [hParams, hLocals]; decide
  have hLtSz : hdr.aux3.toNat < descriptors.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hIndexLt : index < descriptors.size := Nat.lt_of_le_of_lt hLe hLtSz
  unfold closureDescriptorApplicationBody at hDescBody
  simp only [hIndexLt, ↓reduceDIte, Bind.bind, Except.bind] at hDescBody
  cases hDid : checkedClosureWord index with
  | error _ => rw [hDid] at hDescBody; cases hDescBody
  | ok didW =>
      rw [hDid] at hDescBody; dsimp only at hDescBody
      cases hFix : checkedClosureWord descriptors[index].size with
      | error _ => rw [hFix] at hDescBody; cases hDescBody
      | ok fixW =>
          rw [hFix] at hDescBody; dsimp only at hDescBody
          cases hBeg : beginClosureApplication (ClosureApplicationGlobals.mk objGlobal remGlobal)
              descriptors[index] true with
          | error _ => rw [hBeg] at hDescBody; cases hDescBody
          | ok begSym =>
              rw [hBeg] at hDescBody; dsimp only at hDescBody
              cases hRestSym : closureDescriptorApplicationBody descriptors
                  (ClosureApplicationGlobals.mk objGlobal remGlobal) (index + 1) true with
              | error _ => rw [hRestSym] at hDescBody; cases hDescBody
              | ok restSym =>
                  rw [hRestSym] at hDescBody
                  simp only [pure, Except.pure, Except.ok.injEq] at hDescBody
                  subst symBody
                  simp only [List.map_append, List.map_cons, List.map_nil,
                    rewrite.ifElse, rewriter_noncall_fixed rewrite,
                    FirTalos.Binary.HelperStays.CallsOne] at hAdapt
                  have hDidEq : index < UInt32.size ∧ didW = UInt32.ofNat index := by
                    unfold checkedClosureWord at hDid
                    split at hDid
                    · rename_i hLt; simp only [pure, Except.pure, Except.ok.injEq] at hDid
                      exact ⟨hLt, hDid.symm⟩
                    · cases hDid
                  have hFixEq : descriptors[index].size < UInt32.size ∧
                      fixW = UInt32.ofNat descriptors[index].size := by
                    unfold checkedClosureWord at hFix
                    split at hFix
                    · rename_i hLt; simp only [pure, Except.pure, Except.ok.injEq] at hFix
                      exact ⟨hLt, hFix.symm⟩
                    · cases hFix
                  simp only [equalsConst, offset, headerAux3Offset,
                    headerAux2Offset, List.map_cons, List.map_nil,
                    rewriter_noncall_fixed rewrite,
                    FirTalos.Binary.HelperStays.CallsOne, List.cons_append,
                    List.nil_append, FirTalos.instructions, FirTalos.instruction, hObj,
                    Bind.bind, Except.bind, pure, Except.pure] at hAdapt
                  cases hBegProg : FirTalos.instructions sm f (none :: none :: lbls) (begSym.map φ) with
                  | error _ => rw [hBegProg] at hAdapt; cases hAdapt
                  | ok begProg =>
                      rw [hBegProg] at hAdapt; dsimp only at hAdapt
                      cases hElseProg : FirTalos.instructions sm f (none :: lbls) (restSym.map φ) with
                      | error _ => rw [hElseProg] at hAdapt; cases hAdapt
                      | ok elseProg =>
                          rw [hElseProg] at hAdapt
                          simp only [Except.ok.injEq] at hAdapt
                          subst prog
                          have hLoc0 (l : List Value) :
                              (⟨[.i32 a], [.i32 0], l⟩ : Locals).get 0 = some (.i32 a) := rfl
                          have hLoc1 (l : List Value) :
                              (⟨[.i32 a], [.i32 1], l⟩ : Locals).get 0 = some (.i32 a) := rfl
                          have hBnd := hw.bound
                          have hBoundWord (i : Nat) (hi : i < 8) :
                              ¬ (a.toNat + (UInt32.ofNat (4 * i)).toNat + 4 > b.mem.pages * 65536) := by
                            have hSmall : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
                              UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
                            rw [hSmall]; unfold headerBytes wasmPageBytes at hBnd; omega
                          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hLoc0,
                            Wasm.wp_load32_cons, hBoundWord 7 (by decide), ite_false, hw.aux3,
                            Wasm.wp_const_cons, Wasm.wp_eq_cons]
                          apply Wasm.wp_iff_cons rfl
                          by_cases hEqIdx : index = hdr.aux3.toNat
                          · -- Matching descriptor index
                            have hCapEq : descriptors[index] = captureKinds := by
                              have hAt' : descriptors[index]? = some captureKinds := by
                                rw [hEqIdx]; exact hAt
                              rw [Array.getElem?_eq_getElem hIndexLt, Option.some.injEq] at hAt'
                              exact hAt'
                            have hAux3Eq : hdr.aux3 = didW := by
                              rw [hDidEq.2, hEqIdx, UInt32.ofNat_toNat]
                            have hAux2Eq : hdr.aux2 = fixW := by
                              rw [hFixEq.2, hCapEq, ← hAux2, UInt32.ofNat_toNat]
                            rw [hAux3Eq]
                            simp only [ite_true]
                            rw [ite_eq_left (by decide)]
                            simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons,
                              hBoundWord 6 (by decide), ite_false, hw.aux2, hAux2Eq,
                              Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
                            apply Wasm.wp_iff_cons rfl
                            rw [ite_eq_left (by decide)]
                            unfold beginClosureApplication at hBeg
                            simp only [Bind.bind, Except.bind] at hBeg
                            cases hPC : checkedClosureWord (projectedCaptureCount descriptors[index]) with
                            | error _ => rw [hPC] at hBeg; cases hBeg
                            | ok pcW =>
                                rw [hPC] at hBeg
                                simp only [pure, Except.pure, Except.ok.injEq] at hBeg
                                have hPCEq : pcW = UInt32.ofNat (projectedCaptureCount captureKinds) := by
                                  unfold checkedClosureWord at hPC
                                  split at hPC
                                  · simp only [pure, Except.pure, Except.ok.injEq] at hPC
                                    rw [← hPC, hCapEq]
                                  · cases hPC
                                rw [← hBeg] at hBegProg
                                simp only [List.map_append] at hBegProg
                                obtain ⟨preProg, branchProg, hPreProg, hBranchProg, rfl⟩ :=
                                  instructions_append_eq hBegProg
                                simp only [List.map_cons, List.map_nil, rewrite.ifElse] at hBranchProg
                                obtain ⟨clearProg, ordProg, hClearProg, hOrdProg, rfl⟩ :=
                                  instructions_ifElse_eq hBranchProg
                                simp only [equalsConst, loadFlags, offset,
                                  headerFlagsOffset, List.map_cons, List.map_nil,
                                  rewrite.ifElse,
                                  rewriter_noncall_fixed rewrite,
                                  FirTalos.Binary.HelperStays.CallsOne,
                                  List.cons_append, List.nil_append,
                                  FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind,
                                  Except.bind, pure, Except.pure, Except.ok.injEq] at hPreProg
                                subst preProg
                                obtain ⟨remV, hRemAt⟩ := hRemB
                                have hObjLt : objGlobal < b.globals.globals.length :=
                                  (List.getElem?_eq_some_iff.mp hObjZ).1
                                have hRemLt : remGlobal < b.globals.globals.length :=
                                  (List.getElem?_eq_some_iff.mp hRemAt).1
                                obtain ⟨fl, hFlRead, _, hPersIff⟩ := hm.flags
                                have hFlNotPers : fl &&& persistentFlag ≠ persistentFlag := by
                                  intro hFlPers
                                  have hPersTrue := hPersIff.mp hFlPers
                                  rw [hPers] at hPersTrue
                                  cases hPersTrue
                                simp only [List.cons_append, List.nil_append,
                                  Wasm.wp_globalGet_cons, hObjZ, Wasm.wp_const_cons,
                                  Wasm.wp_eq_cons, ite_true]
                                apply Wasm.wp_iff_cons rfl
                                rw [ite_eq_left (by decide)]
                                have hRemAfterObj :
                                    (b.globals.globals.set objGlobal (.i32 a))[remGlobal]? = some remV := by
                                  rw [List.getElem?_set_ne hNe]; exact hRemAt
                                have hBnd1 : ¬ (a.toNat + (UInt32.ofNat 4).toNat + 4 >
                                    b.mem.pages * 65536) := hBoundWord 1 (by decide)
                                have hFlRead' : b.mem.read32 (a + UInt32.ofNat 4) = fl := hFlRead
                                simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, hLoc0,
                                  Wasm.wp_globalSet_cons, hObjZ, hRemAfterObj,
                                  Wasm.wp_const_cons, Wasm.wp_load32_cons, hBnd1, ite_false,
                                  hFlRead', Wasm.wp_and_cons]
                                rw [UInt32.and_comm]
                                simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
                                  hFlNotPers, ite_false]
                                apply Wasm.wp_iff_cons rfl
                                rw [ite_eq_right (by decide)]
                                have hRecycleFixed' :
                                    φ (.call (.declaration releasedBlockRecyclerName)) =
                                      .call (.declaration releasedBlockRecyclerName) := by
                                  simpa [ResidentAllocator.recycleName, releasedBlockRecyclerName] using hRecycleFixed
                                simp only [List.map_append, List.map_cons, List.map_nil,
                                  equalsConst, offset, headerRefCountOffset, rewrite.ifElse,
                                  rewriter_noncall_fixed rewrite,
                                  FirTalos.Binary.HelperStays.CallsOne, hRecycleFixed',
                                  FirTalos.instructions, FirTalos.instruction, hObj,
                                  Bind.bind, Except.bind, pure, Except.pure] at hOrdProg
                                obtain ⟨preProg, tailProg, hPreProg, hTailProg, hOrdEq⟩ :=
                                  instructions_append_eq
                                    (xs := [.localGet objectParam,
                                      .i32Load .uint32 (UInt32.ofNat headerRefCountOffset),
                                      .localSet closureRefCountLocal,
                                      .localGet closureRefCountLocal,
                                      .i32Const .uint32 0, .i32Eq])
                                    (ys := _) hOrdProg
                                obtain ⟨zeroProg, positiveProg, hZeroProg, hPositiveProg, hIfEq⟩ :=
                                  instructions_ifElse_eq hTailProg
                                simp only [FirTalos.instructions, FirTalos.instruction,
                                  hObj, hRefLocal, offset, headerRefCountOffset,
                                  Bind.bind, Except.bind, pure, Except.pure] at hPreProg
                                have hPreEq := Except.ok.inj hPreProg
                                have hRefRead : b.mem.read32
                                    (a + UInt32.ofNat (4 * 2)) = hdr.refCount := by
                                  simpa [headerRefCountOffset] using
                                    (show b.mem.read32
                                      (a + UInt32.ofNat headerRefCountOffset) = hdr.refCount by
                                      rw [hm.refCount])
                                have hRefBound : ¬ (a.toNat + (UInt32.ofNat (4 * 2)).toNat + 4 >
                                    b.mem.pages * 65536) := hBoundWord 2 (by decide)
                                have hLoadOK : ¬ b.mem.pages * 65536 < a.toNat + 8 + 4 := by
                                  have hHead := hw.bound
                                  unfold headerBytes wasmPageBytes at hHead
                                  omega
                                have hRefRead' : b.mem.read32 (a + 8) = hdr.refCount := by
                                  simpa [headerRefCountOffset] using hRefRead
                                have hLocCount (l : List Value) :
                                    (⟨[.i32 a], [.i32 hdr.refCount], l⟩ : Locals).get 1 =
                                      some (.i32 hdr.refCount) := rfl
                                have hSetRef :
                                    (⟨[.i32 a], [.i32 0], [.i32 hdr.refCount]⟩ : Locals).set? 1
                                        (.i32 hdr.refCount) =
                                      some ⟨[.i32 a], [.i32 hdr.refCount], [.i32 hdr.refCount]⟩ := rfl
                                obtain ⟨positivePreProg, innerProg, hPositivePreProg,
                                  hInnerProg, hPositiveEq⟩ :=
                                  instructions_append_eq
                                    (xs := [.localGet closureRefCountLocal,
                                      .i32Const .uint32 1, .i32Eq])
                                    (ys := _) hPositiveProg
                                obtain ⟨exclusiveProg, sharedProg, hExclusiveProg,
                                  hSharedProg, hInnerEq⟩ := instructions_ifElse_eq hInnerProg
                                have hSharedCountMap :
                                    closureSharedCountSource.map φ =
                                      [.i32Const .uint32 stickyRefCountThresholdU32,
                                        .localGet closureRefCountLocal, .i32LtU,
                                        .ifElse []
                                          [.localGet objectParam, .i32Const .uint32 0, .i32Add,
                                            .localGet closureRefCountLocal, .i32Const .uint32 1,
                                            .i32Sub, .i32Store .uint32
                                              (offset headerRefCountOffset)]] := by
                                  simp only [closureSharedCountSource, List.map_cons, List.map_nil,
                                    rewrite.ifElse,
                                    FirTalos.Binary.HelperStays.CallsOne,
                                    rewriter_noncall_fixed rewrite]
                                have hSharedAdapted :
                                    FirTalos.instructions sm f
                                      (none :: none :: none :: none :: none :: lbls)
                                      ((closureSharedBodySource objGlobal remGlobal captureKinds pcW).map φ) =
                                        .ok sharedProg := by
                                  simp only [closureSharedBodySource, closureSharedTailSource,
                                    closureSharedClearSource,
                                    List.map_append, List.append_assoc]
                                  rw [hSharedCountMap]
                                  simpa only [hCapEq, List.append_assoc, offset, headerRefCountOffset]
                                    using hSharedProg
                                let bPre : Store Unit :=
                                  { b with globals := { globals :=
                                    ((b.globals.globals.set objGlobal (.i32 a)).set
                                      remGlobal (.i32 pcW)) } }
                                have hObjPre :
                                    bPre.globals.globals[objGlobal]? = some (.i32 a) := by
                                  simp [bPre, List.getElem?_set_ne hNe.symm,
                                    List.getElem?_set_self hObjLt]
                                have hRemPre :
                                    bPre.globals.globals[remGlobal]? = some (.i32 pcW) := by
                                  change ((b.globals.globals.set objGlobal (.i32 a)).set
                                    remGlobal (.i32 pcW))[remGlobal]? = some (.i32 pcW)
                                  rw [List.getElem?_set_self (by simpa using hRemLt)]
                                have hRemAfterObj :
                                    (bPre.globals.globals.set objGlobal (.i32 0))[remGlobal]? =
                                      some (.i32 pcW) := by
                                  rw [List.getElem?_set_ne hNe, hRemPre]
                                have hSetObj :
                                    (((((b.globals.globals.set objGlobal (.i32 a)).set
                                      remGlobal (.i32 pcW)).set objGlobal (.i32 0)).set
                                      remGlobal (.i32 0))) =
                                      ((b.globals.globals.set objGlobal (.i32 0)).set
                                        remGlobal (.i32 0)) := by
                                  have hMid :
                                      (((b.globals.globals.set objGlobal (.i32 a)).set
                                        remGlobal (.i32 pcW)).set objGlobal (.i32 0)) =
                                        ((b.globals.globals.set objGlobal (.i32 0)).set
                                          remGlobal (.i32 pcW)) := by
                                    rw [List.set_comm _ _ hNe.symm, List.set_set]
                                  rw [hMid, List.set_set]
                                have hInside : a.toNat + headerBytes ≤
                                    bPre.mem.pages * wasmPageBytes := by
                                  simpa [bPre] using hw.bound
                                rw [hOrdEq, hIfEq, ← hPreEq]
                                simp only [List.cons_append, List.nil_append,
                                  Wasm.wp_nil,
                                  Wasm.wp_localGet_cons, hLoc0,
                                  Wasm.wp_load32_cons, hRefBound, hLoadOK, ite_false, hRefRead',
                                  Wasm.wp_localSet_cons, hSetRef,
                                  Wasm.wp_localGet_cons, hLocCount,
                                  Wasm.wp_const_cons, Wasm.wp_eq_cons,
                                  Wasm.Locals.set?, Wasm.Locals.get,
                                  List.length_cons, Nat.zero_lt_one, Nat.lt_irrefl,
                                  List.getElem?_cons_zero]
                                simp [Wasm.Locals.set?, Wasm.Locals.get, hRefRead', hLoadOK]
                                apply Wasm.wp_iff_cons rfl
                                rw [ite_eq_right (by simp [hRefRead', hRef])]
                                simp only [FirTalos.instructions, FirTalos.instruction,
                                  hRefLocal, Bind.bind, Except.bind, pure, Except.pure,
                                  Except.ok.injEq] at hPositivePreProg
                                rw [hPositiveEq, ← hPositivePreProg, hInnerEq]
                                simp only [List.cons_append, List.nil_append,
                                  Wasm.wp_localGet_cons, hLocCount,
                                  Wasm.wp_const_cons, Wasm.wp_eq_cons]
                                apply Wasm.wp_iff_cons rfl
                                by_cases hRefOne : hdr.refCount = 1
                                · rw [ite_eq_left (by simp [hRefOne])]
                                  by_cases hZero : (pcW == 0) = true
                                  · simp only [hZero, ↓reduceIte] at hExclusiveProg
                                    have hPCZero :
                                        UInt32.ofNat (projectedCaptureCount captureKinds) = 0 := by
                                      have hpc0 : pcW = 0 := beq_iff_eq.mp hZero
                                      rw [← hPCEq]
                                      exact hpc0
                                    have hReleaseMap :
                                        (canonicalClosureApplicationRelease true).map φ =
                                          canonicalClosureApplicationRelease true := by
                                      simp only [canonicalClosureApplicationRelease, List.map_append,
                                        List.map_cons, List.map_nil, ↓reduceIte,
                                        FirTalos.Binary.HelperStays.CallsOne,
                                        rewriter_noncall_fixed rewrite, hRecycleFixed']
                                    have hClearMap :
                                        (clearClosureApplication
                                          (ClosureApplicationGlobals.mk objGlobal remGlobal)).map φ =
                                          clearClosureApplication
                                            (ClosureApplicationGlobals.mk objGlobal remGlobal) := by
                                      simp only [clearClosureApplication, List.map_cons, List.map_nil,
                                        FirTalos.Binary.HelperStays.CallsOne,
                                        rewriter_noncall_fixed rewrite]
                                    have hReleaseClearMap :
                                        (canonicalClosureApplicationRelease true ++
                                          clearClosureApplication
                                            (ClosureApplicationGlobals.mk objGlobal remGlobal)).map φ =
                                          canonicalClosureApplicationRelease true ++
                                            clearClosureApplication
                                              (ClosureApplicationGlobals.mk objGlobal remGlobal) := by
                                      simp only [List.map_append, hReleaseMap, hClearMap]
                                    rw [hReleaseClearMap] at hExclusiveProg
                                    obtain ⟨releaseProg, clearProg, hReleaseProg, hClearProg,
                                      hExclusiveEq⟩ := instructions_append_eq
                                        (xs := canonicalClosureApplicationRelease true)
                                        (ys := clearClosureApplication
                                          (ClosureApplicationGlobals.mk objGlobal remGlobal))
                                        hExclusiveProg
                                    obtain ⟨recycleIdx, hRecycleIdx⟩ :=
                                      closureRelease_index hReleaseProg
                                    have hReleaseAdapt := closureRelease_adapted
                                      (labels := none :: none :: none :: none :: none :: lbls)
                                      hObj hRecycleIdx
                                    have hReleaseEq :
                                        releaseProg = closureReleaseProgram recycleIdx := by
                                      exact Except.ok.inj (hReleaseProg.symm.trans hReleaseAdapt)
                                    simp only [clearClosureApplication, FirTalos.instructions,
                                      FirTalos.instruction, Bind.bind, Except.bind, pure,
                                      Except.pure, Except.ok.injEq] at hClearProg
                                    subst clearProg
                                    have hRecycleCall :
                                        ClosureRecycleCall sm n front bPre a mem := by
                                      intro i hi gs hFront
                                      have hFrontOrig :
                                          gs[front]? = b.globals.globals[front]? := by
                                        simpa [bPre, List.getElem?_set_ne hRemFront,
                                          List.getElem?_set_ne hObjFront] using hFront
                                      have hrun := hRecycle hRefOne hPCZero hi gs hFrontOrig
                                      simpa [bPre] using hrun
                                    have hCall : TerminatesWith {} n recycleIdx
                                        { bPre with mem := releaseHeaderMemory bPre.mem a }
                                        [.i32 a] (fun st out =>
                                          st = { bPre with mem := mem } ∧ out = []) := by
                                      have h := hRecycleCall hRecycleIdx bPre.globals.globals rfl
                                      simpa [ClosureRecycleCall] using h
                                    rw [hExclusiveEq, hReleaseEq]
                                    refine wp_closureRelease_then (obj := by rfl) rfl hInside hCall ?_
                                    simp only [bPre, Wasm.wp_const_cons, Wasm.wp_globalSet_cons,
                                      hObjPre, hRemAfterObj, Wasm.wp_nil]
                                    rw [hSetObj]
                                    simpa only [hZero, ↓reduceIte, List.take_zero,
                                      List.drop_zero, List.nil_append, hRefOne] using
                                      hCont pcW hPCEq
                                  · have hCountNe :
                                        UInt32.ofNat (projectedCaptureCount captureKinds) ≠ 0 := by
                                      intro hcount0
                                      apply hZero
                                      rw [hPCEq, hcount0]
                                      simp
                                    simp only [hZero, Bool.false_eq_true, ↓reduceIte,
                                      List.map_cons, List.map_nil,
                                      FirTalos.Binary.HelperStays.CallsOne,
                                      rewriter_noncall_fixed rewrite, FirTalos.instructions,
                                      FirTalos.instruction, hObj, offset, headerRefCountOffset,
                                      Bind.bind, Except.bind, pure, Except.pure,
                                      Except.ok.injEq] at hExclusiveProg
                                    subst exclusiveProg
                                    have hMemEq := hMem hRefOne hCountNe
                                    have hStoreInside : a.toNat +
                                        (UInt32.ofNat headerRefCountOffset).toNat + 4 ≤
                                          bPre.mem.pages * wasmPageBytes := by
                                      have hWord := hBoundWord 2 (by decide)
                                      have hLE : a.toNat +
                                          (UInt32.ofNat (4 * 2)).toNat + 4 ≤
                                            b.mem.pages * 65536 := Nat.le_of_not_gt hWord
                                      simpa [bPre, wasmPageBytes, headerRefCountOffset] using hLE
                                    refine wp_closureReleaseStore (empty := rfl) (obj := by rfl)
                                      hStoreInside ?_
                                    simp only [ResidentMemoryRel.write32Store, bPre, hMemEq]
                                    simp only [Wasm.wp_nil]
                                    simpa [bPre, hZero, hMemEq, headerRefCountOffset, hRefOne] using
                                      hCont pcW hPCEq
                                · rw [ite_eq_right (by simp [hRefOne])]
                                  let hSharedAfter := closureSharedCountStore bPre a hdr.refCount
                                  have hPlan : ClosureRetainPlan sm n φ a mem
                                      captureKinds.toList 0 hSharedAfter := by
                                    have h := hShared hRefOne bPre.globals.globals
                                    simpa [bPre, hSharedAfter] using h
                                  have hSharedZeroState :
                                      { hSharedAfter with globals := { globals :=
                                        ((hSharedAfter.globals.globals.set objGlobal (.i32 0)).set
                                          remGlobal (.i32 0)) }, mem := mem } =
                                        { b with globals := { globals :=
                                          ((b.globals.globals.set objGlobal (.i32 0)).set
                                            remGlobal (.i32 0)) }, mem := mem } := by
                                    by_cases hSticky : stickyRefCountThresholdU32 < hdr.refCount
                                    · simp [hSharedAfter, closureSharedCountStore, hSticky,
                                        bPre, hSetObj]
                                    · simp [hSharedAfter, closureSharedCountStore, hSticky,
                                        bPre, hSetObj]
                                  have hSharedNonzeroState :
                                      { hSharedAfter with mem := mem } =
                                        { b with globals := { globals :=
                                          ((b.globals.globals.set objGlobal (.i32 a)).set
                                            remGlobal (.i32 pcW)) }, mem := mem } := by
                                    by_cases hSticky : stickyRefCountThresholdU32 < hdr.refCount
                                    · simp [hSharedAfter, closureSharedCountStore, hSticky, bPre]
                                    · simp [hSharedAfter, closureSharedCountStore, hSticky, bPre]
                                  have hSharedCont : ∀ (pc : UInt32),
                                      pc = UInt32.ofNat (projectedCaptureCount captureKinds) →
                                      let b' : Store Unit :=
                                        if pc == 0 then
                                          { hSharedAfter with globals := { globals :=
                                            ((hSharedAfter.globals.globals.set objGlobal (.i32 0)).set
                                              remGlobal (.i32 0)) }, mem := mem }
                                        else { hSharedAfter with mem := mem }
                                      Wasm.wp n []
                                        (fun c => ∃ st' ps ls,
                                          c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
                                            Wasm.wp n rest Q st' ⟨ps, ls, []⟩ {})
                                        b' ⟨[.i32 a], [.i32 hdr.refCount], []⟩ {} := by
                                    intro pc hpc
                                    by_cases hPCZero : pc == 0
                                    · simp only [hPCZero, ↓reduceIte, Wasm.wp_nil]
                                      refine ⟨_, _, _, rfl, ?_⟩
                                      simpa only [hPCZero, ↓reduceIte, hSharedZeroState] using
                                        hCont pc hpc
                                    · simp only [hPCZero, Bool.false_eq_true, ↓reduceIte,
                                        Wasm.wp_nil]
                                      refine ⟨_, _, _, rfl, ?_⟩
                                      have hpcW : pc = pcW := hpc.trans hPCEq.symm
                                      have hpcWNotZero : ¬ (pcW == 0) := by
                                        intro h
                                        apply hPCZero
                                        simpa [hpcW] using h
                                      simpa only [hPCZero, Bool.false_eq_true, ↓reduceIte,
                                        hpcW, hpcWNotZero, hSharedNonzeroState] using
                                          hCont pc hpc
                                  have hSharedNext := wp_closureSharedBody rewrite hObj hRefLocal
                                    (objectGlobal := objGlobal) (remainingGlobal := remGlobal)
                                    (descriptor := captureKinds) (projectionCount := pcW)
                                    hPCEq hSharedAdapted (n := n) (b := bPre)
                                    (bAfter := hSharedAfter) (bits := a) (count := hdr.refCount)
                                    (out := mem) (rest := [])
                                    (Q := fun c => ∃ st' ps ls,
                                      c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
                                        Wasm.wp n rest Q st' ⟨ps, ls, []⟩ {})
                                    hInside hObjPre hRemPre hNe rfl hPlan hSharedCont
                                  rw [List.append_nil] at hSharedNext
                                  exact wp_weaken hSharedNext fun c hc => by
                                    rcases hc with ⟨st', ps, ls, rfl, hAfter⟩
                                    simpa [Wasm.wp_nil] using hAfter
                          ·
                            have hAux3Ne : hdr.aux3 ≠ didW := by
                              intro hEq
                              apply hEqIdx
                              have hNat := congrArg UInt32.toNat hEq
                              rw [hDidEq.2, UInt32.toNat_ofNat_of_lt' hDidEq.1] at hNat
                              exact hNat.symm
                            rw [ite_eq_right (fun h => absurd h hAux3Ne),
                              ite_eq_right (by decide)]
                            have hNext := wp_closureDescriptorBody_ordinary rewrite
                              (n := n) (index := index + 1) (lbls := none :: lbls)
                              hParams hLocals hRestSym hElseProg (by omega) hAt
                              hw hm hPers hRef hAux2 hObjZ hRemB hNe
                              hObjFront hRemFront hRecycleFixed hRecycle hMem hShared
                              (rest := []) (Q := fun c =>
                                ∃ st' ps ls, c = .Fallthrough st' ⟨ps, ls, []⟩ ∧
                                  Wasm.wp n rest Q st' ⟨ps, ls, []⟩ {})
                              (fun projCount hPC => by
                                simp only [Wasm.wp_nil]
                                exact ⟨_, _, _, rfl, hCont projCount hPC⟩)
                            rw [List.append_nil] at hNext
                            exact wp_weaken hNext fun c hc => by
                              rcases hc with ⟨st', ps, ls, rfl, hAfter⟩
                              simpa [Wasm.wp_nil] using hAfter
termination_by descriptors.size - index

end FirTalos.Linking
