import Fir.Compiler.LinkCoverage.Probes

/-! Validation of the allocator functions. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ### Part 3B: Symbolic validation of the 4 public allocator functions & `boundedRewind` -/

theorem validateFunction_frontierFunction {m : Fir.Wasm.Module}
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.frontierFunction 0) = .ok () := by
  let fn := ResidentAllocator.frontierFunction 0
  refine validateFunction_ok_of_nodup m fn
    (by simp [fn, ResidentAllocator.frontierFunction])
    (by simp [fn, ResidentAllocator.frontierFunction, collectLabels, collectLabelsInstruction])
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  have hG0 : ctx0.globalKinds[0]? = some .uint32 := hGlob0
  have hFn : ctx0.function = fn := rfl
  change checkInstructions ctx0 (some []) fn.body = .ok { fallthrough := none, branches := [] }
  simp only [fn, ResidentAllocator.frontierFunction, checkInstructions_cons, checkInstructions_nil,
    checkInstruction, hG0, hFn, Bind.bind, Except.bind, pure, Except.pure, Option.map]
  rfl

theorem validateFunction_setFrontierFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.setFrontierFunction 0) = .ok () := by
  let fn := ResidentAllocator.setFrontierFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hBodyEq : fn.body =
      ([.globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`address⟩, .localGet ⟨`current⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       [.localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
        .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
        .memorySize, .localSet ⟨`currentPages⟩,
        .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) := rfl
  have hLblNd : (collectLabels fn.body).Nodup := by
    rw [hBodyEq]; simp [collectLabels, collectLabelsInstruction]
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  have hCtxMem : ctx0.module.memory.isSome = true := hMem
  have hG0 : ctx0.globalKinds[0]? = some .uint32 := hGlob0
  have hFn : ctx0.function = fn := rfl
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList, ctx0.localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hAddr : ctx0.localKind? ⟨`address⟩ = some .uint32 := hL (⟨`address⟩, .uint32) (by decide)
  have hCur : ctx0.localKind? ⟨`current⟩ = some .uint32 := hL (⟨`current⟩, .uint32) (by decide)
  have hReq : ctx0.localKind? ⟨`requiredPages⟩ = some .uint32 := hL (⟨`requiredPages⟩, .uint32) (by decide)
  have hCP : ctx0.localKind? ⟨`currentPages⟩ = some .uint32 := hL (⟨`currentPages⟩, .uint32) (by decide)
  change checkInstructions ctx0 (some []) fn.body = _
  rw [hBodyEq, linker_checkInstructions_append]
  have h1 : checkInstructions ctx0 (some [])
      [.globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`address⟩, .localGet ⟨`current⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hAddr, hCur,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h2 : checkInstructions ctx0 (some [])
      [.localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
       .memorySize, .localSet ⟨`currentPages⟩,
       .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .globalSet 0 .uint32, .ret] = .ok { fallthrough := none, branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0, hFn, hAddr, hReq, hCP,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  rw [h1]; simp only [Bind.bind, Except.bind]; rw [h2]; rfl

private theorem validateFunction_rewindBody {m : Fir.Wasm.Module} {fn : Function}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32)
    (hRes : fn.results = #[])
    (hAddr : (validationContext m.checkIndex m fn).localKind? ⟨`address⟩ = some .uint32)
    (hCur : (validationContext m.checkIndex m fn).localKind? ⟨`current⟩ = some .uint32)
    (hFLC : (validationContext m.checkIndex m fn).localKind? ⟨`freeListCursor⟩ = some .uint32) :
    checkInstructions (validationContext m.checkIndex m fn) (some [])
      (ResidentAllocator.rewindFunction 0).body = .ok { fallthrough := none, branches := [] } := by
  let ctx0 := validationContext m.checkIndex m fn
  let ctx : List LabelTarget → CheckContext := fun ls => { ctx0 with labels := ls }
  have hCtxMem : ∀ ls, (ctx ls).module.memory.isSome = true := fun _ => hMem
  have hG0 : ∀ ls, (ctx ls).globalKinds[0]? = some .uint32 := fun _ => hGlob0
  have hFnRes : ∀ ls, (ctx ls).function.results = #[] := fun _ => hRes
  have hA : ∀ ls, (ctx ls).localKind? ⟨`address⟩ = some .uint32 := fun _ => hAddr
  have hC : ∀ ls, (ctx ls).localKind? ⟨`current⟩ = some .uint32 := fun _ => hCur
  have hF : ∀ ls, (ctx ls).localKind? ⟨`freeListCursor⟩ = some .uint32 := fun _ => hFLC
  have hClearEq : ResidentAllocator.clearFreeListsBody =
      [.i32Const .uint32 0,
       .localSet ⟨`freeListCursor⟩,
       .loop ⟨`freeListClearLoop⟩ [
         .localGet ⟨`freeListCursor⟩,
         .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
         .i32LtU,
         .ifElse [
           .localGet ⟨`freeListCursor⟩,
           .i32Const .uint32 0,
           .i32Store .uint32 0,
           .localGet ⟨`freeListCursor⟩,
           .i32Const .uint32 4,
           .i32Add,
           .localSet ⟨`freeListCursor⟩,
           .br ⟨`freeListClearLoop⟩] []]] := rfl
  have hBodyEq : (ResidentAllocator.rewindFunction 0).body =
      ([.globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`current⟩, .localGet ⟨`address⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       [.memorySize,
        .localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
        .i32Const .uint32 1, .i32Add, .i32LtU, .ifElse [.unreachable] []] ++
       (ResidentAllocator.clearFreeListsBody ++
        [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret])) := rfl
  change checkInstructions (ctx []) (some []) (ResidentAllocator.rewindFunction 0).body = _
  rw [hBodyEq, linker_checkInstructions_append, linker_checkInstructions_append]
  have h1 : checkInstructions (ctx []) (some [])
      [.globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`current⟩, .localGet ⟨`address⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hA, hC,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h2 : checkInstructions (ctx []) (some [])
      [.memorySize,
       .localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .i32LtU, .ifElse [.unreachable] []] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hA,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3a : checkInstructions (ctx []) (some [])
      [.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction, hF,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3b : checkInstructions (ctx []) (some [])
      [.loop ⟨`freeListClearLoop⟩ [
        .localGet ⟨`freeListCursor⟩,
        .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
        .i32LtU,
        .ifElse [
          .localGet ⟨`freeListCursor⟩,
          .i32Const .uint32 0,
          .i32Store .uint32 0,
          .localGet ⟨`freeListCursor⟩,
          .i32Const .uint32 4,
          .i32Add,
          .localSet ⟨`freeListCursor⟩,
          .br ⟨`freeListClearLoop⟩] []]] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      CheckContext.findLabel?, hCtxMem, hF,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3c : checkInstructions (ctx []) (some [])
      [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret] =
      .ok { fallthrough := none, branches := [] } := by
    have hPopU32 : popKinds (ctx []).function.name [.uint32] [.uint32] = .ok [] := by
      have hSM : stackMatches [.uint32] [.uint32] = true := rfl
      unfold popKinds
      simp only [List.length_cons, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
        Nat.sub_self, List.take_zero, List.drop_zero, hSM,         pure, Except.pure]
    have hPopEmpty : popKinds (ctx []).function.name [] [] = .ok [] := by
      have hSM : stackMatches [] [] = true := rfl
      unfold popKinds
      simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.take_zero,
        List.drop_zero, hSM, pure, Except.pure]
    have hRes0 : ctx0.function.results = #[] := hRes
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hG0, hRes0, hA, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map,
      Array.toList_empty, List.nil_append, beq_self_eq_true, ↓reduceIte]
    have hMap1 : (some <$> popKinds (ctx []).function.name [.uint32] [.uint32]) = .ok (some []) := by
      rw [hPopU32]; rfl
    have hMap2 : (some <$> popKinds (ctx []).function.name [] []) = .ok (some []) := by
      rw [hPopEmpty]; rfl
    rw [hMap1]
    have hSM0 : stackMatches [] [] = true := rfl
    simp only [hSM0, ↓reduceIte]
    rfl
  have h3 : checkInstructions (ctx []) (some [])
      (ResidentAllocator.clearFreeListsBody ++ [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) =
      .ok { fallthrough := none, branches := [] } := by
    rw [hClearEq]
    have hSp :
        (([.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩,
          .loop ⟨`freeListClearLoop⟩ [
            .localGet ⟨`freeListCursor⟩,
            .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
            .i32LtU,
            .ifElse [
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 0,
              .i32Store .uint32 0,
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 4,
              .i32Add,
              .localSet ⟨`freeListCursor⟩,
              .br ⟨`freeListClearLoop⟩] []]] : List Instruction) ++
         [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) =
        ([.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩] ++
         [.loop ⟨`freeListClearLoop⟩ [
            .localGet ⟨`freeListCursor⟩,
            .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
            .i32LtU,
            .ifElse [
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 0,
              .i32Store .uint32 0,
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 4,
              .i32Add,
              .localSet ⟨`freeListCursor⟩,
              .br ⟨`freeListClearLoop⟩] []]] ++
         [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) := rfl
    rw [hSp, linker_checkInstructions_append, linker_checkInstructions_append, h3a]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [h3b]; simp only []; rw [h3c]; rfl
  rw [h1]; simp only [Bind.bind, Except.bind, pure, Except.pure]; rw [h2]; simp only []; rw [h3]; rfl

theorem validateFunction_rewindFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.rewindFunction 0) = .ok () := by
  let fn := ResidentAllocator.rewindFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      (validationContext m.checkIndex m fn).localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  exact validateFunction_rewindBody hMem hGlob0 rfl
    (hL (⟨`address⟩, .uint32) (by decide))
    (hL (⟨`current⟩, .uint32) (by decide))
    (hL (⟨`freeListCursor⟩, .uint32) (by decide))

theorem linker_validateFunction_boundedRewind {m : Fir.Wasm.Module}
    (desc : ResidentPanicReport.Descriptor)
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (rprBoundedRewind desc (ResidentAllocator.rewindFunction 0)) = .ok () := by
  let fn := rprBoundedRewind desc (ResidentAllocator.rewindFunction 0)
  have hFnEq : fn = { ResidentAllocator.rewindFunction 0 with
      body := [.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
        .ifElse [.unreachable] []] ++ (ResidentAllocator.rewindFunction 0).body } := rfl
  have hParams : fn.params = (ResidentAllocator.rewindFunction 0).params := rfl
  have hLocals : fn.locals = (ResidentAllocator.rewindFunction 0).locals := rfl
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by
    rw [hParams, hLocals]; decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    rw [hParams, hLocals]; decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by
    have hCollectCons : ∀ i rest, collectLabels (i :: rest) = collectLabelsInstruction i ++ collectLabels rest := by
      intro i rest
      unfold collectLabels
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    have hEq : collectLabels fn.body = collectLabels (ResidentAllocator.rewindFunction 0).body := by
      rw [hFnEq]
      simp only [List.cons_append, List.nil_append, hCollectCons, collectLabelsInstruction,
        collectLabels, List.attach_nil, List.flatMap_nil,
        List.append_nil]
    rw [hEq]; decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      (validationContext m.checkIndex m fn).localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hParamsLocals : (fn.params ++ fn.locals).toList =
      [(⟨`address⟩, .uint32), (⟨`current⟩, .uint32), (⟨`freeListCursor⟩, .uint32)] := by
    rw [hParams, hLocals]; decide +kernel
  have hAddr : (validationContext m.checkIndex m fn).localKind? ⟨`address⟩ = some .uint32 :=
    hL (⟨`address⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hCur : (validationContext m.checkIndex m fn).localKind? ⟨`current⟩ = some .uint32 :=
    hL (⟨`current⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hFLC : (validationContext m.checkIndex m fn).localKind? ⟨`freeListCursor⟩ = some .uint32 :=
    hL (⟨`freeListCursor⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hPre : checkInstructions (validationContext m.checkIndex m fn) (some [])
      [.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
       .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hAddr,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hRest := validateFunction_rewindBody hMem hGlob0 rfl hAddr hCur hFLC
  change checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body = _
  rw [hFnEq]
  change checkInstructions (validationContext m.checkIndex m fn) (some [])
    ([.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
      .ifElse [.unreachable] []] ++ (ResidentAllocator.rewindFunction 0).body) = _
  rw [linker_checkInstructions_append, hPre]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hRest]
  rfl

theorem validateFunction_allocateFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.allocateFunction 0) = .ok () := by
  let fn := ResidentAllocator.allocateFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  let ctx : List LabelTarget → CheckContext := fun ls => { ctx0 with labels := ls }
  have hCtxMem : ∀ ls, (ctx ls).module.memory.isSome = true := fun _ => hMem
  have hG0 : ∀ ls, (ctx ls).globalKinds[0]? = some .uint32 := fun _ => hGlob0
  have hFnRes : ∀ ls, (ctx ls).function.results = #[.uint32] := fun _ => rfl
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      ∀ ls, (ctx ls).localKind? p.1 = some p.2 :=
    fun p hp _ => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hReq : ∀ ls, (ctx ls).localKind? ⟨`requestedBytes⟩ = some .uint32 := hL (⟨`requestedBytes⟩, .uint32) (by decide)
  have hCur : ∀ ls, (ctx ls).localKind? ⟨`current⟩ = some .uint32 := hL (⟨`current⟩, .uint32) (by decide)
  have hEnd : ∀ ls, (ctx ls).localKind? ⟨`allocationEnd⟩ = some .uint32 := hL (⟨`allocationEnd⟩, .uint32) (by decide)
  have hReqP : ∀ ls, (ctx ls).localKind? ⟨`requiredPages⟩ = some .uint32 := hL (⟨`requiredPages⟩, .uint32) (by decide)
  have hCurP : ∀ ls, (ctx ls).localKind? ⟨`currentPages⟩ = some .uint32 := hL (⟨`currentPages⟩, .uint32) (by decide)
  have hGrow : ∀ ls, (ctx ls).localKind? ⟨`growResult⟩ = some .uint32 := hL (⟨`growResult⟩, .uint32) (by decide)
  have hAB : ∀ ls, (ctx ls).localKind? ⟨`allocationBytes⟩ = some .uint32 := hL (⟨`allocationBytes⟩, .uint32) (by decide)
  have hBA : ∀ ls, (ctx ls).localKind? ⟨`bucketAddress⟩ = some .uint32 := hL (⟨`bucketAddress⟩, .uint32) (by decide)
  have hCand : ∀ ls, (ctx ls).localKind? ⟨`candidate⟩ = some .uint32 := hL (⟨`candidate⟩, .uint32) (by decide)
  have hPrev : ∀ ls, (ctx ls).localKind? ⟨`previous⟩ = some .uint32 := hL (⟨`previous⟩, .uint32) (by decide)
  have hNext : ∀ ls, (ctx ls).localKind? ⟨`next⟩ = some .uint32 := hL (⟨`next⟩, .uint32) (by decide)
  -- Validate `validateCandidateBody` under arbitrary label stack `ls`
  have hValCand : ∀ ls, checkInstructions (ctx ls) (some []) ResidentAllocator.validateCandidateBody =
      .ok { fallthrough := some [], branches := [] } := by
    intro ls
    have hSplit : ResidentAllocator.validateCandidateBody =
        ([.localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes),
          .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] ++
         [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
          .i32Const .uint32 Concrete.ObjectKind.freed.code, .i32Ne, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerRefCountOffset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
          .ifElse [.unreachable] []] ++
         [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAllocationBytesOffset),
          .localSet ⟨`allocationBytes⟩] ++
         [.localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .localGet ⟨`allocationBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []]) := by rfl
    rw [hSplit, linker_checkInstructions_append, linker_checkInstructions_append, linker_checkInstructions_append]
    have c1 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes),
         .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
         .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCand, hEnd, hCur,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c2 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
         .i32Const .uint32 Concrete.ObjectKind.freed.code, .i32Ne, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerRefCountOffset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
         .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hCand,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c3 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAllocationBytesOffset),
         .localSet ⟨`allocationBytes⟩] = .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, mergeFallthrough, hCtxMem, hCand, hAB,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c4 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
         .ifElse [.unreachable] [],
         .localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .localGet ⟨`allocationBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
         .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckBinaryPhysical, valRepKind, mergeFallthrough, hAB, hCand, hEnd, hCur,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    rw [c1]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [c2]; simp only []
    rw [c3]; simp only []
    rw [c4]; rfl
  have hReuse : checkInstructions (ctx []) (some []) ResidentAllocator.reuseSearchBody =
      .ok { fallthrough := some [], branches := [] } := by
    have hSplit : ResidentAllocator.reuseSearchBody =
        (ResidentAllocator.bucketAddressBody ⟨`requestedBytes⟩ ⟨`bucketAddress⟩ ++
         [.localGet ⟨`bucketAddress⟩, .i32Load .uint32 0, .localSet ⟨`candidate⟩,
          .i32Const .uint32 0, .localSet ⟨`previous⟩]) ++
        [.loop ⟨`freeListSearchLoop⟩ [
          .localGet ⟨`candidate⟩,
          .ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []]] := by rfl
    rw [hSplit, linker_checkInstructions_append]
    have r1 : checkInstructions (ctx []) (some [])
        (ResidentAllocator.bucketAddressBody ⟨`requestedBytes⟩ ⟨`bucketAddress⟩ ++
         [.localGet ⟨`bucketAddress⟩, .i32Load .uint32 0, .localSet ⟨`candidate⟩,
          .i32Const .uint32 0, .localSet ⟨`previous⟩]) =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ResidentAllocator.bucketAddressBody, List.cons_append, List.nil_append,
        ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind, hCtxMem, hReq, hBA, hCand, hPrev,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have r2 : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
        [.localGet ⟨`candidate⟩,
         .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
         .localSet ⟨`next⟩,
         .localGet ⟨`allocationBytes⟩,
         .localGet ⟨`requestedBytes⟩,
         .i32Eq,
         .ifElse [
           .localGet ⟨`previous⟩,
           .i32Eqz,
           .ifElse [
             .localGet ⟨`bucketAddress⟩,
             .localGet ⟨`next⟩,
             .i32Store .uint32 0] [
             .localGet ⟨`previous⟩,
             .localGet ⟨`next⟩,
             .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
           .localGet ⟨`candidate⟩,
           .ret] [
           .localGet ⟨`candidate⟩,
           .localSet ⟨`previous⟩,
           .localGet ⟨`next⟩,
           .localSet ⟨`candidate⟩,
           .br ⟨`freeListSearchLoop⟩]] =
        .ok { fallthrough := none, branches := [⟨`freeListSearchLoop⟩] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckStorePhysical, valCheckUnaryPhysical,         valRepKind, mergeFallthrough, CheckContext.findLabel?, hCtxMem, hCand, hNext,
        hAB, hReq, hPrev, hBA, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    rw [r1]; simp only [Bind.bind, Except.bind]
    have hLoopBody : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
        [.localGet ⟨`candidate⟩,
         .ifElse
           (ResidentAllocator.validateCandidateBody ++ [
             .localGet ⟨`candidate⟩,
             .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
             .localSet ⟨`next⟩,
             .localGet ⟨`allocationBytes⟩,
             .localGet ⟨`requestedBytes⟩,
             .i32Eq,
             .ifElse [
               .localGet ⟨`previous⟩,
               .i32Eqz,
               .ifElse [
                 .localGet ⟨`bucketAddress⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 0] [
                 .localGet ⟨`previous⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
               .localGet ⟨`candidate⟩,
               .ret] [
               .localGet ⟨`candidate⟩,
               .localSet ⟨`previous⟩,
               .localGet ⟨`next⟩,
               .localSet ⟨`candidate⟩,
               .br ⟨`freeListSearchLoop⟩]])
           []] = .ok { fallthrough := some [], branches := [⟨`freeListSearchLoop⟩] } := by
      have hThen : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
          (ResidentAllocator.validateCandidateBody ++ [
             .localGet ⟨`candidate⟩,
             .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
             .localSet ⟨`next⟩,
             .localGet ⟨`allocationBytes⟩,
             .localGet ⟨`requestedBytes⟩,
             .i32Eq,
             .ifElse [
               .localGet ⟨`previous⟩,
               .i32Eqz,
               .ifElse [
                 .localGet ⟨`bucketAddress⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 0] [
                 .localGet ⟨`previous⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
               .localGet ⟨`candidate⟩,
               .ret] [
               .localGet ⟨`candidate⟩,
               .localSet ⟨`previous⟩,
               .localGet ⟨`next⟩,
               .localSet ⟨`candidate⟩,
               .br ⟨`freeListSearchLoop⟩]]) =
          .ok { fallthrough := none, branches := [⟨`freeListSearchLoop⟩] } := by
        rw [linker_checkInstructions_append, hValCand]
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [r2]; rfl
      have hIf : checkInstruction (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [.uint32])
          (.ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []) = .ok { fallthrough := some [], branches := [⟨`freeListSearchLoop⟩] } := by
        simp only [checkInstruction, Bind.bind, Except.bind]
        have hPop : (some [.uint32] : Option OperandStack).mapM
            (fun s => popKinds (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]).function.name s [.uint32]) =
            .ok (some []) := by
          simp [Option.mapM, popKinds, ctx, stackMatches]; rfl
        rw [hPop]
        dsimp only
        rw [hThen]
        rfl
      have hGetC : checkInstruction (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
          (.localGet ⟨`candidate⟩) = .ok { fallthrough := some [.uint32] } := by
        simp only [checkInstruction, hCand, pure, Except.pure, Option.map]
        rfl
      rw [checkInstructions_cons, hGetC]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [checkInstructions_cons, hIf]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [checkInstructions_nil]
      rfl
    have hLoop : checkInstruction (ctx []) (some [])
        (.loop ⟨`freeListSearchLoop⟩ [
          .localGet ⟨`candidate⟩,
          .ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []]) = .ok { fallthrough := some [], branches := [] } := by
      unfold checkInstruction
      have hCtxEq : ({ ctx [] with labels := ⟨⟨`freeListSearchLoop⟩, some []⟩ :: (ctx []).labels } : CheckContext) =
          ctx [⟨⟨`freeListSearchLoop⟩, some []⟩] := rfl
      rw [hCtxEq]
      dsimp only
      rw [hLoopBody]
      rfl
    rw [checkInstructions_cons, hLoop]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [checkInstructions_nil]
    rfl
  have hBodySplit : fn.body =
      ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] [],
        .globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       ResidentAllocator.reuseSearchBody ++
       ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
         .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
         .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
         .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
         .memorySize, .localSet ⟨`currentPages⟩] ++
        [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
         .ifElse
           [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
            .memoryGrow, .localSet ⟨`growResult⟩,
            .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
            .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
           [],
         .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret])) := by
    have hPreEq :
        ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .globalGet 0 .uint32, .localSet ⟨`current⟩,
          .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] []] : List Instruction) =
        ((([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
            .ifElse [.unreachable] []] ++
           [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
            .i32And, .ifElse [.unreachable] []]) ++
          [.globalGet 0 .uint32, .localSet ⟨`current⟩]) ++
         [.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] []]) ++
        [.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] []] := rfl
    have hPostEq :
        (([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
          .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
          .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
          .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
          .memorySize, .localSet ⟨`currentPages⟩] : List Instruction) ++
         [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
          .ifElse
            [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
             .memoryGrow, .localSet ⟨`growResult⟩,
             .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
             .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
            [],
          .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret]) =
        ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩] ++
         ([.localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
           .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []] ++
          ([.localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
            .i32Const .uint32 1, .i32Add] ++
           [.localSet ⟨`requiredPages⟩, .memorySize, .localSet ⟨`currentPages⟩,
            .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
            .ifElse
              [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
               .memoryGrow, .localSet ⟨`growResult⟩,
               .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
               .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
              [],
            .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret]))) := rfl
    have hRaw : fn.body =
        [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] []] ++
        ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] []] ++
         ([.globalGet 0 .uint32, .localSet ⟨`current⟩] ++
          ([.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
            .ifElse [.unreachable] []] ++
           ([.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
             .i32And, .ifElse [.unreachable] []] ++
            (ResidentAllocator.reuseSearchBody ++
             ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩] ++
              ([.localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
                .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []] ++
               ([.localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
                 .i32Const .uint32 1, .i32Add] ++
                [.localSet ⟨`requiredPages⟩, .memorySize, .localSet ⟨`currentPages⟩,
                 .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
                 .ifElse
                   [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
                    .memoryGrow, .localSet ⟨`growResult⟩,
                    .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
                    .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
                   [],
                 .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret])))))))) := rfl
    rw [hRaw, hPreEq, hPostEq]
    simp only [List.append_assoc]
  change checkInstructions (ctx []) (some []) fn.body = _
  rw [hBodySplit, linker_checkInstructions_append, linker_checkInstructions_append]
  have hPre : checkInstructions (ctx []) (some [])
      [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] [],
       .globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hReq, hCur,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hPost1 : checkInstructions (ctx []) (some [])
      [.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
       .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
       .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
       .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
       .memorySize, .localSet ⟨`currentPages⟩] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0,
      hCur, hReq, hEnd, hReqP, hCurP,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hPost2 : checkInstructions (ctx []) (some [])
      [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
       .ifElse
         [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
          .memoryGrow, .localSet ⟨`growResult⟩,
          .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
          .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
         [],
       .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret] =
      .ok { fallthrough := none, branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0,       hCur, hEnd, hReqP, hCurP, hGrow,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  rw [hPre]; simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hReuse]; simp only []
  rw [linker_checkInstructions_append, hPost1]; simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hPost2]; rfl

end Fir.Compiler.LinkCoverage
