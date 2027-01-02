import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.LinkerNatPowComba
import FirTalos.Binary.LinkerNatMulDiv

/-!
# End-to-End Execution Proofs for `ResidentNatArithmetic.powFunction`

Assembles the full Wasm weakest-precondition and store-refinement proof for
`Fir.Wasm.Emit.ResidentNatArithmetic.powFunction` over `HelperStore`:
1. `PowCoreInstalled` and `powCoreInstalled_of_mem`.
2. Piecewise adapted Wasm programs (`powDispatchProg`, `powSingleBitProg`,
   `powSelectBufferProg`, `powPromoteProg`, `powCombaRunProg`, `powFinalizeProg`,
   `powGenericProg`) and `powFunction_body_adapted`.
3. `BufInv` invariant across Modes 0..3, with `wp_powSelectBuffer`, `wp_powPromote`,
   `wp_powCombaRun`, `wp_powFinalize`, `wp_powSingleBit`, `wp_powGeneric`, and
   the unified 3-arm theorem `pow_allocating_refines`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.NatPow

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.NatBitwise
open FirTalos.Linking.NatPowMath
open FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomTrapFunction oomTrapName oomFrontierMark
  frontierFunction frontierName setFrontierFunction setFrontierName
  bucketAddressBody freeListLinkOffset)

open private powDispatch powTryWord powSingleBit powGeneric
  powIntervalMul powInitBounds powComputeLimbBounds powPeekFreeList
  powSelectBuffer powPromote powCombaRun powFinalize
  powWordAddr powLimbAddr loadNaturalLimb limbAddress allocateNaturalLimbs
  returnNatural64 asNaturalObject validateInputs returnImmediate
  naturalCount naturalPart computePartCount
  leftParam rightParam leftCountLocal indexLocal wordLocal
  powBase64Local powLimit64Local powValue64Local
  partCountLocal partIndexLocal rawLocal rightCountLocal bitIndexLocal
  powBaseWordsLocal powLoLimbsLocal powHiLimbsLocal powCapLimbsLocal
  powCapWordsLocal powCurWordsLocal powModeLocal powBufLocal
  powShiftLocal powColLocal powColLimitLocal powInnerLocal powInnerEndLocal
  powAuxLocal powAux2Local powExp64Local
  powBaseLoMLocal powBaseLoBLocal powBaseHiMLocal powBaseHiBLocal
  powAccLoMLocal powAccLoBLocal powAccHiMLocal powAccHiBLocal
  powU0Local powU1Local powV0Local powV1Local
  powP00Local powP01Local powP10Local powMidLocal powLo64Local powHi64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private writeHeader32_outside_block from FirTalos.Binary.JointNatBitwise
open private oomTrap_in_linked from FirTalos.Binary.JointStringPosRawAlloc
open private compiled_numericCore_ships compiled_bigCore_ships
  numericCoreHelpers bigCoreHelpers kept_decode_same callee_mem_of_valid from FirTalos.Binary.JointNatBitwise

/-! ## Section 1: Installed Core Bundle (`PowCoreInstalled`) -/

section CoreBundle

/-- Exact installed helper bundle reachable from `ResidentNatArithmetic.powFunction`:
extends `ShiftLeftCoreInstalled` with `frontierFunction g` and `setFrontierFunction g`. -/
structure PowCoreInstalled (sm : FwModule) (n : Wasm.Module) (g : Nat)
    extends NatShiftLeft.ShiftLeftCoreInstalled sm n g where
  frontierIdx : Nat
  setFrontierIdx : Nat
  frontierFn : Wasm.Function
  setFrontierFn : Wasm.Function
  frontierFound : FirTalos.callIndex? sm (.declaration frontierName) = some frontierIdx
  setFrontierFound : FirTalos.callIndex? sm (.declaration setFrontierName) = some setFrontierIdx
  frontierAdapted : FirTalos.function sm (frontierFunction g) = .ok frontierFn
  setFrontierAdapted : FirTalos.function sm (setFrontierFunction g) = .ok setFrontierFn
  frontierAt : n.funcs[frontierIdx]? = some frontierFn
  setFrontierAt : n.funcs[setFrontierIdx]? = some setFrontierFn

theorem powCoreInstalled_of_mem {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (frontier : Linker.HeapStart art.linked g)
    (hVN : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateNaturalName)
    (hNC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalCountName)
    (hMN : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.makeNaturalName)
    (hBA : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.allocateName) :
    Nonempty (PowCoreInstalled art.linked (translated art.linked rows) g) := by
  have hKeptNum := compiled_numericCore_ships compiled
  have hKeptBig := compiled_bigCore_ships compiled
  obtain ⟨allocIdx, allocFn, hAllocCall, _, hAllocAdapt, hAllocAt⟩ :=
    decoded_func_of_mem d frontier.allocator
  obtain ⟨mnIdx, mnAct, mnFn, hMnMem, hMnSame, hMnCall, hMnAdapt, hMnAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.makeNaturalFunction) (by simp [numericCoreHelpers]) hMN
  have hOneThere : ∃ h ∈ art.linked.functions, h.name = ResidentNumeric.allocateOneLimbName :=
    callee_mem_of_valid d.valid d.closed hMnMem (hMnSame.body ▸ (by decide +kernel))
  obtain ⟨oneIdx, oneAct, oneFn, _, hOneSame, hOneCall, hOneAdapt, hOneAt⟩ :=
    kept_decode_same d hKeptNum (u := ResidentNumeric.allocateOneLimbFunction) (by simp [numericCoreHelpers]) hOneThere
  obtain ⟨vnIdx, vnAct, vnFn, hVnMem, hVnSame, hVnCall, hVnAdapt, hVnAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateNaturalFunction) (by simp [bigCoreHelpers]) hVN
  have hVC : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.validateCommonName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  have hNL : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalLowName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  have hNH : ∃ h ∈ art.linked.functions, h.name = ResidentBigNumeric.naturalHighName :=
    callee_mem_of_valid d.valid d.closed hVnMem (hVnSame.body ▸ (by decide +kernel))
  obtain ⟨vcIdx, vcAct, vcFn, _, hVcSame, hVcCall, hVcAdapt, hVcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.validateCommonFunction) (by simp [bigCoreHelpers]) hVC
  obtain ⟨ncIdx, ncAct, ncFn, _, hNcSame, hNcCall, hNcAdapt, hNcAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalCountFunction) (by simp [bigCoreHelpers]) hNC
  obtain ⟨nlIdx, nlAct, nlFn, _, hNlSame, hNlCall, hNlAdapt, hNlAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalLowFunction) (by simp [bigCoreHelpers]) hNL
  obtain ⟨nhIdx, nhAct, nhFn, _, hNhSame, hNhCall, hNhAdapt, hNhAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.naturalHighFunction) (by simp [bigCoreHelpers]) hNH
  obtain ⟨baIdx, baAct, baFn, hBaMem, hBaSame, hBaCall, hBaAdapt, hBaAt⟩ :=
    kept_decode_same d hKeptBig (u := ResidentBigNumeric.allocateFunction) (by simp [bigCoreHelpers]) hBA
  have hOomThere : ∃ h ∈ art.linked.functions, h.name = ResidentAllocator.oomTrapName :=
    callee_mem_of_valid d.valid d.closed hBaMem (hBaSame.body ▸ (by decide +kernel))
  have hOomMem : ResidentAllocator.oomTrapFunction g ∈ art.linked.functions :=
    oomTrap_in_linked compiled d.valid frontier hOomThere
  obtain ⟨oomIdx, oomFn, hOomCall, _, hOomAdapt, hOomAt⟩ :=
    decoded_func_of_mem d hOomMem
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  have hMem32 : (translated art.linked rows).memIs64 = false := by
    unfold Wasm.Module.memIs64 translated
    cases art.linked.memory <;> rfl
  let hCore : NatCoreInstalled art.linked (translated art.linked rows) := {
    validateCommonIdx := vcIdx, validateNaturalIdx := vnIdx,
    naturalCountIdx := ncIdx, naturalLowIdx := nlIdx, naturalHighIdx := nhIdx,
    makeNaturalIdx := mnIdx,
    validateCommonActual := vcAct, validateNaturalActual := vnAct,
    naturalLowActual := nlAct, naturalHighActual := nhAct,
    validateCommonFn := vcFn, validateNaturalFn := vnFn,
    naturalCountFn := ncFn, naturalLowFn := nlFn, naturalHighFn := nhFn,
    makeNaturalFn := mnFn,
    validateCommonSame := hVcSame, validateNaturalSame := hVnSame,
    naturalLowSame := hNlSame, naturalHighSame := hNhSame,
    validateCommonFound := hVcCall, validateNaturalFound := hVnCall,
    naturalCountFound := hNcCall, naturalLowFound := hNlCall, naturalHighFound := hNhCall,
    makeNaturalFound := hMnCall,
    validateCommonAdapted := hVcAdapt, validateNaturalAdapted := hVnAdapt,
    naturalCountAdapted := naturalCount_adapt_of_same hNcSame hNcAdapt,
    naturalLowAdapted := hNlAdapt, naturalHighAdapted := hNhAdapt,
    makeNaturalAdapted := makeNatural_adapt_of_same hMnSame hMnAdapt,
    validateCommonNotImp := by simp [hClosed], validateNaturalNotImp := by simp [hClosed],
    naturalCountNotImp := by simp [hClosed], naturalLowNotImp := by simp [hClosed],
    naturalHighNotImp := by simp [hClosed], makeNaturalNotImp := by simp [hClosed],
    validateCommonAt := by simpa [hClosed] using hVcAt,
    validateNaturalAt := by simpa [hClosed] using hVnAt,
    naturalCountAt := by simpa [hClosed] using hNcAt,
    naturalLowAt := by simpa [hClosed] using hNlAt,
    naturalHighAt := by simpa [hClosed] using hNhAt,
    makeNaturalAt := by simpa [hClosed] using hMnAt }
  let base : NatShiftLeft.ShiftLeftCoreInstalled art.linked (translated art.linked rows) g := {
    closed := hClosed, memory32 := hMem32, core := hCore,
    oneLimbIdx := oneIdx, allocIdx := allocIdx, bigAllocIdx := baIdx, oomIdx := oomIdx,
    oneLimbFn := oneFn, allocFn := allocFn, bigAllocFn := baFn, oomFn := oomFn,
    oneLimbFound := hOneCall, allocFound := hAllocCall, bigAllocFound := hBaCall, oomFound := hOomCall,
    oneLimbAdapted := allocateOneLimb_adapt_of_same hOneSame hOneAdapt,
    allocAdapted := hAllocAdapt,
    bigAllocAdapted := bigAllocate_adapt_of_same hBaSame hBaAdapt,
    oomAdapted := hOomAdapt,
    oneLimbAt := by simpa [hClosed] using hOneAt,
    allocAt := by simpa [hClosed] using hAllocAt,
    bigAllocAt := by simpa [hClosed] using hBaAt,
    oomAt := by simpa [hClosed] using hOomAt }
  have hFrontMem : frontierFunction g ∈ art.linked.functions :=
    FirTalos.Linking.frontier_ships compiled frontier
  have hSetMem : setFrontierFunction g ∈ art.linked.functions := by
    refine frontier.setFrontier ?_
    rw [(FirTalos.Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled).2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  obtain ⟨frontIdx, frontFn, hFrontCall, _, hFrontAdapt, hFrontAt⟩ :=
    decoded_func_of_mem d hFrontMem
  obtain ⟨setIdx, setFn, hSetCall, _, hSetAdapt, hSetAt⟩ :=
    decoded_func_of_mem d hSetMem
  exact ⟨{
    toShiftLeftCoreInstalled := base
    frontierIdx := frontIdx, setFrontierIdx := setIdx
    frontierFn := frontFn, setFrontierFn := setFn
    frontierFound := hFrontCall, setFrontierFound := hSetCall
    frontierAdapted := hFrontAdapt, setFrontierAdapted := hSetAdapt
    frontierAt := by simpa [hClosed] using hFrontAt,
    setFrontierAt := by simpa [hClosed] using hSetAt }⟩

end CoreBundle

/-! ## Section 2: Adapted Wasm Programs & `powFunction_body_adapted` -/

section AdaptedBody

def powTryWordProg (makeIdx : Nat) : Wasm.Program := [
  .localGet pRight, .const 1, .shrU, .localSet pWord,
  .constI64 0xffffffffffffffff, .localGet pBase64, .divUI64, .localSet pLimit64,
  .constI64 1, .localSet pValue64,
  .loop 0 0 [
    .localGet pLimit64, .localGet pValue64, .ltUI64,
    .iff 0 0 [] [
      .localGet pValue64, .localGet pBase64, .mulI64, .localSet pValue64,
      .localGet pWord, .const 1, .sub, .localSet pWord,
      .localGet pWord,
      .iff 0 0 [.br 2] [
        .localGet pValue64, .wrapI64,
        .localGet pValue64, .constI64 32, .shrUI64, .wrapI64,
        .call makeIdx, .extendUI32, .wrapI64, .ret]]]]

def powDispatchProg (valIdx cntIdx makeIdx : Nat) : Wasm.Program := [
  .localGet pLeft, .call valIdx,
  .localGet pRight, .call valIdx,
  .localGet pRight, .const 1, .eq, .iff 0 0 [.const 3, .ret] [],
  .localGet pLeft, .const 5, .ltU, .iff 0 0 [.localGet pLeft, .ret] [],
  .localGet pLeft, .call cntIdx, .localSet pLeftCnt,
  .localGet pLeftCnt, .const 1, .sub, .localSet pIndex,
  .localGet pLeft, .const 1, .and,
  .iff 0 0
    [.localGet pLeft, .const 1, .shrU, .extendUI32, .localSet pBase64]
    (powLimbAddrProg pLeft pIndex ++ [.load64 0, .localSet pBase64]),
  .localGet pLeftCnt, .const 1, .eq, .localGet pRight, .and,
  .iff 0 0 (powTryWordProg makeIdx) []]

def powSingleBitProg (bigAllocIdx : Nat) : Wasm.Program := [
  .block 0 0 ([
    .localGet pRight, .const 1, .and, .eqz, .iff 0 0 [.br 1] [],
    .localGet pBase64, .localGet pBase64, .constI64 1, .subI64, .andI64, .eqzI64,
    .iff 0 0 [] [.br 1],
    .const 0, .localSet pPartIdx,
    .block 0 0 [
      .loop 0 0 ([
        .localGet pPartIdx, .localGet pIndex, .eq, .iff 0 0 [.br 2] []] ++
        powLimbAddrProg pLeft pPartIdx ++ [
        .load64 0, .eqzI64, .iff 0 0 [] [.br 3],
        .localGet pPartIdx, .const 1, .add, .localSet pPartIdx,
        .br 0])],
    .localGet pRight, .const 1, .shrU, .extendUI32, .localSet pLimit64,
    .constI64 63, .localGet pBase64, .clzI64, .subI64, .localGet pLimit64, .mulI64, .localSet pValue64,
    .localGet pIndex, .extendUI32, .localGet pLimit64, .mulI64,
    .localGet pValue64, .constI64 6, .shrUI64, .addI64, .constI64 1, .addI64, .localSet pLimit64,
    .localGet pLimit64, .constI64 0xffffffff, .gtUI64,
    .iff 0 0 [.const 0xffffffff, .localSet pPartCnt] [.localGet pLimit64, .wrapI64, .localSet pPartCnt],
    .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
    .localGet pPartCnt, .call bigAllocIdx, .localSet pRaw,
    .localGet pPartCnt, .const 1, .sub, .localSet pIndex,
    .const 0, .localSet pPartIdx,
    .loop 0 0 [
      .localGet pPartIdx, .localGet pIndex, .ltU,
      .iff 0 0 (powLimbAddrProg pRaw pPartIdx ++ [
        .constI64 0, .store64 0,
        .localGet pPartIdx, .const 1, .add, .localSet pPartIdx,
        .br 1]) []]] ++
    powLimbAddrProg pRaw pIndex ++ [
    .constI64 1, .localGet pValue64, .shlI64, .store64 0,
    .localGet pRaw, .extendUI32, .wrapI64, .ret])]

def powSelectBufferProg (bigAllocIdx : Nat) : Wasm.Program := [
  .localGet pLoLimbs, .localGet pHiLimbs, .eq,
  .iff 0 0
    [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
     .localGet pLoLimbs, .call bigAllocIdx, .localSet pBuf,
     .localGet pLoLimbs, .localSet pCapLimbs,
     .const 0, .localSet pMode]
    ([.const (UInt32.ofNat headerBytes), .localGet pHiLimbs, .const 3, .shl, .add, .localSet pAux2] ++
      powPeekFreeListProg pAux2 pBuf ++ [
      .localGet pBuf,
      .iff 0 0
        [.localGet pHiLimbs, .localSet pCapLimbs, .const 1, .localSet pMode]
        ([.const (UInt32.ofNat headerBytes), .localGet pLoLimbs, .const 3, .shl, .add, .localSet pAux2] ++
          powPeekFreeListProg pAux2 pBuf ++ [
          .localGet pBuf,
          .iff 0 0
            [.localGet pLoLimbs, .localSet pCapLimbs, .const 2, .localSet pMode]
            [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
             .localGet pLoLimbs, .call bigAllocIdx, .localSet pBuf,
             .localGet pLoLimbs, .localSet pCapLimbs,
             .const 3, .localSet pMode]])]),
  .localGet pCapLimbs, .const 1, .shl, .localSet pCapWords]

def powPromoteProg (bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) : Wasm.Program := [
  .localGet pMode, .const 2, .eq,
  .iff 0 0
    [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
     .localGet pHiLimbs, .call bigAllocIdx, .localSet pAux2,
     .const 0, .localSet pAux,
     .loop 0 0 [
       .localGet pAux, .localGet pCurWords, .ltU,
       .iff 0 0 (powWordAddrProg pAux2 pAux ++ powWordAddrProg pBuf pAux ++ [
         .load32 0, .store32 0,
         .localGet pAux, .const 1, .add, .localSet pAux,
         .br 1]) []],
     .localGet pAux2, .localSet pBuf]
    [.call frontIdx, .localSet pAux,
     .localGet pAux, .const 8, .add, .localSet pAux2,
     .localGet pAux2, .localGet pAux, .ltU, .iff 0 0 [.call oomIdx] [],
     .localGet pAux2, .const 1, .sub, .const 16, .shrU, .const 1, .add, .localSet pAux,
     .memorySize, .localGet pAux, .ltU,
     .iff 0 0 [.localGet pAux, .memorySize, .sub, .memoryGrow, .const 4294967295, .eq,
       .iff 0 0 [.call oomIdx] []] [],
     .localGet pAux2, .call setFrontIdx,
     .localGet pBuf, .const (UInt32.ofNat headerBytes), .localGet pHiLimbs, .const 3, .shl, .add,
     .store32 (UInt32.ofNat headerAllocationBytesOffset),
     .localGet pBuf, .localGet pHiLimbs, .store32 (UInt32.ofNat headerAux1Offset)],
  .localGet pHiLimbs, .localSet pCapLimbs,
  .localGet pHiLimbs, .const 1, .shl, .localSet pCapWords,
  .const 0, .localSet pMode]

def powCombaRunProg (lowIdx highIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) : Wasm.Program :=
  powComputePartCountProg highIdx ++ [
    .localGet pPartCnt, .localSet pBaseWords,
    .const 0, .localSet pAux,
    .loop 0 0 [
      .localGet pAux, .localGet pBaseWords, .ltU,
      .iff 0 0 (powNaturalPartProg lowIdx highIdx pLeft pAux pWord ++
        powWordAddrProg pBuf pAux ++ [
        .localGet pWord, .store32 0,
        .localGet pAux, .const 1, .add, .localSet pAux,
        .br 1]) []],
    .localGet pBaseWords, .localSet pCurWords,
    .const 63, .localGet pExp64, .clzI64, .wrapI64, .sub, .localSet pBitIdx,
    .loop 0 0 [
      .localGet pBitIdx,
      .iff 0 0 ([
        .localGet pBitIdx, .const 1, .sub, .localSet pBitIdx,
        .localGet pCurWords, .localGet pCapLimbs, .gtU,
        .iff 0 0 (powPromoteProg bigAllocIdx frontIdx setFrontIdx oomIdx) [],
        .localGet pCapWords, .localGet pCurWords, .sub, .localSet pShift,
        .localGet pCurWords, .localSet pInner] ++
        powShiftLoopProg ++ powCombaSqProg ++ [
        .localGet pExp64, .localGet pBitIdx, .extendUI32, .shrUI64,
        .constI64 1, .andI64, .wrapI64,
        .iff 0 0 ([
          .localGet pCurWords, .localGet pBaseWords, .add, .const 1, .sub, .localSet pColLimit,
          .localGet pColLimit, .localGet pCapWords, .gtU,
          .iff 0 0 (powPromoteProg bigAllocIdx frontIdx setFrontIdx oomIdx) [],
          .localGet pCapWords, .localGet pCurWords, .sub, .localSet pShift,
          .localGet pCurWords, .localSet pInner] ++
          powShiftLoopProg ++ powCombaMulProg lowIdx highIdx ++ [
          .localGet pAccLoM, .wrapI64, .localSet pAux,
          .localGet pAux,
          .iff 0 0 ([
            .localGet pColLimit, .localGet pCapWords, .eq,
            .iff 0 0 ([.localGet pCapWords, .localSet pCurWords] ++
              powPromoteProg bigAllocIdx frontIdx setFrontIdx oomIdx ++ [
              .localGet pAccLoM, .wrapI64, .localSet pAux]) []] ++
            powWordAddrProg pBuf pColLimit ++ [
            .localGet pAux, .store32 0,
            .localGet pColLimit, .const 1, .add, .localSet pCurWords])
            [.localGet pColLimit, .localSet pCurWords]]) [],
        .br 1]) []]]

def powFinalizeProg (bigAllocIdx : Nat) : Wasm.Program := [
  .localGet pCurWords, .const 1, .and,
  .iff 0 0 (powWordAddrProg pBuf pCurWords ++ [.const 0, .store32 0]) [],
  .localGet pMode, .const 1, .eq,
  .iff 0 0 [
    .localGet pCurWords, .const 1, .add, .const 1, .shrU, .localSet pAux,
    .localGet pAux, .localGet pHiLimbs, .eq,
    .iff 0 0
      [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
       .localGet pHiLimbs, .call bigAllocIdx, .localSet pRaw]
      [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
       .localGet pLoLimbs, .call bigAllocIdx, .localSet pRaw,
       .const 0, .localSet pAux,
       .loop 0 0 [
         .localGet pAux, .localGet pLoLimbs, .ltU,
         .iff 0 0 (powLimbAddrProg pRaw pAux ++ powLimbAddrProg pBuf pAux ++ [
           .load64 0, .store64 0,
           .localGet pAux, .const 1, .add, .localSet pAux,
           .br 1]) []]]]
    [.localGet pMode, .const 2, .eq,
     .iff 0 0
       [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
        .localGet pLoLimbs, .call bigAllocIdx, .localSet pRaw]
       [.localGet pBuf, .localSet pRaw]],
  .localGet pRaw, .extendUI32, .wrapI64, .ret]

def powGenericProg (cntIdx lowIdx highIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) : Wasm.Program := [
  .localGet pRight, .call cntIdx, .localSet pRightCnt,
  .localGet pRightCnt, .const 1, .gtU, .iff 0 0 [.call oomIdx] [],
  .const 0, .localSet pAux,
  .localGet pRight, .const 1, .and,
  .iff 0 0
    [.localGet pRight, .const 1, .shrU, .extendUI32, .localSet pExp64]
    (powLimbAddrProg pRight pAux ++ [.load64 0, .localSet pExp64]),
  .localGet pExp64, .constI64 34359738368, .geUI64, .iff 0 0 [.call oomIdx] [],
  .localGet pExp64, .constI64 1, .eqI64,
  .iff 0 0 [
    .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
    .localGet pLeftCnt, .call bigAllocIdx, .localSet pRaw,
    .const 0, .localSet pAux,
    .loop 0 0 [
      .localGet pAux, .localGet pLeftCnt, .ltU,
      .iff 0 0 (powLimbAddrProg pRaw pAux ++ powLimbAddrProg pLeft pAux ++ [
        .load64 0, .store64 0,
        .localGet pAux, .const 1, .add, .localSet pAux,
        .br 1]) []],
    .localGet pRaw, .extendUI32, .wrapI64, .ret] []] ++
  powComputeLimbBoundsProg oomIdx ++
  powSelectBufferProg bigAllocIdx ++
  powCombaRunProg lowIdx highIdx bigAllocIdx frontIdx setFrontIdx oomIdx ++
  powFinalizeProg bigAllocIdx

private def powAdaptList (f : Fir.Wasm.Instruction → Option Wasm.Instruction) :
    List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match f i, powAdaptList f is with
      | some w, some ws => some (w :: ws)
      | _, _ => none

private def powAdaptInstrsFuel (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat)) :
    Nat → LabelContext → List Fir.Wasm.Instruction → Option Wasm.Program
  | 0, _, _ => none
  | fuel + 1, labels, is =>
      powAdaptList (fun i =>
        match i with
        | .i32Const _ v => some (.const v)
        | .i64Const _ v => some (.constI64 v)
        | .localGet fv | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
        | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
        | .globalGet idx _ => some (.globalGet idx)
        | .globalSet idx _ => some (.globalSet idx)
        | .call (.declaration nm) => (calls.lookup nm).map .call
        | .i32Eqz => some .eqz
        | .i32Eq => some .eq
        | .i32Ne => some .ne
        | .i32LtU => some .ltU
        | .i32GtU => some .gtU
        | .i32LeU => some .leU
        | .i32GeU => some .geU
        | .i32Add => some .add
        | .i32Sub => some .sub
        | .i32Mul => some .mul
        | .i32And => some .and
        | .i32Or => some .or
        | .i32Xor => some .xor
        | .i32Shl => some .shl
        | .i32ShrU => some .shrU
        | .i64Eqz => some .eqzI64
        | .i64Eq => some .eqI64
        | .i64Ne => some .neI64
        | .i64LtU => some .ltUI64
        | .i64GtU => some .gtUI64
        | .i64LeU => some .leUI64
        | .i64GeU => some .geUI64
        | .i64Clz => some .clzI64
        | .i64Add => some .addI64
        | .i64Sub => some .subI64
        | .i64Mul => some .mulI64
        | .i64DivU => some .divUI64
        | .i64And => some .andI64
        | .i64Or => some .orI64
        | .i64Shl => some .shlI64
        | .i64ShrU => some .shrUI64
        | .i64ExtendI32U _ => some .extendUI32
        | .i32WrapI64 _ => some .wrapI64
        | .i32Load _ off => some (.load32 off)
        | .i64Load _ off => some (.load64 off)
        | .i32Store _ off => some (.store32 off)
        | .i64Store _ off => some (.store64 off)
        | .memorySize => some .memorySize
        | .memoryGrow => some .memoryGrow
        | .block l body => (powAdaptInstrsFuel locals calls fuel (some l :: labels) body).map (.block 0 0)
        | .loop l body => (powAdaptInstrsFuel locals calls fuel (some l :: labels) body).map (.loop 0 0)
        | .ifElse t e =>
            match powAdaptInstrsFuel locals calls fuel (none :: labels) t,
                  powAdaptInstrsFuel locals calls fuel (none :: labels) e with
            | some a, some b => some (.iff 0 0 a b)
            | _, _ => none
        | .br l => (FirTalos.findLabel? labels l).map .br
        | .ret => some .ret
        | .unreachable => some .unreachable
        | _ => none) is

private theorem powAdaptList_append {f : Fir.Wasm.Instruction → Option Wasm.Instruction}
    {xs ys : List Fir.Wasm.Instruction} {px py : Wasm.Program}
    (hx : powAdaptList f xs = some px) (hy : powAdaptList f ys = some py) :
    powAdaptList f (xs ++ ys) = some (px ++ py) := by
  induction xs generalizing px with
  | nil => cases hx; simpa using hy
  | cons i rest ih =>
    simp only [powAdaptList] at hx ⊢
    cases hi : f i with
    | none => rw [hi] at hx; cases hx
    | some w =>
      rw [hi] at hx
      cases hr : powAdaptList f rest with
      | none => rw [hr] at hx; cases hx
      | some ws =>
        rw [hr] at hx; cases Option.some.inj hx
        simp only [List.cons_append, powAdaptList, hi, ih hr]

private theorem powAdaptInstrsFuel_append {locals : List (FVarId × AbiKind)}
    {calls : List (Name × Nat)} {labels : LabelContext} {fuel : Nat}
    {xs ys : List Fir.Wasm.Instruction} {px py : Wasm.Program}
    (hx : powAdaptInstrsFuel locals calls fuel labels xs = some px)
    (hy : powAdaptInstrsFuel locals calls fuel labels ys = some py) :
    powAdaptInstrsFuel locals calls fuel labels (xs ++ ys) = some (px ++ py) := by
  cases fuel with
  | zero => simp [powAdaptInstrsFuel] at hx
  | succ fuel => exact powAdaptList_append hx hy

private theorem powAdaptInstrsFuel_to_powAdaptInstrs {locals : List (FVarId × AbiKind)}
    {calls : List (Name × Nat)} :
    ∀ fuel labels is ws,
      powAdaptInstrsFuel locals calls fuel labels is = some ws →
      powAdaptInstrs locals calls labels is = some ws := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [powAdaptInstrsFuel] at h
  | succ fuel ih =>
    intro labels is
    induction is with
    | nil =>
      intro ws h
      simp only [powAdaptInstrsFuel, powAdaptList, Option.some.injEq] at h
      subst h; rfl
    | cons i rest ihL =>
      intro ws h
      simp only [powAdaptInstrsFuel, powAdaptList] at h
      split at h
      · next w ws' hw hrest =>
        cases Option.some.inj h
        have hR := ihL ws' hrest
        have hW : powAdaptInstr locals calls labels i = some w := by
          cases i with
          | block body =>
            simp only [powAdaptInstr, Option.map_eq_some_iff] at hw ⊢
            obtain ⟨b, hb, rfl⟩ := hw; exact ⟨b, ih _ _ _ hb, rfl⟩
          | loop body =>
            simp only [powAdaptInstr, Option.map_eq_some_iff] at hw ⊢
            obtain ⟨b, hb, rfl⟩ := hw; exact ⟨b, ih _ _ _ hb, rfl⟩
          | ifElse tb eb =>
            dsimp only [powAdaptInstr] at hw ⊢
            cases ha : powAdaptInstrsFuel locals calls fuel (none :: labels) tb with
            | none => rw [ha] at hw; cases hw
            | some a =>
              cases hb : powAdaptInstrsFuel locals calls fuel (none :: labels) eb with
              | none => rw [ha, hb] at hw; cases hw
              | some b =>
                rw [ha, hb] at hw; cases Option.some.inj hw
                rw [ih _ _ _ ha, ih _ _ _ hb]
          | call target =>
            cases target <;> exact hw
          | _ => exact hw
        rw [powAdaptInstrs, hW, hR]
      · cases h

private abbrev powLocalsList : List (FVarId × AbiKind) :=
  ResidentNatArithmetic.powFunction.params.toList ++ ResidentNatArithmetic.powFunction.locals.toList

private def powCallsList (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    List (Name × Nat) := [
  (ResidentBigNumeric.validateNaturalName, valIdx),
  (ResidentBigNumeric.naturalCountName, cntIdx),
  (ResidentBigNumeric.naturalLowName, lowIdx),
  (ResidentBigNumeric.naturalHighName, highIdx),
  (ResidentNumeric.makeNaturalName, makeIdx),
  (ResidentBigNumeric.allocateName, bigAllocIdx),
  (frontierName, frontIdx),
  (setFrontierName, setFrontIdx),
  (oomTrapName, oomIdx)]

set_option maxRecDepth 4096 in
private theorem powAdapt_dispatch (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powDispatch = some (powDispatchProg valIdx cntIdx makeIdx) := rfl

set_option maxRecDepth 4096 in
private theorem powAdapt_singleBit (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powSingleBit = some (powSingleBitProg bigAllocIdx) := rfl

set_option maxRecDepth 4096 in
private theorem powAdapt_computeLimbBounds (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powComputeLimbBounds = some (powComputeLimbBoundsProg oomIdx) := rfl

set_option maxRecDepth 4096 in
private theorem powAdapt_selectBuffer (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powSelectBuffer = some (powSelectBufferProg bigAllocIdx) := rfl

set_option maxRecDepth 4096 in
private theorem powAdapt_combaRun (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powCombaRun = some (powCombaRunProg lowIdx highIdx bigAllocIdx frontIdx setFrontIdx oomIdx) := rfl

set_option maxRecDepth 4096 in
private theorem powAdapt_finalize (valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx : Nat) :
    powAdaptInstrsFuel powLocalsList (powCallsList valIdx cntIdx lowIdx highIdx makeIdx bigAllocIdx frontIdx setFrontIdx oomIdx)
      12 [] powFinalize = some (powFinalizeProg bigAllocIdx) := rfl

set_option maxRecDepth 4096 in
theorem powFunction_body_adapted {sm : FwModule} {n : Wasm.Module} {g : Nat}
    (inst : PowCoreInstalled sm n g)
    {actual : FwFunction} {fn : Wasm.Function}
    (hSame : Same ResidentNatArithmetic.powFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn) :
    fn.numParams = 2 ∧ fn.results.length = 1 ∧ fn.locals.length = 45 ∧
    fn.body = (powDispatchProg inst.core.validateNaturalIdx inst.core.naturalCountIdx inst.core.makeNaturalIdx ++
      (powSingleBitProg inst.bigAllocIdx ++
        powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
          inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx)) ++
      FirTalos.functionTerminal sm actual := by
  let calls := powCallsList inst.core.validateNaturalIdx inst.core.naturalCountIdx
    inst.core.naturalLowIdx inst.core.naturalHighIdx inst.core.makeNaturalIdx
    inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx
  have hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2 := by
    intro p hp
    simp only [calls, powCallsList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inst.core.validateNaturalFound
    · exact inst.core.naturalCountFound
    · exact inst.core.naturalLowFound
    · exact inst.core.naturalHighFound
    · exact inst.core.makeNaturalFound
    · exact inst.bigAllocFound
    · exact inst.frontierFound
    · exact inst.setFrontierFound
    · exact inst.oomFound
  have hGenPre : powAdaptInstrsFuel powLocalsList calls 12 []
      (naturalCount rightParam rightCountLocal ++ [
        .localGet rightCountLocal, .i32Const .uint32 1, .i32GtU,
        .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
        .i32Const .uint32 0, .localSet powAuxLocal] ++
      loadNaturalLimb rightParam powAuxLocal powExp64Local ++ [
        .localGet powExp64Local, .i64Const .uint64 34359738368, .i64GeU,
        .ifElse [.call (.declaration ResidentAllocator.oomTrapName)] [],
        .localGet powExp64Local, .i64Const .uint64 1, .i64Eq,
        .ifElse
          (allocateNaturalLimbs leftCountLocal rawLocal ++ [
            .i32Const .uint32 0, .localSet powAuxLocal,
            .loop ⟨`natPowExp1Copy⟩ [
              .localGet powAuxLocal, .localGet leftCountLocal, .i32LtU,
              .ifElse
                (powLimbAddr rawLocal powAuxLocal ++ powLimbAddr leftParam powAuxLocal ++ [
                  .i64Load .uint64 0, .i64Store .uint64 0,
                  .localGet powAuxLocal, .i32Const .uint32 1, .i32Add, .localSet powAuxLocal,
                  .br ⟨`natPowExp1Copy⟩]) []],
            .localGet rawLocal] ++ asNaturalObject ++ [.ret]) []]) =
      some [
        .localGet pRight, .call inst.core.naturalCountIdx, .localSet pRightCnt,
        .localGet pRightCnt, .const 1, .gtU, .iff 0 0 [.call inst.oomIdx] [],
        .const 0, .localSet pAux,
        .localGet pRight, .const 1, .and,
        .iff 0 0
          [.localGet pRight, .const 1, .shrU, .extendUI32, .localSet pExp64]
          (powLimbAddrProg pRight pAux ++ [.load64 0, .localSet pExp64]),
        .localGet pExp64, .constI64 34359738368, .geUI64, .iff 0 0 [.call inst.oomIdx] [],
        .localGet pExp64, .constI64 1, .eqI64,
        .iff 0 0 [
          .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
          .localGet pLeftCnt, .call inst.bigAllocIdx, .localSet pRaw,
          .const 0, .localSet pAux,
          .loop 0 0 [
            .localGet pAux, .localGet pLeftCnt, .ltU,
            .iff 0 0 (powLimbAddrProg pRaw pAux ++ powLimbAddrProg pLeft pAux ++ [
              .load64 0, .store64 0,
              .localGet pAux, .const 1, .add, .localSet pAux,
              .br 1]) []],
          .localGet pRaw, .extendUI32, .wrapI64, .ret] []] := rfl
  have hGen : powAdaptInstrsFuel powLocalsList calls 12 [] powGeneric =
      some (powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
        inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx) := by
    unfold powGeneric powGenericProg
    exact powAdaptInstrsFuel_append
      (powAdaptInstrsFuel_append
        (powAdaptInstrsFuel_append
          (powAdaptInstrsFuel_append hGenPre (powAdapt_computeLimbBounds ..))
          (powAdapt_selectBuffer ..))
        (powAdapt_combaRun ..))
      (powAdapt_finalize ..)
  have hBodyFuel : powAdaptInstrsFuel powLocalsList calls 12 [] ResidentNatArithmetic.powFunction.body =
      some (powDispatchProg inst.core.validateNaturalIdx inst.core.naturalCountIdx inst.core.makeNaturalIdx ++
        (powSingleBitProg inst.bigAllocIdx ++
          powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
            inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx)) :=
    powAdaptInstrsFuel_append (powAdapt_dispatch ..) (powAdaptInstrsFuel_append (powAdapt_singleBit ..) hGen)
  have hBody := powAdaptInstrsFuel_to_powAdaptInstrs 12 [] _ _ hBodyFuel
  have hIns := powAdaptInstrs_sound (f := ResidentNatArithmetic.powFunction) hCalls [] _ _ hBody
  obtain ⟨hP, hL, hR, hB⟩ := function_decomp_of_same hSame hAdapt hIns
  exact ⟨by simp [Wasm.Function.numParams, hP, ResidentNatArithmetic.powFunction],
    by simp [hR, ResidentNatArithmetic.powFunction],
    by simp [hL, ResidentNatArithmetic.powFunction], hB⟩

end AdaptedBody

/-! ## Section 3: Unified OOM Cutoff & 3-Arm Outcome (`PowAllocOutcome`) -/

section Outcome

/-- Any limb count `L ≥ 536870907` has `align8 (32 + 8*L) ≥ 2^32 - 8`, which cannot match
any released block (`blk.bytes ≤ cursor - 1024 < 2^32 - 1024`) and overflows `cursor + bytes ≥ 2^32`. -/
theorem oom_cond_of_limbs_ge_cutoff {n : Wasm.Module} {start g L : Nat} {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b) (hBase : heapBase ≤ start)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hL : 536870907 ≤ L) :
    536870908 ≤ L ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
          (align8 (headerBytes + naturalLimbBytes * L)) = none ∧
       (UInt32.size ≤ a.host.runtime.heap.heapCursor +
          align8 (headerBytes + naturalLimbBytes * L) ∨
        (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
           align8 (headerBytes + naturalLimbBytes * L)) ∧
         b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
           align8 (headerBytes + naturalLimbBytes * L))))) := by
  by_cases hBig : 536870908 ≤ L
  · exact .inl hBig
  · right
    have hAlign : align8 (headerBytes + naturalLimbBytes * L) = 32 + 8 * L := by
      unfold align8 headerBytes naturalLimbBytes; omega
    have hNoTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (align8 (headerBytes + naturalLimbBytes * L)) = none := by
      cases hT : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
          (align8 (headerBytes + naturalLimbBytes * L)) with
      | none => rfl
      | some p =>
        rcases p with ⟨blk, rest⟩
        obtain ⟨before, after, hEq, _, _, hSz⟩ := takeExact_split hT
        have hMem : blk ∈ a.host.runtime.heap.released := by simp [hEq]
        have hDead := sv.lists.dead blk hMem
        have hB1 := hDead.base; have hLim := hDead.limit; have hFits := sv.lists.fits
        unfold heapBase at hB1; change _ < 4294967296 at hFits
        rw [hAlign] at hSz; omega
    refine ⟨hNoTake, .inl ?_⟩
    rw [hAlign]; unfold heapBase at hBase; change 4294967296 ≤ _; omega

/-- Unified 3-arm outcome for `ResidentNatArithmetic.powFunction` over `HelperStore`. -/
inductive PowAllocOutcome {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (cut : Store Unit → Prop) (g powIdx : Nat)
    (a : Store Host) (b : Store Unit) (wL wR : Word32) (x y : Nat) (tail : List Wasm.Value) : Prop where
  | immediate (hFits : x ^ y ≤ maxImmediatePayload)
      (hRun : Wasm.TerminatesWith {} n powIdx b
        (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail)
        (fun st vs => st = b ∧ vs = .i32 (UInt32.ofNat (Word32.encodeImmediate (x ^ y) hFits).value) :: tail))
  | allocated (hLarge : maxImmediatePayload < x ^ y)
      (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hAlloc : allocateIn (allocateNatural · (x ^ y))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, addr))
      (hRel : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Wasm.TerminatesWith {} n powIdx b
        (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail)
        (fun st vs => st = b' ∧ vs = .i32 (UInt32.ofNat addr.value) :: tail))
  | oom (hLarge : maxImmediatePayload < x ^ y)
      (hNoRoom : 536870908 ≤ (naturalLimbs (x ^ y)).length ∨
        (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) = none ∧
         (UInt32.size ≤ a.host.runtime.heap.heapCursor +
            align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) ∨
          (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
             align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) ∧
           b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
             align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length))))))
      (bOom : Store Unit)
      (hCut : cut (setFrontierStore b g oomFrontierMark) → cut bOom)
      (hView : view bOom = view b)
      (hTrap : ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n powIdx b (.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail) {} =
          .Trap bOom "unreachable")

/-- Unified `Wasm.Assertion` for all large-result (`maxImmediatePayload < x ^ y`) branches of
`powFunction`: accepts either the exact `allocateIn` return or a justified marked OOM trap! -/
def PowPost {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (cut : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (x y : Nat) : Wasm.Assertion Unit := fun c =>
  match c with
  | .Return b' [.i32 resW] =>
      ∃ s' rest addr,
        allocateIn (allocateNatural · (x ^ y))
          a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, addr) ∧
        R (setHeap (clearFailure a) s' rest) b' ∧
        resW = UInt32.ofNat addr.value
  | .Trap bOom "unreachable" =>
      (536870908 ≤ (naturalLimbs (x ^ y)).length ∨
        (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) = none ∧
         (UInt32.size ≤ a.host.runtime.heap.heapCursor +
            align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) ∨
          (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
             align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) ∧
           b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
             align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)))))) ∧
      (cut (setFrontierStore b g oomFrontierMark) → cut bOom) ∧
      view bOom = view b
  | _ => False

/-- Convert a unified `Wasm.wp` proof for `PowPost` into `PowAllocOutcome` (`.allocated` or `.oom`)
using Talos fuel monotonicity (`Wasm.run_fuel_mono`). -/
theorem powOutcome_of_wp_large {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {cut : Store Unit → Prop} {g powIdx : Nat} {fn : Wasm.Function}
    {a : Store Host} {b : Store Unit} {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hFound : n.funcs[powIdx]? = some fn)
    (hNP : fn.numParams = 2) (hNR : fn.results.length = 1)
    (hLarge : maxImmediatePayload < x ^ y)
    (hWp : Wasm.wp n fn.body (PowPost n R view cut g a b x y) b
      (fn.toLocals ((.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail).take fn.numParams).reverse) {}) :
    PowAllocOutcome n R view cut g powIdx a b wL wR x y tail := by
  unfold Wasm.wp at hWp
  obtain ⟨N, hN⟩ := hWp
  have hAtN := hN N (Nat.le_refl _)
  set args := Wasm.Value.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail
  cases hRes : Wasm.exec N n b (fn.toLocals (args.take fn.numParams).reverse) fn.body {} with
  | Return b' vs =>
    rw [hRes] at hAtN
    cases vs with
    | nil => cases hAtN
    | cons v vs' =>
      cases vs' with
      | cons _ _ => simp [PowPost] at hAtN
      | nil =>
        cases v with
        | i32 resW =>
          obtain ⟨s', rest, addr, hAl, hRel', rfl⟩ := hAtN
          have hRunN : Wasm.run N n powIdx b args {} =
              .Success (.i32 (UInt32.ofNat addr.value) :: tail) b' := by
            simp only [hNP, args, List.take_succ_cons, List.take_zero] at hRes
            rw [Wasm.run_eq (by simp [hClosed])]
            simp only [hClosed, List.length_nil, Nat.sub_zero, hFound, hNP, hNR, args,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              hRes, List.cons_append, List.nil_append]
          refine .allocated hLarge s' rest addr b' hAl hRel' ⟨N, fun fuel hFuel => ?_⟩
          have hMono := Wasm.run_fuel_mono hFuel (by rw [hRunN]; intro h; cases h)
          exact ⟨_, b', hMono.trans hRunN, rfl, rfl⟩
        | _ => simp [PowPost] at hAtN
  | Trap bOom msg =>
    rw [hRes] at hAtN
    by_cases hMsg : msg = "unreachable"
    · subst hMsg
      obtain ⟨hNoRoom, hCut, hView⟩ := hAtN
      have hRunN : Wasm.run N n powIdx b args {} = .Trap bOom "unreachable" := by
        rw [Wasm.run_eq (by simp [hClosed])]
        simp only [hClosed, List.length_nil, Nat.sub_zero, hFound, hRes]
      refine .oom hLarge hNoRoom bOom hCut hView ⟨N, fun fuel hFuel => ?_⟩
      exact (Wasm.run_fuel_mono hFuel (by rw [hRunN]; intro h; cases h)).trans hRunN
    · simp [PowPost, hMsg] at hAtN
  | _ => rw [hRes] at hAtN; simp [PowPost] at hAtN

/-- Lift a single `oomTrapName` call trap into `Wasm.wp` for `PowPost`. -/
theorem wp_powPost_oomCall {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {cut : Store Unit → Prop} {g oomIdx : Nat}
    {a : Store Host} {b st : Store Unit} {loc : Wasm.Locals} {rest : Wasm.Program} {x y : Nat}
    (hTrap : ∃ N, ∀ fuel ≥ N, Wasm.run fuel n oomIdx st [] {} =
      .Trap (setFrontierStore st g oomFrontierMark) "unreachable")
    (hNoRoom : 536870908 ≤ (naturalLimbs (x ^ y)).length ∨
      (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
          (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) = none ∧
       (UInt32.size ≤ a.host.runtime.heap.heapCursor +
          align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) ∨
        (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
           align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) ∧
         b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
           align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length))))))
    (hCut : cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore st g oomFrontierMark))
    (hView : view (setFrontierStore st g oomFrontierMark) = view b) :
    Wasm.wp n (.call oomIdx :: rest) (PowPost n R view cut g a b x y) st { loc with values := [] } {} := by
  refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore st g oomFrontierMark) "unreachable")
    (fun c hc => by subst hc; exact ⟨hNoRoom, hCut, hView⟩)
    (wp_call_trap hTrap rfl)

end Outcome

/-! ## Section 4: Buffer Mode Invariant (`BufInv`) & Modes 0..3 Proofs -/

section BufferModes

/-- Working-buffer invariant across Modes 0..3 of `powGeneric`:
- `mode = 0`: `bufAddr` is already the final exact `L`-limb allocated block (`capLimbs = L`),
  with `b1` from `natural_allocBlock_dispatch`, header `[bufAddr .. bufAddr + 32)` matching
  `writeHeader32 b1.mem bufAddr ... L (32 + 8*L)`, and bytes outside `[bufAddr + 32 .. bufAddr + 32 + 8*L)`
  matching `writeHeader32 b1.mem ...`.
- `mode = 1`: `bufAddr = cand1.address` (`cand1 ∈ s.released` of size `32 + 8*Lhi`),
  `capLimbs = Lhi`, `curSt` only changed inside `[cand1 + 32 .. cand1 + 32 + 8*Lhi)`.
- `mode = 2`: `bufAddr = cand0.address` (`cand0 ∈ s.released` of size `32 + 8*Llo`),
  `capLimbs = Llo`, `FL[32 + 8*Lhi] = none`, `curSt` only changed inside `[cand0 + 32 .. cand0 + 32 + 8*Llo)`.
- `mode = 3`: `bufAddr = F₀ = s.heapCursor`, `capLimbs = Llo`, `FL[32 + 8*Llo] = FL[32 + 8*Lhi] = none`,
  `curSt` bumped to `F₀ + 32 + 8*Llo` with canonical `Llo`-limb header at `F₀` and bytes outside
  `[F₀ + 32 .. F₀ + 32 + 8*Llo)` matching `writeHeader32 bBump.mem F₀ ... Llo`. -/
inductive BufInv {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (start g : Nat) (a : Store Host) (b : Store Unit)
    (wL : Word32) (x y Llo Lhi : Nat) :
    Nat → Nat → Nat → Store Unit → Prop where
  | mode0 (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit)
      (hL : (naturalLimbs (x ^ y)).length = Lhi ∨ (naturalLimbs (x ^ y)).length = Llo)
      (capLimbs : Nat) (hCapEq : capLimbs = (naturalLimbs (x ^ y)).length)
      (hAlloc : allocateIn (allocateNatural · (x ^ y))
        a.host.runtime.heap.released a.host.runtime.heap = .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ^ y) })
      (hFit : addr.value + headerBytes + naturalLimbBytes * capLimbs < UInt32.size)
      (hIn : addr.value + headerBytes + naturalLimbBytes * capLimbs ≤ b1.mem.pages * wasmPageBytes)
      (hPagesLe : b.mem.pages ≤ b1.mem.pages)
      (hPagesCap : b1.mem.pages * wasmPageBytes ≤ UInt32.size)
      (hDisjL : maxImmediatePayload < x →
        addr.value + headerBytes + naturalLimbBytes * capLimbs ≤ wL.value ∨
        wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ addr.value)
      (hLeftFrame : maxImmediatePayload < x →
        ∀ p, wL.value ≤ p → p < wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) →
          b1.mem.bytes p = b.mem.bytes p)
      (mem : Wasm.Mem) (hMemPages : mem.pages = b1.mem.pages)
      (hHdr : ∀ p, addr.value ≤ p → p < addr.value + headerBytes →
        mem.bytes p = (writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat capLimbs) (UInt32.ofNat (headerBytes + naturalLimbBytes * capLimbs))).bytes p)
      (hOut : ∀ p, p < addr.value ∨ addr.value + headerBytes + naturalLimbBytes * capLimbs ≤ p →
        mem.bytes p = b1.mem.bytes p) :
      BufInv n R view start g a b wL x y Llo Lhi 0 addr.value capLimbs { b1 with mem := mem }
  | mode1 (cand1 : ReleasedBlock) (rest1 : ReleasedBlockIndex)
      (hStraddle : Lhi = Llo + 1)
      (hTake1 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * Lhi) = some (cand1, rest1))
      (hCand1Mem : cand1 ∈ a.host.runtime.heap.released)
      (hCand1Sz : cand1.bytes = headerBytes + naturalLimbBytes * Lhi)
      (hFit : cand1.address.value + headerBytes + naturalLimbBytes * Lhi < UInt32.size)
      (hIn : cand1.address.value + headerBytes + naturalLimbBytes * Lhi ≤ b.mem.pages * wasmPageBytes)
      (hDisjL : maxImmediatePayload < x →
        cand1.address.value + headerBytes + naturalLimbBytes * Lhi ≤ wL.value ∨
        wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ cand1.address.value + headerBytes)
      (mem : Wasm.Mem) (hMemPages : mem.pages = b.mem.pages)
      (hOut : ∀ p, p < cand1.address.value + headerBytes ∨
        cand1.address.value + headerBytes + naturalLimbBytes * Lhi ≤ p →
        mem.bytes p = b.mem.bytes p) :
      BufInv n R view start g a b wL x y Llo Lhi 1 cand1.address.value Lhi { b with mem := mem }
  | mode2 (cand0 : ReleasedBlock) (rest0 : ReleasedBlockIndex)
      (hStraddle : Lhi = Llo + 1)
      (hNo1 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * Lhi) = none)
      (hTake0 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * Llo) = some (cand0, rest0))
      (hCand0Mem : cand0 ∈ a.host.runtime.heap.released)
      (hCand0Sz : cand0.bytes = headerBytes + naturalLimbBytes * Llo)
      (hFit : cand0.address.value + headerBytes + naturalLimbBytes * Llo < UInt32.size)
      (hIn : cand0.address.value + headerBytes + naturalLimbBytes * Llo ≤ b.mem.pages * wasmPageBytes)
      (hDisjL : maxImmediatePayload < x →
        cand0.address.value + headerBytes + naturalLimbBytes * Llo ≤ wL.value ∨
        wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ cand0.address.value + headerBytes)
      (mem : Wasm.Mem) (hMemPages : mem.pages = b.mem.pages)
      (hOut : ∀ p, p < cand0.address.value + headerBytes ∨
        cand0.address.value + headerBytes + naturalLimbBytes * Llo ≤ p →
        mem.bytes p = b.mem.bytes p) :
      BufInv n R view start g a b wL x y Llo Lhi 2 cand0.address.value Llo { b with mem := mem }
  | mode3
      (hStraddle : Lhi = Llo + 1)
      (hNo1 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * Lhi) = none)
      (hNo0 : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (headerBytes + naturalLimbBytes * Llo) = none)
      (hFit0 : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo) < UInt32.size)
      (hRoom0 : pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ≤ b.memoryCap n 0)
      (hDisjL : maxImmediatePayload < x →
        wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ a.host.runtime.heap.heapCursor)
      (mem : Wasm.Mem)
      (hMemPages : mem.pages = max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo))))
      (hHdr : ∀ p, a.host.runtime.heap.heapCursor ≤ p → p < a.host.runtime.heap.heapCursor + headerBytes →
        mem.bytes p = (writeHeader32 (bumped b g (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo))).mem
          (UInt32.ofNat a.host.runtime.heap.heapCursor) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat Llo) (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo))).bytes p)
      (hOut : ∀ p, p < a.host.runtime.heap.heapCursor ∨
        a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo) ≤ p →
        mem.bytes p = b.mem.bytes p) :
      BufInv n R view start g a b wL x y Llo Lhi 3 a.host.runtime.heap.heapCursor Llo
        { bumped b g (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo)) with mem := mem }

/-- Any payload-only write inside `[bufAddr + 32 .. bufAddr + 32 + 8 * capLimbs)` preserves `BufInv`! -/
theorem BufInv.write_payload {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit}
    {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs : Nat} {mem' : Wasm.Mem}
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hPages : mem'.pages = curSt.mem.pages)
    (hFrame : ∀ p, p < bufAddr + headerBytes ∨ bufAddr + headerBytes + 4 * (2 * capLimbs) ≤ p →
      mem'.bytes p = curSt.mem.bytes p) :
    BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs { curSt with mem := mem' } := by
  have h8 : 4 * (2 * capLimbs) = naturalLimbBytes * capLimbs := by unfold naturalLimbBytes; omega
  rw [h8] at hFrame
  cases hInv with
  | mode0 s' rest addr b1 hL _ hCapEq hAlloc hRel' hFit hIn hPgLe hPgCap hDisjL hLF mem hMP hHdr hOut =>
    exact .mode0 s' rest addr b1 hL capLimbs hCapEq hAlloc hRel' hFit hIn hPgLe hPgCap hDisjL hLF mem'
      (hPages.trans hMP)
      (fun p h1 h2 => (hFrame p (.inl h2)).trans (hHdr p h1 h2))
      (fun p hp => (hFrame p (hp.imp (by unfold headerBytes; omega) id)).trans (hOut p hp))
  | mode1 cand1 rest1 hStr hT1 hM1 hS1 hFit hIn hDisjL mem hMP hOut =>
    exact .mode1 cand1 rest1 hStr hT1 hM1 hS1 hFit hIn hDisjL mem' (hPages.trans hMP)
      (fun p hp => (hFrame p hp).trans (hOut p hp))
  | mode2 cand0 rest0 hStr hNo1 hT0 hM0 hS0 hFit hIn hDisjL mem hMP hOut =>
    exact .mode2 cand0 rest0 hStr hNo1 hT0 hM0 hS0 hFit hIn hDisjL mem' (hPages.trans hMP)
      (fun p hp => (hFrame p hp).trans (hOut p hp))
  | mode3 hStr hNo1 hNo0 hFit0 hRoom0 hDisjL mem hMP hHdr hOut =>
    exact .mode3 hStr hNo1 hNo0 hFit0 hRoom0 hDisjL mem' (hPages.trans hMP)
      (fun p h1 h2 => (hFrame p (.inl h2)).trans (hHdr p h1 h2))
      (fun p hp => (hFrame p (hp.elim (fun h1 => .inl (by unfold headerBytes; omega)) (fun h2 => .inr (by omega)))).trans (hOut p hp))

/-- Extract bounds and `NaturalRep` for `wL` on `curSt.mem` from `BufInv`. -/
theorem BufInv.facts {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit}
    {t : MemoryState} {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs : Nat}
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hLhiLe : Lhi ≤ 536870907) (hLloLe : Llo ≤ Lhi) :
    bufAddr + headerBytes + 4 * (2 * capLimbs) ≤ UInt32.size ∧
    bufAddr + headerBytes + 4 * (2 * capLimbs) ≤ curSt.mem.pages * wasmPageBytes ∧
    2 * capLimbs ≤ 2 * 536870907 ∧
    (maxImmediatePayload < x →
      bufAddr + headerBytes + 4 * (2 * capLimbs) ≤ wL.value ∨
      wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ bufAddr + headerBytes) ∧
    ∃ t', ResidentMemoryRel t' curSt.mem ∧ NaturalRep t' wL x := by
  have hCapB : b.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [← hMem.size_eq]; exact hMem.size_le
  cases hInv with
  | mode0 s' rest addr b1 hL _ hCapEq hAlloc hRel' hFit hIn hPgLe hPgCap hDisjL hLF mem hMP hHdr hOut =>
    have hCapBnd : capLimbs ≤ 536870907 := by
      rw [hCapEq]; rcases hL with h1 | h2 <;> omega
    have hDisj' : maxImmediatePayload < x →
        addr.value + headerBytes + 4 * (2 * capLimbs) ≤ wL.value ∨
        wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ addr.value + headerBytes := by
      intro hB; have := hDisjL hB; unfold naturalLimbBytes headerBytes at this ⊢; omega
    have hRep' := naturalRep_of_frame hMem hRepL (hMP ▸ hPgLe) (hMP ▸ hPgCap) fun hB p hLo hHi => by
      have hOutP : p < addr.value ∨ addr.value + headerBytes + naturalLimbBytes * capLimbs ≤ p := by
        rcases hDisjL hB with h1 | h2
        · exact .inr (by omega)
        · exact .inl (by omega)
      exact (hOut p hOutP).trans (hLF hB p hLo hHi)
    exact ⟨by unfold naturalLimbBytes at hFit; omega, by rw [hMP]; unfold naturalLimbBytes at hIn; omega,
      by omega, hDisj', hRep'⟩
  | mode1 cand1 rest1 hStr hT1 hM1 hS1 hFit hIn hDisjL mem hMP hOut =>
    have hRep' := naturalRep_of_frame hMem hRepL (Nat.le_of_eq hMP.symm) (hMP ▸ hCapB) fun hB p hLo hHi =>
      hOut p ((hDisjL hB).elim (fun h1 => .inr (by omega)) (fun h2 => .inl (by omega)))
    exact ⟨by unfold naturalLimbBytes at hFit; omega, by rw [hMP]; unfold naturalLimbBytes at hIn; omega,
      by omega, fun hB => by have := hDisjL hB; unfold naturalLimbBytes headerBytes at this ⊢; omega, hRep'⟩
  | mode2 cand0 rest0 hStr hNo1 hT0 hM0 hS0 hFit hIn hDisjL mem hMP hOut =>
    have hRep' := naturalRep_of_frame hMem hRepL (Nat.le_of_eq hMP.symm) (hMP ▸ hCapB) fun hB p hLo hHi =>
      hOut p ((hDisjL hB).elim (fun h1 => .inr (by omega)) (fun h2 => .inl (by omega)))
    exact ⟨by unfold naturalLimbBytes at hFit; omega, by rw [hMP]; unfold naturalLimbBytes at hIn; omega,
      by omega, fun hB => by have := hDisjL hB; unfold naturalLimbBytes headerBytes at this ⊢; omega, hRep'⟩
  | mode3 hStr hNo1 hNo0 hFit0 hRoom0 hDisjL mem hMP hHdr hOut =>
    have hPgGe : b.mem.pages ≤ mem.pages := by rw [hMP]; exact Nat.le_max_left ..
    have hPgLe64k : mem.pages ≤ 65536 := by
      rw [hMP]; apply Nat.max_le.mpr
      refine ⟨by unfold wasmPageBytes at hCapB; change _ ≤ 4294967296 at hCapB; omega, ?_⟩
      unfold pagesFor wasmPageBytes; change _ < 4294967296 at hFit0; omega
    have hPgCap : mem.pages * wasmPageBytes ≤ UInt32.size := by
      unfold wasmPageBytes; change _ ≤ 4294967296; omega
    have hIn0 : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo) ≤ mem.pages * wasmPageBytes := by
      rw [hMP]
      have h1 : pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ≤
          max b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo))) :=
        Nat.le_max_right ..
      have h2 : a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo) ≤
          pagesFor (a.host.runtime.heap.heapCursor + (headerBytes + naturalLimbBytes * Llo)) * wasmPageBytes := by
        unfold pagesFor wasmPageBytes; omega
      exact Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
    have hRep' := naturalRep_of_frame hMem hRepL hPgGe hPgCap fun hB p hLo hHi =>
      hOut p (.inl (by have := hDisjL hB; omega))
    exact ⟨by unfold naturalLimbBytes at hFit0; omega,
      by dsimp only; unfold naturalLimbBytes at hIn0; omega,
      by omega, fun hB => .inr (by have := hDisjL hB; unfold headerBytes at *; omega), hRep'⟩

/-- Determinism of `Wasm.TerminatesWith`: two postconditions on the same call share a witness. -/
theorem terminatesWith_det {host : Type} {env : Wasm.HostEnv host} {n : Wasm.Module}
    {idx : Nat} {b : Store host} {args : List Wasm.Value}
    {P1 P2 : Store host → List Wasm.Value → Prop}
    (h1 : Wasm.TerminatesWith env n idx b args P1)
    (h2 : Wasm.TerminatesWith env n idx b args P2) :
    ∃ st vs, P1 st vs ∧ P2 st vs := by
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  obtain ⟨vs1, st1, hR1, hP1⟩ := hN1 (max N1 N2) (Nat.le_max_left ..)
  obtain ⟨vs2, st2, hR2, hP2⟩ := hN2 (max N1 N2) (Nat.le_max_right ..)
  rw [hR1] at hR2; cases hR2
  exact ⟨st1, vs1, hP1, hP2⟩

/-- A live heap-backed `Natural` block `wL` is completely disjoint from any newly allocated
address `addr` (whether bumped at `≥ s.heapCursor` or reused from `s.released`). -/
theorem live_disj_of_alloc_addr {s : MemoryState} {wL addr : Word32} {x bytes : Nat}
    (hBlk : LiveNaturalBlock s wL x)
    (hBig : maxImmediatePayload < x)
    (hWhere : s.heapCursor ≤ addr.value ∨ ∃ blk ∈ s.released, blk.address = addr ∧ blk.bytes = bytes) :
    addr.value + bytes ≤ wL.value ∨
    wL.value + (headerBytes + naturalLimbBytes * (naturalLimbs x).length) ≤ addr.value := by
  rcases hBlk with ⟨hFits, _⟩ | ⟨_, hLim, hDisj⟩
  · omega
  · rcases hWhere with hBump | ⟨blk, hMem, hAddr, hSz⟩
    · exact .inr (by omega)
    · rcases hDisj blk hMem with h1 | h2
      · exact .inr (by rw [← hAddr]; omega)
      · exact .inl (by rw [← hAddr, ← hSz]; omega)

/-- Any successful `allocateFunction` call preserves ALL dead payload bytes
`[cand.address + 32 .. cand.address + cand.bytes)` of EVERY released block `cand ∈ s.released`
(whether `cand` itself is being reused in-place or another block is reused/bumped!). -/
theorem allocBlock_preserves_dead_payload {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx bytes : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b b1 : Store Unit} {addr : Word32} {cand : ReleasedBlock}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hLeast : headerBytes ≤ bytes) (hAligned : bytes % 8 = 0) (hBytesLt : bytes < UInt32.size)
    (hRuns : Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]))
    (hCand : cand ∈ a.host.runtime.heap.released) :
    ∀ p, cand.address.value + headerBytes ≤ p → p < cand.address.value + cand.bytes →
      b1.mem.bytes p = b.mem.bytes p := by
  set s := a.host.runtime.heap
  have sv := alloc.store rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hCandDead := sv.lists.dead cand hCand
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | none =>
    by_cases hRoom : s.heapCursor + bytes < UInt32.size ∧
        pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0
    · obtain ⟨_, _, _, hBump⟩ := allocBlock_storeView_bump sv hBase (alloc.cap rel)
        allocAdapted allocNotImport allocFound memory32 hTake hLeast hAligned hRoom.1 hRoom.2
      obtain ⟨_, _, ⟨rfl, _⟩, ⟨hB1, _⟩⟩ := terminatesWith_det hRuns hBump
      subst hB1; intro p _ _; rfl
    · have hOomCond : UInt32.size ≤ s.heapCursor + bytes ∨
          (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
           b.memoryCap n 0 < pagesFor (s.heapCursor + bytes)) := by
        by_cases h1 : UInt32.size ≤ s.heapCursor + bytes
        · exact .inl h1
        · right
          have hPg : b.memoryCap n 0 < pagesFor (s.heapCursor + bytes) := by omega
          exact ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hPg, hPg⟩
      obtain ⟨N1, hOom⟩ := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
        memory32 hTake hLeast hAligned hBytesLt hOomCond
      obtain ⟨N2, hOk⟩ := hRuns
      obtain ⟨_, _, hEq, _⟩ := hOk (max N1 N2) (Nat.le_max_right ..)
      rw [hOom (max N1 N2) (Nat.le_max_left ..)] at hEq; cases hEq
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    obtain ⟨place, linkVal, hPlace, _, _, _, _, _, _, hReuse⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
    obtain ⟨_, _, ⟨rfl, _⟩, ⟨hB1, _⟩⟩ := terminatesWith_det hRuns hReuse
    subst hB1
    intro p hLo hHi
    have hRestSub : ∀ y ∈ rest, y ∈ s.released := by
      obtain ⟨before, after, hEq, hRestEq, _, _⟩ := takeExact_split hTake
      intro y hy; rw [hEq]; rw [hRestEq] at hy
      simp only [List.mem_append, List.mem_cons] at hy ⊢; rcases hy with h1 | h2; exact .inl h1; exact .inr (.inr h2)
    have hOutPlace : p < place.toNat ∨ place.toNat + 4 ≤ p := by
      rcases hPlace with rfl | ⟨y, hy, rfl⟩
      · right
        have hSlotLt : slot bytes < 256 := slot_lt bytes
        have hEntNat : (entryAt (slot bytes)).toNat = 4 * slot bytes := entry_toNat hSlotLt
        have hCB := hCandDead.base; unfold heapBase at hCB; unfold headerBytes at hLo; omega
      · have hyMem : y ∈ s.released := hRestSub y hy
        have hyDead := sv.lists.dead y hyMem
        have hYLink : (linkAt y).toNat = y.address.value + headerAux3Offset := by
          unfold linkAt
          have hFits : s.heapCursor < 4294967296 := sv.lists.fits
          have hYL := hyDead.limit
          have hYLeast := (sv.memory.choose_spec.2).least y hyMem
          dsimp only [s] at hFits
          unfold leastReusable headerAux3Offset headerBytes at *
          rw [UInt32.toNat_ofNat_of_lt' (by change _ < 4294967296; omega)]
        rw [hYLink]
        by_cases hEq : y = cand
        · subst hEq; right; unfold headerAux3Offset headerBytes at *; omega
        · have hAp : Apart y cand := by
            have : ∀ ls : List ReleasedBlock, ls.Pairwise Apart → y ∈ ls → cand ∈ ls → y ≠ cand → Apart y cand := by
              intro ls hP; induction hP with
              | nil => intro h; cases h
              | cons hHd _ ih =>
                intro h1 h2 hNe
                rcases List.mem_cons.mp h1 with rfl | h1'
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact absurd rfl hNe
                  · exact hHd cand h2'
                · rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact (hHd y h1').symm
                  · exact ih h1' h2' hNe
            exact this s.released sv.lists.apart hyMem hCand hEq
          unfold Apart at hAp
          rcases hAp with h1 | h2
          · right
            have hYLeast := (sv.memory.choose_spec.2).least y hyMem
            unfold leastReusable headerAux3Offset headerBytes at *; omega
          · left; unfold headerAux3Offset headerBytes at *; omega
    exact mem_write32_byte_outside hOutPlace

/-- When `takeExact s.released bytes = none`, a successful `natural_allocBlock_dispatch`
necessarily returned the exact bump store `bumped b g (s.heapCursor + bytes)` at `s.heapCursor`. -/
theorem allocBlock_bump_unique {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx bytes : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b b1 : Store Unit} {addr : Word32}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released bytes = none)
    (hLeast : headerBytes ≤ bytes) (hAligned : bytes % 8 = 0)
    (hFits : a.host.runtime.heap.heapCursor + bytes < UInt32.size)
    (hRoom : pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0)
    (hRuns : Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)])) :
    b1 = bumped b g (a.host.runtime.heap.heapCursor + bytes) ∧
    addr.value = a.host.runtime.heap.heapCursor := by
  have sv := alloc.store rel
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor := Nat.le_trans alloc.startBase (alloc.startLe rel)
  obtain ⟨_, _, _, hBump⟩ := allocBlock_storeView_bump sv hBase (alloc.cap rel)
    allocAdapted allocNotImport allocFound memory32 hTake hLeast hAligned hFits hRoom
  obtain ⟨_, _, ⟨rfl, hV1⟩, ⟨hB1, hV2⟩⟩ := terminatesWith_det hRuns hBump
  rw [hV1] at hV2
  have hEq32 : UInt32.ofNat addr.value = UInt32.ofNat a.host.runtime.heap.heapCursor := by
    simpa using hV2
  have hCurLt : a.host.runtime.heap.heapCursor < UInt32.size := sv.lists.fits
  have hAddrLt : addr.value < UInt32.size := addr.isLt
  have hEq := congrArg UInt32.toNat hEq32
  rw [UInt32.toNat_ofNat_of_lt' hAddrLt, UInt32.toNat_ofNat_of_lt' hCurLt] at hEq
  exact ⟨hB1, hEq⟩

/-- `wp_powSelectBuffer`: selects Modes 0..3 from `Llo`, `Lhi`, either trapping cleanly into
`PowPost` on OOM or continuing with a valid `BufInv` and `pCapWords = 2 * capLimbs`. -/
theorem wp_powSelectBuffer {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} (alloc : Allocating n R view full ends start g)
    (inst : PowCoreInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {wL : Word32} {x y Llo Lhi : Nat}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLarge : maxImmediatePayload < x ^ y)
    (hLloPos : 1 ≤ Llo)
    (hLoLe : Llo ≤ (naturalLimbs (x ^ y)).length)
    (hHiGe : (naturalLimbs (x ^ y)).length ≤ Lhi)
    (hStraddle : Lhi ≤ Llo + 1)
    (hHiBnd : Lhi ≤ 536870907)
    (hSh : PowShape loc)
    (hLoLoc : loc.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)))
    (hHiLoc : loc.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)))
    (hCont : ∀ (curSt : Store Unit) (loc' : Wasm.Locals) (mode bufAddr capLimbs : Nat),
      PowShape loc' →
      BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt →
      loc'.get pMode = some (.i32 (UInt32.ofNat mode)) →
      loc'.get pBuf = some (.i32 (UInt32.ofNat bufAddr)) →
      loc'.get pCapLimbs = some (.i32 (UInt32.ofNat capLimbs)) →
      loc'.get pCapWords = some (.i32 (UInt32.ofNat (2 * capLimbs))) →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt, pExp64, pLoLimbs, pHiLimbs] →
        loc'.get k = loc.get k) →
      Wasm.wp n rest (PowPost n R view cut g a b x y) curSt { loc' with values := [] } {}) :
    Wasm.wp n (powSelectBufferProg inst.bigAllocIdx ++ rest) (PowPost n R view cut g a b x y)
      b { loc with values := [] } {} := by
  set s := a.host.runtime.heap
  have sv := alloc.store rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hLoLt : Llo < UInt32.size := by omega
  have hHiLt : Lhi < UInt32.size := by omega
  have hBytesOf : ∀ k, k ≤ 536870907 →
      (UInt32.ofNat k <<< (3 % 32)) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * k) := fun k hk => by
    apply UInt32.toNat_inj.mp
    unfold headerBytes naturalLimbBytes
    have hKlt : k < UInt32.size := by omega
    have hShl : (UInt32.ofNat k <<< (3 % 32)).toNat = 8 * k := by
      change (UInt32.ofNat k <<< (3 : UInt32)).toNat = 8 * k
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' hKlt]
      simp [Nat.shiftLeft_eq]; omega
    rw [UInt32.toNat_add, hShl, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hDouble : ∀ k, k ≤ 536870907 →
      UInt32.ofNat k <<< (1 % 32) = UInt32.ofNat (2 * k) := fun k hk => by
    apply UInt32.toNat_inj.mp
    change (UInt32.ofNat k <<< (1 : UInt32)).toNat = (UInt32.ofNat (2 * k)).toNat
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    simp [Nat.shiftLeft_eq]; omega
  unfold powSelectBufferProg
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hLoLoc, hHiLoc,
    Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hEqLH : Llo = Lhi
  · -- Mode 0: `Llo = Lhi = L`
    have hLenEq : (naturalLimbs (x ^ y)).length = Llo := by omega
    have hEqW : UInt32.ofNat Llo = UInt32.ofNat Lhi := by rw [hEqLH]
    rw [ite_eq_left hEqW, ite_eq_left (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, hLoLoc]
    have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
      inst.memory32 hLarge (by omega)
    have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) =
        headerBytes + naturalLimbBytes * Llo := by
      rw [hLenEq]; unfold align8 headerBytes naturalLimbBytes; omega
    rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFit, hIn, hPgLe, hPgCap, hLiveF, _, hWhere, hAllocRuns, hRel'⟩ |
      ⟨hNoTake, hNoFit, hAllocOom, _, hViewOom⟩
    · rw [hAlEq] at hFit hIn hWhere hAllocRuns
      have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
        inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908)
        hAllocRuns (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hIn; unfold headerBytes; omega)
      refine Wasm.wp_call_tw hBigRuns ?_
      rintro st1 _ ⟨rfl, rfl⟩
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1Buf h1O => ?_
      simp only [Wasm.wp_localGet_cons, hGetV, h1O pLoLimbs (by decide), hLoLoc]
      refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Cap h2O => ?_
      simp only [Wasm.wp_const_cons]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Mode h3O => ?_
      rw [Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h3O pCapLimbs (by decide), h2Cap, Wasm.wp_const_cons, Wasm.wp_shl_cons, hDouble Llo (by omega)]
      refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4CW h4O => ?_
      have hInv : BufInv n R view start g a b wL x y Llo Lhi 0 addr.value Llo
          { b1 with mem := (writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
            bigNaturalMarker (UInt32.ofNat Llo) (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo))) } := by
        refine .mode0 s' rest' addr b1 (.inr hLenEq) Llo hLenEq.symm hAllocIn hRel'
          (by omega) (by omega) hPgLe hPgCap
          (fun hBig => (live_disj_of_alloc_addr hBlkL hBig hWhere).elim (fun h => .inl (by omega)) .inr)
          (fun hBig p hLoP hHiP => by
            have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
            rcases hBlkL with ⟨hFitsX, _⟩ | ⟨hBaseL, hLimL, hDisjL⟩
            · omega
            · rcases hLiveF (addr.value + (headerBytes + naturalLimbBytes * Llo)) with hBad | hPres
              · omega
              · exact hPres p (by omega) (by omega) fun r hr => by
                  rcases hDisjL r hr with h1 | h2
                  · exact .inl (by omega)
                  · exact .inr (by omega))
          _ rfl (fun _ _ _ => rfl) (fun p hp => by
            apply writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
            · rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit; unfold headerBytes; omega
            · rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
              rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega))
      exact hCont _ l4 0 addr.value Llo hSh4 hInv
        (by rw [h4O pMode (by decide), h3Mode]; rfl)
        (by rw [h4O pBuf (by decide), h3O pBuf (by decide), h2O pBuf (by decide), h1Buf])
        (by rw [h4O pCapLimbs (by decide), h3O pCapLimbs (by decide), h2Cap])
        h4CW
        (fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [h4O _ (by decide), h3O _ (by decide), h2O _ (by decide), h1O _ (by decide), hGetV])
    · rw [hAlEq] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
        (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
        inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908) hAllocOom
      refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
        (fun c hc => by subst hc; exact ⟨.inr ⟨hNoTake, hNoFit⟩, id, hViewOom⟩)
        (wp_call_trap hBigOom rfl)
  · -- Straddling case: `Lhi = Llo + 1`
    have hStr : Lhi = Llo + 1 := by omega
    have hNeW : ¬ (UInt32.ofNat Llo = UInt32.ofNat Lhi) := by
      intro hE
      have := congrArg UInt32.toNat hE
      rw [UInt32.toNat_ofNat_of_lt' hLoLt, UInt32.toNat_ofNat_of_lt' hHiLt] at this; omega
    rw [ite_eq_right hNeW, ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, hHiLoc, Wasm.wp_shl_cons, Wasm.wp_add_cons,
      hBytesOf Lhi hHiBnd]
    refine wp_set_pow hSh (by decide) fun l1 hSh1 h1A2 h1O => ?_
    have hFrontIn : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hMem.size_eq]; obtain ⟨t', hRel', hMir'⟩ := sv.memory
      have hEqSz : t'.memory.size = t.memory.size := by rw [hRel'.size_eq, ← hMem.size_eq]
      rw [← hEqSz]; exact hMir'.cursor ▸ hMir'.frontier.cursorInBounds
    refine wp_powPeekFreeList (reqIdx := pAux2) (destIdx := pBuf) hSh1 (by decide) (by decide) (by decide) (by decide) h1A2
      sv.lists hFrontIn hBase (by unfold headerBytes naturalLimbBytes; omega)
      (by unfold headerBytes naturalLimbBytes; omega) fun l2 hSh2 h2Buf h2O => ?_
    simp only [Wasm.wp_localGet_cons, hGetV, h2Buf]
    apply Wasm.wp_iff_cons rfl
    cases hTake1 : ReleasedBlockIndex.takeExact s.released (headerBytes + naturalLimbBytes * Lhi) with
    | some pair1 =>
      -- Mode 1: `FL[s_{k+1}] = some (cand1, rest1)`
      obtain ⟨cand1, rest1⟩ := pair1
      obtain ⟨before1, after1, hEq1, _, _, hSz1⟩ := takeExact_split hTake1
      have hCand1Mem : cand1 ∈ s.released := by rw [hEq1]; simp
      have hCand1Dead := sv.lists.dead cand1 hCand1Mem
      have hCand1Ne0 : UInt32.ofNat cand1.address.value ≠ 0 := by
        intro hZ
        have := congrArg UInt32.toNat hZ
        rw [UInt32.toNat_ofNat_of_lt' cand1.address.isLt, UInt32.toNat_zero] at this
        have hB := hCand1Dead.base; unfold heapBase at hB; omega
      dsimp only
      rw [ite_eq_left hCand1Ne0]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h2O pHiLimbs (by decide) (by decide), h1O pHiLimbs (by decide), hHiLoc]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Cap h3O => ?_
      simp only [Wasm.wp_const_cons]
      refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4Mode h4O => ?_
      rw [Wasm.wp_nil]; dsimp only
      rw [Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h4O pCapLimbs (by decide), h3Cap, Wasm.wp_const_cons, Wasm.wp_shl_cons, hDouble Lhi hHiBnd]
      refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5CW h5O => ?_
      have hInv : BufInv n R view start g a b wL x y Llo Lhi 1 cand1.address.value Lhi b :=
        .mode1 cand1 rest1 hStr hTake1 hCand1Mem hSz1
          (by have := hCand1Dead.limit; have := sv.lists.fits; omega)
          (by have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
              have := hCand1Dead.limit; omega)
          (fun hBig => by
            have hD := live_disj_of_alloc_addr hBlkL hBig (.inr ⟨cand1, hCand1Mem, rfl, hSz1⟩)
            rcases hD with h1 | h2; exact .inl (by omega); exact .inr (by unfold headerBytes; omega))
          b.mem rfl (fun _ _ => rfl)
      exact hCont b l5 1 cand1.address.value Lhi hSh5 hInv
        (by rw [h5O pMode (by decide), h4Mode]; rfl)
        (by rw [h5O pBuf (by decide), h4O pBuf (by decide), h3O pBuf (by decide), h2Buf, hTake1])
        (by rw [h5O pCapLimbs (by decide), h4O pCapLimbs (by decide), h3Cap])
        h5CW
        (fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            rw [h5O _ (by decide), h4O _ (by decide), h3O _ (by decide), h2O _ (by decide) (by decide), h1O _ (by decide)])
    | none =>
      -- `FL[s_{k+1}] = none` → peek `FL[s_k]`
      dsimp only
      rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV,
        h2O pLoLimbs (by decide) (by decide), h1O pLoLimbs (by decide), hLoLoc,
        Wasm.wp_shl_cons, Wasm.wp_add_cons, hBytesOf Llo (by omega)]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3A2 h3O => ?_
      refine wp_powPeekFreeList hSh3 (by decide) (by decide) (by decide) (by decide) h3A2
        sv.lists hFrontIn hBase (by unfold headerBytes naturalLimbBytes; omega)
        (by unfold headerBytes naturalLimbBytes; omega) fun l4 hSh4 h4Buf h4O => ?_
      simp only [Wasm.wp_localGet_cons, hGetV, h4Buf]
      apply Wasm.wp_iff_cons rfl
      cases hTake0 : ReleasedBlockIndex.takeExact s.released (headerBytes + naturalLimbBytes * Llo) with
      | some pair0 =>
        -- Mode 2: `FL[s_{k+1}] = none`, `FL[s_k] = some (cand0, rest0)`
        obtain ⟨cand0, rest0⟩ := pair0
        obtain ⟨before0, after0, hEq0, _, _, hSz0⟩ := takeExact_split hTake0
        have hCand0Mem : cand0 ∈ s.released := by rw [hEq0]; simp
        have hCand0Dead := sv.lists.dead cand0 hCand0Mem
        have hCand0Ne0 : UInt32.ofNat cand0.address.value ≠ 0 := by
          intro hZ
          have := congrArg UInt32.toNat hZ
          rw [UInt32.toNat_ofNat_of_lt' cand0.address.isLt, UInt32.toNat_zero] at this
          have hB := hCand0Dead.base; unfold heapBase at hB; omega
        dsimp only
        rw [ite_eq_left hCand0Ne0]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
          h4O pLoLimbs (by decide) (by decide), h3O pLoLimbs (by decide),
          h2O pLoLimbs (by decide) (by decide), h1O pLoLimbs (by decide), hLoLoc]
        refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5Cap h5O => ?_
        simp only [Wasm.wp_const_cons]
        refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6Mode h6O => ?_
        rw [Wasm.wp_nil]; dsimp only
        rw [Wasm.wp_nil]; dsimp only
        rw [Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
          h6O pCapLimbs (by decide), h5Cap, Wasm.wp_const_cons, Wasm.wp_shl_cons, hDouble Llo (by omega)]
        refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7CW h7O => ?_
        have hInv : BufInv n R view start g a b wL x y Llo Lhi 2 cand0.address.value Llo b :=
          .mode2 cand0 rest0 hStr hTake1 hTake0 hCand0Mem hSz0
            (by have := hCand0Dead.limit; have := sv.lists.fits; omega)
            (by have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
                have := hCand0Dead.limit; omega)
            (fun hBig => by
              have hD := live_disj_of_alloc_addr hBlkL hBig (.inr ⟨cand0, hCand0Mem, rfl, hSz0⟩)
              rcases hD with h1 | h2; exact .inl (by omega); exact .inr (by unfold headerBytes; omega))
            b.mem rfl (fun _ _ => rfl)
        exact hCont b l7 2 cand0.address.value Llo hSh7 hInv
          (by rw [h7O pMode (by decide), h6Mode]; rfl)
          (by rw [h7O pBuf (by decide), h6O pBuf (by decide), h5O pBuf (by decide), h4Buf, hTake0])
          (by rw [h7O pCapLimbs (by decide), h6O pCapLimbs (by decide), h5Cap])
          h7CW
          (fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rw [h7O _ (by decide), h6O _ (by decide), h5O _ (by decide), h4O _ (by decide) (by decide),
                h3O _ (by decide), h2O _ (by decide) (by decide), h1O _ (by decide)])
      | none =>
        -- Mode 3: `FL[s_{k+1}] = FL[s_k] = none` → bump-allocate `Llo` limbs at `F₀`
        dsimp only
        rw [ite_eq_right (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV,
          h4O pLoLimbs (by decide) (by decide), h3O pLoLimbs (by decide),
          h2O pLoLimbs (by decide) (by decide), h1O pLoLimbs (by decide), hLoLoc]
        have hSkLeast : headerBytes ≤ headerBytes + naturalLimbBytes * Llo := by omega
        have hSkAlign : (headerBytes + naturalLimbBytes * Llo) % 8 = 0 := by
          unfold headerBytes naturalLimbBytes; omega
        have hSkLt : headerBytes + naturalLimbBytes * Llo < UInt32.size := by
          unfold headerBytes naturalLimbBytes; omega
        by_cases hRoom0 : s.heapCursor + (headerBytes + naturalLimbBytes * Llo) < UInt32.size ∧
            pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ≤ b.memoryCap n 0
        · obtain ⟨_, _, _, hBumpRuns⟩ := allocBlock_storeView_bump sv hBase (alloc.cap rel)
            inst.allocAdapted hAllocNotImp hAllocFound inst.memory32 hTake0 hSkLeast hSkAlign hRoom0.1 hRoom0.2
          have hCurIn : (UInt32.ofNat s.heapCursor).toNat + headerBytes ≤
              (bumped b g (s.heapCursor + (headerBytes + naturalLimbBytes * Llo))).mem.pages * wasmPageBytes := by
            rw [UInt32.toNat_ofNat_of_lt' sv.lists.fits]
            have h1 : pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ≤
                max b.mem.pages (pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo))) :=
              Nat.le_max_right ..
            have h2 : s.heapCursor + (headerBytes + naturalLimbBytes * Llo) ≤
                pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) * wasmPageBytes := by
              unfold pagesFor wasmPageBytes; omega
            have h3 := Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
            dsimp only [bumped, setFrontierStore, s]; dsimp only [s] at h3; omega
          have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
            inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908) hBumpRuns hCurIn
          refine Wasm.wp_call_tw hBigRuns ?_
          rintro st1 _ ⟨rfl, rfl⟩
          refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5Buf h5O => ?_
          simp only [Wasm.wp_localGet_cons, hGetV,
            h5O pLoLimbs (by decide), h4O pLoLimbs (by decide) (by decide), h3O pLoLimbs (by decide),
            h2O pLoLimbs (by decide) (by decide), h1O pLoLimbs (by decide), hLoLoc]
          refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6Cap h6O => ?_
          simp only [Wasm.wp_const_cons]
          refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7Mode h7O => ?_
          rw [Wasm.wp_nil]; dsimp only
          rw [Wasm.wp_nil]; dsimp only
          rw [Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
            h7O pCapLimbs (by decide), h6Cap, Wasm.wp_const_cons, Wasm.wp_shl_cons, hDouble Llo (by omega)]
          refine wp_set_pow hSh7 (by decide) fun l8 hSh8 h8CW h8O => ?_
          have hInv : BufInv n R view start g a b wL x y Llo Lhi 3 s.heapCursor Llo
              { bumped b g (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) with
                mem := writeHeader32 (bumped b g (s.heapCursor + (headerBytes + naturalLimbBytes * Llo))).mem
                  (UInt32.ofNat s.heapCursor) ObjectKind.natural.code bigNaturalMarker
                  (UInt32.ofNat Llo) (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo)) } :=
            .mode3 hStr hTake1 hTake0 hRoom0.1 hRoom0.2
              (fun hBig => by
                have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
                rcases hBlkL with ⟨hFitsX, _⟩ | ⟨_, hLimL, _⟩
                · omega
                · omega)
              _ rfl (fun _ _ _ => rfl) (fun p hp => by
                have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
                apply writeHeader32_outside_block (bumped b g _).mem (UInt32.ofNat s.heapCursor) _ _ _ _ p
                · rw [UInt32.toNat_ofNat_of_lt' sv.lists.fits]; unfold headerBytes naturalLimbBytes at *; omega
                · rw [UInt32.toNat_ofNat_of_lt' sv.lists.fits]
                  rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega))
          exact hCont _ l8 3 s.heapCursor Llo hSh8 hInv
            (by rw [h8O pMode (by decide), h7Mode]; rfl)
            (by rw [h8O pBuf (by decide), h7O pBuf (by decide), h6O pBuf (by decide), h5Buf])
            (by rw [h8O pCapLimbs (by decide), h7O pCapLimbs (by decide), h6Cap])
            h8CW
            (fun k hk => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                rw [h8O _ (by decide), h7O _ (by decide), h6O _ (by decide), h5O _ (by decide), hGetV,
                  h4O _ (by decide) (by decide), h3O _ (by decide), h2O _ (by decide) (by decide), h1O _ (by decide)])
        · -- Mode 3 initial bump OOM: since `Llo ≤ L ≤ Lhi` and both `FL[s_k] = FL[s_{k+1}] = none`, `L` also OOMs!
          have hOomSk : UInt32.size ≤ s.heapCursor + (headerBytes + naturalLimbBytes * Llo) ∨
              (b.mem.pages < pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ∧
               b.memoryCap n 0 < pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo))) := by
            by_cases h1 : UInt32.size ≤ s.heapCursor + (headerBytes + naturalLimbBytes * Llo)
            · exact .inl h1
            · right
              have hPg : b.memoryCap n 0 < pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) := by omega
              exact ⟨Nat.lt_of_le_of_lt (alloc.cap rel) hPg, hPg⟩
          have hAllocOom := allocBlock_storeView_oom sv hBase inst.allocAdapted hAllocNotImp hAllocFound
            inst.memory32 hTake0 hSkLeast hSkAlign hSkLt hOomSk
          have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
            (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
            inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908) hAllocOom
          have hAlL : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) =
              headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length := by
            unfold align8 headerBytes naturalLimbBytes; omega
          have hNoTakeL : ReleasedBlockIndex.takeExact s.released
              (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) = none := by
            rw [hAlL]
            have : (naturalLimbs (x ^ y)).length = Llo ∨ (naturalLimbs (x ^ y)).length = Lhi := by omega
            rcases this with hE | hE <;> rw [hE]
            · exact hTake0
            · exact hTake1
          have hNoFitL : UInt32.size ≤ s.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) ∨
              (b.mem.pages < pagesFor (s.heapCursor +
                 align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) ∧
               b.memoryCap n 0 < pagesFor (s.heapCursor +
                 align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length))) := by
            rw [hAlL]
            have hLeBytes : s.heapCursor + (headerBytes + naturalLimbBytes * Llo) ≤
                s.heapCursor + (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) := by
              unfold naturalLimbBytes; omega
            have hLePg : pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) ≤
                pagesFor (s.heapCursor + (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length)) := by
              unfold pagesFor wasmPageBytes; omega
            rcases hOomSk with h1 | ⟨h2, h3⟩
            · exact .inl (Nat.le_trans h1 hLeBytes)
            · exact .inr ⟨Nat.lt_of_lt_of_le h2 hLePg, Nat.lt_of_lt_of_le h3 hLePg⟩
          refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
            (fun c hc => by subst hc; exact ⟨.inr ⟨hNoTakeL, hNoFitL⟩, id, (alloc.oom rel).2⟩)
            (wp_call_trap hBigOom rfl)

/-- Helper: word-copy loop in Mode 2 `powPromote`, copying `curWords` 32-bit words from
`srcAddr` to `dstAddr` (disjoint blocks). -/
private theorem wp_powCopyWords {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {loc : Wasm.Locals} {srcAddr dstAddr curWords : Nat}
    (hSh : PowShape loc)
    (hBuf : loc.get pBuf = some (.i32 (UInt32.ofNat srcAddr)))
    (hDst : loc.get pAux2 = some (.i32 (UInt32.ofNat dstAddr)))
    (hCur : loc.get pCurWords = some (.i32 (UInt32.ofNat curWords)))
    (hAux0 : loc.get pAux = some (.i32 0))
    (hSrcFit : srcAddr + headerBytes + 4 * curWords ≤ UInt32.size)
    (hSrcIn : srcAddr + headerBytes + 4 * curWords ≤ st.mem.pages * wasmPageBytes)
    (hDstFit : dstAddr + headerBytes + 4 * curWords ≤ UInt32.size)
    (hDstIn : dstAddr + headerBytes + 4 * curWords ≤ st.mem.pages * wasmPageBytes)
    (hDisj : srcAddr + headerBytes + 4 * curWords ≤ dstAddr + headerBytes ∨
             dstAddr + headerBytes + 4 * curWords ≤ srcAddr + headerBytes)
    (hCurLt : curWords < UInt32.size)
    (hCont : ∀ (mem' : Wasm.Mem) (loc' : Wasm.Locals),
      PowShape loc' →
      mem'.pages = st.mem.pages →
      (∀ p, p < dstAddr + headerBytes ∨ dstAddr + headerBytes + 4 * curWords ≤ p →
        mem'.bytes p = st.mem.bytes p) →
      (∀ j, j < curWords → readWordAt mem' dstAddr j = readWordAt st.mem srcAddr j) →
      (∀ k, k ≠ pAux → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { st with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (.loop 0 0 [
        .localGet pAux, .localGet pCurWords, .ltU,
        .iff 0 0 (powWordAddrProg pAux2 pAux ++ powWordAddrProg pBuf pAux ++ [
          .load32 0, .store32 0,
          .localGet pAux, .const 1, .add, .localSet pAux,
          .br 1]) []] :: rest) Q st { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  let Inv : Wasm.AssertionF Unit := fun stC lC =>
    lC.values = [] ∧ PowShape lC ∧
    (∀ k, k ≠ pAux → lC.get k = loc.get k) ∧
    ∃ (memC : Wasm.Mem) (i : Nat),
      stC = { st with mem := memC } ∧
      memC.pages = st.mem.pages ∧
      (∀ p, p < dstAddr + headerBytes ∨ dstAddr + headerBytes + 4 * curWords ≤ p →
        memC.bytes p = st.mem.bytes p) ∧
      i ≤ curWords ∧
      lC.get pAux = some (.i32 (UInt32.ofNat i)) ∧
      (∀ j, j < i → readWordAt memC dstAddr j = readWordAt st.mem srcAddr j)
  let V : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lC =>
    match lC.get pAux with
    | some (.i32 w) => curWords - w.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv V
    ⟨rfl, hSh, fun _ _ => rfl, st.mem, 0, by cases st; rfl, rfl, fun _ _ => rfl,
      Nat.zero_le _, hAux0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rintro stC lC ⟨hVals, hShC, hKeepC, memC, i, hStC, hPg, hFrC, hiLe, hIAux, hCopied⟩
  subst stC
  have hLC : lC = { lC with values := [] } := by cases lC; simp at hVals; subst hVals; rfl
  rw [hLC]
  have hILt32 : i < UInt32.size := Nat.lt_of_le_of_lt hiLe hCurLt
  simp only [Wasm.wp_localGet_cons, hGetV, hIAux, hKeepC pCurWords (by decide), hCur, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hi : i < curWords
  · have hU : UInt32.size = 4294967296 := rfl
    have hSrcLt : srcAddr + headerBytes + 4 * i < UInt32.size := by omega
    have hDstLt : dstAddr + headerBytes + 4 * i < UInt32.size := by omega
    have hLtW : UInt32.ofNat i < UInt32.ofNat curWords := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hCurLt]; exact hi
    have hSrcInI : ¬ (memC.pages * 65536 < (UInt32.ofNat (srcAddr + headerBytes + 4 * i)).toNat + 4) := by
      clear hKeepC hFrC hCopied hLC hVals
      rw [hPg, UInt32.toNat_ofNat_of_lt' hSrcLt]; unfold wasmPageBytes at hSrcIn; omega
    have hDstInI : ¬ (memC.pages * 65536 < (UInt32.ofNat (dstAddr + headerBytes + 4 * i)).toNat + 4) := by
      clear hSrcInI hKeepC hFrC hCopied hLC hVals
      rw [hPg, UInt32.toNat_ofNat_of_lt' hDstLt]; unfold wasmPageBytes at hDstIn; omega
    have hSrcWordEq : memC.read32 (UInt32.ofNat (srcAddr + headerBytes + 4 * i)) =
        readWordAt st.mem srcAddr i := by
      unfold readWordAt Wasm.Mem.read32
      have hAddrN : (UInt32.ofNat (srcAddr + headerBytes + 4 * i)).toNat = srcAddr + headerBytes + 4 * i :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hB : ∀ d, d < 4 → memC.bytes (srcAddr + headerBytes + 4 * i + d) =
          st.mem.bytes (srcAddr + headerBytes + 4 * i + d) := fun d hd =>
        hFrC _ (hDisj.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))
      have hB0 : memC.bytes (srcAddr + headerBytes + 4 * i) = st.mem.bytes (srcAddr + headerBytes + 4 * i) := by
        simpa using hB 0 (by omega)
      rw [hAddrN, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
    have hAddI : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨hSrcW, _⟩ := powWordAddr_val (bufAddr := srcAddr) (idx := i) (by omega)
    obtain ⟨hDstW, _⟩ := powWordAddr_val (bufAddr := dstAddr) (idx := i) (by omega)
    rw [ite_eq_left hLtW, ite_eq_left (by decide)]
    simp only [List.take_zero, List.drop_zero, powWordAddrProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, hGetV, hKeepC pAux2 (by decide), hDst, hKeepC pBuf (by decide), hBuf,
      hIAux, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons,
      hDstW, hSrcW, Wasm.wp_load32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
      ite_eq_right hSrcInI, hSrcWordEq, Wasm.wp_store32_cons, ite_eq_right hDstInI, hAddI]
    refine wp_set_pow hShC (by decide) fun lN hShN hNAux hNO => ?_
    rw [Wasm.wp_br_cons]
    refine ⟨⟨rfl, hShN,
      fun k hk => (hNO k hk).trans (hKeepC k hk),
      memC.write32 (UInt32.ofNat (dstAddr + headerBytes + 4 * i)) (readWordAt st.mem srcAddr i),
      i + 1, rfl, hPg,
      fun p hp => (mem_write32_byte_outside (by
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        exact hp.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))).trans (hFrC p hp),
      by omega, hNAux, fun j hj => ?_⟩, ?_⟩
    · by_cases hEq : j = i
      · subst hEq
        exact write32_readWordAt_eq memC dstAddr j _ (by omega)
      · rw [write32_readWordAt_ne memC dstAddr i j _ (by omega) (by omega) (Ne.symm hEq)]
        exact hCopied j (by omega)
    · simp only [V, hGetV, hNAux, hIAux, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega : i + 1 < UInt32.size)]; omega
  · have hGeW : ¬ (UInt32.ofNat i < UInt32.ofNat curWords) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hCurLt]; omega
    rw [ite_eq_right hGeW, ite_eq_right (by decide), Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hiEq : i = curWords := by omega
    subst i
    exact hCont memC lC hShC hPg hFrC hCopied hKeepC

/-- `wp_powPromote`: promotes a Mode 2 or Mode 3 working buffer to Mode 0 (`capLimbs = Lhi`),
either closing `PowPost` via a justified marked OOM trap or continuing with `BufInv.mode0`
and all `curWords` payload words preserved! -/
theorem wp_powPromote {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {Q : Wasm.Assertion Unit} {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs curWords : Nat}
    (alloc : Allocating n R view full ends start g)
    (hViewGrow : ∀ {b'}, b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (hCutOom : ∀ {a' b'}, R a' b' →
      cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore b' g oomFrontierMark))
    (inst : PowCoreInstalled sm n g)
    (rel : R a b)
    (hLift : ∀ c, PowPost n R view cut g a b x y c → Q c)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLarge : maxImmediatePayload < x ^ y)
    (hLloPos : 1 ≤ Llo)
    (hLenHi : (naturalLimbs (x ^ y)).length = Lhi)
    (hHiBnd : Lhi ≤ 536870907)
    (hMode23 : mode = 2 ∨ mode = 3)
    (hCurLe : curWords ≤ 2 * Llo)
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hSh : PowShape loc)
    (hModeLoc : loc.get pMode = some (.i32 (UInt32.ofNat mode)))
    (hBufLoc : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hHiLoc : loc.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)))
    (hCurLoc : loc.get pCurWords = some (.i32 (UInt32.ofNat curWords)))
    (hCont : ∀ (st' : Store Unit) (loc' : Wasm.Locals) (bufAddr' : Nat),
      PowShape loc' →
      BufInv n R view start g a b wL x y Llo Lhi 0 bufAddr' Lhi st' →
      loc'.get pMode = some (.i32 0) →
      loc'.get pBuf = some (.i32 (UInt32.ofNat bufAddr')) →
      loc'.get pCapLimbs = some (.i32 (UInt32.ofNat Lhi)) →
      loc'.get pCapWords = some (.i32 (UInt32.ofNat (2 * Lhi))) →
      (∀ j, j < curWords → readWordAt st'.mem bufAddr' j = readWordAt curSt.mem bufAddr j) →
      (∀ k, k ∉ [pAux, pAux2, pBuf, pCapLimbs, pCapWords, pMode] → loc'.get k = loc.get k) →
      Wasm.wp n rest Q st' { loc' with values := [] } {}) :
    Wasm.wp n (powPromoteProg inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++ rest)
      Q curSt { loc with values := [] } {} := by
  set s := a.host.runtime.heap
  have sv := alloc.store rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hDoubleHi : UInt32.ofNat Lhi <<< (1 % 32) = UInt32.ofNat (2 * Lhi) := by
    apply UInt32.toNat_inj.mp
    change (UInt32.ofNat Lhi <<< (1 : UInt32)).toNat = (UInt32.ofNat (2 * Lhi)).toNat
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    simp [Nat.shiftLeft_eq]; omega
  have hAlHi : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) =
      headerBytes + naturalLimbBytes * Lhi := by
    rw [hLenHi]; unfold align8 headerBytes naturalLimbBytes; omega
  have hSetEqClear : ∀ s' rest', setHeap (clearFailure (clearFailure a)) s' rest' =
      setHeap (clearFailure a) s' rest' := fun _ _ => rfl
  unfold powPromoteProg
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hModeLoc,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  cases hInv with
  | mode0 => rcases hMode23 with h | h <;> cases h
  | mode1 => rcases hMode23 with h | h <;> cases h
  | mode2 cand0 rest0 hStr hNo1 hTake0 hCand0Mem hCand0Sz hFit0 hIn0 hDisjL0 mem0 hMP0 hOut0 =>
    -- Mode 2 promote: `curSt` only mutated `cand0`'s dead payload → `R (clearFailure a) curSt`,
    -- then `bigAllocate Lhi` bumps at `F₀` (disjoint from `cand0`) and copies `curWords` words!
    rw [ite_eq_left (by decide), ite_eq_left (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, hHiLoc]
    have hRelCur : R (clearFailure a) { b with mem := mem0 } :=
      store_preserve_dead_payload alloc rel hCand0Mem hMP0
        (fun p hp => hOut0 p (hp.elim .inl (fun h => .inr (by rw [hCand0Sz] at h; omega))))
    have hDisp := natural_allocBlock_dispatch alloc hRelCur inst.allocAdapted hAllocNotImp hAllocFound
      inst.memory32 hLarge (by omega)
    rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFit1, hIn1, hPgLe1, hPgCap1, hLiveF1, _, hWhere1, hAllocRuns, hRel1⟩ |
      ⟨hNoTake, hNoFit, hAllocOom, _, _⟩
    · rw [hAlHi] at hFit1 hIn1 hWhere1 hAllocRuns
      have hCurBump : s.heapCursor ≤ addr.value := by
        rcases hWhere1 with hB | ⟨blk, hBM, _, hBS⟩
        · exact hB
        · exfalso
          have hNE : ReleasedBlockIndex.takeExact s.released (headerBytes + naturalLimbBytes * Lhi) ≠ none := by
            intro hN
            cases hT : ReleasedBlockIndex.takeExact s.released (headerBytes + naturalLimbBytes * Lhi) with
            | none =>
              have : ∀ b ∈ s.released, b.bytes ≠ headerBytes + naturalLimbBytes * Lhi := by
                intro r hr hEq
                have hInList : ∀ ls : List ReleasedBlock, r ∈ ls → r.bytes = headerBytes + naturalLimbBytes * Lhi →
                    ReleasedBlockIndex.takeExact ls (headerBytes + naturalLimbBytes * Lhi) ≠ none := by
                  intro ls; induction ls with
                  | nil => intro h; cases h
                  | cons hd tl ih =>
                    intro hM hR
                    unfold ReleasedBlockIndex.takeExact
                    by_cases hHd : hd.bytes = headerBytes + naturalLimbBytes * Lhi
                    · simp [hHd]
                    · simp only [hHd, ↓reduceIte]
                      rcases List.mem_cons.mp hM with rfl | hTl
                      · exact absurd hR hHd
                      · cases hRec : ReleasedBlockIndex.takeExact tl (headerBytes + naturalLimbBytes * Lhi) with
                        | none => exact absurd hRec (ih hTl hR)
                        | some _ => simp
                exact hInList s.released hr hEq hT
              exact this blk hBM hBS
            | some _ => rw [hNo1] at hT; cases hT
          exact hNE hNo1
      have hCand0Lim : cand0.address.value + (headerBytes + naturalLimbBytes * Llo) ≤ s.heapCursor := by
        rw [← hCand0Sz]; exact (sv.lists.dead cand0 hCand0Mem).limit
      have hCand0Pres := allocBlock_preserves_dead_payload alloc hRelCur inst.allocAdapted
        hAllocNotImp hAllocFound inst.memory32 (by unfold headerBytes naturalLimbBytes; omega)
        (by unfold headerBytes naturalLimbBytes; omega) (by unfold headerBytes naturalLimbBytes; omega)
        hAllocRuns hCand0Mem
      have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
        inst.bigAllocAdapted inst.bigAllocAt (by omega : Lhi < 536870908)
        hAllocRuns (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hIn1; unfold headerBytes; omega)
      refine Wasm.wp_call_tw hBigRuns ?_
      rintro st1 _ ⟨rfl, rfl⟩
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1A2 h1O => ?_
      simp only [Wasm.wp_const_cons]
      refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2A h2O => ?_
      set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
        bigNaturalMarker (UInt32.ofNat Lhi) (UInt32.ofNat (headerBytes + naturalLimbBytes * Lhi))
      have hHdrPages : hdrMem.pages = b1.mem.pages := writeHeader32_pages ..
      have hCand0InHdr : ∀ p, cand0.address.value + headerBytes ≤ p →
          p < cand0.address.value + (headerBytes + naturalLimbBytes * Llo) →
          hdrMem.bytes p = mem0.bytes p := fun p hLo hHi => by
        have hOutH := writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value)
          ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat Lhi)
          (UInt32.ofNat (headerBytes + naturalLimbBytes * Lhi)) p
          (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit1; unfold headerBytes; omega)
          (.inl (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega))
        exact hOutH.trans (hCand0Pres p hLo (by rw [hCand0Sz]; exact hHi))
      refine wp_powCopyWords (srcAddr := cand0.address.value) (dstAddr := addr.value) (curWords := curWords)
        hSh2 (by rw [h2O pBuf (by decide), h1O pBuf (by decide), hGetV, hBufLoc])
        (by rw [h2O pAux2 (by decide), h1A2])
        (by rw [h2O pCurWords (by decide), h1O pCurWords (by decide), hGetV, hCurLoc]) h2A
        (by unfold naturalLimbBytes at hFit0; omega)
        (by rw [hHdrPages]; have := Nat.mul_le_mul_right wasmPageBytes hPgLe1; rw [hMP0] at this; unfold naturalLimbBytes at hIn0; omega)
        (by unfold naturalLimbBytes at hFit1; omega)
        (by rw [hHdrPages]; unfold naturalLimbBytes at hIn1; omega)
        (.inl (by unfold naturalLimbBytes at hCand0Lim; omega))
        (by omega) fun mem2 l3 hSh3 hPg2 hFr2 hCopied2 h3O => ?_
      simp only [Wasm.wp_localGet_cons, hGetV, h3O pAux2 (by decide), h2O pAux2 (by decide), h1A2]
      refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4Buf h4O => ?_
      rw [Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h4O pHiLimbs (by decide), h3O pHiLimbs (by decide), h2O pHiLimbs (by decide), h1O pHiLimbs (by decide), hHiLoc]
      refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5Cap h5O => ?_
      simp only [Wasm.wp_localGet_cons, hGetV,
        h5O pHiLimbs (by decide), h4O pHiLimbs (by decide), h3O pHiLimbs (by decide),
        h2O pHiLimbs (by decide), h1O pHiLimbs (by decide), hHiLoc,
        Wasm.wp_const_cons, Wasm.wp_shl_cons, hDoubleHi]
      refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6CW h6O => ?_
      simp only [Wasm.wp_const_cons]
      refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7Mode h7O => ?_
      have hInv0 : BufInv n R view start g a b wL x y Llo Lhi 0 addr.value Lhi { b1 with mem := mem2 } := by
        change allocateIn (allocateNatural · (x ^ y)) a.host.runtime.heap.released a.host.runtime.heap = _ at hAllocIn
        refine .mode0 s' rest' addr b1 (.inl hLenHi) Lhi hLenHi.symm hAllocIn
          (by simpa [hSetEqClear] using hRel1) (by omega) (by omega) (hMP0 ▸ hPgLe1) hPgCap1
          (fun hBig => (live_disj_of_alloc_addr hBlkL hBig hWhere1).elim (fun h => .inl (by omega)) .inr)
          (fun hBig p hLoP hHiP => by
            have hCurEq : (clearFailure a).host.runtime.heap.heapCursor = s.heapCursor := rfl
            rcases hBlkL with ⟨hFitsX, _⟩ | ⟨hBaseL, hLimL, hDisjL⟩
            · omega
            · have hPresB1 : b1.mem.bytes p = mem0.bytes p := by
                rcases hLiveF1 (addr.value + (headerBytes + naturalLimbBytes * Lhi)) with hBad | hPres
                · omega
                · exact hPres p (by omega) (by omega) fun r hr => by
                    rcases hDisjL r hr with h1 | h2
                    · exact .inl (by omega)
                    · exact .inr (by omega)
              have hPresMem0 : mem0.bytes p = b.mem.bytes p :=
                hOut0 p (by
                  rcases hDisjL cand0 hCand0Mem with h1 | h2
                  · exact .inl (by unfold headerBytes at *; omega)
                  · exact .inr (by rw [hCand0Sz] at h2; omega))
              exact hPresB1.trans hPresMem0)
          mem2 (hPg2.trans hHdrPages)
          (fun p h1 h2 => hFr2 p (.inl h2))
          (fun p hp => (hFr2 p (by rcases hp with h1 | h2; exact .inl (by unfold headerBytes; omega); exact .inr (by unfold naturalLimbBytes at *; omega))).trans
            (writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit1; unfold headerBytes; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega))))
      have hWordsEq : ∀ j, j < curWords → readWordAt mem2 addr.value j = readWordAt mem0 cand0.address.value j := by
        intro j hj
        rw [hCopied2 j hj]
        unfold readWordAt Wasm.Mem.read32
        have hAddrN : (UInt32.ofNat (cand0.address.value + headerBytes + 4 * j)).toNat =
            cand0.address.value + headerBytes + 4 * j := UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit0; omega)
        rw [hAddrN,
          hCand0InHdr _ (by omega) (by unfold naturalLimbBytes; omega),
          hCand0InHdr _ (by omega) (by unfold naturalLimbBytes; omega),
          hCand0InHdr _ (by omega) (by unfold naturalLimbBytes; omega),
          hCand0InHdr _ (by omega) (by unfold naturalLimbBytes; omega)]
      exact hCont { b1 with mem := mem2 } l7 addr.value hSh7 hInv0 h7Mode
        (by rw [h7O pBuf (by decide), h6O pBuf (by decide), h5O pBuf (by decide), h4Buf])
        (by rw [h7O pCapLimbs (by decide), h6O pCapLimbs (by decide), h5Cap])
        (by rw [h7O pCapWords (by decide), h6CW]) hWordsEq
        (fun k hk => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
          obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := hk
          rw [h7O k hn6, h6O k hn5, h5O k hn4, h4O k hn3, h3O k hn1, h2O k hn1, h1O k hn2, hGetV])
    · -- Mode 2 promote OOM
      rw [hAlHi] at hAllocOom
      have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
        (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
        inst.bigAllocAdapted inst.bigAllocAt (by omega : Lhi < 536870908) hAllocOom
      have hStartC0 : start ≤ cand0.address.value := alloc.releasedAbove rel cand0 hCand0Mem
      have hViewOom : view (setFrontierStore { b with mem := mem0 } g oomFrontierMark) = view b :=
        hViewGrow (Nat.le_of_eq hMP0.symm) fun x _ hHi => hOut0 x (.inl (by unfold headerBytes; omega))
      refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore { b with mem := mem0 } g oomFrontierMark) "unreachable")
        (fun c hc => by
          subst hc
          exact hLift _ ⟨.inr ⟨hNoTake, by simpa only [clearFailure, hMP0, Wasm.Store.memoryCap] using hNoFit⟩, hCutOom hRelCur, hViewOom⟩)
        (wp_call_trap hBigOom rfl)
  | mode3 hStr hNo1 hNo0 hFit0 hRoom0 hDisjL3 mem3 hMP3 hHdr3 hOut3 =>
    -- Mode 3 promote: extend frontier in-place by `+8` bytes (`F₀ + s_k → F₀ + s_{k+1}`),
    -- growing pages if needed, or trapping via `oomIdx` cleanly!
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    set sk := headerBytes + naturalLimbBytes * Llo
    set sk1 := headerBytes + naturalLimbBytes * Lhi
    have hSk1Eq : sk + 8 = sk1 := by unfold sk sk1 naturalLimbBytes; omega
    set curMid := s.heapCursor + sk
    set bBump0 := bumped b g curMid
    set st3 : Store Unit := { bBump0 with mem := mem3 }
    have hGl3 : st3.globals = (setFrontierStore b g (UInt32.ofNat curMid)).globals := rfl
    have hGlLen : g < b.globals.globals.length :=
      (List.getElem?_eq_some_iff.mp sv.frontier).1
    have hGlAt3 : st3.globals.globals[g]? = some (.i32 (UInt32.ofNat curMid)) := by
      simp only [st3, bBump0, bumped, setFrontierStore,
        List.getElem?_set_self hGlLen]
    have hFrontNotImp : n.imports[inst.frontierIdx]? = none := by simp [inst.closed]
    have hFrontFound : n.funcs[inst.frontierIdx - n.imports.length]? = some inst.frontierFn := by
      simpa [inst.closed] using inst.frontierAt
    have hFrontRuns := frontier_runs (n := n) (b := st3) (tail := [])
      inst.frontierAdapted hFrontNotImp hFrontFound hGlAt3
    refine Wasm.wp_call_tw hFrontRuns ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_set_pow hSh (by decide) fun l1 hSh1 h1A h1O => ?_
    have hAdd8 : (8 : UInt32) + UInt32.ofNat curMid = UInt32.ofNat (curMid + 8) := by
      apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      simp [UInt32.toNat_ofNat_of_lt' hFit0]; omega
    simp only [Wasm.wp_localGet_cons, hGetV, h1A, Wasm.wp_const_cons, Wasm.wp_add_cons, hAdd8]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2A2 h2O => ?_
    -- Prepare `aMid` witness for Mode 3 OOM (used in both wrap-OOM and grow-OOM arms!)
    have hPgGe3 : b.mem.pages ≤ mem3.pages := by rw [hMP3]; exact Nat.le_max_left ..
    have hPgCap3 : mem3.pages ≤ st3.memoryCap n 0 := by
      change mem3.pages ≤ b.memoryCap n 0
      rw [hMP3]; exact Nat.max_le.mpr ⟨alloc.cap rel, hRoom0⟩
    have hPg64k3 : mem3.pages ≤ 65536 := by
      have hCapB : b.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [← hMem.size_eq]; exact hMem.size_le
      rw [hMP3]; apply Nat.max_le.mpr
      refine ⟨by unfold wasmPageBytes at hCapB; omega, by unfold pagesFor wasmPageBytes; omega⟩
    have hEndIn3 : curMid ≤ mem3.pages * wasmPageBytes := by
      rw [hMP3]
      have h1 := Nat.le_max_right b.mem.pages (pagesFor curMid)
      have h2 : curMid ≤ pagesFor curMid * wasmPageBytes := by unfold pagesFor wasmPageBytes; omega
      exact Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
    have hFit0' : curMid < 4294967296 := hFit0
    have hBase' : heapBase ≤ s.heapCursor := hBase
    have hMidRel : ∃ aMid, R aMid st3 :=
      store_preserve_mode3_mid alloc rel (by unfold sk headerBytes naturalLimbBytes; omega) hFit0
        hPgGe3 hPgCap3 hPg64k3 hEndIn3 hGl3 rfl hOut3
    have hOomTrap3 := oomTrap_traps inst.closed inst.oomAdapted inst.oomAt
      ⟨.i32 (UInt32.ofNat curMid), hGlAt3⟩ (args := [])
    have hStartLe : start ≤ s.heapCursor := alloc.startLe rel
    have hViewOom3 : view (setFrontierStore st3 g oomFrontierMark) = view b :=
      hViewGrow hPgGe3 fun x _ hHi => hOut3 x (.inl (by dsimp only [s] at hStartLe; omega))
    simp only [Wasm.wp_localGet_cons, hGetV, h2A2, h2O pAux (by decide), h1A, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hWrap : UInt32.size ≤ curMid + 8
    · -- Wrap OOM (`curMid + 8 ≥ 2^32`)
      have hLtWrap : UInt32.ofNat (curMid + 8) < UInt32.ofNat curMid := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat', UInt32.toNat_ofNat_of_lt' hFit0]
        change (curMid + 8) % 4294967296 < curMid; unfold curMid sk headerBytes at *; omega
      rw [ite_eq_left hLtWrap, ite_eq_left (by decide)]
      obtain ⟨aMid, hRelMid⟩ := hMidRel
      have hCurEq : s.heapCursor = a.host.runtime.heap.heapCursor := rfl
      exact Wasm.wp.conseq (fun c hc => by cases c <;> first | exact hLift _ hc | cases hc)
        (wp_powPost_oomCall (rest := []) hOomTrap3
          (.inr ⟨by rw [hAlHi]; exact hNo1,
            .inl (by rw [hAlHi]; unfold curMid sk headerBytes naturalLimbBytes at *; omega)⟩)
          (hCutOom hRelMid) hViewOom3)
    · -- No wrap: `curMid + 8 = s.heapCursor + sk1 < 2^32`
      have hFit1 : curMid + 8 < UInt32.size := by omega
      have hNotLtWrap : ¬ (UInt32.ofNat (curMid + 8) < UInt32.ofNat curMid) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hFit1, UInt32.toNat_ofNat_of_lt' hFit0]; omega
      simp only [hNotLtWrap, ↓reduceIte, show ¬ ((0 : UInt32) ≠ 0) by decide]
      rw [Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      have hNeedWord : (1 : UInt32) + (UInt32.ofNat (curMid + 8) - 1) >>> (16 % 32) =
          UInt32.ofNat (pagesFor (curMid + 8)) := by
        rw [UInt32.add_comm]
        apply UInt32.toNat_inj.mp
        have hNeedLe : pagesFor (curMid + 8) ≤ 65536 := by unfold pagesFor wasmPageBytes; omega
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        exact ResidentAllocatorRel.pagesForEnd_word_toNat (by unfold curMid sk headerBytes; omega) hFit1
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2A2]
      rw [Wasm.wp_const_cons, Wasm.wp_sub_cons]; dsimp only
      rw [Wasm.wp_const_cons, Wasm.wp_shrU_cons]; dsimp only
      rw [Wasm.wp_const_cons, Wasm.wp_add_cons]; dsimp only
      rw [hNeedWord]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3A h3O => ?_
      have hOldNat : (UInt32.ofNat mem3.pages).toNat = mem3.pages := UInt32.toNat_ofNat_of_lt' (by omega)
      have hNeedLe : pagesFor (curMid + 8) ≤ 65536 := by unfold pagesFor wasmPageBytes; omega
      have hNeedNat : (UInt32.ofNat (pagesFor (curMid + 8))).toNat = pagesFor (curMid + 8) :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      rw [Wasm.wp_memorySize_cons, inst.memory32, Wasm.sizeValue_false, Wasm.wp_localGet_cons]
      simp only [hGetV]; rw [h3A]; dsimp only
      rw [Wasm.wp_ltU_cons]
      by_cases hRoom1 : pagesFor (curMid + 8) ≤ b.memoryCap n 0
      · -- Room available for `+8B`!
        -- Prove the continuation after the optional `memory.grow` first (shared by grow/no-grow arms).
        have hAfterGrow : ∀ (memG : Wasm.Mem),
            memG.pages = max b.mem.pages (pagesFor (curMid + 8)) →
            memG.bytes = mem3.bytes →
            Wasm.wp n [.localGet pAux2, .call inst.setFrontierIdx,
              .localGet pBuf, .const (UInt32.ofNat headerBytes), .localGet pHiLimbs, .const 3, .shl, .add,
              .store32 (UInt32.ofNat headerAllocationBytesOffset),
              .localGet pBuf, .localGet pHiLimbs, .store32 (UInt32.ofNat headerAux1Offset)]
              (fun cont => match cont with
                | .Fallthrough st' s' =>
                  Wasm.wp n ([.localGet pHiLimbs, .localSet pCapLimbs,
                    .localGet pHiLimbs, .const 1, .shl, .localSet pCapWords,
                    .const 0, .localSet pMode] ++ rest) Q st' { s' with values := [] } {}
                | .Break 0 st' s' =>
                  Wasm.wp n ([.localGet pHiLimbs, .localSet pCapLimbs,
                    .localGet pHiLimbs, .const 1, .shl, .localSet pCapWords,
                    .const 0, .localSet pMode] ++ rest) Q st' { s' with values := [] } {}
                | .Break (k + 1) st' s' => Q (.Break k st' s')
                | other => Q other)
              { st3 with mem := memG } { l3 with values := [] } {} := by
          intro memG hPgG hBytesG
          have hSetNotImp : n.imports[inst.setFrontierIdx]? = none := by simp [inst.closed]
          have hSetFound : n.funcs[inst.setFrontierIdx - n.imports.length]? = some inst.setFrontierFn := by
            simpa [inst.closed] using inst.setFrontierAt
          obtain ⟨_, _, hMir3⟩ := sv.memory
          have hCurAl : s.heapCursor % 8 = 0 := by rw [← hMir3.cursor]; exact hMir3.frontier.cursorAligned
          have hSetRuns := setFrontier_runs (n := n) (b := { st3 with mem := memG }) (cur := curMid) (newFront := curMid + 8) (tail := [])
            inst.closed inst.memory32 inst.setFrontierAdapted inst.setFrontierAt hGlAt3
            hFit0 (by omega) (by unfold curMid; omega)
            (by unfold curMid sk headerBytes naturalLimbBytes; omega)
            hFit1 (by rw [hPgG]; exact Nat.le_max_right ..)
            (by rw [hPgG]; exact Nat.max_le.mpr ⟨by
              have hCapB : b.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [← hMem.size_eq]; exact hMem.size_le
              change b.mem.pages * 65536 ≤ 4294967296 at hCapB; omega, hNeedLe⟩)
          rw [Wasm.wp_localGet_cons]; simp only [hGetV]; rw [h3O pAux2 (by decide), h2A2]
          refine Wasm.wp_call_tw hSetRuns ?_
          rintro _ _ ⟨rfl, rfl⟩
          have hSk1W : (UInt32.ofNat Lhi <<< (3 % 32)) + UInt32.ofNat headerBytes = UInt32.ofNat sk1 := by
            apply UInt32.toNat_inj.mp; unfold sk1 headerBytes naturalLimbBytes
            have hShl : (UInt32.ofNat Lhi <<< (3 % 32)).toNat = 8 * Lhi := by
              change (UInt32.ofNat Lhi <<< (3 : UInt32)).toNat = 8 * Lhi
              rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega)]; simp [Nat.shiftLeft_eq]; omega
            rw [UInt32.toNat_add, hShl, UInt32.toNat_ofNat_of_lt' (by omega),
              UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hEndInG : curMid + 8 ≤ memG.pages * wasmPageBytes := by
            rw [hPgG]
            have h1 := Nat.le_max_right b.mem.pages (pagesFor (curMid + 8))
            have h2 : curMid + 8 ≤ pagesFor (curMid + 8) * wasmPageBytes := by unfold pagesFor wasmPageBytes; omega
            exact Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
          have hCurN3 : (UInt32.ofNat s.heapCursor).toNat = s.heapCursor :=
            UInt32.toNat_ofNat_of_lt' sv.lists.fits
          have hInAllocOff : ¬ (memG.pages * 65536 < (UInt32.ofNat s.heapCursor).toNat + (UInt32.ofNat headerAllocationBytesOffset).toNat + 4) := by
            rw [hCurN3, UInt32.toNat_ofNat_of_lt' (by decide)]
            unfold headerAllocationBytesOffset; unfold wasmPageBytes curMid sk headerBytes naturalLimbBytes at hEndInG; omega
          have hInAux1Off : ¬ (memG.pages * 65536 < (UInt32.ofNat s.heapCursor).toNat + (UInt32.ofNat headerAux1Offset).toNat + 4) := by
            rw [hCurN3, UInt32.toNat_ofNat_of_lt' (by decide)]
            unfold headerAux1Offset; unfold wasmPageBytes curMid sk headerBytes naturalLimbBytes at hEndInG; omega
          have hSetMem : (setFrontierStore { st3 with mem := memG } g (UInt32.ofNat (curMid + 8))).mem = memG := rfl
          have hPagesW : (memG.write32 (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAllocationBytesOffset)
              (UInt32.ofNat sk1)).pages = memG.pages := rfl
          rw [Wasm.wp_localGet_cons]; simp only [hGetV, h3O pBuf (by decide), h2O pBuf (by decide), h1O pBuf (by decide), hBufLoc]
          rw [Wasm.wp_const_cons, Wasm.wp_localGet_cons]; simp only [hGetV, h3O pHiLimbs (by decide), h2O pHiLimbs (by decide), h1O pHiLimbs (by decide), hHiLoc]
          rw [Wasm.wp_const_cons, Wasm.wp_shl_cons]; dsimp only
          rw [Wasm.wp_add_cons]; dsimp only
          rw [hSk1W, Wasm.wp_store32_cons]; dsimp only; rw [hSetMem, ite_eq_right hInAllocOff]
          rw [Wasm.wp_localGet_cons]; simp only [hGetV, h3O pBuf (by decide), h2O pBuf (by decide), h1O pBuf (by decide), hBufLoc]
          rw [Wasm.wp_localGet_cons]; simp only [hGetV, h3O pHiLimbs (by decide), h2O pHiLimbs (by decide), h1O pHiLimbs (by decide), hHiLoc]
          rw [Wasm.wp_store32_cons]; dsimp only; rw [hPagesW, ite_eq_right hInAux1Off]
          rw [Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
            h3O pHiLimbs (by decide), h2O pHiLimbs (by decide), h1O pHiLimbs (by decide), hHiLoc]
          refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4Cap h4O => ?_
          simp only [Wasm.wp_localGet_cons, hGetV,
            h4O pHiLimbs (by decide), h3O pHiLimbs (by decide), h2O pHiLimbs (by decide),
            h1O pHiLimbs (by decide), hHiLoc, Wasm.wp_const_cons, Wasm.wp_shl_cons, hDoubleHi]
          refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5CW h5O => ?_
          simp only [Wasm.wp_const_cons]
          refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6Mode h6O => ?_
          -- Obtain exact `allocateIn` & `R` for `x^y` (`Lhi` limbs) via `natural_allocBlock_dispatch` + `allocBlock_bump_unique`!
          have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
            inst.memory32 hLarge (by omega)
          rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFitA, hInA, hPgLeA, hPgCapA, hLiveFA, _, hWhereA, hAllocRuns, hRelA⟩ |
            ⟨_, hNoFitA, _, _, _⟩
          · rw [hAlHi] at hFitA hInA hWhereA hAllocRuns
            have hSumEq : curMid + 8 = s.heapCursor + sk1 := by
              unfold curMid sk sk1 naturalLimbBytes; omega
            obtain ⟨hB1Eq, hAddrEq⟩ := allocBlock_bump_unique alloc rel inst.allocAdapted hAllocNotImp hAllocFound
              inst.memory32 hNo1 (by unfold sk1 headerBytes naturalLimbBytes; omega)
              (by unfold sk1 headerBytes naturalLimbBytes; omega) (by change s.heapCursor + sk1 < UInt32.size; omega)
              (by change pagesFor (s.heapCursor + sk1) ≤ b.memoryCap n 0; rw [← hSumEq]; exact hRoom1) hAllocRuns
            set memFinal := (memG.write32 (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAllocationBytesOffset) (UInt32.ofNat sk1)).write32
              (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAux1Offset) (UInt32.ofNat Lhi)
            have hOff : ∀ (off : Nat), off ≤ 28 →
                (UInt32.ofNat s.heapCursor + UInt32.ofNat off).toNat = s.heapCursor + off := fun off hoff => by
              rw [UInt32.toNat_add, hCurN3, UInt32.toNat_ofNat_of_lt' (by omega)]
              change (s.heapCursor + off) % 4294967296 = s.heapCursor + off
              unfold curMid sk headerBytes naturalLimbBytes at hFit0; omega
            have hAddrOff12 := hOff headerAllocationBytesOffset (by decide)
            have hAddrOff20 := hOff headerAux1Offset (by decide)
            have hStFinalEq : { setFrontierStore { st3 with mem := memG } g (UInt32.ofNat (curMid + 8)) with mem := memFinal } =
                { b1 with mem := memFinal } := by
              rw [hB1Eq, hSumEq]
              change { setFrontierStore { st3 with mem := memG } g (UInt32.ofNat (s.heapCursor + sk1)) with mem := memFinal } =
                { bumped b g (s.heapCursor + sk1) with mem := memFinal }
              simp only [st3, bBump0, bumped, setFrontierStore, List.set_set]
            have hHdrFinal : ∀ p, addr.value ≤ p → p < addr.value + headerBytes →
                memFinal.bytes p = (writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
                  bigNaturalMarker (UInt32.ofNat Lhi) (UInt32.ofNat (headerBytes + naturalLimbBytes * Lhi))).bytes p := by
              intro p hLo hHi
              have hAddrEqS : addr.value = s.heapCursor := hAddrEq
              rw [hAddrEqS] at hLo hHi ⊢
              rw [hB1Eq]
              have hW32 : ∀ (m : Wasm.Mem) (off : Nat) (v : UInt32), off ≤ 28 →
                  (m.write32 (UInt32.ofNat s.heapCursor + UInt32.ofNat off) v).bytes p =
                    if s.heapCursor + off ≤ p ∧ p < s.heapCursor + off + 4
                    then (v >>> UInt32.ofNat (8 * (p - (s.heapCursor + off)))).toUInt8
                    else m.bytes p := fun m off v hoff => by
                have hO := hOff off hoff
                by_cases hIn : s.heapCursor + off ≤ p ∧ p < s.heapCursor + off + 4
                · rw [ite_eq_left hIn]; unfold Wasm.Mem.write32; rw [hO]
                  have hMask : ∀ u : UInt8, u &&& 255 = u := by decide
                  have hC : p = s.heapCursor + off ∨ p = s.heapCursor + off + 1 ∨
                      p = s.heapCursor + off + 2 ∨ p = s.heapCursor + off + 3 := by omega
                  rcases hC with rfl | rfl | rfl | rfl <;> simp [hMask]
                · rw [ite_eq_right hIn]
                  exact mem_write32_byte_outside (by rw [hO]; omega)
              have hBaseBytes : (bumped b g (s.heapCursor + sk1)).mem.bytes = b.mem.bytes := rfl
              have hBaseBytes0 : bBump0.mem.bytes = b.mem.bytes := rfl
              have hSk1Def : headerBytes + naturalLimbBytes * Lhi = sk1 := rfl
              rw [hSk1Def]
              change ((memG.write32 (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAllocationBytesOffset) (UInt32.ofNat sk1)).write32
                (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAux1Offset) (UInt32.ofNat Lhi)).bytes p = _
              unfold writeHeader32
              rw [hW32 _ headerAux1Offset _ (by decide),
                hW32 _ headerAllocationBytesOffset _ (by decide),
                hW32 _ headerAux3Offset _ (by decide),
                hW32 _ headerAux2Offset _ (by decide),
                hW32 _ headerAux1Offset _ (by decide),
                hW32 _ headerAux0Offset _ (by decide),
                hW32 _ headerAllocationBytesOffset _ (by decide),
                hW32 _ headerRefCountOffset _ (by decide),
                hW32 _ headerFlagsOffset _ (by decide),
                hW32 _ headerKindOffset _ (by decide)]
              by_cases h20 : s.heapCursor + headerAux1Offset ≤ p ∧ p < s.heapCursor + headerAux1Offset + 4
              · unfold headerAux1Offset at h20 ⊢
                rw [ite_eq_left h20,
                  ite_eq_right (by unfold headerAux3Offset; omega),
                  ite_eq_right (by unfold headerAux2Offset; omega),
                  ite_eq_left h20]
              · rw [ite_eq_right h20]
                by_cases h12 : s.heapCursor + headerAllocationBytesOffset ≤ p ∧ p < s.heapCursor + headerAllocationBytesOffset + 4
                · unfold headerAllocationBytesOffset at h12 ⊢
                  rw [ite_eq_left h12,
                    ite_eq_right (by unfold headerAux3Offset; omega),
                    ite_eq_right (by unfold headerAux2Offset; omega),
                    ite_eq_right h20,
                    ite_eq_right (by unfold headerAux0Offset; omega),
                    ite_eq_left h12]
                · rw [ite_eq_right h12, hBytesG, hHdr3 p hLo hHi]
                  unfold writeHeader32
                  rw [hW32 _ headerAux3Offset _ (by decide),
                    hW32 _ headerAux2Offset _ (by decide),
                    hW32 _ headerAux1Offset _ (by decide),
                    hW32 _ headerAux0Offset _ (by decide),
                    hW32 _ headerAllocationBytesOffset _ (by decide),
                    hW32 _ headerRefCountOffset _ (by decide),
                    hW32 _ headerFlagsOffset _ (by decide),
                    hW32 _ headerKindOffset _ (by decide)]
                  simp only [ite_eq_right h20, ite_eq_right h12, hBaseBytes, hBaseBytes0]; rfl
            have hOutFinal : ∀ p, p < addr.value ∨ addr.value + headerBytes + naturalLimbBytes * Lhi ≤ p →
                memFinal.bytes p = b1.mem.bytes p := fun p hp => by
              have hAddrEqS : addr.value = s.heapCursor := hAddrEq
              rw [hAddrEqS] at hp
              change ((memG.write32 (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAllocationBytesOffset) (UInt32.ofNat sk1)).write32
                (UInt32.ofNat s.heapCursor + UInt32.ofNat headerAux1Offset) (UInt32.ofNat Lhi)).bytes p = _
              rw [mem_write32_byte_outside (by rw [hAddrOff20]; unfold headerAux1Offset headerBytes naturalLimbBytes at *; omega)]
              rw [mem_write32_byte_outside (by rw [hAddrOff12]; unfold headerAllocationBytesOffset headerBytes naturalLimbBytes at *; omega)]
              rw [hBytesG, hB1Eq]
              exact hOut3 p (by rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold curMid sk headerBytes naturalLimbBytes at *; omega))
            have hInv0 : BufInv n R view start g a b wL x y Llo Lhi 0 addr.value Lhi { b1 with mem := memFinal } :=
              .mode0 s' rest' addr b1 (.inl hLenHi) Lhi hLenHi.symm hAllocIn hRelA
                (by omega) (by omega) hPgLeA hPgCapA
                (fun hBig => by
                  have hD := live_disj_of_alloc_addr hBlkL hBig hWhereA
                  unfold sk1 at hD
                  exact hD.elim (fun h1 => .inl (by omega)) (fun h2 => .inr h2))
                (fun _ _ _ _ => by rw [hB1Eq]; rfl)
                memFinal (by
                  rw [hB1Eq]
                  change memG.pages = max b.mem.pages (pagesFor (s.heapCursor + sk1))
                  rw [hPgG, hSumEq])
                hHdrFinal hOutFinal
            have hWordsPres : ∀ j, j < curWords →
                readWordAt memFinal addr.value j = readWordAt mem3 s.heapCursor j := fun j hj => by
              have hAddrEqS : addr.value = s.heapCursor := hAddrEq
              rw [hAddrEqS]
              unfold readWordAt Wasm.Mem.read32
              have hN : (UInt32.ofNat (s.heapCursor + headerBytes + 4 * j)).toNat = s.heapCursor + headerBytes + 4 * j :=
                UInt32.toNat_ofNat_of_lt' (by unfold curMid sk naturalLimbBytes at hFit0; omega)
              have hB : ∀ d, d < 4 → memFinal.bytes (s.heapCursor + headerBytes + 4 * j + d) =
                  mem3.bytes (s.heapCursor + headerBytes + 4 * j + d) := fun d hd => by
                rw [mem_write32_byte_outside (by rw [hAddrOff20]; unfold headerAux1Offset headerBytes; omega)]
                rw [mem_write32_byte_outside (by rw [hAddrOff12]; unfold headerAllocationBytesOffset headerBytes; omega)]
                rw [hBytesG]
              have hB0 := hB 0 (by omega); simp only [Nat.add_zero] at hB0
              rw [hN, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
            rw [hStFinalEq]
            exact hCont { b1 with mem := memFinal } l6 addr.value hSh6 hInv0 h6Mode
              (by rw [h6O pBuf (by decide), h5O pBuf (by decide), h4O pBuf (by decide),
                h3O pBuf (by decide), h2O pBuf (by decide), h1O pBuf (by decide), hGetV, hBufLoc, hAddrEq])
              (by rw [h6O pCapLimbs (by decide), h5O pCapLimbs (by decide), h4Cap])
              (by rw [h6O pCapWords (by decide), h5CW]) hWordsPres
              (fun k hk => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
                obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := hk
                rw [h6O k hn6, h5O k hn5, h4O k hn4, h3O k hn1, h2O k hn2, h1O k hn1, hGetV])
          · -- Contradiction: we have `hFit1` and `hRoom1`!
            rw [hAlHi] at hNoFitA
            have hSumEq : s.heapCursor + sk1 = curMid + 8 := by unfold curMid sk sk1 naturalLimbBytes; omega
            change UInt32.size ≤ s.heapCursor + sk1 ∨
              (b.mem.pages < pagesFor (s.heapCursor + sk1) ∧ b.memoryCap n 0 < pagesFor (s.heapCursor + sk1)) at hNoFitA
            rw [hSumEq] at hNoFitA
            rcases hNoFitA with hW | ⟨_, hC⟩ <;> omega
        -- Now handle the `memory.size < pagesFor (curMid + 8)` branch!
        have hCapEq3 : ({ bBump0 with mem := mem3 } : Store Unit).memoryCap n 0 = b.memoryCap n 0 := rfl
        dsimp only [st3]
        apply Wasm.wp_iff_cons rfl
        by_cases hGrows : mem3.pages < pagesFor (curMid + 8)
        · have hLtPg : UInt32.ofNat mem3.pages < UInt32.ofNat (pagesFor (curMid + 8)) := by
            rw [UInt32.lt_iff_toNat_lt, hOldNat, hNeedNat]; exact hGrows
          have hGrown := ResidentAllocatorRel.mem_grow_to_pages mem3 (pagesFor (curMid + 8)) (b.memoryCap n 0)
            (Nat.le_of_lt hGrows) (by change _ < 4294967296; omega) hRoom1
          rw [UInt32.ofNat_sub (Nat.le_of_lt hGrows)] at hGrown
          have hNotMax : ¬ (UInt32.ofNat mem3.pages = 4294967295) := fun hE => by
            have := congrArg UInt32.toNat hE; rw [hOldNat] at this; change _ = 4294967295 at this; omega
          rw [ite_eq_left hLtPg, ite_eq_left (by decide)]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_localGet_cons]; simp only [hGetV, h3A]
          rw [Wasm.wp_memorySize_cons, inst.memory32, Wasm.sizeValue_false]; dsimp only
          rw [Wasm.wp_sub_cons]; dsimp only
          rw [Wasm.wp_memoryGrow_cons]; dsimp only
          rw [hCapEq3, hGrown]; dsimp only
          rw [Wasm.wp_const_cons, Wasm.wp_eq_cons]; dsimp only
          rw [ite_eq_right hNotMax]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide), Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hMaxEq : pagesFor (curMid + 8) = max b.mem.pages (pagesFor (curMid + 8)) := by
            have : b.mem.pages ≤ pagesFor (curMid + 8) := Nat.le_trans hPgGe3 (Nat.le_of_lt hGrows)
            exact (Nat.max_eq_right this).symm
          refine Wasm.wp.conseq (fun c hc => ?_) (hAfterGrow { mem3 with pages := pagesFor (curMid + 8) } hMaxEq rfl)
          cases c with
          | Fallthrough st' s' => simpa only [Wasm.wp_localGet_cons, hGetV, List.cons_append, List.nil_append] using hc
          | Break k st' s' =>
            cases k with
            | zero => simpa only [Wasm.wp_localGet_cons, hGetV, List.cons_append, List.nil_append] using hc
            | succ k => exact hc
          | _ => exact hc
        · have hGePg : ¬ (UInt32.ofNat mem3.pages < UInt32.ofNat (pagesFor (curMid + 8))) := by
            rw [UInt32.lt_iff_toNat_lt, hOldNat, hNeedNat]; exact hGrows
          rw [ite_eq_right hGePg, ite_eq_right (by decide), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hMaxEq : mem3.pages = max b.mem.pages (pagesFor (curMid + 8)) := by
            have hPgMono : pagesFor curMid ≤ pagesFor (curMid + 8) := by
              unfold pagesFor
              have hDiv := Nat.div_le_div_right (c := wasmPageBytes) (by omega : curMid - 1 ≤ curMid + 8 - 1)
              omega
            have hLe1 : pagesFor (curMid + 8) ≤ mem3.pages := Nat.le_of_not_lt hGrows
            rw [hMP3] at hLe1 ⊢
            by_cases hCmp : b.mem.pages ≤ pagesFor curMid
            · rw [Nat.max_eq_right hCmp] at hLe1 ⊢
              rw [Nat.max_eq_right (Nat.le_trans hCmp hPgMono)]; omega
            · rw [Nat.max_eq_left (Nat.le_of_not_le hCmp)] at hLe1 ⊢
              exact (Nat.max_eq_left hLe1).symm
          refine Wasm.wp.conseq (fun c hc => ?_) (hAfterGrow mem3 hMaxEq rfl)
          cases c with
          | Fallthrough st' s' => simpa only [Wasm.wp_localGet_cons, hGetV, List.cons_append, List.nil_append] using hc
          | Break k st' s' =>
            cases k with
            | zero => simpa only [Wasm.wp_localGet_cons, hGetV, List.cons_append, List.nil_append] using hc
            | succ k => exact hc
          | _ => exact hc
      · -- Grow OOM (`b.memoryCap n 0 < pagesFor (curMid + 8)`)!
        have hCapEq3 : ({ bBump0 with mem := mem3 } : Store Unit).memoryCap n 0 = b.memoryCap n 0 := rfl
        have hCapLt : b.memoryCap n 0 < pagesFor (curMid + 8) := by omega
        have hGrows : mem3.pages < pagesFor (curMid + 8) := Nat.lt_of_le_of_lt hPgCap3 hCapLt
        have hLtPg : UInt32.ofNat mem3.pages < UInt32.ofNat (pagesFor (curMid + 8)) := by
          rw [UInt32.lt_iff_toNat_lt, hOldNat, hNeedNat]; exact hGrows
        have hGrowFail : mem3.grow (UInt32.ofNat (pagesFor (curMid + 8)) - UInt32.ofNat mem3.pages) (b.memoryCap n 0) = none := by
          rw [← UInt32.ofNat_sub (Nat.le_of_lt hGrows), Wasm.Mem.grow, UInt32.toNat_ofNat_of_lt' (by omega)]
          exact ite_eq_right (by change ¬ (mem3.pages + (pagesFor (curMid + 8) - mem3.pages) ≤ b.memoryCap n 0); omega)
        dsimp only [st3]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left hLtPg, ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, hGetV, h3A, Wasm.wp_memorySize_cons, inst.memory32, Wasm.sizeValue_false,
          Wasm.wp_sub_cons, Wasm.wp_memoryGrow_cons, hCapEq3, hGrowFail, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide), ite_eq_left (by decide)]
        obtain ⟨aMid, hRelMid⟩ := hMidRel
        exact Wasm.wp.conseq (fun c hc => by cases c <;> first | exact hLift _ hc | cases hc)
          (wp_powPost_oomCall (rest := []) hOomTrap3
            (.inr ⟨by rw [hAlHi]; exact hNo1,
              .inr ⟨Nat.lt_of_le_of_lt (alloc.cap rel) (by rw [hAlHi, ← hSk1Eq]; exact hCapLt),
                by rw [hAlHi, ← hSk1Eq]; exact hCapLt⟩⟩)
            (hCutOom hRelMid) hViewOom3)

private theorem u64_pack_bytes_extract (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let v : UInt64 := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    v.toUInt8 = b0 ∧ (v >>> 8).toUInt8 = b1 ∧ (v >>> 16).toUInt8 = b2 ∧ (v >>> 24).toUInt8 = b3 ∧
    (v >>> 32).toUInt8 = b4 ∧ (v >>> 40).toUInt8 = b5 ∧ (v >>> 48).toUInt8 = b6 ∧ (v >>> 56).toUInt8 = b7 := by
  dsimp only
  have hTB : ∀ (b : UInt8) (s : UInt64) (i : Nat), s.toNat < 64 → i < 64 →
      (b.toUInt64 <<< s).toNat.testBit i =
        (decide (s.toNat ≤ i) && decide (i < s.toNat + 8) && b.toNat.testBit (i - s.toNat)) := by
    intro b s i hs hi
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hs, UInt8.toNat_toUInt64]
    change ((b.toNat <<< s.toNat) % 2 ^ 64).testBit i = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h1 : s.toNat ≤ i
    · by_cases h2 : i < s.toNat + 8
      · simp [hi, h1, h2]
      · simp only [hi, h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_and]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [hi, h1]
  have hTB0 : ∀ (b : UInt8) (i : Nat), i < 64 →
      b.toUInt64.toNat.testBit i = (decide (i < 8) && b.toNat.testBit i) := by
    intro b i hi
    rw [UInt8.toNat_toUInt64]
    by_cases h2 : i < 8
    · simp [h2]
    · simp only [h2, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hBit : ∀ (v s : UInt64) (bk : UInt8), s.toNat < 64 →
      (∀ i < 8, v.toNat.testBit (s.toNat + i) = bk.toNat.testBit i) →
      (v >>> s).toUInt8 = bk := by
    intro v s bk hs h
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 8
    · rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hs]
      change ((v.toNat >>> s.toNat) % 2 ^ 8).testBit i = _
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp only [hi, decide_true, Bool.true_and]
      exact h i hi
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bk.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
  have hBit0 : ∀ (v : UInt64) (bk : UInt8),
      (∀ i < 8, v.toNat.testBit i = bk.toNat.testBit i) →
      v.toUInt8 = bk := by
    intro v bk h
    have hSh : v >>> (0 : UInt64) = v := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_shiftRight]; simp
    rw [← hSh]
    exact hBit v 0 bk (by decide) fun i hi => by simpa using h i hi
  have hAll : ∀ (k : Nat), k < 64 →
      (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) |||
        (b3.toUInt64 <<< 24) ||| (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
        (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)).toNat.testBit k =
      ((decide (k < 8) && b0.toNat.testBit k) ||
       (decide (8 ≤ k) && decide (k < 16) && b1.toNat.testBit (k - 8)) ||
       (decide (16 ≤ k) && decide (k < 24) && b2.toNat.testBit (k - 16)) ||
       (decide (24 ≤ k) && decide (k < 32) && b3.toNat.testBit (k - 24)) ||
       (decide (32 ≤ k) && decide (k < 40) && b4.toNat.testBit (k - 32)) ||
       (decide (40 ≤ k) && decide (k < 48) && b5.toNat.testBit (k - 40)) ||
       (decide (48 ≤ k) && decide (k < 56) && b6.toNat.testBit (k - 48)) ||
       (decide (56 ≤ k) && decide (k < 64) && b7.toNat.testBit (k - 56))) := fun k hk => by
    simp only [UInt64.toNat_or, Nat.testBit_or,
      hTB0 b0 k hk, hTB b1 8 k (by decide) hk, hTB b2 16 k (by decide) hk,
      hTB b3 24 k (by decide) hk, hTB b4 32 k (by decide) hk, hTB b5 40 k (by decide) hk,
      hTB b6 48 k (by decide) hk, hTB b7 56 k (by decide) hk]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hBit0 _ b0 fun i hi => by
      rw [hAll i (by omega)]
      simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
  · exact hBit _ 8 b1 (by decide) fun i hi => by
      change _ = _; rw [show (8 : UInt64).toNat = 8 by decide, hAll (8 + i) (by omega)]
      simp [show ¬(8 + i < 8) by omega, show 8 ≤ 8 + i by omega, show 8 + i < 16 by omega,
        show ¬(16 ≤ 8 + i) by omega, show ¬(24 ≤ 8 + i) by omega, show ¬(32 ≤ 8 + i) by omega,
        show ¬(40 ≤ 8 + i) by omega, show ¬(48 ≤ 8 + i) by omega, show ¬(56 ≤ 8 + i) by omega]
  · exact hBit _ 16 b2 (by decide) fun i hi => by
      rw [show (16 : UInt64).toNat = 16 by decide, hAll (16 + i) (by omega)]
      simp [show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega, show 16 ≤ 16 + i by omega,
        show 16 + i < 24 by omega, show ¬(24 ≤ 16 + i) by omega, show ¬(32 ≤ 16 + i) by omega,
        show ¬(40 ≤ 16 + i) by omega, show ¬(48 ≤ 16 + i) by omega, show ¬(56 ≤ 16 + i) by omega]
  · exact hBit _ 24 b3 (by decide) fun i hi => by
      rw [show (24 : UInt64).toNat = 24 by decide, hAll (24 + i) (by omega)]
      simp [show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega,
        show 24 ≤ 24 + i by omega, show 24 + i < 32 by omega, show ¬(32 ≤ 24 + i) by omega,
        show ¬(40 ≤ 24 + i) by omega, show ¬(48 ≤ 24 + i) by omega, show ¬(56 ≤ 24 + i) by omega]
  · exact hBit _ 32 b4 (by decide) fun i hi => by
      rw [show (32 : UInt64).toNat = 32 by decide, hAll (32 + i) (by omega)]
      simp [show ¬(32 + i < 8) by omega, show ¬(32 + i < 16) by omega, show ¬(32 + i < 24) by omega,
        show ¬(32 + i < 32) by omega, show 32 ≤ 32 + i by omega, show 32 + i < 40 by omega,
        show ¬(40 ≤ 32 + i) by omega, show ¬(48 ≤ 32 + i) by omega, show ¬(56 ≤ 32 + i) by omega]
  · exact hBit _ 40 b5 (by decide) fun i hi => by
      rw [show (40 : UInt64).toNat = 40 by decide, hAll (40 + i) (by omega)]
      simp [show ¬(40 + i < 8) by omega, show ¬(40 + i < 16) by omega, show ¬(40 + i < 24) by omega,
        show ¬(40 + i < 32) by omega, show ¬(40 + i < 40) by omega, show 40 ≤ 40 + i by omega,
        show 40 + i < 48 by omega, show ¬(48 ≤ 40 + i) by omega, show ¬(56 ≤ 40 + i) by omega]
  · exact hBit _ 48 b6 (by decide) fun i hi => by
      rw [show (48 : UInt64).toNat = 48 by decide, hAll (48 + i) (by omega)]
      simp [show ¬(48 + i < 8) by omega, show ¬(48 + i < 16) by omega, show ¬(48 + i < 24) by omega,
        show ¬(48 + i < 32) by omega, show ¬(48 + i < 40) by omega, show ¬(48 + i < 48) by omega,
        show 48 ≤ 48 + i by omega, show 48 + i < 56 by omega, show ¬(56 ≤ 48 + i) by omega]
  · exact hBit _ 56 b7 (by decide) fun i hi => by
      rw [show (56 : UInt64).toNat = 56 by decide, hAll (56 + i) (by omega)]
      simp [show ¬(56 + i < 8) by omega, show ¬(56 + i < 16) by omega, show ¬(56 + i < 24) by omega,
        show ¬(56 + i < 32) by omega, show ¬(56 + i < 40) by omega, show ¬(56 + i < 48) by omega,
        show ¬(56 + i < 56) by omega, show 56 ≤ 56 + i by omega, show 56 + i < 64 by omega]

/-- Helper: 64-bit limb copy loop (`load64`/`store64`), copying `count` limbs from `srcAddr` to `dstAddr`
(used by BOTH Mode 1 `L = Llo` in `powFinalize` and `exp64 = 1` in `powGeneric`). -/
private theorem wp_powCopyLimbs {n : Wasm.Module} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {st : Store Unit} {loc : Wasm.Locals} {srcSlot dstSlot cntSlot srcAddr dstAddr count : Nat}
    (hSh : PowShape loc)
    (hSrcNe : srcSlot ≠ pAux) (hDstNe : dstSlot ≠ pAux) (hCntNe : cntSlot ≠ pAux)
    (hSrc : loc.get srcSlot = some (.i32 (UInt32.ofNat srcAddr)))
    (hDst : loc.get dstSlot = some (.i32 (UInt32.ofNat dstAddr)))
    (hCnt : loc.get cntSlot = some (.i32 (UInt32.ofNat count)))
    (hAux0 : loc.get pAux = some (.i32 0))
    (hSrcFit : srcAddr + headerBytes + naturalLimbBytes * count ≤ UInt32.size)
    (hSrcIn : srcAddr + headerBytes + naturalLimbBytes * count ≤ st.mem.pages * wasmPageBytes)
    (hDstFit : dstAddr + headerBytes + naturalLimbBytes * count ≤ UInt32.size)
    (hDstIn : dstAddr + headerBytes + naturalLimbBytes * count ≤ st.mem.pages * wasmPageBytes)
    (hDisj : srcAddr + headerBytes + naturalLimbBytes * count ≤ dstAddr + headerBytes ∨
             dstAddr + headerBytes + naturalLimbBytes * count ≤ srcAddr + headerBytes)
    (hCntLt : count < UInt32.size)
    (hCont : ∀ (mem' : Wasm.Mem) (loc' : Wasm.Locals),
      PowShape loc' →
      mem'.pages = st.mem.pages →
      (∀ p, p < dstAddr + headerBytes ∨ dstAddr + headerBytes + naturalLimbBytes * count ≤ p →
        mem'.bytes p = st.mem.bytes p) →
      (∀ i, i < count →
        ∀ d, d < 8 → mem'.bytes (dstAddr + headerBytes + 8 * i + d) =
          st.mem.bytes (srcAddr + headerBytes + 8 * i + d)) →
      (∀ k, k ≠ pAux → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { st with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (.loop 0 0 [
        .localGet pAux, .localGet cntSlot, .ltU,
        .iff 0 0 (powLimbAddrProg dstSlot pAux ++ powLimbAddrProg srcSlot pAux ++ [
          .load64 0, .store64 0,
          .localGet pAux, .const 1, .add, .localSet pAux,
          .br 1]) []] :: rest) Q st { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hLimbAddr : ∀ (base idx : Nat), base + headerBytes + 8 * idx + 8 ≤ UInt32.size →
      (UInt32.ofNat idx <<< (3 % 32)) + (UInt32.ofNat headerBytes + UInt32.ofNat base) =
      UInt32.ofNat (base + headerBytes + 8 * idx) := fun base idx hF => by
    apply UInt32.toNat_inj.mp
    have hShl : (UInt32.ofNat idx <<< (3 % 32)).toNat = 8 * idx := by
      change (UInt32.ofNat idx <<< (3 : UInt32)).toNat = 8 * idx
      rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega)]; simp [Nat.shiftLeft_eq]; omega
    rw [UInt32.toNat_add, UInt32.toNat_add, hShl,
      UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at *; omega),
      UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at *; omega),
      UInt32.toNat_ofNat_of_lt' (by omega),
      Nat.mod_eq_of_lt (by unfold headerBytes at *; omega),
      Nat.mod_eq_of_lt (by unfold headerBytes at *; omega)]; omega
  let Inv : Wasm.AssertionF Unit := fun stC lC =>
    lC.values = [] ∧ PowShape lC ∧
    (∀ k, k ≠ pAux → lC.get k = loc.get k) ∧
    ∃ (memC : Wasm.Mem) (i : Nat),
      stC = { st with mem := memC } ∧
      memC.pages = st.mem.pages ∧
      (∀ p, p < dstAddr + headerBytes ∨ dstAddr + headerBytes + naturalLimbBytes * count ≤ p →
        memC.bytes p = st.mem.bytes p) ∧
      i ≤ count ∧
      lC.get pAux = some (.i32 (UInt32.ofNat i)) ∧
      (∀ j, j < i → ∀ d, d < 8 →
        memC.bytes (dstAddr + headerBytes + 8 * j + d) =
          st.mem.bytes (srcAddr + headerBytes + 8 * j + d))
  let V : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lC =>
    match lC.get pAux with
    | some (.i32 w) => count - w.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv V
    ⟨rfl, hSh, fun _ _ => rfl, st.mem, 0, by cases st; rfl, rfl, fun _ _ => rfl,
      Nat.zero_le _, hAux0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rintro stC lC ⟨hVals, hShC, hKeepC, memC, i, hStC, hPg, hFrC, hiLe, hIAux, hCopied⟩
  subst stC
  have hLC : lC = { lC with values := [] } := by cases lC; simp at hVals; subst hVals; rfl
  rw [hLC]
  have hILt32 : i < UInt32.size := Nat.lt_of_le_of_lt hiLe hCntLt
  simp only [Wasm.wp_localGet_cons, hGetV, hIAux, hKeepC cntSlot hCntNe, hCnt, Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hi : i < count
  · have hSrcLt : srcAddr + headerBytes + 8 * i < UInt32.size := by unfold naturalLimbBytes at hSrcFit; omega
    have hDstLt : dstAddr + headerBytes + 8 * i < UInt32.size := by unfold naturalLimbBytes at hDstFit; omega
    have hLtW : UInt32.ofNat i < UInt32.ofNat count := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hCntLt]; exact hi
    have hSrcInI : ¬ (memC.pages * 65536 < (UInt32.ofNat (srcAddr + headerBytes + 8 * i)).toNat + 8) := by
      clear hKeepC hFrC hCopied hLC hVals
      rw [hPg, UInt32.toNat_ofNat_of_lt' hSrcLt]
      unfold wasmPageBytes naturalLimbBytes at hSrcIn; omega
    have hDstInI : ¬ (memC.pages * 65536 < (UInt32.ofNat (dstAddr + headerBytes + 8 * i)).toNat + 8) := by
      clear hSrcInI hKeepC hFrC hCopied hLC hVals
      rw [hPg, UInt32.toNat_ofNat_of_lt' hDstLt]
      unfold wasmPageBytes naturalLimbBytes at hDstIn; omega
    have hSrcBytes : ∀ d, d < 8 → memC.bytes (srcAddr + headerBytes + 8 * i + d) =
        st.mem.bytes (srcAddr + headerBytes + 8 * i + d) := fun d hd =>
      hFrC _ (by unfold naturalLimbBytes at *; exact hDisj.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))
    have hAddI : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hSrcW := hLimbAddr srcAddr i (by unfold naturalLimbBytes at hSrcFit; omega)
    have hDstW := hLimbAddr dstAddr i (by unfold naturalLimbBytes at hDstFit; omega)
    rw [ite_eq_left hLtW, ite_eq_left (by decide)]
    simp only [List.take_zero, List.drop_zero,
      powLimbAddrProg, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, hGetV, hKeepC dstSlot hDstNe, hDst, hKeepC srcSlot hSrcNe, hSrc,
      hIAux, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons,
      hDstW, hSrcW, Wasm.wp_load64_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
      ite_eq_right hSrcInI, Wasm.wp_store64_cons, ite_eq_right hDstInI, hAddI]
    refine wp_set_pow hShC (by decide) fun lN hShN hNAux hNO => ?_
    rw [Wasm.wp_br_cons]
    have hSrcN : (UInt32.ofNat (srcAddr + headerBytes + 8 * i)).toNat = srcAddr + headerBytes + 8 * i :=
      UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hSrcFit; omega)
    have hDstN : (UInt32.ofNat (dstAddr + headerBytes + 8 * i)).toNat = dstAddr + headerBytes + 8 * i :=
      UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hDstFit; omega)
    refine ⟨⟨rfl, hShN,
      fun k hk => (hNO k hk).trans (hKeepC k hk),
      memC.write64 (UInt32.ofNat (dstAddr + headerBytes + 8 * i)) (memC.read64 (UInt32.ofNat (srcAddr + headerBytes + 8 * i))),
      i + 1, rfl, hPg,
      fun p hp => (mem_write64_byte_outside (by
        rw [hDstN]; unfold naturalLimbBytes at *; exact hp.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))).trans (hFrC p hp),
      by omega, hNAux, fun j hj d hd => ?_⟩, ?_⟩
    · by_cases hEq : j = i
      · subst hEq
        have hRW := u64_pack_bytes_extract
          (memC.bytes (srcAddr + headerBytes + 8 * j))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 1))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 2))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 3))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 4))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 5))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 6))
          (memC.bytes (srcAddr + headerBytes + 8 * j + 7))
        have hMask : ∀ x : UInt8, x &&& 255 = x := by decide
        have hCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
        unfold Wasm.Mem.write64 Wasm.Mem.read64
        simp only [hDstN, hSrcN]
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [hMask] using hRW.1.trans (hSrcBytes 0 (by omega))
        · simpa [hMask] using hRW.2.1.trans (hSrcBytes 1 (by omega))
        · simpa [hMask] using hRW.2.2.1.trans (hSrcBytes 2 (by omega))
        · simpa [hMask] using hRW.2.2.2.1.trans (hSrcBytes 3 (by omega))
        · simpa [hMask] using hRW.2.2.2.2.1.trans (hSrcBytes 4 (by omega))
        · simpa [hMask] using hRW.2.2.2.2.2.1.trans (hSrcBytes 5 (by omega))
        · simpa [hMask] using hRW.2.2.2.2.2.2.1.trans (hSrcBytes 6 (by omega))
        · simpa [hMask] using hRW.2.2.2.2.2.2.2.trans (hSrcBytes 7 (by omega))
      · rw [mem_write64_byte_outside (by rw [hDstN]; omega)]
        exact hCopied j (by omega) d hd
    · simp only [V, hGetV, hNAux, hIAux, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega : i + 1 < UInt32.size)]; omega
  · have hGeW : ¬ (UInt32.ofNat i < UInt32.ofNat count) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hCntLt]; omega
    rw [ite_eq_right hGeW, ite_eq_right (by decide), Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hiEq : i = count := by omega
    subst i
    exact hCont memC lC hShC hPg hFrC hCopied hKeepC

/-- `wp_powFinalize`: pads odd trailing word to 0, commits/copies Modes 0..3 into the exact
canonical `Natural` block matching `allocateIn (allocateNatural · (x ^ y))`, and closes `PowPost`! -/
theorem wp_powFinalize {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs curWords : Nat}
    (alloc : Allocating n R view full ends start g)
    (hViewGrow : ∀ {b'}, b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (hCutOom : ∀ {a' b'}, R a' b' →
      cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore b' g oomFrontierMark))
    (inst : PowCoreInstalled sm n g)
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hLarge : maxImmediatePayload < x ^ y)
    (hLloPos : 1 ≤ Llo) (hLoLe : Llo ≤ (naturalLimbs (x ^ y)).length)
    (hHiGe : (naturalLimbs (x ^ y)).length ≤ Lhi) (hStr : Lhi ≤ Llo + 1)
    (hHiBnd : Lhi ≤ 536870907)
    (hCurPos : 1 ≤ curWords) (hCurLeCap : curWords ≤ 2 * capLimbs)
    (hVal : wordsValue (readWordAt curSt.mem bufAddr) curWords = x ^ y)
    (hTopNz : readWordAt curSt.mem bufAddr (curWords - 1) ≠ 0)
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hSh : PowShape loc)
    (hModeLoc : loc.get pMode = some (.i32 (UInt32.ofNat mode)))
    (hBufLoc : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hLoLoc : loc.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)))
    (hHiLoc : loc.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)))
    (hCurLoc : loc.get pCurWords = some (.i32 (UInt32.ofNat curWords))) :
    Wasm.wp n (powFinalizeProg inst.bigAllocIdx ++ rest)
      (PowPost n R view cut g a b x y) curSt { loc with values := [] } {} := by
  set s := a.host.runtime.heap
  set L := (curWords + 1) / 2
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  obtain ⟨hBufFit, hBufIn, hCapBnd, _, _⟩ := hInv.facts hMem hRepL hHiBnd (by omega)
  have hLPos : 1 ≤ L := by unfold L; omega
  have hLleCap : L ≤ capLimbs := by unfold L; omega
  have h2Lge : curWords ≤ 2 * L := by unfold L; omega
  have hSetEqClear : ∀ s' rest', setHeap (clearFailure (clearFailure a)) s' rest' =
      setHeap (clearFailure a) s' rest' := fun _ _ => rfl
  -- Step 1: after optional odd-word zeroing, we reach a state `{ curSt with mem := mem1 }` with
  -- `wordsValue (readWordAt mem1 bufAddr) (2 * L) = x ^ y`, top limb nonzero, and `BufInv` preserved!
  have hAfterPad : ∀ (st1 : Store Unit),
      BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs st1 →
      wordsValue (readWordAt st1.mem bufAddr) (2 * L) = x ^ y →
      (readWordAt st1.mem bufAddr (2 * L - 2) ≠ 0 ∨ readWordAt st1.mem bufAddr (2 * L - 1) ≠ 0) →
      Wasm.wp n ([.localGet pMode, .const 1, .eq,
        .iff 0 0 [
          .localGet pCurWords, .const 1, .add, .const 1, .shrU, .localSet pAux,
          .localGet pAux, .localGet pHiLimbs, .eq,
          .iff 0 0
            [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
             .localGet pHiLimbs, .call inst.bigAllocIdx, .localSet pRaw]
            [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
             .localGet pLoLimbs, .call inst.bigAllocIdx, .localSet pRaw,
             .const 0, .localSet pAux,
             .loop 0 0 [
               .localGet pAux, .localGet pLoLimbs, .ltU,
               .iff 0 0 (powLimbAddrProg pRaw pAux ++ powLimbAddrProg pBuf pAux ++ [
                 .load64 0, .store64 0,
                 .localGet pAux, .const 1, .add, .localSet pAux,
                 .br 1]) []]]]
          [.localGet pMode, .const 2, .eq,
           .iff 0 0
             [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
              .localGet pLoLimbs, .call inst.bigAllocIdx, .localSet pRaw]
             [.localGet pBuf, .localSet pRaw]],
        .localGet pRaw, .extendUI32, .wrapI64, .ret] ++ rest)
        (PowPost n R view cut g a b x y) st1 { loc with values := [] } {} := by
    intro st1 hInv1 hVal1 hTop1
    have hLenL : (naturalLimbs (x ^ y)).length = L := by
      have := naturalLimbs_of_wordsValue hLPos hVal1 hTop1
      rw [this, wordsToLimbs_length]
    have hAlL : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) =
        headerBytes + naturalLimbBytes * L := by
      rw [hLenL]; unfold align8 headerBytes naturalLimbBytes; omega
    have hRetId : ∀ w : UInt32, (UInt64.ofNat w.toNat).toUInt32 = w := fun w => by
      apply UInt32.toNat_inj.mp
      have hwLt : w.toNat < 4294967296 := w.toNat_lt
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by change w.toNat < 18446744073709551616; omega)]
      exact Nat.mod_eq_of_lt w.toNat_lt
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hModeLoc,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    cases hInv1 with
    | mode0 s' rest' addr b1 _ _ hCapEq hAllocIn hRel' hFit0 _ _ _ _ _ memF hMPF hHdrF hOutF =>
      -- Mode 0: `capLimbs = L`, `memF = writeNaturalBytes b1.mem addr (x ^ y)`!
      have hCapL : capLimbs = L := hCapEq.trans hLenL
      subst hCapL
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hModeLoc, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hBufLoc]
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1Raw h1O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      simp only [Wasm.wp_localGet_cons, hGetV, h1Raw, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
        hRetId, Wasm.wp_ret_cons, PowPost]
      have hMemEq := mem_eq_writeNaturalBytes_of_words hMPF hLPos (by omega) hVal1 hTop1 hHdrF hOutF
      rw [hMemEq]
      exact ⟨s', rest', addr, hAllocIn, hRel', rfl⟩
    | mode1 cand1 rest1 hStr1 hTake1 hCand1Mem hCand1Sz hFit1 hIn1 _ memF hMPF hOutF =>
      -- Mode 1: `L = Lhi` (pop `cand1` in-place) or `L = Llo` (alloc `Llo` & copy `Llo` limbs from `cand1`)!
      rw [ite_eq_left (by decide), ite_eq_left (by decide)]
      have hDiv2 : ((1 : UInt32) + UInt32.ofNat curWords) >>> (1 % 32) = UInt32.ofNat L := by
        apply UInt32.toNat_inj.mp
        have hAdd1 : ((1 : UInt32) + UInt32.ofNat curWords).toNat = curWords + 1 := by
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega
        change (((1 : UInt32) + UInt32.ofNat curWords) >>> (1 : UInt32)).toNat = (UInt32.ofNat L).toNat
        rw [UInt32.toNat_shiftRight, hAdd1, UInt32.toNat_ofNat_of_lt' (by unfold L; omega)]
        simp [L, Nat.shiftRight_eq_div_pow]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hCurLoc, Wasm.wp_const_cons, Wasm.wp_add_cons,
        Wasm.wp_shrU_cons, hDiv2]
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1A h1O => ?_
      simp only [Wasm.wp_localGet_cons, hGetV, h1A, h1O pHiLimbs (by decide), hHiLoc, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      have hRelF : R (clearFailure a) { b with mem := memF } :=
        store_preserve_dead_payload alloc rel hCand1Mem hMPF
          (fun p hp => hOutF p (by rw [hCand1Sz] at hp; exact hp.elim .inl (fun h => .inr (by omega))))
      by_cases hEqHi : L = Lhi
      · -- Mode 1a (`L = Lhi`): pop `cand1` in-place via `bigAllocate Lhi`!
        have hEqW : UInt32.ofNat L = UInt32.ofNat Lhi := by rw [hEqHi]
        rw [ite_eq_left hEqW, ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h1O pHiLimbs (by decide), hHiLoc]
        have hDisp := natural_allocBlock_dispatch alloc hRelF inst.allocAdapted hAllocNotImp hAllocFound
          inst.memory32 hLarge (by omega)
        rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFitA, hInA, _, _, _, _, _, hAllocRuns, hRelA⟩ |
          ⟨hNoTake, _, _, _, _⟩
        · rw [hAlL, hEqHi] at hAllocRuns hFitA hInA
          -- Since `takeExact s.released (32 + 8*Lhi) = some (cand1, rest1)`, `addr = cand1.address`!
          have svF := alloc.store hRelF
          obtain ⟨_, _, _, _, _, _, _, _, _, hReuseRuns⟩ := allocBlock_storeView_reuse svF
            (Nat.le_trans alloc.startBase (alloc.startLe hRelF)) inst.allocAdapted hAllocNotImp hAllocFound hTake1
          obtain ⟨_, _, ⟨_, hV1⟩, ⟨_, hV2⟩⟩ := terminatesWith_det hAllocRuns hReuseRuns
          have hAddrEq : addr.value = cand1.address.value := by
            have hW : UInt32.ofNat addr.value = UInt32.ofNat cand1.address.value := by
              rw [hV1] at hV2; exact Value.i32.inj (List.cons.inj hV2).1
            have hE := congrArg UInt32.toNat hW
            rwa [UInt32.toNat_ofNat_of_lt' addr.isLt, UInt32.toNat_ofNat_of_lt' cand1.address.isLt] at hE
          have hCand1Pres := allocBlock_preserves_dead_payload alloc hRelF inst.allocAdapted
            hAllocNotImp hAllocFound inst.memory32 (by unfold headerBytes naturalLimbBytes; omega)
            (by unfold headerBytes naturalLimbBytes; omega) (by unfold headerBytes naturalLimbBytes; omega)
            hAllocRuns hCand1Mem
          have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
            inst.bigAllocAdapted inst.bigAllocAt (by omega : Lhi < 536870908)
            hAllocRuns (by unfold headerBytes naturalLimbBytes at hInA; unfold headerBytes; rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega)
          refine Wasm.wp_call_tw hBigRuns ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Raw h2O => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          simp only [Wasm.wp_localGet_cons, hGetV, h2Raw, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
            hRetId, Wasm.wp_ret_cons, PowPost]
          set memHdr := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
            bigNaturalMarker (UInt32.ofNat Lhi) (UInt32.ofNat (headerBytes + naturalLimbBytes * Lhi))
          have hWordsHdr : ∀ j, j < 2 * Lhi → readWordAt memHdr addr.value j = readWordAt memF cand1.address.value j := by
            intro j hj
            unfold readWordAt Wasm.Mem.read32
            have hN : (UInt32.ofNat (addr.value + headerBytes + 4 * j)).toNat = cand1.address.value + headerBytes + 4 * j := by
              rw [hAddrEq, UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)]
            have hNC : (UInt32.ofNat (cand1.address.value + headerBytes + 4 * j)).toNat = cand1.address.value + headerBytes + 4 * j :=
              UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)
            have hB : ∀ d, d < 4 → memHdr.bytes (cand1.address.value + headerBytes + 4 * j + d) =
                memF.bytes (cand1.address.value + headerBytes + 4 * j + d) := fun d hd => by
              have h1 := writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value)
                ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat Lhi)
                (UInt32.ofNat (headerBytes + naturalLimbBytes * Lhi)) (cand1.address.value + headerBytes + 4 * j + d)
                (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
                (.inr (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, hAddrEq]; omega))
              exact h1.trans (hCand1Pres _ (by omega) (by rw [hCand1Sz]; unfold naturalLimbBytes; omega))
            have hB0 := hB 0 (by omega); simp only [Nat.add_zero] at hB0
            rw [hN, hNC, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
          have hValHdr : wordsValue (readWordAt memHdr addr.value) (2 * Lhi) = x ^ y := by
            have hEqW' : wordsValue (readWordAt memHdr addr.value) (2 * Lhi) =
                wordsValue (readWordAt memF cand1.address.value) (2 * Lhi) :=
              wordsValue_congr fun j hj => hWordsHdr j hj
            rw [hEqW', ← hEqHi]; exact hVal1
          have hTopHdr : readWordAt memHdr addr.value (2 * Lhi - 2) ≠ 0 ∨
              readWordAt memHdr addr.value (2 * Lhi - 1) ≠ 0 := by
            rw [hWordsHdr (2 * Lhi - 2) (by omega), hWordsHdr (2 * Lhi - 1) (by omega), ← hEqHi]; exact hTop1
          have hMemEq := mem_eq_writeNaturalBytes_of_words (mem := memHdr) (baseMem := b1.mem) (bufAddr := addr.value)
            (L := Lhi) (v := x ^ y) (writeHeader32_pages ..) (by omega) (by omega) hValHdr hTopHdr
            (fun _ _ _ => rfl) (fun p hp => writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega)))
          rw [hMemEq]
          exact ⟨s', rest', addr, hAllocIn, by simpa [hSetEqClear] using hRelA, rfl⟩
        · change ReleasedBlockIndex.takeExact s.released _ = none at hNoTake
          rw [hAlL, hEqHi, hTake1] at hNoTake; cases hNoTake
      · -- Mode 1b (`L = Llo`): allocate `Llo` limbs and copy `Llo` 64-bit limbs from `cand1` to `raw`!
        have hEqLo : L = Llo := by omega
        have hNeW : ¬ (UInt32.ofNat L = UInt32.ofNat Lhi) := by
          intro hE
          have := congrArg UInt32.toNat hE
          rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this; omega
        rw [ite_eq_right hNeW, ite_eq_right (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h1O pLoLimbs (by decide), hLoLoc]
        have hDisp := natural_allocBlock_dispatch alloc hRelF inst.allocAdapted hAllocNotImp hAllocFound
          inst.memory32 hLarge (by omega)
        rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFitA, hInA, hPgLeA, _, _, hApartA, hWhereA, hAllocRuns, hRelA⟩ |
          ⟨hNoTake, hNoFit, hAllocOom, _, _⟩
        · rw [hAlL, hEqLo] at hAllocRuns hFitA hInA hApartA hWhereA
          -- `addr` is completely disjoint from `cand1` because `cand1.bytes = 32 + 8*Lhi ≠ 32 + 8*Llo`!
          have hAddrNeC1 : cand1.address.value ≠ addr.value := by
            intro hEqA
            rcases hWhereA with hBump | ⟨blk, hBM, hBA, hBS⟩
            · have hLim := ((alloc.store rel).lists.dead cand1 hCand1Mem).limit
              change a.host.runtime.heap.heapCursor ≤ addr.value at hBump
              rw [hCand1Sz] at hLim; unfold headerBytes naturalLimbBytes at *; omega
            · have hNeBlk : blk ≠ cand1 := by intro hE; subst hE; rw [hCand1Sz] at hBS; unfold naturalLimbBytes at *; omega
              have hAp : Apart blk cand1 := by
                have : ∀ ls : List ReleasedBlock, ls.Pairwise Apart → blk ∈ ls → cand1 ∈ ls → blk ≠ cand1 → Apart blk cand1 := by
                  intro ls hP; induction hP with
                  | nil => intro h; cases h
                  | cons hHd _ ih =>
                    intro h1 h2 hNe
                    rcases List.mem_cons.mp h1 with rfl | h1'
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · exact absurd rfl hNe
                      · exact hHd cand1 h2'
                    · rcases List.mem_cons.mp h2 with rfl | h2'
                      · exact (hHd blk h1').symm
                      · exact ih h1' h2' hNe
                exact this s.released (alloc.store rel).lists.apart hBM hCand1Mem hNeBlk
              unfold Apart at hAp
              have hBL : blk.bytes = headerBytes + naturalLimbBytes * Llo := hBS
              rw [hBA, hCand1Sz, hBL] at hAp
              unfold headerBytes naturalLimbBytes at hAp; omega
          have hDisjC1A : cand1.address.value + headerBytes + naturalLimbBytes * Llo ≤ addr.value + headerBytes ∨
              addr.value + headerBytes + naturalLimbBytes * Llo ≤ cand1.address.value + headerBytes := by
            rcases hApartA cand1 hCand1Mem hAddrNeC1 with h1 | h2
            · exact .inr (by unfold headerBytes at *; omega)
            · exact .inl (by rw [hCand1Sz] at h2; unfold headerBytes naturalLimbBytes at *; omega)
          have hCand1Pres := allocBlock_preserves_dead_payload alloc hRelF inst.allocAdapted
            hAllocNotImp hAllocFound inst.memory32 (by unfold headerBytes naturalLimbBytes; omega)
            (by unfold headerBytes naturalLimbBytes; omega) (by unfold headerBytes naturalLimbBytes; omega)
            hAllocRuns hCand1Mem
          have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
            inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908)
            hAllocRuns (by unfold headerBytes naturalLimbBytes at hInA; unfold headerBytes; rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega)
          refine Wasm.wp_call_tw hBigRuns ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Raw h2O => ?_
          simp only [Wasm.wp_const_cons]
          refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3A h3O => ?_
          set memHdr := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
            bigNaturalMarker (UInt32.ofNat Llo) (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo))
          have hHdrPg : memHdr.pages = b1.mem.pages := writeHeader32_pages ..
          have hCand1InHdr : ∀ p, cand1.address.value + headerBytes ≤ p →
              p < cand1.address.value + headerBytes + naturalLimbBytes * Llo →
              memHdr.bytes p = memF.bytes p := fun p hLo hHi => by
            have hOutH := writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value)
              ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat Llo)
              (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo)) p
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                  rcases hApartA cand1 hCand1Mem hAddrNeC1 with h1 | h2
                  · exact .inr (by unfold headerBytes at *; omega)
                  · exact .inl (by rw [hCand1Sz] at h2; unfold headerBytes naturalLimbBytes at *; omega))
            exact hOutH.trans (hCand1Pres p hLo (by rw [hCand1Sz]; unfold naturalLimbBytes at hHi ⊢; omega))
          refine wp_powCopyLimbs (srcSlot := pBuf) (dstSlot := pRaw) (cntSlot := pLoLimbs)
            (srcAddr := cand1.address.value) (dstAddr := addr.value) (count := Llo)
            hSh3 (by decide) (by decide) (by decide)
            (by rw [h3O pBuf (by decide), h2O pBuf (by decide), hGetV, h1O pBuf (by decide), hBufLoc])
            (by rw [h3O pRaw (by decide), h2Raw])
            (by rw [h3O pLoLimbs (by decide), h2O pLoLimbs (by decide), hGetV, h1O pLoLimbs (by decide), hLoLoc]) h3A
            (by unfold naturalLimbBytes at hFit1 ⊢; omega)
            (by rw [hHdrPg]; have := Nat.mul_le_mul_right wasmPageBytes hPgLeA; rw [hMPF] at this; unfold naturalLimbBytes at hIn1 ⊢; omega)
            (by omega) (by rw [hHdrPg]; omega) hDisjC1A (by omega) fun mem2 l4 hSh4 hPg2 hFr2 hBytes2 h4O => ?_
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          simp only [Wasm.wp_localGet_cons, hGetV, h4O pRaw (by decide), h3O pRaw (by decide), h2Raw,
            Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hRetId, Wasm.wp_ret_cons, PowPost]
          have hWords2 : ∀ j, j < 2 * Llo → readWordAt mem2 addr.value j = readWordAt memF cand1.address.value j := by
            intro j hj
            unfold readWordAt Wasm.Mem.read32
            have hNA : (UInt32.ofNat (addr.value + headerBytes + 4 * j)).toNat = addr.value + headerBytes + 4 * j :=
              UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFitA; omega)
            have hNC : (UInt32.ofNat (cand1.address.value + headerBytes + 4 * j)).toNat = cand1.address.value + headerBytes + 4 * j :=
              UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)
            have hB : ∀ d, d < 4 → mem2.bytes (addr.value + headerBytes + 4 * j + d) =
                memF.bytes (cand1.address.value + headerBytes + 4 * j + d) := fun d hd => by
              have hIdx : j / 2 < Llo := by omega
              have hOff : 4 * (j % 2) + d < 8 := by omega
              have hEqA : addr.value + headerBytes + 4 * j + d = addr.value + headerBytes + 8 * (j / 2) + (4 * (j % 2) + d) := by omega
              have hEqC : cand1.address.value + headerBytes + 4 * j + d =
                  cand1.address.value + headerBytes + 8 * (j / 2) + (4 * (j % 2) + d) := by omega
              rw [hEqA, hBytes2 (j / 2) hIdx (4 * (j % 2) + d) hOff, ← hEqC]
              exact hCand1InHdr _ (by omega) (by unfold naturalLimbBytes; omega)
            have hB0 := hB 0 (by omega); simp only [Nat.add_zero] at hB0
            rw [hNA, hNC, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
          have hVal2 : wordsValue (readWordAt mem2 addr.value) (2 * Llo) = x ^ y := by
            rw [wordsValue_congr fun j hj => hWords2 j hj, ← hEqLo]; exact hVal1
          have hTop2 : readWordAt mem2 addr.value (2 * Llo - 2) ≠ 0 ∨
              readWordAt mem2 addr.value (2 * Llo - 1) ≠ 0 := by
            rw [hWords2 (2 * Llo - 2) (by omega), hWords2 (2 * Llo - 1) (by omega), ← hEqLo]; exact hTop1
          have hMemEq := mem_eq_writeNaturalBytes_of_words (mem := mem2) (baseMem := b1.mem) (bufAddr := addr.value)
            (L := Llo) (v := x ^ y) (hPg2.trans hHdrPg) hLloPos (by omega) hVal2 hTop2
            (fun p h1 h2 => hFr2 p (.inl h2))
            (fun p hp => (hFr2 p (by rcases hp with h1 | h2; exact .inl (by unfold headerBytes; omega); exact .inr h2)).trans
              (writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
                (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
                (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                    rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega))))
          rw [hMemEq]
          exact ⟨s', rest', addr, hAllocIn, by simpa [hSetEqClear] using hRelA, rfl⟩
        · -- Mode 1b OOM
          rw [hAlL, hEqLo] at hAllocOom
          have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
            (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
            inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908) hAllocOom
          have hStartC1 : start ≤ cand1.address.value := alloc.releasedAbove rel cand1 hCand1Mem
          have hViewOom : view (setFrontierStore { b with mem := memF } g oomFrontierMark) = view b :=
            hViewGrow (Nat.le_of_eq hMPF.symm) fun x _ hHi => hOutF x (.inl (by unfold headerBytes; omega))
          refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore { b with mem := memF } g oomFrontierMark) "unreachable")
            (fun c hc => by
              subst hc
              refine ⟨.inr ⟨hNoTake, ?_⟩, hCutOom hRelF, hViewOom⟩
              simpa only [clearFailure, hMPF, Wasm.Store.memoryCap] using hNoFit)
            (wp_call_trap hBigOom rfl)
    | mode2 cand0 rest0 _ _ hTake0 hCand0Mem hCand0Sz hFit0 hIn0 _ memF hMPF hOutF =>
      -- Mode 2: `L = Llo`, pop `cand0` in-place via `bigAllocate Llo`!
      have hEqLo : L = Llo := by omega
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hModeLoc, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide), ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, hLoLoc]
      have hRelF : R (clearFailure a) { b with mem := memF } :=
        store_preserve_dead_payload alloc rel hCand0Mem hMPF
          (fun p hp => hOutF p (by rw [hCand0Sz] at hp; exact hp.elim .inl (fun h => .inr (by omega))))
      have hDisp := natural_allocBlock_dispatch alloc hRelF inst.allocAdapted hAllocNotImp hAllocFound
        inst.memory32 hLarge (by omega)
      rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFitA, hInA, _, _, _, _, _, hAllocRuns, hRelA⟩ |
        ⟨hNoTake, _, _, _, _⟩
      · rw [hAlL, hEqLo] at hAllocRuns hFitA hInA
        have svF := alloc.store hRelF
        obtain ⟨_, _, _, _, _, _, _, _, _, hReuseRuns⟩ := allocBlock_storeView_reuse svF
          (Nat.le_trans alloc.startBase (alloc.startLe hRelF)) inst.allocAdapted hAllocNotImp hAllocFound hTake0
        obtain ⟨_, _, ⟨_, hV1⟩, ⟨_, hV2⟩⟩ := terminatesWith_det hAllocRuns hReuseRuns
        have hAddrEq : addr.value = cand0.address.value := by
          have hW : UInt32.ofNat addr.value = UInt32.ofNat cand0.address.value := by
            rw [hV1] at hV2; exact Value.i32.inj (List.cons.inj hV2).1
          have hE := congrArg UInt32.toNat hW
          rwa [UInt32.toNat_ofNat_of_lt' addr.isLt, UInt32.toNat_ofNat_of_lt' cand0.address.isLt] at hE
        have hCand0Pres := allocBlock_preserves_dead_payload alloc hRelF inst.allocAdapted
          hAllocNotImp hAllocFound inst.memory32 (by unfold headerBytes naturalLimbBytes; omega)
          (by unfold headerBytes naturalLimbBytes; omega) (by unfold headerBytes naturalLimbBytes; omega)
          hAllocRuns hCand0Mem
        have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
          inst.bigAllocAdapted inst.bigAllocAt (by omega : Llo < 536870908)
          hAllocRuns (by unfold headerBytes naturalLimbBytes at hInA; unfold headerBytes; rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega)
        refine Wasm.wp_call_tw hBigRuns ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine wp_set_pow hSh (by decide) fun l1 hSh1 h1Raw h1O => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
        simp only [Wasm.wp_localGet_cons, hGetV, h1Raw, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
          hRetId, Wasm.wp_ret_cons, PowPost]
        set memHdr := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
          bigNaturalMarker (UInt32.ofNat Llo) (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo))
        have hWordsHdr : ∀ j, j < 2 * Llo → readWordAt memHdr addr.value j = readWordAt memF cand0.address.value j := by
          intro j hj
          unfold readWordAt Wasm.Mem.read32
          have hN : (UInt32.ofNat (addr.value + headerBytes + 4 * j)).toNat = cand0.address.value + headerBytes + 4 * j := by
            rw [hAddrEq, UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit0; omega)]
          have hNC : (UInt32.ofNat (cand0.address.value + headerBytes + 4 * j)).toNat = cand0.address.value + headerBytes + 4 * j :=
            UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit0; omega)
          have hB : ∀ d, d < 4 → memHdr.bytes (cand0.address.value + headerBytes + 4 * j + d) =
              memF.bytes (cand0.address.value + headerBytes + 4 * j + d) := fun d hd => by
            have h1 := writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value)
              ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat Llo)
              (UInt32.ofNat (headerBytes + naturalLimbBytes * Llo)) (cand0.address.value + headerBytes + 4 * j + d)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
              (.inr (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt, hAddrEq]; omega))
            exact h1.trans (hCand0Pres _ (by omega) (by rw [hCand0Sz]; unfold naturalLimbBytes; omega))
          have hB0 := hB 0 (by omega); simp only [Nat.add_zero] at hB0
          rw [hN, hNC, hB0, hB 1 (by omega), hB 2 (by omega), hB 3 (by omega)]
        have hValHdr : wordsValue (readWordAt memHdr addr.value) (2 * Llo) = x ^ y := by
          rw [wordsValue_congr fun j hj => hWordsHdr j hj, ← hEqLo]; exact hVal1
        have hTopHdr : readWordAt memHdr addr.value (2 * Llo - 2) ≠ 0 ∨
            readWordAt memHdr addr.value (2 * Llo - 1) ≠ 0 := by
          rw [hWordsHdr (2 * Llo - 2) (by omega), hWordsHdr (2 * Llo - 1) (by omega), ← hEqLo]; exact hTop1
        have hMemEq := mem_eq_writeNaturalBytes_of_words (mem := memHdr) (baseMem := b1.mem) (bufAddr := addr.value)
          (L := Llo) (v := x ^ y) (writeHeader32_pages ..) hLloPos (by omega) hValHdr hTopHdr
          (fun _ _ _ => rfl) (fun p hp => writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
            (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFitA; unfold headerBytes; omega)
            (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega)))
        rw [hMemEq]
        exact ⟨s', rest', addr, hAllocIn, by simpa [hSetEqClear] using hRelA, rfl⟩
      · change ReleasedBlockIndex.takeExact s.released _ = none at hNoTake
        rw [hAlL, hEqLo, hTake0] at hNoTake; cases hNoTake
    | mode3 _ _ hNo0 hFit0 hRoom0 _ memF hMPF hHdrF hOutF =>
      -- Mode 3: `L = Llo`, already bumped at `F₀` with canonical header!
      have hEqLo : L = Llo := by omega
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hModeLoc, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hBufLoc]
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1Raw h1O => ?_
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      simp only [Wasm.wp_localGet_cons, hGetV, h1Raw, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32,
        hRetId, Wasm.wp_ret_cons, PowPost]
      have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
        inst.memory32 hLarge (by omega)
      rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, _, _, _, _, _, _, _, hAllocRuns, hRelA⟩ |
        ⟨_, hNoFit, _, _, _⟩
      · rw [hAlL, hEqLo] at hAllocRuns
        obtain ⟨hB1Eq, hAddrEq⟩ := allocBlock_bump_unique alloc rel inst.allocAdapted hAllocNotImp hAllocFound
          inst.memory32 hNo0 (by unfold headerBytes naturalLimbBytes; omega)
          (by unfold headerBytes naturalLimbBytes; omega) hFit0 hRoom0 hAllocRuns
        have hMemEq := mem_eq_writeNaturalBytes_of_words (mem := memF) (baseMem := b1.mem) (bufAddr := s.heapCursor)
          (L := Llo) (v := x ^ y) (by rw [hB1Eq]; exact hMPF) hLloPos (by unfold naturalLimbBytes at hFit0 ⊢; dsimp only [s]; omega)
          (hEqLo ▸ hVal1) (hEqLo ▸ hTop1)
          (fun p h1 h2 => by rw [hB1Eq]; exact hHdrF p h1 h2)
          (fun p hp => by
            rw [hB1Eq]
            exact hOutF p (hp.elim .inl (fun h => .inr (by dsimp only [s] at h; omega))))
        have hStEq : { bumped b g (s.heapCursor + (headerBytes + naturalLimbBytes * Llo)) with mem := memF } =
            { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x ^ y) } := by
          subst hB1Eq; rw [hAddrEq, ← hMemEq]
        rw [hStEq]
        exact ⟨s', rest', addr, hAllocIn, hRelA, by rw [hAddrEq]⟩
      · rw [hAlL, hEqLo] at hNoFit; rcases hNoFit with hW | ⟨_, hC⟩ <;> omega
  -- Now run Step 1 (`if curWords & 1 != 0 then write32 (bufAddr + 32 + 4 * curWords) 0`)!
  unfold powFinalizeProg
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hCurLoc,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  have hMod2 : ((1 : UInt32) &&& UInt32.ofNat curWords).toNat = curWords % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by omega)]
    change (1 &&& curWords) = curWords % 2
    rw [Nat.and_comm]; exact Nat.and_one_is_mod curWords
  by_cases hOdd : curWords % 2 = 1
  · have hNe0 : (1 : UInt32) &&& UInt32.ofNat curWords ≠ 0 := by
      intro hZ; have := congrArg UInt32.toNat hZ; rw [hMod2, UInt32.toNat_zero] at this; omega
    have h2LEq : 2 * L = curWords + 1 := by unfold L; omega
    have hCurLtCap : curWords < 2 * capLimbs := by omega
    have hInW : ¬ (curSt.mem.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * curWords)).toNat + 4) := by
      rw [UInt32.toNat_ofNat_of_lt' (by omega)]; unfold wasmPageBytes at hBufIn; omega
    obtain ⟨hWAddr, _⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := curWords) (by omega)
    rw [ite_eq_left hNe0]
    unfold powWordAddrProg
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
      List.cons_append, List.cons_append, List.nil_append]
    rw [Wasm.wp_localGet_cons]; simp only [hGetV, hBufLoc]
    rw [Wasm.wp_const_cons, Wasm.wp_add_cons]; dsimp only
    rw [Wasm.wp_localGet_cons]; simp only [hGetV, hCurLoc]
    rw [Wasm.wp_const_cons, Wasm.wp_shl_cons]; dsimp only
    rw [Wasm.wp_add_cons]; dsimp only
    rw [hWAddr, Wasm.wp_const_cons, Wasm.wp_store32_cons]
    simp only [UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInW]
    rw [Wasm.wp_nil]; dsimp only
    set mem1 := curSt.mem.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * curWords)) 0
    have hInv1 := hInv.write_payload (mem' := mem1) rfl fun p hp =>
      mem_write32_byte_outside (by
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        exact hp.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))
    have hVal1 : wordsValue (readWordAt mem1 bufAddr) (2 * L) = x ^ y := by
      rw [h2LEq, wordsValue_odd_pad]
      · have hEq : wordsValue (readWordAt mem1 bufAddr) curWords = wordsValue (readWordAt curSt.mem bufAddr) curWords :=
          wordsValue_congr fun j hj => write32_readWordAt_ne curSt.mem bufAddr curWords j 0 (by omega) (by omega) (by omega)
        rw [hEq]; exact hVal
      · exact write32_readWordAt_eq curSt.mem bufAddr curWords 0 (by omega)
    have hTop1 : readWordAt mem1 bufAddr (2 * L - 2) ≠ 0 ∨ readWordAt mem1 bufAddr (2 * L - 1) ≠ 0 := by
      left
      have hIdx : 2 * L - 2 = curWords - 1 := by omega
      rw [hIdx, write32_readWordAt_ne curSt.mem bufAddr curWords (curWords - 1) 0 (by omega) (by omega) (by omega)]
      exact hTopNz
    exact hAfterPad { curSt with mem := mem1 } hInv1 hVal1 hTop1
  · have hEq0 : ¬ ((1 : UInt32) &&& UInt32.ofNat curWords ≠ 0) := by
      intro hNe
      have hPos : 0 < ((1 : UInt32) &&& UInt32.ofNat curWords).toNat := by
        rcases Nat.eq_zero_or_pos ((1 : UInt32) &&& UInt32.ofNat curWords).toNat with hZ | hP
        · exact absurd (UInt32.toNat_inj.mp hZ) hNe
        · exact hP
      rw [hMod2] at hPos; omega
    have h2LEq : 2 * L = curWords := by unfold L; omega
    rw [ite_eq_right hEq0, Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact hAfterPad curSt hInv (h2LEq ▸ hVal) (.inr (by rw [h2LEq]; exact hTopNz))

end BufferModes

/-! ## Section 5: `wp_powCombaRun`, `wp_powSingleBit`, and `pow_allocating_refines` -/

section MainExecution

/-- Helper: if `NaturalRep t w n` and `n ≤ maxImmediatePayload`, then `w = Word32.encodeImmediate n`. -/
private theorem naturalRep_tagged_eq {t : MemoryState} {w : Word32} {n : Nat}
    (hRep : NaturalRep t w n) (hFits : n ≤ maxImmediatePayload) :
    w = Word32.encodeImmediate n hFits := by
  cases hRep with
  | immediate _ hW => exact hW
  | heap hdr hAdm => exact absurd hFits (Nat.not_le.mpr hAdm.heapBacked)

/-- Helper: if `NaturalRep t w n` and `maxImmediatePayload < n`, then `w.value % 2 = 0`. -/
private theorem naturalRep_heap_even {t : MemoryState} {w : Word32} {n : Nat}
    (hRep : NaturalRep t w n) (hBig : maxImmediatePayload < n) : w.value % 2 = 0 := by
  cases hRep with
  | immediate hFits _ => omega
  | heap hdr hAdm =>
    have hCls := (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).1
    unfold Word32.classify at hCls
    split at hCls
    · cases hCls
    · split at hCls
      · cases hCls
      · omega

/-- Helper: if `NaturalRep t w n` and `maxImmediatePayload < n`, then `heapBase ≤ w.value`. -/
private theorem naturalRep_heap_base {t : MemoryState} {w : Word32} {n : Nat}
    (hRep : NaturalRep t w n) (hBig : maxImmediatePayload < n) : heapBase ≤ w.value := by
  cases hRep with
  | immediate hFits _ => omega
  | heap hdr hAdm => exact hAdm.addressBase

/-- Helper: if `NaturalRep t w n` and `w.value = 1`, then `n = 0`. -/
private theorem naturalRep_eq_zero_of_val_one {t : MemoryState} {w : Word32} {n : Nat}
    (hRep : NaturalRep t w n) (hV1 : w.value = 1) : n = 0 := by
  cases hRep with
  | immediate hFits hW =>
    rw [hW] at hV1; unfold Word32.encodeImmediate at hV1
    simp only at hV1; omega
  | heap hdr hAdm =>
    have hBase := hAdm.addressBase
    unfold heapBase at hBase; omega

/-- Helper: `naturalLimbs n = [UInt64.ofNat n]` when `n < 2 ^ 64`. -/
private theorem naturalLimbs_of_lt_u64 {n : Nat} (hLt : n < 2 ^ 64) :
    naturalLimbs n = [UInt64.ofNat n] := by
  rw [naturalLimbs, dif_pos (show n < UInt64.size from hLt)]

/-- Helper: bounds and limb-reading from a heap-backed `NaturalRep`. -/
private theorem naturalRep_heap_limb {t : MemoryState} {mem : Wasm.Mem} {w : Word32} {n j : Nat}
    (hMem : ResidentMemoryRel t mem) (hRep : NaturalRep t w n)
    (hBig : maxImmediatePayload < n) (hj : j < (naturalLimbs n).length) :
    (w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ UInt32.size ∧
     w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ mem.pages * wasmPageBytes) ∧
    mem.read64 (UInt32.ofNat (w.value + headerBytes + 8 * j)) = naturalLimbAt n j := by
  cases hRep with
  | immediate hFits _ => omega
  | heap hdr hAdm =>
    have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).2.2.2.2.2
    have hAlloc := hAdm.allocationBytes
    have hSzEq := hMem.size_eq
    have hSzLe := hMem.size_le
    have hIn : w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ mem.pages * wasmPageBytes := by
      rw [← hSzEq]; rw [hAlloc] at hExt; omega
    have hFit : w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ UInt32.size :=
      Nat.le_trans (by rw [hAlloc] at hExt; omega) hSzLe
    refine ⟨⟨hFit, hIn⟩, ?_⟩
    have hAt : (naturalLimbs n)[j]? = some (naturalLimbAt n j) := by
      unfold naturalLimbAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have hRd64 := hAdm.limbAt j (naturalLimbAt n j) hAt
    have hRdB := hMem.readUInt64_eq_read64 (address := w.value + headerBytes + naturalLimbBytes * j)
      (by rw [hAlloc] at hExt; unfold naturalLimbBytes at hExt ⊢; omega)
    rw [hRd64] at hRdB
    exact (Except.ok.inj hRdB).symm

/-- Helper: byte-level bounds and exact limb bytes from a heap-backed `NaturalRep`. -/
private theorem naturalRep_heap_bounds {t : MemoryState} {mem : Wasm.Mem} {w : Word32} {n : Nat}
    (hMem : ResidentMemoryRel t mem) (hRep : NaturalRep t w n) (hBig : maxImmediatePayload < n) :
    (w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ UInt32.size ∧
     w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ mem.pages * wasmPageBytes) ∧
    ∀ (i : Nat) (hi : i < (naturalLimbs n).length) (d : Nat), d < 8 →
      mem.bytes (w.value + headerBytes + 8 * i + d) =
        ((naturalLimbs n)[i] >>> UInt64.ofNat (8 * d)).toUInt8 := by
  have hPos : 0 < (naturalLimbs n).length := NatPowMath.naturalLimbs_length_pos n
  obtain ⟨hBnd, _⟩ := naturalRep_heap_limb hMem hRep hBig hPos
  refine ⟨hBnd, fun i hi d hd => ?_⟩
  obtain ⟨_, hRd⟩ := naturalRep_heap_limb hMem hRep hBig hi
  have hAt : naturalLimbAt n i = (naturalLimbs n)[i] := by
    unfold naturalLimbAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hAt] at hRd
  have hAddrN : (UInt32.ofNat (w.value + headerBytes + 8 * i)).toNat = w.value + headerBytes + 8 * i :=
    UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hBnd; omega)
  rw [← hRd]
  unfold Wasm.Mem.read64; simp only [hAddrN]
  have hRW := u64_pack_bytes_extract
    (mem.bytes (w.value + headerBytes + 8 * i))
    (mem.bytes (w.value + headerBytes + 8 * i + 1))
    (mem.bytes (w.value + headerBytes + 8 * i + 2))
    (mem.bytes (w.value + headerBytes + 8 * i + 3))
    (mem.bytes (w.value + headerBytes + 8 * i + 4))
    (mem.bytes (w.value + headerBytes + 8 * i + 5))
    (mem.bytes (w.value + headerBytes + 8 * i + 6))
    (mem.bytes (w.value + headerBytes + 8 * i + 7))
  have hC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hRW.1.symm
  · simpa using hRW.2.1.symm
  · simpa using hRW.2.2.1.symm
  · simpa using hRW.2.2.2.1.symm
  · simpa using hRW.2.2.2.2.1.symm
  · simpa using hRW.2.2.2.2.2.1.symm
  · simpa using hRW.2.2.2.2.2.2.1.symm
  · simpa using hRW.2.2.2.2.2.2.2.symm

/-- Helper: if `wordsValue f m = v` and `f (m - 1) ≠ 0` (`1 ≤ m`), then `2 ^ (32 * (m - 1)) ≤ v`. -/
private theorem pow32_le_of_wordsValue_top_nz {f : Nat → UInt32} {m v : Nat}
    (hm : 1 ≤ m) (hVal : wordsValue f m = v) (hTop : f (m - 1) ≠ 0) :
    2 ^ (32 * (m - 1)) ≤ v :=
  hVal ▸ NatPowMath.wordsValue_ge_of_top_ne_zero hm hTop

/-- Helper: `wordsValue f m < 2 ^ (32 * m)`. -/
private theorem wordsValue_lt_pow32 (f : Nat → UInt32) (m : Nat) : wordsValue f m < 2 ^ (32 * m) :=
  NatPowMath.wordsValue_lt f m

/-- Helper: initial base-copy loop in `powCombaRun`, copying `nw = naturalWordCount x` words of `x`
into `buf[0 .. nw - 1]`. -/
private theorem wp_powInitBaseCopy {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit} {t : MemoryState}
    {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs nw : Nat}
    (core : NatCoreInstalled sm n)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hxPos : 1 ≤ x) (hNwEq : nw = naturalWordCount x)
    (hNwLeCap : nw ≤ 2 * capLimbs) (hLhiBnd : Lhi ≤ 536870907) (hLloLe : Llo ≤ Lhi)
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hBuf : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hBaseW : loc.get pBaseWords = some (.i32 (UInt32.ofNat nw)))
    (hAux0 : loc.get pAux = some (.i32 0))
    (hCont : ∀ (mem' : Wasm.Mem) (loc' : Wasm.Locals),
      PowShape loc' →
      BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs { curSt with mem := mem' } →
      wordsValue (readWordAt mem' bufAddr) nw = x →
      readWordAt mem' bufAddr (nw - 1) ≠ 0 →
      (∀ k, k ≠ pAux → k ≠ pWord → loc'.get k = loc.get k) →
      Wasm.wp n rest Q { curSt with mem := mem' } { loc' with values := [] } {}) :
    Wasm.wp n (.loop 0 0 [
        .localGet pAux, .localGet pBaseWords, .ltU,
        .iff 0 0 (powNaturalPartProg core.naturalLowIdx core.naturalHighIdx pLeft pAux pWord ++
          powWordAddrProg pBuf pAux ++ [
          .localGet pWord, .store32 0,
          .localGet pAux, .const 1, .add, .localSet pAux,
          .br 1]) []] :: rest) Q curSt { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  obtain ⟨hnwPos, hnwLe2, hValX, hTopX⟩ := naturalWordCount_spec hxPos
  rw [← hNwEq] at hnwPos hnwLe2 hValX hTopX
  have hNwLt32 : nw < UInt32.size := by
    have := (hInv.facts hMem hRepL hLhiBnd hLloLe).2.2.1; change _ < 4294967296; omega
  let Inv : Wasm.AssertionF Unit := fun stC lC =>
    lC.values = [] ∧ PowShape lC ∧
    (∀ k, k ≠ pAux → k ≠ pWord → lC.get k = loc.get k) ∧
    ∃ (memC : Wasm.Mem) (i : Nat),
      stC = { curSt with mem := memC } ∧
      BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs { curSt with mem := memC } ∧
      i ≤ nw ∧
      lC.get pAux = some (.i32 (UInt32.ofNat i)) ∧
      (∀ j, j < i → readWordAt memC bufAddr j = naturalWordAt x j)
  let V : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lC =>
    match lC.get pAux with
    | some (.i32 w) => nw - w.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv V
    ⟨rfl, hSh, fun _ _ _ => rfl, curSt.mem, 0, by cases curSt; rfl, hInv, Nat.zero_le _,
      hAux0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
  rintro stC lC ⟨hVals, hShC, hKeepC, memC, i, hStC, hInvC, hiLe, hIAux, hCopied⟩
  subst stC
  have hLS : lC = { lC with values := [] } := by cases lC; simp at hVals; subst hVals; rfl
  rw [hLS]
  have hILt32 : i < UInt32.size := Nat.lt_of_le_of_lt hiLe hNwLt32
  simp only [Wasm.wp_localGet_cons, hGetV, hIAux, hKeepC pBaseWords (by decide) (by decide), hBaseW,
    Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hi : i < nw
  · have hLtW : UInt32.ofNat i < UInt32.ofNat nw := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hNwLt32]; exact hi
    obtain ⟨hBufFit, hBufIn, _, _, tC, hMemC, hRepLC⟩ := hInvC.facts hMem hRepL hLhiBnd hLloLe
    simp only [hLtW, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide, List.append_assoc]
    refine wp_powNaturalPart core hMemC hRepLC (by omega) hShC (by decide)
      (by rw [hKeepC pLeft (by decide) (by decide), hLeft]) hIAux fun l1 hSh1 h1W h1O => ?_
    obtain ⟨hWAddr, _⟩ := powWordAddr_val (bufAddr := bufAddr) (idx := i) (by omega)
    have hInI : ¬ (memC.pages * 65536 < (UInt32.ofNat (bufAddr + headerBytes + 4 * i)).toNat + 4) := by
      dsimp only at hBufIn
      rw [UInt32.toNat_ofNat_of_lt' (by omega)]; unfold wasmPageBytes at hBufIn; omega
    simp only [powWordAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
      h1O pBuf (by decide), hKeepC pBuf (by decide) (by decide), hBuf,
      h1O pAux (by decide), hIAux, h1W, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons,
      hWAddr, Wasm.wp_store32_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
      ite_eq_right hInI]
    have hAddI : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    simp only [Wasm.wp_localGet_cons, hGetV, h1O pAux (by decide), hIAux, Wasm.wp_const_cons,
      Wasm.wp_add_cons, hAddI]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Aux h2O => ?_
    rw [Wasm.wp_br_cons]
    set memN := memC.write32 (UInt32.ofNat (bufAddr + headerBytes + 4 * i)) (naturalWordAt x i)
    have hInvN := hInvC.write_payload (mem' := memN) rfl fun p hp =>
      mem_write32_byte_outside (by
        rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        exact hp.elim (fun h1 => .inl (by omega)) (fun h2 => .inr (by omega)))
    refine ⟨⟨rfl, hSh2, fun k hk1 hk2 => (h2O k hk1).trans ((h1O k hk2).trans (hKeepC k hk1 hk2)),
      memN, i + 1, rfl, hInvN, by omega, h2Aux, fun j hj => ?_⟩, ?_⟩
    · by_cases hEq : j = i
      · subst hEq; exact write32_readWordAt_eq memC bufAddr j _ (by omega)
      · rw [write32_readWordAt_ne memC bufAddr i j _ (by omega) (by omega) (Ne.symm hEq)]
        exact hCopied j (by omega)
    · simp only [V, hGetV, h2Aux, hIAux, UInt32.toNat_ofNat_of_lt' hILt32,
        UInt32.toNat_ofNat_of_lt' (by omega : i + 1 < UInt32.size)]; omega
  · have hGeW : ¬ (UInt32.ofNat i < UInt32.ofNat nw) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hILt32, UInt32.toNat_ofNat_of_lt' hNwLt32]; omega
    simp only [hGeW, ↓reduceIte, show ¬ ((0 : UInt32) ≠ 0) by decide]
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hiEq : i = nw := by omega
    subst i
    have hValC : wordsValue (readWordAt memC bufAddr) nw = x := by
      rw [wordsValue_congr hCopied]; exact hValX
    have hTopC : readWordAt memC bufAddr (nw - 1) ≠ 0 := by
      rw [hCopied (nw - 1) (by omega)]; exact hTopX
    exact hCont memC lC hShC hInvC hValC hTopC hKeepC

set_option maxHeartbeats 600000 in
/-- `wp_powCombaRun`: executes `powCombaRunProg` followed by `powFinalizeProg` to compute
`x ^ y` in-place via MSB-first Comba squaring and multiply-by-base, closing `PowPost`! -/
theorem wp_powCombaRun {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b curSt : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {wL : Word32} {x y Llo Lhi mode bufAddr capLimbs : Nat}
    (alloc : Allocating n R view full ends start g)
    (hViewGrow : ∀ {b'}, b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (hCutOom : ∀ {a' b'}, R a' b' →
      cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore b' g oomFrontierMark))
    (inst : PowCoreInstalled sm n g)
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hxGe2 : 2 ≤ x) (hyGe2 : 2 ≤ y) (hyLt : y < 34359738368)
    (hLarge : maxImmediatePayload < x ^ y)
    (hLloPos : 1 ≤ Llo) (hLoLe : Llo ≤ (naturalLimbs (x ^ y)).length)
    (hHiGe : (naturalLimbs (x ^ y)).length ≤ Lhi) (hStr : Lhi ≤ Llo + 1)
    (hHiBnd : Lhi ≤ 536870907)
    (hInv : BufInv n R view start g a b wL x y Llo Lhi mode bufAddr capLimbs curSt)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hLeftCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (hExp64 : loc.get pExp64 = some (.i64 (UInt64.ofNat y)))
    (hLoLoc : loc.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)))
    (hHiLoc : loc.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)))
    (hModeLoc : loc.get pMode = some (.i32 (UInt32.ofNat mode)))
    (hBufLoc : loc.get pBuf = some (.i32 (UInt32.ofNat bufAddr)))
    (hCapLoc : loc.get pCapLimbs = some (.i32 (UInt32.ofNat capLimbs)))
    (hCWLoc : loc.get pCapWords = some (.i32 (UInt32.ofNat (2 * capLimbs)))) :
    Wasm.wp n (powCombaRunProg inst.core.naturalLowIdx inst.core.naturalHighIdx
        inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++
        powFinalizeProg inst.bigAllocIdx ++ rest)
      (PowPost n R view cut g a b x y) curSt { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  set nw := naturalWordCount x
  obtain ⟨hnwPos, hnwLe2, hValX, hTopX⟩ := naturalWordCount_spec (by omega : 1 ≤ x)
  have hBaseLeLo : (naturalLimbs x).length ≤ Llo := by
    by_cases h64 : 2 ^ 64 ≤ x ^ y
    · exact base_limbs_le_lo hxGe2 hyGe2 h64 hHiGe hStr
    · have hXlt : x < 2 ^ 64 := by
        have : x ≤ x ^ y := by simpa using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ y)
        omega
      rw [naturalLimbs_of_lt_u64 hXlt]; exact hLloPos
  have hCapGeLo : Llo ≤ capLimbs := by
    cases hInv with
    | mode0 _ _ _ _ hL _ hCap => omega
    | mode1 => omega
    | mode2 => omega
    | mode3 => omega
  have hNwLeCap : nw ≤ 2 * capLimbs := by unfold nw; omega
  obtain ⟨_, _, _, _, t0, hMem0, hRepL0⟩ := hInv.facts hMem hRepL hHiBnd (by omega)
  -- Step 1: `powComputePartCountProg` sets `pPartCnt := nw`, then `pBaseWords := nw`, `pAux := 0`
  unfold powCombaRunProg
  simp only [List.append_assoc]
  refine wp_powComputePartCount inst.core hMem0 hRepL0 hSh hLeft hLeftCnt fun l1 hSh1 h1PC h1O => ?_
  simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, h1PC]
  refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2BW h2O => ?_
  simp only [Wasm.wp_const_cons]
  refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Aux h3O => ?_
  -- Step 2: initial copy loop writes `x` into `buf[0 .. nw - 1]`
  refine wp_powInitBaseCopy inst.core hMem hRepL (by omega) rfl hNwLeCap hHiBnd (by omega)
    hInv hSh3
    (by rw [h3O pLeft (by decide), h2O pLeft (by decide), h1O pLeft (by decide), hLeft])
    (by rw [h3O pBuf (by decide), h2O pBuf (by decide), h1O pBuf (by decide), hBufLoc])
    (by rw [h3O pBaseWords (by decide), h2BW]) h3Aux fun mem4 l4 hSh4 hInv4 hVal4 hTop4 h4O => ?_
  simp only [Wasm.wp_localGet_cons, hGetV, h4O pBaseWords (by decide) (by decide),
    h3O pBaseWords (by decide), h2BW]
  refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5Cur h5O => ?_
  -- Step 3: `pBitIdx := 63 - clz64(y) = y.log2`
  have hY64Lt : y < UInt64.size := by change y < 18446744073709551616; omega
  have hYNe0 : UInt64.ofNat y ≠ 0 := by
    intro hZ; have := congrArg UInt64.toNat hZ; rw [UInt64.toNat_ofNat_of_lt' hY64Lt, UInt64.toNat_zero] at this; omega
  have hClzY : Wasm.clz64 64 (UInt64.ofNat y) = 63 - y.log2 := by
    rw [clz64_eq_sub_log2 hYNe0, UInt64.toNat_ofNat_of_lt' hY64Lt]
  have hLogYLt : y.log2 < 35 := (Nat.log2_lt (by omega)).mpr (by change y < 34359738368; exact hyLt)
  have hBitInit : (63 : UInt32) - (UInt64.ofNat (63 - y.log2)).toUInt32 = UInt32.ofNat y.log2 := by
    apply UInt32.toNat_inj.mp
    have hW : (UInt64.ofNat (63 - y.log2)).toUInt32.toNat = 63 - y.log2 := by
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hW]; simp),
      hW, UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV,
    h5O pExp64 (by decide), h4O pExp64 (by decide) (by decide), h3O pExp64 (by decide),
    h2O pExp64 (by decide), h1O pExp64 (by decide), hExp64,
    Wasm.wp_clzI64_cons, hClzY, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_sub_cons, hBitInit]
  refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6Bit h6O => ?_
  -- Step 4: Main MSB-first loop!
  -- Invariant: `bitIdx ≤ y.log2`, `curVal = x ^ (y >>> bitIdx)` stored in `buf[0 .. curWords - 1]`
  -- with `1 ≤ curWords ≤ 2 * capLimbs`, top word nonzero, and `BufInv` holding!
  have hKeepBase : ∀ k, k ∈ [pLeft, pLeftCnt, pExp64, pLoLimbs, pHiLimbs] → l6.get k = loc.get k := by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      exact (h6O _ (by decide)).trans ((h5O _ (by decide)).trans
        ((h4O _ (by decide) (by decide)).trans ((h3O _ (by decide)).trans
          ((h2O _ (by decide)).trans (h1O _ (by decide))))))
  let InvLoop : Wasm.AssertionF Unit := fun stL lL =>
    lL.values = [] ∧ PowShape lL ∧
    lL.get pLeft = some (.i32 (UInt32.ofNat wL.value)) ∧
    lL.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)) ∧
    lL.get pExp64 = some (.i64 (UInt64.ofNat y)) ∧
    lL.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) ∧
    lL.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) ∧
    lL.get pBaseWords = some (.i32 (UInt32.ofNat nw)) ∧
    ∃ (bitIdx modeL bufL capL curW : Nat),
      bitIdx ≤ y.log2 ∧
      BufInv n R view start g a b wL x y Llo Lhi modeL bufL capL stL ∧
      lL.get pBitIdx = some (.i32 (UInt32.ofNat bitIdx)) ∧
      lL.get pMode = some (.i32 (UInt32.ofNat modeL)) ∧
      lL.get pBuf = some (.i32 (UInt32.ofNat bufL)) ∧
      lL.get pCapLimbs = some (.i32 (UInt32.ofNat capL)) ∧
      lL.get pCapWords = some (.i32 (UInt32.ofNat (2 * capL))) ∧
      lL.get pCurWords = some (.i32 (UInt32.ofNat curW)) ∧
      1 ≤ curW ∧ curW ≤ 2 * capL ∧
      wordsValue (readWordAt stL.mem bufL) curW = x ^ (y >>> bitIdx) ∧
      readWordAt stL.mem bufL (curW - 1) ≠ 0
  let V : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lL =>
    match lL.get pBitIdx with
    | some (.i32 w) => w.toNat
    | _ => 0
  have hYShrLog : y >>> y.log2 = 1 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h1 : 2 ^ y.log2 ≤ y := Nat.log2_self_le (by omega)
    have h2 : y < 2 ^ (y.log2 + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
    rw [Nat.pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  refine Wasm.wp_loop_cons InvLoop V
    ⟨rfl, hSh6,
      hKeepBase pLeft (by simp) ▸ hLeft,
      hKeepBase pLeftCnt (by simp) ▸ hLeftCnt,
      hKeepBase pExp64 (by simp) ▸ hExp64,
      hKeepBase pLoLimbs (by simp) ▸ hLoLoc,
      hKeepBase pHiLimbs (by simp) ▸ hHiLoc,
      by rw [hGetV, h6O pBaseWords (by decide), h5O pBaseWords (by decide), h4O pBaseWords (by decide) (by decide),
        h3O pBaseWords (by decide), h2BW],
      y.log2, mode, bufAddr, capLimbs, nw, Nat.le_refl _, hInv4, h6Bit,
      by rw [hGetV, h6O pMode (by decide), h5O pMode (by decide), h4O pMode (by decide) (by decide),
        h3O pMode (by decide), h2O pMode (by decide), h1O pMode (by decide), hModeLoc],
      by rw [hGetV, h6O pBuf (by decide), h5O pBuf (by decide), h4O pBuf (by decide) (by decide),
        h3O pBuf (by decide), h2O pBuf (by decide), h1O pBuf (by decide), hBufLoc],
      by rw [hGetV, h6O pCapLimbs (by decide), h5O pCapLimbs (by decide), h4O pCapLimbs (by decide) (by decide),
        h3O pCapLimbs (by decide), h2O pCapLimbs (by decide), h1O pCapLimbs (by decide), hCapLoc],
      by rw [hGetV, h6O pCapWords (by decide), h5O pCapWords (by decide), h4O pCapWords (by decide) (by decide),
        h3O pCapWords (by decide), h2O pCapWords (by decide), h1O pCapWords (by decide), hCWLoc],
      by rw [hGetV, h6O pCurWords (by decide), h5Cur],
      hnwPos, hNwLeCap, by rw [hYShrLog, Nat.pow_one]; exact hVal4, hTop4⟩ ?_
  · rintro stL lL ⟨hValsL, hShL, hLLeft, hLCnt, hLExp, hLLo, hLHi, hLBW,
      bitIdx, modeL, bufL, capL, curW, hBitLe, hInvL, hLBit, hLMode, hLBuf, hLCap, hLCW, hLCur,
      hCurPos, hCurLeCap, hValL, hTopL⟩
    have hLS : lL = { lL with values := [] } := by cases lL; simp at hValsL; subst hValsL; rfl
    rw [hLS]
    simp only [Wasm.wp_localGet_cons, hGetV, hLBit]
    apply Wasm.wp_iff_cons rfl
    cases bitIdx with
    | zero =>
      -- Loop terminates! `y >>> 0 = y`, run `wp_powFinalize`!
      simp only [show ¬ (UInt32.ofNat 0 ≠ 0) by decide, ↓reduceIte]
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact wp_powFinalize alloc hViewGrow hCutOom inst rel hMem hRepL hLarge hLloPos hLoLe hHiGe hStr hHiBnd
        hCurPos hCurLeCap (by simpa using hValL) hTopL hInvL hShL hLMode hLBuf hLLo hLHi hLCur
    | succ k =>
      -- Iteration for bit `k`: square, then conditionally multiply by `x`!
      have hK1Ne0 : UInt32.ofNat (k + 1) ≠ 0 := by
        intro hZ; have := congrArg UInt32.toNat hZ
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_zero] at this; omega
      have hSubBit : UInt32.ofNat (k + 1) - 1 = UInt32.ofNat k := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; simp),
          UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; simp
      rw [ite_eq_left hK1Ne0]
      simp only [List.take_zero, List.drop_zero, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, hGetV, hLBit, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubBit]
      refine wp_set_pow hShL (by decide) fun lA hShA hABit hAO => ?_
      -- Useful arithmetic facts about `y >>> (k + 1)` and `y >>> k`:
      have hExpStep : y >>> k = 2 * (y >>> (k + 1)) + ((y >>> k) % 2) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (y / 2 ^ k) 2; omega
      have hExpSqLe : 2 * (y >>> (k + 1)) ≤ y := by
        have h1 : y >>> k ≤ y := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..
        omega
      have hExpKLe : y >>> k ≤ y := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self ..
      have hCurSqLe : (x ^ (y >>> (k + 1))) * (x ^ (y >>> (k + 1))) ≤ x ^ y := by
        rw [← Nat.pow_add, show (y >>> (k + 1)) + (y >>> (k + 1)) = 2 * (y >>> (k + 1)) by omega]
        exact Nat.pow_le_pow_right (by omega) hExpSqLe
      have hCapBndL : capL ≤ 536870907 := by
        cases hInvL with
        | mode0 _ _ _ _ hL _ hC => rw [hC]; rcases hL with h1 | h2 <;> omega
        | mode1 => omega
        | mode2 => omega
        | mode3 => omega
      have hCurLt32 : curW < UInt32.size := by omega
      have hCapLt32 : capL < UInt32.size := by omega
      -- Helper: continuation AFTER optional squaring-promotion (now `curW ≤ cap1`!).
      have hAfterSqPromote : ∀ (Q1 : Wasm.Assertion Unit)
          (hLift1 : ∀ c, PowPost n R view cut g a b x y c → Q1 c)
          (hFinishIter : ∀ (stF : Store Unit) (lF : Wasm.Locals) (modeF bufF capF curF : Nat),
            PowShape lF →
            BufInv n R view start g a b wL x y Llo Lhi modeF bufF capF stF →
            1 ≤ curF → curF ≤ 2 * capF →
            wordsValue (readWordAt stF.mem bufF) curF = x ^ (y >>> k) →
            readWordAt stF.mem bufF (curF - 1) ≠ 0 →
            lF.get pLeft = some (.i32 (UInt32.ofNat wL.value)) →
            lF.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)) →
            lF.get pExp64 = some (.i64 (UInt64.ofNat y)) →
            lF.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) →
            lF.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) →
            lF.get pBaseWords = some (.i32 (UInt32.ofNat nw)) →
            lF.get pBitIdx = some (.i32 (UInt32.ofNat k)) →
            lF.get pMode = some (.i32 (UInt32.ofNat modeF)) →
            lF.get pBuf = some (.i32 (UInt32.ofNat bufF)) →
            lF.get pCapLimbs = some (.i32 (UInt32.ofNat capF)) →
            lF.get pCapWords = some (.i32 (UInt32.ofNat (2 * capF))) →
            lF.get pCurWords = some (.i32 (UInt32.ofNat curF)) →
            Wasm.wp n [.br 1] Q1 stF { lF with values := [] } {})
          (st1 : Store Unit) (l1 : Wasm.Locals) (mode1 buf1 cap1 : Nat),
          PowShape l1 →
          BufInv n R view start g a b wL x y Llo Lhi mode1 buf1 cap1 st1 →
          curW ≤ cap1 →
          wordsValue (readWordAt st1.mem buf1) curW = x ^ (y >>> (k + 1)) →
          readWordAt st1.mem buf1 (curW - 1) ≠ 0 →
          l1.get pLeft = some (.i32 (UInt32.ofNat wL.value)) →
          l1.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)) →
          l1.get pExp64 = some (.i64 (UInt64.ofNat y)) →
          l1.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) →
          l1.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) →
          l1.get pBaseWords = some (.i32 (UInt32.ofNat nw)) →
          l1.get pBitIdx = some (.i32 (UInt32.ofNat k)) →
          l1.get pMode = some (.i32 (UInt32.ofNat mode1)) →
          l1.get pBuf = some (.i32 (UInt32.ofNat buf1)) →
          l1.get pCapLimbs = some (.i32 (UInt32.ofNat cap1)) →
          l1.get pCapWords = some (.i32 (UInt32.ofNat (2 * cap1))) →
          l1.get pCurWords = some (.i32 (UInt32.ofNat curW)) →
          Wasm.wp n ([.localGet pCapWords, .localGet pCurWords, .sub, .localSet pShift,
            .localGet pCurWords, .localSet pInner] ++
            powShiftLoopProg ++ powCombaSqProg ++ [
            .localGet pExp64, .localGet pBitIdx, .extendUI32, .shrUI64,
            .constI64 1, .andI64, .wrapI64,
            .iff 0 0 ([
              .localGet pCurWords, .localGet pBaseWords, .add, .const 1, .sub, .localSet pColLimit,
              .localGet pColLimit, .localGet pCapWords, .gtU,
              .iff 0 0 (powPromoteProg inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx) [],
              .localGet pCapWords, .localGet pCurWords, .sub, .localSet pShift,
              .localGet pCurWords, .localSet pInner] ++
              powShiftLoopProg ++ powCombaMulProg inst.core.naturalLowIdx inst.core.naturalHighIdx ++ [
              .localGet pAccLoM, .wrapI64, .localSet pAux,
              .localGet pAux,
              .iff 0 0 ([
                .localGet pColLimit, .localGet pCapWords, .eq,
                .iff 0 0 ([.localGet pCapWords, .localSet pCurWords] ++
                  powPromoteProg inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++ [
                  .localGet pAccLoM, .wrapI64, .localSet pAux]) []] ++
                powWordAddrProg pBuf pColLimit ++ [
                .localGet pAux, .store32 0,
                .localGet pColLimit, .const 1, .add, .localSet pCurWords])
                [.localGet pColLimit, .localSet pCurWords]]) [],
            .br 1]) Q1 st1 { l1 with values := [] } {} := by
        intro Q1 hLift1 hFinishIter st1 l1 mode1 buf1 cap1 hSh1 hInv1 hCurLeCap1 hVal1 hTop1
          h1Left h1Cnt h1Exp h1Lo h1Hi h1BW h1Bit h1Mode h1Buf h1Cap h1CW h1Cur
        have hSubShift : UInt32.ofNat (2 * cap1) - UInt32.ofNat curW = UInt32.ofNat (2 * cap1 - curW) := by
          obtain ⟨_, _, hCB1, _, _⟩ := hInv1.facts hMem hRepL hHiBnd (by omega)
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by
            rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
            UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
        obtain ⟨hBufFit1, hBufIn1, hCapBnd1, _, _⟩ := hInv1.facts hMem hRepL hHiBnd (by omega)
        simp only [List.append_assoc, List.cons_append, List.nil_append,
          Wasm.wp_localGet_cons, hGetV, h1CW, h1Cur, Wasm.wp_sub_cons, hSubShift]
        refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Sh h2O => ?_
        simp only [Wasm.wp_localGet_cons, hGetV, h2O pCurWords (by decide), h1Cur]
        refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3In h3O => ?_
        -- Shift + Comba Square!
        refine wp_powShiftLoop (bufAddr := buf1) (capWords := 2 * cap1) (m := curW) (shift := 2 * cap1 - curW)
          hSh3 (by omega) hBufFit1 hBufIn1
          (by rw [h3O pBuf (by decide), h2O pBuf (by decide), h1Buf])
          (by rw [h3O pShift (by decide), h2Sh]) h3In fun l4 mem4 hSh4 hPg4 hFr4 hShifted4 h4O => ?_
        have hInv4' := hInv1.write_payload hPg4 hFr4
        obtain ⟨hBufFit4, hBufIn4, _, _, _⟩ := hInv4'.facts hMem hRepL hHiBnd (by omega)
        have hValSh : wordsValue (fun i => readWordAt mem4 buf1 (2 * cap1 - curW + i)) curW = x ^ (y >>> (k + 1)) := by
          rw [wordsValue_congr fun i hi => hShifted4 i hi]; exact hVal1
        have hTopSh : readWordAt mem4 buf1 (2 * cap1 - curW + (curW - 1)) ≠ 0 := by
          rw [hShifted4 (curW - 1) (by omega)]; exact hTop1
        refine wp_powCombaSq (bufAddr := buf1) (capWords := 2 * cap1) (m := curW) (shift := 2 * cap1 - curW)
          (x := x ^ (y >>> (k + 1))) hSh4 hCurPos (by omega) (by omega) hCapBnd1 hBufFit4 hBufIn4
          (by rw [h4O pBuf (by decide) (by decide), h3O pBuf (by decide), h2O pBuf (by decide), h1Buf])
          (by rw [h4O pCurWords (by decide) (by decide), h3O pCurWords (by decide), h2O pCurWords (by decide), h1Cur])
          (by rw [h4O pShift (by decide) (by decide), h3O pShift (by decide), h2Sh])
          hValSh hTopSh fun l5 mem5 mSq hSh5 hPg5 hFr5 hmSqPos hmSqLe h5Cur hValSq hTopSq h5Keep => ?_
        have hInv5 := hInv4'.write_payload hPg5 hFr5
        have h5Get : ∀ idx, idx ∈ [pLeft, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
            pCapWords, pMode, pBuf, pBitIdx, pExp64] → l5.get idx = l1.get idx := fun idx hidx => by
          have h5Eq : l5.get idx = l4.get idx := h5Keep idx (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx ⊢
            rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          rw [h5Eq]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
          rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact (h4O _ (by decide) (by decide)).trans ((h3O _ (by decide)).trans (h2O _ (by decide)))
        -- Compute bit `k` of `y`: `(UInt64.ofNat y >>> k) &&& 1`!
        have hExtK : UInt64.ofNat (UInt32.ofNat k).toNat = UInt64.ofNat k := by
          rw [UInt32.toNat_ofNat_of_lt' (by omega)]
        have hBitVal : ((UInt64.ofNat y >>> (UInt64.ofNat k % 64)) &&& (1 : UInt64)).toUInt32 =
            UInt32.ofNat ((y >>> k) % 2) := by
          apply UInt32.toNat_inj.mp
          have hModK : UInt64.ofNat k % 64 = UInt64.ofNat k := by
            apply UInt64.toNat_inj.mp; rw [UInt64.toNat_mod,
              UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega)]; simp; omega
          rw [hModK, UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' hY64Lt, UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega),
            UInt64.toNat_one, Nat.mod_eq_of_lt (by omega : k < 64), Nat.and_one_is_mod,
            UInt32.toNat_ofNat_of_lt' (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
          h5Get pExp64 (by simp), h1Exp, h5Get pBitIdx (by simp), h1Bit,
          Wasm.wp_extendUI32_cons, hExtK, Wasm.wp_shrUI64_cons, Wasm.wp_constI64_cons,
          Wasm.wp_andI64_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hBitVal]
        apply Wasm.wp_iff_cons rfl
        by_cases hBit1 : (y >>> k) % 2 = 1
        · -- Bit `k` is 1: multiply by `x`!
          have hBitEq1 : UInt32.ofNat ((y >>> k) % 2) ≠ 0 := by rw [hBit1]; decide
          have hMulValEq : x ^ (y >>> (k + 1)) * x ^ (y >>> (k + 1)) * x = x ^ (y >>> k) := by
            rw [← Nat.pow_add, show (y >>> (k + 1)) + (y >>> (k + 1)) = 2 * (y >>> (k + 1)) by omega,
              ← Nat.pow_succ, Nat.succ_eq_add_one, show 2 * (y >>> (k + 1)) + 1 = y >>> k by omega]
          have hMulLeFinal : x ^ (y >>> (k + 1)) * x ^ (y >>> (k + 1)) * x ≤ x ^ y := by
            rw [hMulValEq]; exact Nat.pow_le_pow_right (by omega) hExpKLe
          set colLim := mSq + nw - 1
          have hColLimEq : UInt32.ofNat nw + UInt32.ofNat mSq - 1 = UInt32.ofNat colLim := by
            have hSumLt : mSq + nw < UInt32.size := by
              have := hnwLe2; have := hBaseLeLo; omega
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_sub_of_le _ _ (by
              rw [UInt32.le_iff_toNat_le, UInt32.toNat_add,
                UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega),
              UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
              UInt32.toNat_ofNat_of_lt' (by unfold colLim; omega)]; simp [colLim]; omega
          rw [ite_eq_left hBitEq1]
          simp only [List.take_zero, List.drop_zero, List.append_assoc, List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, hGetV, h5Cur, h5Get pBaseWords (by simp), h1BW,
            Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_sub_cons, hColLimEq]
          refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6CL h6O => ?_
          -- Helper: continuation AFTER optional pre-mul promote (`colLim ≤ 2 * cap2`)!
          have hAfterMulPromote : ∀ (Q2 : Wasm.Assertion Unit)
              (hLift2 : ∀ c, PowPost n R view cut g a b x y c → Q2 c)
              (hExit2 : ∀ (stF : Store Unit) (lF : Wasm.Locals), Wasm.wp n [.br 1] Q1 stF { lF with values := [] } {} →
                Q2 (.Fallthrough stF { lF with values := [] }))
              (st2 : Store Unit) (l2 : Wasm.Locals) (mode2 buf2 cap2 : Nat),
              PowShape l2 →
              BufInv n R view start g a b wL x y Llo Lhi mode2 buf2 cap2 st2 →
              colLim ≤ 2 * cap2 → mSq ≤ 2 * cap2 →
              wordsValue (readWordAt st2.mem buf2) mSq = x ^ (y >>> (k + 1)) * x ^ (y >>> (k + 1)) →
              readWordAt st2.mem buf2 (mSq - 1) ≠ 0 →
              l2.get pLeft = some (.i32 (UInt32.ofNat wL.value)) →
              l2.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)) →
              l2.get pExp64 = some (.i64 (UInt64.ofNat y)) →
              l2.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) →
              l2.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) →
              l2.get pBaseWords = some (.i32 (UInt32.ofNat nw)) →
              l2.get pBitIdx = some (.i32 (UInt32.ofNat k)) →
              l2.get pMode = some (.i32 (UInt32.ofNat mode2)) →
              l2.get pBuf = some (.i32 (UInt32.ofNat buf2)) →
              l2.get pCapLimbs = some (.i32 (UInt32.ofNat cap2)) →
              l2.get pCapWords = some (.i32 (UInt32.ofNat (2 * cap2))) →
              l2.get pCurWords = some (.i32 (UInt32.ofNat mSq)) →
              l2.get pColLimit = some (.i32 (UInt32.ofNat colLim)) →
              Wasm.wp n ([.localGet pCapWords, .localGet pCurWords, .sub, .localSet pShift,
                .localGet pCurWords, .localSet pInner] ++
                powShiftLoopProg ++ powCombaMulProg inst.core.naturalLowIdx inst.core.naturalHighIdx ++ [
                .localGet pAccLoM, .wrapI64, .localSet pAux,
                .localGet pAux,
                .iff 0 0 ([
                  .localGet pColLimit, .localGet pCapWords, .eq,
                  .iff 0 0 ([.localGet pCapWords, .localSet pCurWords] ++
                    powPromoteProg inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++ [
                    .localGet pAccLoM, .wrapI64, .localSet pAux]) []] ++
                  powWordAddrProg pBuf pColLimit ++ [
                  .localGet pAux, .store32 0,
                  .localGet pColLimit, .const 1, .add, .localSet pCurWords])
                  [.localGet pColLimit, .localSet pCurWords]]) Q2 st2 { l2 with values := [] } {} := by
            intro Q2 hLift2 hExit2 st2 l2 mode2 buf2 cap2 hSh2 hInv2 hColLe2 hmSqLe2 hVal2 hTop2
              h2Left h2Cnt h2Exp h2Lo h2Hi h2BW h2Bit h2Mode h2Buf h2Cap h2CW h2Cur h2CL
            obtain ⟨hBufFit2, hBufIn2, hCapBnd2, _, _⟩ := hInv2.facts hMem hRepL hHiBnd (by omega)
            have hSubSh2 : UInt32.ofNat (2 * cap2) - UInt32.ofNat mSq = UInt32.ofNat (2 * cap2 - mSq) := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_sub_of_le _ _ (by
                rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega),
                UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by omega)]
            simp only [List.append_assoc, List.cons_append, List.nil_append,
              Wasm.wp_localGet_cons, hGetV, h2CW, h2Cur, Wasm.wp_sub_cons, hSubSh2]
            refine wp_set_pow hSh2 (by decide) fun l7 hSh7 h7Sh h7O => ?_
            simp only [Wasm.wp_localGet_cons, hGetV, h7O pCurWords (by decide), h2Cur]
            refine wp_set_pow hSh7 (by decide) fun l8 hSh8 h8In h8O => ?_
            refine wp_powShiftLoop (bufAddr := buf2) (capWords := 2 * cap2) (m := mSq) (shift := 2 * cap2 - mSq)
              hSh8 (by omega) hBufFit2 hBufIn2
              (by rw [h8O pBuf (by decide), h7O pBuf (by decide), h2Buf])
              (by rw [h8O pShift (by decide), h7Sh]) h8In fun l9 mem9 hSh9 hPg9 hFr9 hShifted9 h9O => ?_
            have hInv9 := hInv2.write_payload hPg9 hFr9
            obtain ⟨hBufFit9, hBufIn9, _, hDisjL9, t9, hMem9, hRepL9⟩ := hInv9.facts hMem hRepL hHiBnd (by omega)
            have hValSh9 : wordsValue (fun i => readWordAt mem9 buf2 (2 * cap2 - mSq + i)) mSq =
                x ^ (y >>> (k + 1)) * x ^ (y >>> (k + 1)) := by
              rw [wordsValue_congr fun i hi => hShifted9 i hi]; exact hVal2
            refine wp_powCombaMul inst.core hMem9 hRepL9 (by omega) rfl hDisjL9 hSh9 hmSqPos
              (by omega) hColLe2 hCapBnd2 hBufFit9 hBufIn9
              (by rw [h9O pLeft (by decide) (by decide), h8O pLeft (by decide), h7O pLeft (by decide), h2Left])
              (by rw [h9O pBuf (by decide) (by decide), h8O pBuf (by decide), h7O pBuf (by decide), h2Buf])
              (by rw [h9O pCurWords (by decide) (by decide), h8O pCurWords (by decide), h7O pCurWords (by decide), h2Cur])
              (by rw [h9O pBaseWords (by decide) (by decide), h8O pBaseWords (by decide), h7O pBaseWords (by decide), h2BW])
              (by rw [h9O pShift (by decide) (by decide), h8O pShift (by decide), h7Sh])
              (by rw [h9O pColLimit (by decide) (by decide), h8O pColLimit (by decide), h7O pColLimit (by decide), h2CL])
              hValSh9 fun l10 mem10 carry hSh10 hPg10 hFr10 hCarryLt h10Acc hMulEq _ h10Keep => ?_
            have hInv10 := hInv9.write_payload hPg10 hFr10
            have h10Get : ∀ idx, idx ∈ [pLeft, pLeftCnt, pBaseWords, pLoLimbs, pHiLimbs, pCapLimbs,
                pCapWords, pMode, pBuf, pBitIdx, pExp64, pColLimit] → l10.get idx = l2.get idx := fun idx hidx => by
              have hEq : l10.get idx = l9.get idx := h10Keep idx (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx ⊢
                rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              rw [hEq]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
              rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (h9O _ (by decide) (by decide)).trans ((h8O _ (by decide)).trans (h7O _ (by decide)))
            have hWrapCarry : (UInt64.ofNat carry).toUInt32 = UInt32.ofNat carry := by
              apply UInt32.toNat_inj.mp
              rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by change carry < 18446744073709551616; omega),
                UInt32.toNat_ofNat_of_lt' (by change carry < 4294967296; omega)]
              exact Nat.mod_eq_of_lt hCarryLt
            simp only [Wasm.wp_localGet_cons, hGetV, h10Acc, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapCarry]
            refine wp_set_pow hSh10 (by decide) fun l11 hSh11 h11Aux h11O => ?_
            simp only [Wasm.wp_localGet_cons, hGetV, h11Aux]
            apply Wasm.wp_iff_cons rfl
            by_cases hCarryNz : carry ≠ 0
            · -- `carry ≠ 0`: write `carry` at `colLim` (promoting first if `colLim = 2 * cap2`)!
              have hCarryWNe : UInt32.ofNat carry ≠ 0 := by
                intro hZ; have := congrArg UInt32.toNat hZ
                rw [UInt32.toNat_ofNat_of_lt' (by change carry < 4294967296; omega), UInt32.toNat_zero] at this
                exact hCarryNz this
              rw [ite_eq_left hCarryWNe]
              simp only [List.append_assoc, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, hGetV, h11O pColLimit (by decide), h10Get pColLimit (by simp), h2CL,
                h11O pCapWords (by decide), h10Get pCapWords (by simp), h2CW, Wasm.wp_eq_cons]
              -- Continuation after optional late-carry promote (`colLim < 2 * cap3`)!
              have hAfterCarryProm : ∀ (Q3 : Wasm.Assertion Unit)
                  (hExit3 : ∀ (stF : Store Unit) (lF : Wasm.Locals), Wasm.wp n [.br 1] Q1 stF { lF with values := [] } {} →
                    Q3 (.Fallthrough stF { lF with values := [] }))
                  (st3 : Store Unit) (l3 : Wasm.Locals) (mode3 buf3 cap3 : Nat),
                  PowShape l3 →
                  BufInv n R view start g a b wL x y Llo Lhi mode3 buf3 cap3 st3 →
                  colLim < 2 * cap3 →
                  wordsValue (readWordAt st3.mem buf3) colLim + carry * 2 ^ (32 * colLim) = x ^ (y >>> k) →
                  l3.get pLeft = some (.i32 (UInt32.ofNat wL.value)) →
                  l3.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)) →
                  l3.get pExp64 = some (.i64 (UInt64.ofNat y)) →
                  l3.get pLoLimbs = some (.i32 (UInt32.ofNat Llo)) →
                  l3.get pHiLimbs = some (.i32 (UInt32.ofNat Lhi)) →
                  l3.get pBaseWords = some (.i32 (UInt32.ofNat nw)) →
                  l3.get pBitIdx = some (.i32 (UInt32.ofNat k)) →
                  l3.get pMode = some (.i32 (UInt32.ofNat mode3)) →
                  l3.get pBuf = some (.i32 (UInt32.ofNat buf3)) →
                  l3.get pCapLimbs = some (.i32 (UInt32.ofNat cap3)) →
                  l3.get pCapWords = some (.i32 (UInt32.ofNat (2 * cap3))) →
                  l3.get pColLimit = some (.i32 (UInt32.ofNat colLim)) →
                  l3.get pAux = some (.i32 (UInt32.ofNat carry)) →
                  Wasm.wp n (powWordAddrProg pBuf pColLimit ++ [
                    .localGet pAux, .store32 0,
                    .localGet pColLimit, .const 1, .add, .localSet pCurWords]) Q3 st3 { l3 with values := [] } {} := by
                intro Q3 hExit3 st3 l3 mode3 buf3 cap3 hSh3 hInv3 hColLt3 hMulEq3
                  h3Left h3Cnt h3Exp h3Lo h3Hi h3BW h3Bit h3Mode h3Buf h3Cap h3CW h3CL h3Aux
                obtain ⟨hBufFit3, hBufIn3, hCapBnd3, _, _⟩ := hInv3.facts hMem hRepL hHiBnd (by omega)
                obtain ⟨hWAddr, _⟩ := powWordAddr_val (bufAddr := buf3) (idx := colLim) (by omega)
                have hInC : ¬ (st3.mem.pages * 65536 < (UInt32.ofNat (buf3 + headerBytes + 4 * colLim)).toNat + 4) := by
                  rw [UInt32.toNat_ofNat_of_lt' (by omega)]; unfold wasmPageBytes at hBufIn3; omega
                have hAdd1 : (1 : UInt32) + UInt32.ofNat colLim = UInt32.ofNat (colLim + 1) := by
                  apply UInt32.toNat_inj.mp
                  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
                    UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega
                simp only [powWordAddrProg, List.cons_append, List.nil_append,
                  Wasm.wp_localGet_cons, hGetV, h3Buf, h3CL, h3Aux, Wasm.wp_const_cons,
                  Wasm.wp_shl_cons, Wasm.wp_add_cons, hWAddr, Wasm.wp_store32_cons,
                  UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInC, hAdd1]
                refine wp_set_pow hSh3 (by decide) fun lF hShF hFCur hFO => ?_
                rw [Wasm.wp_nil]
                set memF := st3.mem.write32 (UInt32.ofNat (buf3 + headerBytes + 4 * colLim)) (UInt32.ofNat carry)
                have hInvF := hInv3.write_payload (mem' := memF) rfl fun p hp =>
                  mem_write32_byte_outside (by
                    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
                    rcases hp with h1 | h2; exact .inl (by omega); exact .inr (by omega))
                have hValF : wordsValue (readWordAt memF buf3) (colLim + 1) = x ^ (y >>> k) := by
                  unfold wordsValue
                  have hLow : wordsValue (readWordAt memF buf3) colLim = wordsValue (readWordAt st3.mem buf3) colLim :=
                    wordsValue_congr fun j hj => write32_readWordAt_ne st3.mem buf3 colLim j _ (by omega) (by omega) (by omega)
                  have hHiW : (readWordAt memF buf3 colLim).toNat = carry := by
                    rw [write32_readWordAt_eq st3.mem buf3 colLim _ (by omega),
                      UInt32.toNat_ofNat_of_lt' (by change carry < 4294967296; omega)]
                  rw [hLow, hHiW]; exact hMulEq3
                have hTopF : readWordAt memF buf3 (colLim + 1 - 1) ≠ 0 := by
                  simp only [Nat.add_sub_cancel]
                  rw [write32_readWordAt_eq st3.mem buf3 colLim _ (by omega)]; exact hCarryWNe
                exact hExit3 _ _ (hFinishIter { st3 with mem := memF } lF mode3 buf3 cap3 (colLim + 1) hShF hInvF
                  (by omega) (by omega) hValF hTopF
                  (by rw [hFO pLeft (by decide), h3Left]) (by rw [hFO pLeftCnt (by decide), h3Cnt])
                  (by rw [hFO pExp64 (by decide), h3Exp]) (by rw [hFO pLoLimbs (by decide), h3Lo])
                  (by rw [hFO pHiLimbs (by decide), h3Hi]) (by rw [hFO pBaseWords (by decide), h3BW])
                  (by rw [hFO pBitIdx (by decide), h3Bit]) (by rw [hFO pMode (by decide), h3Mode])
                  (by rw [hFO pBuf (by decide), h3Buf]) (by rw [hFO pCapLimbs (by decide), h3Cap])
                  (by rw [hFO pCapWords (by decide), h3CW]) hFCur)
              apply Wasm.wp_iff_cons rfl
              by_cases hNeedPromC : colLim = 2 * cap2
              · -- Late-carry promote!
                have hEqW : UInt32.ofNat colLim = UInt32.ofNat (2 * cap2) := by rw [hNeedPromC]
                have hGePow64 : 2 ^ (64 * cap2) ≤ x ^ y := by
                  have h1 : 2 ^ (64 * cap2) ≤ carry * 2 ^ (32 * colLim) := by
                    rw [hNeedPromC, show 32 * (2 * cap2) = 64 * cap2 by omega]
                    exact Nat.le_mul_of_pos_left _ (by omega)
                  have h2 : carry * 2 ^ (32 * colLim) ≤ x ^ (y >>> k) := by
                    rw [← hMulValEq, ← hMulEq]; unfold colLim nw; omega
                  exact Nat.le_trans (Nat.le_trans h1 h2) (Nat.pow_le_pow_right (by omega) hExpKLe)
                have hLenGtCap2 : cap2 + 1 ≤ (naturalLimbs (x ^ y)).length :=
                  limbs_ge_succ_of_intermediate_ge (by omega) hGePow64
                have hMode23 : mode2 = 2 ∨ mode2 = 3 := by
                  cases hInv2 with
                  | mode0 _ _ _ _ _ _ hCapEq => omega
                  | mode1 => omega
                  | mode2 => exact .inl rfl
                  | mode3 => exact .inr rfl
                have hCap2Lo : cap2 = Llo := by cases hInv2 <;> first | omega | rfl
                have hLenHi : (naturalLimbs (x ^ y)).length = Lhi := by omega
                rw [ite_eq_left hEqW, ite_eq_left (by decide)]
                simp only [List.take_zero, List.drop_zero, List.nil_append,
                  Wasm.wp_localGet_cons, hGetV, h11O pCapWords (by decide), h10Get pCapWords (by simp), h2CW]
                refine wp_set_pow hSh11 (by decide) fun l12 hSh12 h12Cur h12O => ?_
                refine wp_powPromote (curWords := 2 * Llo) alloc hViewGrow hCutOom inst rel
                  (fun c hc => by cases c <;> first | exact hLift2 _ hc | cases hc)
                  hMem hRepL hBlkL hLarge hLloPos hLenHi
                  hHiBnd hMode23 (Nat.le_refl _) (hCap2Lo ▸ hInv10) hSh12
                  (by rw [h12O pMode (by decide), h11O pMode (by decide), h10Get pMode (by simp), h2Mode])
                  (by rw [h12O pBuf (by decide), h11O pBuf (by decide), h10Get pBuf (by simp), h2Buf])
                  (by rw [h12O pHiLimbs (by decide), h11O pHiLimbs (by decide), h10Get pHiLimbs (by simp), h2Hi])
                  (by rw [h12Cur, hCap2Lo]) fun stP lP bufP hShP hInvP hPMode hPBuf hPCap hPCW hPWords hPO => ?_
                simp only [Wasm.wp_localGet_cons, hGetV,
                  hPO pAccLoM (by decide), h12O pAccLoM (by decide), h11O pAccLoM (by decide), h10Acc,
                  Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapCarry]
                refine wp_set_pow hShP (by decide) fun l13 hSh13 h13Aux h13O => ?_
                rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
                have hMulEqP : wordsValue (readWordAt stP.mem bufP) colLim + carry * 2 ^ (32 * colLim) = x ^ (y >>> k) := by
                  unfold colLim nw
                  rw [wordsValue_congr fun j hj => hPWords j (by unfold colLim nw at *; omega), ← hMulValEq]
                  exact hMulEq
                exact hAfterCarryProm _ (fun stF lF hBr => by
                    simp only [List.take_zero, List.drop_zero, List.nil_append]
                    rw [Wasm.wp_nil]; exact hExit2 stF lF hBr)
                  stP l13 0 bufP Lhi hSh13 hInvP (by omega) hMulEqP
                  (by rw [h13O pLeft (by decide), hPO pLeft (by decide), h12O pLeft (by decide), h11O pLeft (by decide), h10Get pLeft (by simp), h2Left])
                  (by rw [h13O pLeftCnt (by decide), hPO pLeftCnt (by decide), h12O pLeftCnt (by decide), h11O pLeftCnt (by decide), h10Get pLeftCnt (by simp), h2Cnt])
                  (by rw [h13O pExp64 (by decide), hPO pExp64 (by decide), h12O pExp64 (by decide), h11O pExp64 (by decide), h10Get pExp64 (by simp), h2Exp])
                  (by rw [h13O pLoLimbs (by decide), hPO pLoLimbs (by decide), h12O pLoLimbs (by decide), h11O pLoLimbs (by decide), h10Get pLoLimbs (by simp), h2Lo])
                  (by rw [h13O pHiLimbs (by decide), hPO pHiLimbs (by decide), h12O pHiLimbs (by decide), h11O pHiLimbs (by decide), h10Get pHiLimbs (by simp), h2Hi])
                  (by rw [h13O pBaseWords (by decide), hPO pBaseWords (by decide), h12O pBaseWords (by decide), h11O pBaseWords (by decide), h10Get pBaseWords (by simp), h2BW])
                  (by rw [h13O pBitIdx (by decide), hPO pBitIdx (by decide), h12O pBitIdx (by decide), h11O pBitIdx (by decide), h10Get pBitIdx (by simp), h2Bit])
                  (by rw [h13O pMode (by decide), hPMode]; rfl)
                  (by rw [h13O pBuf (by decide), hPBuf])
                  (by rw [h13O pCapLimbs (by decide), hPCap])
                  (by rw [h13O pCapWords (by decide), hPCW])
                  (by rw [h13O pColLimit (by decide), hPO pColLimit (by decide), h12O pColLimit (by decide), h11O pColLimit (by decide), h10Get pColLimit (by simp), h2CL])
                  h13Aux
              · -- No late-carry promote needed (`colLim < 2 * cap2`)!
                have hNeW : ¬ (UInt32.ofNat colLim = UInt32.ofNat (2 * cap2)) := by
                  intro hE
                  have := congrArg UInt32.toNat hE
                  rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this; omega
                rw [ite_eq_right hNeW, ite_eq_right (by decide), Wasm.wp_nil]
                simp only [List.take_zero, List.drop_zero, List.nil_append]
                exact hAfterCarryProm _ (fun stF lF hBr => by
                    simp only [List.take_zero, List.drop_zero, List.nil_append]
                    rw [Wasm.wp_nil]; exact hExit2 stF lF hBr)
                  { st2 with mem := mem10 } l11 mode2 buf2 cap2 hSh11 hInv10 (by omega)
                  (by rw [← hMulValEq]; exact hMulEq)
                  (by rw [h11O pLeft (by decide), h10Get pLeft (by simp), h2Left])
                  (by rw [h11O pLeftCnt (by decide), h10Get pLeftCnt (by simp), h2Cnt])
                  (by rw [h11O pExp64 (by decide), h10Get pExp64 (by simp), h2Exp])
                  (by rw [h11O pLoLimbs (by decide), h10Get pLoLimbs (by simp), h2Lo])
                  (by rw [h11O pHiLimbs (by decide), h10Get pHiLimbs (by simp), h2Hi])
                  (by rw [h11O pBaseWords (by decide), h10Get pBaseWords (by simp), h2BW])
                  (by rw [h11O pBitIdx (by decide), h10Get pBitIdx (by simp), h2Bit])
                  (by rw [h11O pMode (by decide), h10Get pMode (by simp), h2Mode])
                  (by rw [h11O pBuf (by decide), h10Get pBuf (by simp), h2Buf])
                  (by rw [h11O pCapLimbs (by decide), h10Get pCapLimbs (by simp), h2Cap])
                  (by rw [h11O pCapWords (by decide), h10Get pCapWords (by simp), h2CW])
                  (by rw [h11O pColLimit (by decide), h10Get pColLimit (by simp), h2CL])
                  h11Aux
            · -- `carry = 0`: `curWords := colLim`!
              have hC0 : carry = 0 := Classical.byContradiction hCarryNz
              subst hC0
              rw [ite_eq_right (by decide)]
              simp only [Wasm.wp_localGet_cons, hGetV, h11O pColLimit (by decide), h10Get pColLimit (by simp), h2CL]
              refine wp_set_pow hSh11 (by decide) fun lF hShF hFCur hFO => ?_
              rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
              rw [Wasm.wp_nil]
              have hValF : wordsValue (readWordAt mem10 buf2) colLim = x ^ (y >>> k) := by
                rw [← hMulValEq, ← hMulEq]; simp [colLim, nw]
              have hTopF : readWordAt mem10 buf2 (colLim - 1) ≠ 0 := by
                intro hZ
                have hSqLB := pow32_le_of_wordsValue_top_nz hmSqPos hVal2 hTop2
                have hBaseLB := pow32_le_of_wordsValue_top_nz hnwPos hValX hTopX
                have hProdLB : 2 ^ (32 * (colLim - 1)) ≤ x ^ (y >>> k) := by
                  rw [← hMulValEq]
                  have hP : 2 ^ (32 * (colLim - 1)) = 2 ^ (32 * (mSq - 1)) * 2 ^ (32 * (nw - 1)) := by
                    rw [← Nat.pow_add]; congr 1; unfold colLim; omega
                  rw [hP]; exact Nat.mul_le_mul hSqLB hBaseLB
                have hProdUB : x ^ (y >>> k) < 2 ^ (32 * (colLim - 1)) := by
                  have hValSplit : wordsValue (readWordAt mem10 buf2) colLim =
                      wordsValue (readWordAt mem10 buf2) (colLim - 1) +
                      (readWordAt mem10 buf2 (colLim - 1)).toNat * 2 ^ (32 * (colLim - 1)) := by
                    conv_lhs => rw [show colLim = (colLim - 1) + 1 by unfold colLim; omega]
                    rfl
                  rw [← hValF, hValSplit, show (readWordAt mem10 buf2 (colLim - 1)).toNat = 0 by rw [hZ]; rfl]
                  simp only [Nat.zero_mul, Nat.add_zero]
                  exact wordsValue_lt_pow32 (readWordAt mem10 buf2) (colLim - 1)
                omega
              exact hExit2 _ _ (hFinishIter { st2 with mem := mem10 } lF mode2 buf2 cap2 colLim hShF hInv10
                (by unfold colLim; omega) hColLe2 hValF hTopF
                (by rw [hFO pLeft (by decide), h11O pLeft (by decide), h10Get pLeft (by simp), h2Left])
                (by rw [hFO pLeftCnt (by decide), h11O pLeftCnt (by decide), h10Get pLeftCnt (by simp), h2Cnt])
                (by rw [hFO pExp64 (by decide), h11O pExp64 (by decide), h10Get pExp64 (by simp), h2Exp])
                (by rw [hFO pLoLimbs (by decide), h11O pLoLimbs (by decide), h10Get pLoLimbs (by simp), h2Lo])
                (by rw [hFO pHiLimbs (by decide), h11O pHiLimbs (by decide), h10Get pHiLimbs (by simp), h2Hi])
                (by rw [hFO pBaseWords (by decide), h11O pBaseWords (by decide), h10Get pBaseWords (by simp), h2BW])
                (by rw [hFO pBitIdx (by decide), h11O pBitIdx (by decide), h10Get pBitIdx (by simp), h2Bit])
                (by rw [hFO pMode (by decide), h11O pMode (by decide), h10Get pMode (by simp), h2Mode])
                (by rw [hFO pBuf (by decide), h11O pBuf (by decide), h10Get pBuf (by simp), h2Buf])
                (by rw [hFO pCapLimbs (by decide), h11O pCapLimbs (by decide), h10Get pCapLimbs (by simp), h2Cap])
                (by rw [hFO pCapWords (by decide), h11O pCapWords (by decide), h10Get pCapWords (by simp), h2CW])
                hFCur)
          -- Now run the pre-mul promote check (`colLim > 2 * cap1`)!
          simp only [Wasm.wp_localGet_cons, hGetV, h6CL, h6O pCapWords (by decide), h5Get pCapWords (by simp),
            h1CW, Wasm.wp_gtU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hNeedPromM : 2 * cap1 < colLim
          · have hGtW : UInt32.ofNat colLim > UInt32.ofNat (2 * cap1) := by
              have hSumLt : mSq + nw < UInt32.size := by have := hnwLe2; have := hBaseLeLo; omega
              rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by unfold colLim; omega)]; exact hNeedPromM
            have hGePow64 : 2 ^ (64 * cap1) ≤ x ^ y := by
              have hSqLB := pow32_le_of_wordsValue_top_nz hmSqPos hValSq hTopSq
              have hBaseLB := pow32_le_of_wordsValue_top_nz hnwPos hValX hTopX
              have h1 : 2 ^ (64 * cap1) ≤ 2 ^ (32 * (mSq - 1)) * 2 ^ (32 * (nw - 1)) := by
                rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); unfold colLim at hNeedPromM; omega
              exact Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul hSqLB hBaseLB)) hMulLeFinal
            have hLenGtCap1 : cap1 + 1 ≤ (naturalLimbs (x ^ y)).length :=
              limbs_ge_succ_of_intermediate_ge (by omega) hGePow64
            have hMode23 : mode1 = 2 ∨ mode1 = 3 := by
              cases hInv1 with
              | mode0 _ _ _ _ _ _ hCapEq => omega
              | mode1 => omega
              | mode2 => exact .inl rfl
              | mode3 => exact .inr rfl
            have hCap1Lo : cap1 = Llo := by cases hInv1 <;> first | omega | rfl
            have hLenHi : (naturalLimbs (x ^ y)).length = Lhi := by omega
            have hColLeHi : colLim ≤ 2 * Lhi := by
              by_contra hBig
              have hSqLB := pow32_le_of_wordsValue_top_nz hmSqPos hValSq hTopSq
              have hBaseLB := pow32_le_of_wordsValue_top_nz hnwPos hValX hTopX
              have h1 : 2 ^ (64 * Lhi) ≤ 2 ^ (32 * (mSq - 1)) * 2 ^ (32 * (nw - 1)) := by
                rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); unfold colLim at hBig; omega
              have hGe := Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul hSqLB hBaseLB)) hMulLeFinal
              have hLhiGt : Lhi + 1 ≤ (naturalLimbs (x ^ y)).length :=
                limbs_ge_succ_of_intermediate_ge (by omega) hGe
              omega
            rw [ite_eq_left hGtW, ite_eq_left (by decide)]
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            refine wp_powPromote (curWords := mSq) alloc hViewGrow hCutOom inst rel
              (fun c hc => by cases c <;> first | exact hLift1 _ hc | cases hc)
              hMem hRepL hBlkL hLarge hLloPos hLenHi
              hHiBnd hMode23 (by omega) (hCap1Lo ▸ hInv5) hSh6
              (by rw [h6O pMode (by decide), h5Get pMode (by simp), h1Mode])
              (by rw [h6O pBuf (by decide), h5Get pBuf (by simp), h1Buf])
              (by rw [h6O pHiLimbs (by decide), h5Get pHiLimbs (by simp), h1Hi])
              (by rw [h6O pCurWords (by decide), h5Cur])
              fun stP lP bufP hShP hInvP hPMode hPBuf hPCap hPCW hPWords hPO => ?_
            rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
            exact hAfterMulPromote _ (fun c hc => by cases c <;> first | exact hLift1 _ hc | cases hc)
              (fun stF lF hBr => by simpa only [List.take_zero, List.drop_zero, List.nil_append] using hBr)
              stP lP 0 bufP Lhi hShP hInvP hColLeHi (by omega)
              (by rw [wordsValue_congr hPWords]; exact hValSq)
              (by rw [hPWords (mSq - 1) (by omega)]; exact hTopSq)
              (by rw [hPO pLeft (by decide), h6O pLeft (by decide), h5Get pLeft (by simp), h1Left])
              (by rw [hPO pLeftCnt (by decide), h6O pLeftCnt (by decide), h5Get pLeftCnt (by simp), h1Cnt])
              (by rw [hPO pExp64 (by decide), h6O pExp64 (by decide), h5Get pExp64 (by simp), h1Exp])
              (by rw [hPO pLoLimbs (by decide), h6O pLoLimbs (by decide), h5Get pLoLimbs (by simp), h1Lo])
              (by rw [hPO pHiLimbs (by decide), h6O pHiLimbs (by decide), h5Get pHiLimbs (by simp), h1Hi])
              (by rw [hPO pBaseWords (by decide), h6O pBaseWords (by decide), h5Get pBaseWords (by simp), h1BW])
              (by rw [hPO pBitIdx (by decide), h6O pBitIdx (by decide), h5Get pBitIdx (by simp), h1Bit])
              hPMode hPBuf hPCap hPCW
              (by rw [hPO pCurWords (by decide), h6O pCurWords (by decide), h5Cur])
              (by rw [hPO pColLimit (by decide), h6CL])
          · -- No pre-mul promote needed (`colLim ≤ 2 * cap1`)!
            have hLeW : ¬ (UInt32.ofNat colLim > UInt32.ofNat (2 * cap1)) := by
              have hSumLt : mSq + nw < UInt32.size := by have := hnwLe2; have := hBaseLeLo; omega
              rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by unfold colLim; omega)]; exact hNeedPromM
            rw [ite_eq_right hLeW, ite_eq_right (by decide), Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append]
            exact hAfterMulPromote _ (fun c hc => by cases c <;> first | exact hLift1 _ hc | cases hc)
              (fun stF lF hBr => by simpa only [List.take_zero, List.drop_zero, List.nil_append] using hBr)
              { st1 with mem := mem5 } l6 mode1 buf1 cap1 hSh6 hInv5
              (by omega) (by omega) hValSq hTopSq
              (by rw [h6O pLeft (by decide), h5Get pLeft (by simp), h1Left])
              (by rw [h6O pLeftCnt (by decide), h5Get pLeftCnt (by simp), h1Cnt])
              (by rw [h6O pExp64 (by decide), h5Get pExp64 (by simp), h1Exp])
              (by rw [h6O pLoLimbs (by decide), h5Get pLoLimbs (by simp), h1Lo])
              (by rw [h6O pHiLimbs (by decide), h5Get pHiLimbs (by simp), h1Hi])
              (by rw [h6O pBaseWords (by decide), h5Get pBaseWords (by simp), h1BW])
              (by rw [h6O pBitIdx (by decide), h5Get pBitIdx (by simp), h1Bit])
              (by rw [h6O pMode (by decide), h5Get pMode (by simp), h1Mode])
              (by rw [h6O pBuf (by decide), h5Get pBuf (by simp), h1Buf])
              (by rw [h6O pCapLimbs (by decide), h5Get pCapLimbs (by simp), h1Cap])
              (by rw [h6O pCapWords (by decide), h5Get pCapWords (by simp), h1CW])
              (by rw [h6O pCurWords (by decide), h5Cur]) h6CL
        · -- Bit `k` is 0: skip multiply, `x ^ (y >>> k) = (x ^ (y >>> (k+1)))^2`!
          have hBit0 : (y >>> k) % 2 = 0 := by omega
          simp only [hBit0, show ¬ (UInt32.ofNat 0 ≠ 0) by decide, ↓reduceIte]
          rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          have hSqValEq : x ^ (y >>> (k + 1)) * x ^ (y >>> (k + 1)) = x ^ (y >>> k) := by
            rw [← Nat.pow_add, show (y >>> (k + 1)) + (y >>> (k + 1)) = y >>> k by omega]
          exact hFinishIter { st1 with mem := mem5 } l5 mode1 buf1 cap1 mSq hSh5 hInv5
            hmSqPos (by omega) (hValSq.trans hSqValEq) hTopSq
            (by rw [h5Get pLeft (by simp), h1Left]) (by rw [h5Get pLeftCnt (by simp), h1Cnt])
            (by rw [h5Get pExp64 (by simp), h1Exp]) (by rw [h5Get pLoLimbs (by simp), h1Lo])
            (by rw [h5Get pHiLimbs (by simp), h1Hi]) (by rw [h5Get pBaseWords (by simp), h1BW])
            (by rw [h5Get pBitIdx (by simp), h1Bit]) (by rw [h5Get pMode (by simp), h1Mode])
            (by rw [h5Get pBuf (by simp), h1Buf]) (by rw [h5Get pCapLimbs (by simp), h1Cap])
            (by rw [h5Get pCapWords (by simp), h1CW]) h5Cur
      -- Run the pre-squaring promote check (`curW > capL`)!
      simp only [Wasm.wp_localGet_cons, hGetV, hAO pCurWords (by decide), hLCur,
        hAO pCapLimbs (by decide), hLCap, Wasm.wp_gtU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hNeedPromS : capL < curW
      · have hGtW : UInt32.ofNat curW > UInt32.ofNat capL := by
          rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLt32,
            UInt32.toNat_ofNat_of_lt' hCurLt32]; exact hNeedPromS
        have hGePow64 : 2 ^ (64 * capL) ≤ x ^ y := by
          have hCurLB := pow32_le_of_wordsValue_top_nz hCurPos hValL hTopL
          have h1 : 2 ^ (64 * capL) ≤ 2 ^ (32 * (curW - 1)) * 2 ^ (32 * (curW - 1)) := by
            rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); omega
          exact Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul hCurLB hCurLB)) hCurSqLe
        have hLenGtCapL : capL + 1 ≤ (naturalLimbs (x ^ y)).length :=
          limbs_ge_succ_of_intermediate_ge (by omega) hGePow64
        have hMode23 : modeL = 2 ∨ modeL = 3 := by
          cases hInvL with
          | mode0 _ _ _ _ _ _ hCapEq => omega
          | mode1 => omega
          | mode2 => exact .inl rfl
          | mode3 => exact .inr rfl
        have hCapLLo : capL = Llo := by cases hInvL <;> first | omega | rfl
        have hLenHi : (naturalLimbs (x ^ y)).length = Lhi := by omega
        have hCurLeHi : curW ≤ Lhi := by
          by_contra hBig
          have hCurLB := pow32_le_of_wordsValue_top_nz hCurPos hValL hTopL
          have h1 : 2 ^ (64 * Lhi) ≤ 2 ^ (32 * (curW - 1)) * 2 ^ (32 * (curW - 1)) := by
            rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by omega); omega
          have hGe := Nat.le_trans h1 (Nat.mul_le_mul hCurLB hCurLB)
          have := limbs_ge_succ_of_intermediate_ge hCurSqLe hGe; omega
        rw [ite_eq_left hGtW, ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [← List.append_nil (powPromoteProg inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx)]
        refine wp_powPromote (curWords := curW) alloc hViewGrow hCutOom inst rel
          (fun c hc => by cases c <;> first | exact hc | cases hc)
          hMem hRepL hBlkL hLarge hLloPos hLenHi
          hHiBnd hMode23 (by omega) hInvL hShA
          (by rw [hAO pMode (by decide), hLMode])
          (by rw [hAO pBuf (by decide), hLBuf])
          (by rw [hAO pHiLimbs (by decide), hLHi])
          (by rw [hAO pCurWords (by decide), hLCur])
          fun stP lP bufP hShP hInvP hPMode hPBuf hPCap hPCW hPWords hPO => ?_
        rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hAfterSqPromote _ (fun c hc => by cases c <;> first | exact hc | cases hc)
          (fun stF lF modeF bufF capF curF hShF hInvF hFPos hFLe hFVal hFTop
              hFLeft hFCnt hFExp hFLo hFHi hFBW hFBit hFMode hFBuf hFCap hFCW hFCur => by
            rw [Wasm.wp_br_cons]
            refine ⟨⟨rfl, hShF, hFLeft, hFCnt, hFExp, hFLo, hFHi, hFBW,
              k, modeF, bufF, capF, curF, by omega, hInvF, hFBit, hFMode, hFBuf, hFCap, hFCW, hFCur,
              hFPos, hFLe, hFVal, hFTop⟩, ?_⟩
            simp only [V, hGetV, hFBit, hLBit, UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]; omega)
          stP lP 0 bufP Lhi hShP hInvP hCurLeHi
          (by rw [wordsValue_congr hPWords]; exact hValL)
          (by rw [hPWords (curW - 1) (by omega)]; exact hTopL)
          (by rw [hPO pLeft (by decide), hAO pLeft (by decide), hLLeft])
          (by rw [hPO pLeftCnt (by decide), hAO pLeftCnt (by decide), hLCnt])
          (by rw [hPO pExp64 (by decide), hAO pExp64 (by decide), hLExp])
          (by rw [hPO pLoLimbs (by decide), hAO pLoLimbs (by decide), hLLo])
          (by rw [hPO pHiLimbs (by decide), hAO pHiLimbs (by decide), hLHi])
          (by rw [hPO pBaseWords (by decide), hAO pBaseWords (by decide), hLBW])
          (by rw [hPO pBitIdx (by decide), hABit])
          hPMode hPBuf hPCap hPCW
          (by rw [hPO pCurWords (by decide), hAO pCurWords (by decide), hLCur])
      · -- No pre-squaring promote needed (`curW ≤ capL`)!
        have hLeW : ¬ (UInt32.ofNat curW > UInt32.ofNat capL) := by
          rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCapLt32,
            UInt32.toNat_ofNat_of_lt' hCurLt32]; exact hNeedPromS
        rw [ite_eq_right hLeW, ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hAfterSqPromote _ (fun c hc => by cases c <;> first | exact hc | cases hc)
          (fun stF lF modeF bufF capF curF hShF hInvF hFPos hFLe hFVal hFTop
              hFLeft hFCnt hFExp hFLo hFHi hFBW hFBit hFMode hFBuf hFCap hFCW hFCur => by
            rw [Wasm.wp_br_cons]
            refine ⟨⟨rfl, hShF, hFLeft, hFCnt, hFExp, hFLo, hFHi, hFBW,
              k, modeF, bufF, capF, curF, by omega, hInvF, hFBit, hFMode, hFBuf, hFCap, hFCW, hFCur,
              hFPos, hFLe, hFVal, hFTop⟩, ?_⟩
            simp only [V, hGetV, hFBit, hLBit, UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]; omega)
          stL lA modeL bufL capL hShA hInvL (by omega) hValL hTopL
          (by rw [hAO pLeft (by decide), hLLeft]) (by rw [hAO pLeftCnt (by decide), hLCnt])
          (by rw [hAO pExp64 (by decide), hLExp]) (by rw [hAO pLoLimbs (by decide), hLLo])
          (by rw [hAO pHiLimbs (by decide), hLHi]) (by rw [hAO pBaseWords (by decide), hLBW])
          hABit (by rw [hAO pMode (by decide), hLMode]) (by rw [hAO pBuf (by decide), hLBuf])
          (by rw [hAO pCapLimbs (by decide), hLCap]) (by rw [hAO pCapWords (by decide), hLCW])
          (by rw [hAO pCurWords (by decide), hLCur])

/-- General limb-by-limb equivalence with `writeNaturalBytes`: used by both `powSingleBit`
and `exp64 = 1` copy loop! -/
private theorem mem_eq_writeNaturalBytes_of_limbs {mem baseMem : Wasm.Mem} {addr v : Nat}
    (hPages : mem.pages = baseMem.pages)
    (hFit : addr + headerBytes + naturalLimbBytes * (naturalLimbs v).length ≤ UInt32.size)
    (hHdr : ∀ p, addr ≤ p → p < addr + headerBytes →
      mem.bytes p = (writeHeader32 baseMem (UInt32.ofNat addr) ObjectKind.natural.code
        bigNaturalMarker (UInt32.ofNat (naturalLimbs v).length)
        (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs v).length))).bytes p)
    (hOut : ∀ p, p < addr ∨ addr + headerBytes + naturalLimbBytes * (naturalLimbs v).length ≤ p →
      mem.bytes p = baseMem.bytes p)
    (hLimbs : ∀ (i : Nat) (hi : i < (naturalLimbs v).length) (d : Nat), d < 8 →
      mem.bytes (addr + headerBytes + 8 * i + d) =
        ((naturalLimbs v)[i] >>> UInt64.ofNat (8 * d)).toUInt8) :
    mem = writeNaturalBytes baseMem (UInt32.ofNat addr) v := by
  set ls := naturalLimbs v
  set L := ls.length
  have hAlign : align8 (headerBytes + naturalLimbBytes * L) = headerBytes + naturalLimbBytes * L := by
    unfold align8 headerBytes naturalLimbBytes; omega
  set allocSize := headerBytes + naturalLimbBytes * L
  set m0 := zeroMemWords baseMem (UInt32.ofNat addr) (allocSize / 4)
  set hdrMem := writeHeader32 m0 (UInt32.ofNat addr) ObjectKind.natural.code
    bigNaturalMarker (UInt32.ofNat L) (UInt32.ofNat allocSize)
  have hWN : writeNaturalBytes baseMem (UInt32.ofNat addr) v =
      writeLimbsWasm hdrMem (UInt32.ofNat addr) 0 ls := by
    unfold writeNaturalBytes; dsimp only; rw [hAlign]
  rw [hWN]
  have hAddrN : (UInt32.ofNat addr).toNat = addr := UInt32.toNat_ofNat_of_lt' (by
    unfold headerBytes naturalLimbBytes at hFit; omega)
  have hLimbsSpec : ∀ (m : Wasm.Mem) (startIdx : Nat) (xs : List UInt64) (p : Nat),
      addr + headerBytes + 8 * (startIdx + xs.length) ≤ UInt32.size →
      (writeLimbsWasm m (UInt32.ofNat addr) startIdx xs).pages = m.pages ∧
      (p < addr + headerBytes + 8 * startIdx ∨ addr + headerBytes + 8 * (startIdx + xs.length) ≤ p →
        (writeLimbsWasm m (UInt32.ofNat addr) startIdx xs).bytes p = m.bytes p) ∧
      (∀ (i : Nat) (hi : i < xs.length) (d : Nat), d < 8 →
        p = addr + headerBytes + 8 * (startIdx + i) + d →
        (writeLimbsWasm m (UInt32.ofNat addr) startIdx xs).bytes p =
          (xs[i] >>> UInt64.ofNat (8 * d)).toUInt8) := by
    intro m startIdx xs
    induction xs generalizing m startIdx with
    | nil =>
      intro p _; refine ⟨rfl, fun _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons hd tl ih =>
      intro p hF
      simp only [List.length_cons] at hF
      have hOffEq : UInt32.ofNat addr + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx) =
          UInt32.ofNat (addr + headerBytes + 8 * startIdx) := by
        apply UInt32.toNat_inj.mp
        have hU : UInt32.size = 4294967296 := rfl
        rw [UInt32.toNat_add, hAddrN, UInt32.toNat_ofNat_of_lt' (by unfold headerBytes naturalLimbBytes at *; omega),
          UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by unfold headerBytes naturalLimbBytes at *; omega)]; unfold naturalLimbBytes; omega
      have hHeadN : (UInt32.ofNat (addr + headerBytes + 8 * startIdx)).toNat = addr + headerBytes + 8 * startIdx :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hStep : writeLimbsWasm m (UInt32.ofNat addr) startIdx (hd :: tl) =
          writeLimbsWasm (m.write64 (UInt32.ofNat (addr + headerBytes + 8 * startIdx)) hd)
            (UInt32.ofNat addr) (startIdx + 1) tl := by
        simp only [writeLimbsWasm, hOffEq]
      rw [hStep]
      have hRec := ih (m.write64 (UInt32.ofNat (addr + headerBytes + 8 * startIdx)) hd) (startIdx + 1) p (by omega)
      refine ⟨hRec.1, fun hp => ?_, fun i hi d hd8 hp => ?_⟩
      · simp only [List.length_cons] at hp
        rcases hp with h1 | h2
        · rw [hRec.2.1 (.inl (by omega)), mem_write64_byte_outside (.inl (by rw [hHeadN]; omega))]
        · rw [hRec.2.1 (.inr (by omega)), mem_write64_byte_outside (.inr (by rw [hHeadN]; omega))]
      · cases i with
        | zero =>
          simp only [Nat.add_zero] at hp
          rw [hRec.2.1 (.inl (by omega))]
          subst hp
          have hC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
          have hMask : ∀ x : UInt8, x &&& 255 = x := by decide
          unfold Wasm.Mem.write64; simp only [hHeadN]
          rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hMask]
        | succ i' =>
          have hEqI : startIdx + (i' + 1) = (startIdx + 1) + i' := by omega
          exact hRec.2.2 i' (by simp only [List.length_cons] at hi; omega) d hd8 (by rw [← hEqI]; exact hp)
  have hFinalPg : (writeLimbsWasm hdrMem (UInt32.ofNat addr) 0 ls).pages = baseMem.pages := by
    rw [(hLimbsSpec hdrMem 0 ls 0 (by unfold naturalLimbBytes at hFit; omega)).1]
    simp [hdrMem, m0]
  cases mem with
  | mk pgM bsM =>
    dsimp only at hOut hHdr hLimbs
    cases hWL : writeLimbsWasm hdrMem (UInt32.ofNat addr) 0 ls with
    | mk pgW bsW =>
      have hPgEq : pgM = pgW := by
        have h1 : pgW = baseMem.pages := by rw [hWL] at hFinalPg; exact hFinalPg
        exact hPages.trans h1.symm
      subst hPgEq
      congr 1
      funext p
      have hSpec := hLimbsSpec hdrMem 0 ls p (by unfold naturalLimbBytes at hFit; omega)
      rw [hWL] at hSpec; dsimp only at hSpec
      by_cases hInPay : addr + headerBytes ≤ p ∧ p < addr + headerBytes + 8 * L
      · set i := (p - (addr + headerBytes)) / 8
        set d := (p - (addr + headerBytes)) % 8
        have hi : i < L := by unfold i; omega
        have hd : d < 8 := by unfold d; omega
        have hpEq : p = addr + headerBytes + 8 * (0 + i) + d := by unfold i d; omega
        rw [hSpec.2.2 i hi d hd hpEq]
        have hpEq' : p = addr + headerBytes + 8 * i + d := by omega
        rw [hpEq']; exact hLimbs i hi d hd
      · rw [hSpec.2.1 (by omega)]
        by_cases hInHdr : addr ≤ p ∧ p < addr + headerBytes
        · rw [hHdr p hInHdr.1 hInHdr.2]
          have hHdrEq : ∀ (a1 a2 : Wasm.Mem),
              (writeHeader32 a1 (UInt32.ofNat addr) ObjectKind.natural.code bigNaturalMarker
                (UInt32.ofNat L) (UInt32.ofNat allocSize)).bytes p =
              (writeHeader32 a2 (UInt32.ofNat addr) ObjectKind.natural.code bigNaturalMarker
                (UInt32.ofNat L) (UInt32.ofNat allocSize)).bytes p := fun a1 a2 => by
            unfold writeHeader32
            have hAdd : ∀ off < headerBytes, (UInt32.ofNat addr + UInt32.ofNat off).toNat = addr + off := fun off hoff => by
              have hU : UInt32.size = 4294967296 := rfl
              rw [UInt32.toNat_add, hAddrN, UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at hoff; omega),
                Nat.mod_eq_of_lt (by unfold headerBytes at hoff; unfold headerBytes naturalLimbBytes at hFit; omega)]
            have hStep : ∀ (m1 m2 : Wasm.Mem) (pos v : UInt32),
                (pos.toNat ≤ p ∧ p < pos.toNat + 4 → (m1.write32 pos v).bytes p = (m2.write32 pos v).bytes p) ∧
                ((p < pos.toNat ∨ pos.toNat + 4 ≤ p) → m1.bytes p = m2.bytes p → (m1.write32 pos v).bytes p = (m2.write32 pos v).bytes p) := by
              intro m1 m2 pos v; constructor
              · intro ⟨h1, h2⟩
                have hC : p = pos.toNat ∨ p = pos.toNat + 1 ∨ p = pos.toNat + 2 ∨ p = pos.toNat + 3 := by omega
                rcases hC with rfl | rfl | rfl | rfl <;> simp [Wasm.Mem.write32]
              · intro hOut hEq; rw [mem_write32_byte_outside hOut, mem_write32_byte_outside hOut, hEq]
            by_cases c7 : addr + 28 ≤ p
            · exact (hStep _ _ _ _).1 (by rw [hAdd headerAux3Offset (by decide)]; unfold headerAux3Offset headerBytes at *; omega)
            · refine (hStep _ _ _ _).2 (by rw [hAdd headerAux3Offset (by decide)]; unfold headerAux3Offset; omega) ?_
              by_cases c6 : addr + 24 ≤ p
              · exact (hStep _ _ _ _).1 (by rw [hAdd headerAux2Offset (by decide)]; unfold headerAux2Offset; omega)
              · refine (hStep _ _ _ _).2 (by rw [hAdd headerAux2Offset (by decide)]; unfold headerAux2Offset; omega) ?_
                by_cases c5 : addr + 20 ≤ p
                · exact (hStep _ _ _ _).1 (by rw [hAdd headerAux1Offset (by decide)]; unfold headerAux1Offset; omega)
                · refine (hStep _ _ _ _).2 (by rw [hAdd headerAux1Offset (by decide)]; unfold headerAux1Offset; omega) ?_
                  by_cases c4 : addr + 16 ≤ p
                  · exact (hStep _ _ _ _).1 (by rw [hAdd headerAux0Offset (by decide)]; unfold headerAux0Offset; omega)
                  · refine (hStep _ _ _ _).2 (by rw [hAdd headerAux0Offset (by decide)]; unfold headerAux0Offset; omega) ?_
                    by_cases c3 : addr + 12 ≤ p
                    · exact (hStep _ _ _ _).1 (by rw [hAdd headerAllocationBytesOffset (by decide)]; unfold headerAllocationBytesOffset; omega)
                    · refine (hStep _ _ _ _).2 (by rw [hAdd headerAllocationBytesOffset (by decide)]; unfold headerAllocationBytesOffset; omega) ?_
                      by_cases c2 : addr + 8 ≤ p
                      · exact (hStep _ _ _ _).1 (by rw [hAdd headerRefCountOffset (by decide)]; unfold headerRefCountOffset; omega)
                      · refine (hStep _ _ _ _).2 (by rw [hAdd headerRefCountOffset (by decide)]; unfold headerRefCountOffset; omega) ?_
                        by_cases c1 : addr + 4 ≤ p
                        · exact (hStep _ _ _ _).1 (by rw [hAdd headerFlagsOffset (by decide)]; unfold headerFlagsOffset; omega)
                        · refine (hStep _ _ _ _).2 (by rw [hAdd headerFlagsOffset (by decide)]; unfold headerFlagsOffset; omega) ?_
                          exact (hStep _ _ _ _).1 (by rw [hAdd headerKindOffset (by decide)]; unfold headerKindOffset; omega)
          exact hHdrEq baseMem m0
        · have hOutP : p < addr ∨ addr + headerBytes + naturalLimbBytes * L ≤ p := by
            unfold naturalLimbBytes; omega
          rw [hOut p hOutP]
          have hHOut := writeHeader32_outside_block m0 (UInt32.ofNat addr) ObjectKind.natural.code
            bigNaturalMarker (UInt32.ofNat L) (UInt32.ofNat allocSize) p
            (by rw [hAddrN]; unfold naturalLimbBytes at hFit; omega)
            (by rw [hAddrN]; unfold headerBytes naturalLimbBytes at hOutP; unfold headerBytes; exact hOutP.elim (fun h1 => .inl h1) (fun h2 => .inr (by omega)))
          have hM0Out := zeroMemWords_outside baseMem (addr := UInt32.ofNat addr) (k := allocSize / 4) (n := p)
            (by rw [hAddrN]; unfold headerBytes naturalLimbBytes at hFit; unfold allocSize headerBytes naturalLimbBytes; omega)
            (by rw [hAddrN]; unfold headerBytes naturalLimbBytes at hOutP; unfold allocSize headerBytes naturalLimbBytes; exact hOutP.elim (fun h1 => .inl h1) (fun h2 => .inr (by omega)))
          exact (hHOut.trans hM0Out).symm

/-- `wp_powSingleBit`: handles exact power-of-two bases `x = 2 ^ bit` with tagged exponent `y`
in a single exact-size allocation (or marked OOM when `L ≥ 536870908` or heap full), and
otherwise breaks cleanly to `rest` (`powGenericProg`) without modifying memory or base locals! -/
theorem wp_powSingleBit {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} (alloc : Allocating n R view full ends start g)
    (inst : PowCoreInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {wL wR : Word32} {x y : Nat}
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hxGe2 : 2 ≤ x) (hyGe1 : 1 ≤ y) (hLarge : maxImmediatePayload < x ^ y)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hRight : loc.get pRight = some (.i32 (UInt32.ofNat wR.value)))
    (hLeftCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (hIdx : loc.get pIndex = some (.i32 (UInt32.ofNat ((naturalLimbs x).length - 1))))
    (hBase64 : loc.get pBase64 = some (.i64 (naturalLimbAt x ((naturalLimbs x).length - 1))))
    (hFall : ∀ loc' : Wasm.Locals, PowShape loc' →
      (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64] → loc'.get k = loc.get k) →
      Wasm.wp n rest (PowPost n R view cut g a b x y) b { loc' with values := [] } {}) :
    Wasm.wp n (powSingleBitProg inst.bigAllocIdx ++ rest)
      (PowPost n R view cut g a b x y) b { loc with values := [] } {} := by
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  set cx := (naturalLimbs x).length
  have hCxPos : 1 ≤ cx := NatPowMath.naturalLimbs_length_pos x
  have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hTopNz : naturalLimbAt x (cx - 1) ≠ 0 := by
    have hNe : naturalLimbs x ≠ [] := fun h => by have := hCxPos; simp [cx, h] at this
    have hAt : (naturalLimbs x)[cx - 1]? = some (naturalLimbAt x (cx - 1)) := by
      unfold naturalLimbAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hLastSome : (naturalLimbs x).getLast? = some (naturalLimbAt x (cx - 1)) := by
      rw [List.getLast?_eq_getElem?]; exact hAt
    exact naturalLimbs_getLast_ne_zero x (by omega) _ hLastSome
  unfold powSingleBitProg
  simp only [List.cons_append, List.nil_append]
  apply Wasm.wp_block_cons
  simp only [Wasm.wp_localGet_cons, hGetV, hRight, Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eqz_cons]
  -- Test 1: is `wR` tagged (`y ≤ maxImmediatePayload`)?
  by_cases hRTag : y ≤ maxImmediatePayload
  · have hWR : wR = Word32.encodeImmediate y hRTag := naturalRep_tagged_eq hRepR hRTag
    have hAnd1 : (1 : UInt32) &&& UInt32.ofNat wR.value = 1 := by
      rw [hWR]; apply UInt32.toNat_inj.mp
      simp only [Word32.encodeImmediate]
      rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
      rw [Nat.and_comm, Nat.and_one_is_mod]; omega
    simp only [hAnd1, show ¬ ((1 : UInt32) = 0) by decide, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    -- Test 2: is `topLimb` a power of 2 (`top & (top - 1) == 0`)?
    set top := naturalLimbAt x (cx - 1)
    simp only [Wasm.wp_localGet_cons, hGetV, hBase64, Wasm.wp_constI64_cons,
      Wasm.wp_subI64_cons, Wasm.wp_andI64_cons, Wasm.wp_eqzI64_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hPow2Top : top &&& (top - 1) = 0
    · rw [ite_eq_left hPow2Top, ite_eq_left (by decide), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      simp only [Wasm.wp_const_cons]
      refine wp_set_pow hSh (by decide) fun l1 hSh1 h1PI h1O => ?_
      -- Test 3: scan limbs `0 .. cx - 2` checking all are `0`!
      have hScanAllZero : (∀ j, j < cx - 1 → naturalLimbAt x j = 0) ∨
          ∃ j, j < cx - 1 ∧ naturalLimbAt x j ≠ 0 := by
        by_cases hAll : ∀ j, j < cx - 1 → naturalLimbAt x j = 0
        · exact .inl hAll
        · right
          have hEx : ∃ j ∈ List.range (cx - 1), naturalLimbAt x j ≠ 0 := by
            by_contra hNone
            apply hAll; intro j hj
            by_contra hNz; exact hNone ⟨j, List.mem_range.mpr hj, hNz⟩
          obtain ⟨j, hjM, hjNz⟩ := hEx
          exact ⟨j, List.mem_range.mp hjM, hjNz⟩
      -- Inner `.block 0 0 [.loop 0 0 ...]`
      -- First handle `cx = 1` vs `2 ≤ cx` uniformly via loop invariant!
      have hLimbAddr : ∀ (base idx : Nat), base + headerBytes + 8 * idx + 8 ≤ UInt32.size →
          (UInt32.ofNat idx <<< (3 % 32)) + (UInt32.ofNat headerBytes + UInt32.ofNat base) =
          UInt32.ofNat (base + headerBytes + 8 * idx) := fun base idx hF => by
        apply UInt32.toNat_inj.mp
        have hShl : (UInt32.ofNat idx <<< (3 % 32)).toNat = 8 * idx := by
          change (UInt32.ofNat idx <<< (3 : UInt32)).toNat = 8 * idx
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega)]; simp [Nat.shiftLeft_eq]; omega
        rw [UInt32.toNat_add, UInt32.toNat_add, hShl,
          UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at *; omega),
          UInt32.toNat_ofNat_of_lt' (by unfold headerBytes at *; omega),
          UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by unfold headerBytes at *; omega),
          Nat.mod_eq_of_lt (by unfold headerBytes at *; omega)]; omega
      apply Wasm.wp_block_cons
      let InvScan : Wasm.AssertionF Unit := fun stS lS =>
        stS = b ∧ lS.values = [] ∧ PowShape lS ∧
        (∀ k, k ≠ pPartIdx → lS.get k = loc.get k) ∧
        ∃ j : Nat, j ≤ cx - 1 ∧
          lS.get pPartIdx = some (.i32 (UInt32.ofNat j)) ∧
          (∀ i, i < j → naturalLimbAt x i = 0)
      let VScan : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lS =>
        match lS.get pPartIdx with
        | some (.i32 w) => (cx - 1) - w.toNat
        | _ => 0
      refine Wasm.wp_loop_cons InvScan VScan
        ⟨rfl, rfl, hSh1, h1O, 0, Nat.zero_le _, h1PI, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
      · rintro stS lS ⟨hStS, hValsS, hShS, hKeepS, j, hjLe, hSPI, hZeroBelow⟩
        subst stS
        have hLS : lS = { lS with values := [] } := by cases lS; simp at hValsS; subst hValsS; rfl
        rw [hLS]
        simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
          hSPI, hKeepS pIndex (by decide), hIdx, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hjEq : j = cx - 1
        · -- All lower limbs `0 .. cx - 2` are `0`! Break `.br 2` exits inner `.block 0 0`!
          have hEqW : UInt32.ofNat j = UInt32.ofNat (cx - 1) := by rw [hjEq]
          rw [ite_eq_left hEqW, ite_eq_left (by decide), Wasm.wp_br_cons]
          -- Now we are right AFTER inner `.block 0 0`, with `x = 2 ^ bit`!
          have hAllZero : ∀ i, i < cx - 1 → naturalLimbAt x i = 0 := hjEq ▸ hZeroBelow
          set r := top.toNat.log2
          have hTopPos : 0 < top.toNat := Nat.pos_of_ne_zero (fun h0 => hTopNz (UInt64.toNat_inj.mp h0))
          have hrLt : r < 64 := (Nat.log2_lt (by omega)).mpr top.toNat_lt
          have hTopNat : top.toNat = 2 ^ r := (u64_power_of_two_iff hTopNz).mp hPow2Top
          have hClzTop : Wasm.clz64 64 top = 63 - r := clz64_eq_sub_log2 hTopNz
          have hXEqPow : x = 2 ^ (64 * (cx - 1) + r) := by
            have hEval := naturalLimbs_value x
            have hListEq : naturalLimbs x = List.replicate (cx - 1) 0 ++ [top] := by
              apply List.ext_getElem (by simp [cx]; omega)
              intro i h1 h2
              by_cases hLt : i < cx - 1
              · have hZ := hAllZero i hLt
                unfold naturalLimbAt at hZ
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hZ
                rw [hZ, List.getElem_append_left (by simp; exact hLt), List.getElem_replicate]
              · have hiEq : i = cx - 1 := by omega
                subst hiEq
                have hAtTop : (naturalLimbs x)[cx - 1] = top := by
                  unfold top naturalLimbAt
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                rw [hAtTop, List.getElem_append_right (by simp)]
                simp
            rw [← hEval, hListEq]
            have hEvalRep : ∀ k (u : UInt64),
                naturalLimbsValue (List.replicate k (0 : UInt64) ++ [u]) =
                  u.toNat * 2 ^ (64 * k) := by
              intro k u; induction k with
              | zero => simp [naturalLimbsValue]
              | succ k ih =>
                rw [List.replicate_succ, List.cons_append]
                change (0 : UInt64).toNat + UInt64.size * naturalLimbsValue (List.replicate k 0 ++ [u]) = _
                rw [ih, UInt64.toNat_zero, Nat.zero_add]
                change 2 ^ 64 * (u.toNat * 2 ^ (64 * k)) = _
                rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]; ring
            rw [hEvalRep, hTopNat, Nat.mul_comm, ← Nat.pow_add]
          set bit := 64 * (cx - 1) + r
          have hBitPos : 1 ≤ bit := by
            by_contra h0; have : bit = 0 := by omega
            rw [this] at hXEqPow; simp at hXEqPow; omega
          have hPowVal : x ^ y = 2 ^ (bit * y) := by rw [hXEqPow, ← Nat.pow_mul]
          have hLimbsPow : naturalLimbs (x ^ y) =
              List.replicate ((bit * y) / 64) 0 ++ [UInt64.ofNat (2 ^ ((bit * y) % 64))] := by
            have hSB := (powSingleBit_naturalLimbs (cx - 1) r y).1
            rw [← hXEqPow] at hSB
            have hQEq : (cx - 1) * y + (r * y) / 64 = (bit * y) / 64 := by
              unfold bit
              have hDistrib : (64 * (cx - 1) + r) * y = r * y + 64 * ((cx - 1) * y) := by ring
              rw [hDistrib, Nat.add_mul_div_left _ _ (by omega)]; omega
            have hREq : (r * y) % 64 = (bit * y) % 64 := by
              unfold bit
              have hDistrib : (64 * (cx - 1) + r) * y = r * y + 64 * ((cx - 1) * y) := by ring
              rw [hDistrib, Nat.add_mul_mod_self_left]
            rwa [hQEq, hREq] at hSB
          set L := (bit * y) / 64 + 1
          have hLenPow : (naturalLimbs (x ^ y)).length = L := by rw [hLimbsPow]; simp [L]
          have hU64 : UInt64.size = 18446744073709551616 := rfl
          -- Arithmetic of `pLimit64 := y`, `pValue64 := r * y`, `pLimit64 := L`!
          have hYNat : (UInt32.ofNat wR.value >>> (1 % 32 : UInt32)).toNat = y := by
            rw [hWR]; simp only [Word32.encodeImmediate]
            change (UInt32.ofNat (y * 2 + 1) >>> (1 : UInt32)).toNat = y
            rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
            simp [Nat.shiftRight_eq_div_pow]; omega
          have hExtY : UInt64.ofNat (UInt32.ofNat wR.value >>> (1 % 32 : UInt32)).toNat = UInt64.ofNat y := by
            rw [hYNat]
          have hSubR : (63 : UInt64) - UInt64.ofNat (63 - r) = UInt64.ofNat r := by
            apply UInt64.toNat_inj.mp
            rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (by omega)]; simp),
              UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]; simp; omega
          have hRYLt : r * y < UInt64.size := by
            unfold maxImmediatePayload at hRTag
            have := Nat.mul_le_mul (Nat.le_of_lt hrLt) hRTag; omega
          have hMulRY : UInt64.ofNat r * UInt64.ofNat y = UInt64.ofNat (r * y) := by
            rw [← UInt64.ofNat_mul]
          have hLForm : L = (cx - 1) * y + (r * y) / 64 + 1 := by
            unfold L bit
            have hDistrib : (64 * (cx - 1) + r) * y = (r * y) + 64 * ((cx - 1) * y) := by ring
            rw [hDistrib, Nat.add_mul_div_left _ _ (by omega)]; omega
          have hCxYLt : (cx - 1) * y < UInt64.size := by
            unfold maxImmediatePayload at hRTag
            have := Nat.mul_lt_mul'' (by omega : cx - 1 < 536870908) (by omega : y < 2147483648); omega
          have hL64Lt : L < UInt64.size := by
            rw [hLForm]; unfold maxImmediatePayload at hRTag
            have h1 : (cx - 1) * y < 536870908 * 2147483648 := Nat.mul_lt_mul'' (by omega) (by omega)
            have h2 : r * y < 64 * 2147483648 := Nat.mul_lt_mul'' hrLt (by omega)
            omega
          have hLEq : UInt64.ofNat (UInt32.ofNat (cx - 1)).toNat * UInt64.ofNat y +
              (UInt64.ofNat (r * y) >>> (6 % 64 : UInt64)) + (1 : UInt64) = UInt64.ofNat L := by
            apply UInt64.toNat_inj.mp
            have hExtCx : UInt64.ofNat (UInt32.ofNat (cx - 1)).toNat = UInt64.ofNat (cx - 1) := by
              rw [UInt32.toNat_ofNat_of_lt' (by omega)]
            have hMulCx : UInt64.ofNat (cx - 1) * UInt64.ofNat y = UInt64.ofNat ((cx - 1) * y) := by
              rw [← UInt64.ofNat_mul]
            have hShr6 : (UInt64.ofNat (r * y) >>> (6 % 64 : UInt64)).toNat = (r * y) / 64 := by
              change (UInt64.ofNat (r * y) >>> (6 : UInt64)).toNat = (r * y) / 64
              rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hRYLt]
              simp [Nat.shiftRight_eq_div_pow]
            rw [hExtCx, hMulCx, UInt64.toNat_add, UInt64.toNat_add, hShr6,
              UInt64.toNat_ofNat_of_lt' hCxYLt, UInt64.toNat_ofNat_of_lt' hL64Lt]
            simp only [UInt64.toNat_one]; rw [hLForm]
            have hMidLt : (cx - 1) * y + r * y / 64 < UInt64.size := by omega
            rw [Nat.mod_eq_of_lt hMidLt, Nat.mod_eq_of_lt (by omega : (cx - 1) * y + r * y / 64 + 1 < UInt64.size)]
          simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
            hKeepS pRight (by decide), hRight, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
            Wasm.wp_extendUI32_cons, hExtY]
          refine wp_set_pow hShS (by decide) fun l2 hSh2 h2Lim h2O => ?_
          simp only [Wasm.wp_constI64_cons, Wasm.wp_localGet_cons, hGetV,
            h2O pBase64 (by decide), hKeepS pBase64 (by decide), hBase64,
            Wasm.wp_clzI64_cons, hClzTop, Wasm.wp_subI64_cons, hSubR, h2Lim,
            Wasm.wp_mulI64_cons, hMulRY]
          refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Val h3O => ?_
          simp only [Wasm.wp_localGet_cons, hGetV,
            h3O pIndex (by decide), h2O pIndex (by decide), hKeepS pIndex (by decide), hIdx,
            Wasm.wp_extendUI32_cons, h3O pLimit64 (by decide), h2Lim, Wasm.wp_mulI64_cons,
            h3Val, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons, Wasm.wp_addI64_cons, hLEq]
          refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4Lim h4O => ?_
          simp only [Wasm.wp_localGet_cons, hGetV, h4Lim, Wasm.wp_constI64_cons, Wasm.wp_gtUI64_cons]
          apply Wasm.wp_iff_cons rfl
          -- Branch on `L ≥ 536870908` (OOM cap) vs `L < 536870908` (allocate & fill)!
          by_cases hLBig : 536870908 ≤ L
          · -- OOM cap via `bigAllocate_oom_cap_runs`!
            have hGlLen : g < b.globals.globals.length :=
              (List.getElem?_eq_some_iff.mp (alloc.store rel).frontier).1
            by_cases hGt32 : 0xffffffff < L
            · have hGtW : UInt64.ofNat L > (0xffffffff : UInt64) := by
                rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hL64Lt]; exact hGt32
              rw [ite_eq_left hGtW, ite_eq_left (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons]
              refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5PC h5O => ?_
              rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
              simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h5PC]
              have hBigOom := bigAllocate_oom_cap_runs (count := 0xffffffff) (k := ObjectKind.natural.code)
                (mk := bigNaturalMarker) (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
                inst.bigAllocAdapted inst.bigAllocAt inst.oomAdapted inst.oomAt hGlLen (by omega) (by omega)
              refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
                (fun c hc => by subst hc; exact ⟨.inl (by omega), id, (alloc.oom rel).2⟩)
                (wp_call_trap hBigOom rfl)
            · have hLeW : ¬ (UInt64.ofNat L > (0xffffffff : UInt64)) := by
                rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hL64Lt]; exact hGt32
              have hWrapL : (UInt64.ofNat L).toUInt32 = UInt32.ofNat L := by
                apply UInt32.toNat_inj.mp
                rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hL64Lt,
                  UInt32.toNat_ofNat_of_lt' (by change L < 4294967296; omega)]
                exact Nat.mod_eq_of_lt (by change L < 4294967296; omega)
              rw [ite_eq_right hLeW, ite_eq_right (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append,
                Wasm.wp_localGet_cons, hGetV, h4Lim, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapL]
              refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5PC h5O => ?_
              rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
              simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h5PC]
              have hBigOom := bigAllocate_oom_cap_runs (count := L) (k := ObjectKind.natural.code)
                (mk := bigNaturalMarker) (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
                inst.bigAllocAdapted inst.bigAllocAt inst.oomAdapted inst.oomAt hGlLen hLBig (by change L < 4294967296; omega)
              refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
                (fun c hc => by subst hc; exact ⟨.inl (by omega), id, (alloc.oom rel).2⟩)
                (wp_call_trap hBigOom rfl)
          · -- `L < 536870908`: allocate `L` limbs via `natural_allocBlock_dispatch`, zero-fill `0..L-2`, store top limb!
            have hLLt : L < 536870908 := by omega
            have hLeW : ¬ (UInt64.ofNat L > (0xffffffff : UInt64)) := by
              rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hL64Lt]
              change ¬ (4294967295 < L); omega
            have hWrapL : (UInt64.ofNat L).toUInt32 = UInt32.ofNat L := by
              apply UInt32.toNat_inj.mp
              rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hL64Lt,
                UInt32.toNat_ofNat_of_lt' (by omega)]
              exact Nat.mod_eq_of_lt (by omega)
            rw [ite_eq_right hLeW, ite_eq_right (by decide)]
            simp only [List.take_zero, List.drop_zero, List.nil_append,
              Wasm.wp_localGet_cons, hGetV, h4Lim, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hWrapL]
            refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5PC h5O => ?_
            rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
            simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV, h5PC]
            have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
              inst.memory32 hLarge (by rw [hLenPow]; exact hLLt)
            have hAlL : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) =
                headerBytes + naturalLimbBytes * L := by
              rw [hLenPow]; unfold align8 headerBytes naturalLimbBytes; omega
            rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFit1, hIn1, _, _, _, _, _, hAllocRuns, hRel1⟩ |
              ⟨hNoTake, hNoFit, hAllocOom, _, hViewOom⟩
            · rw [hAlL] at hFit1 hIn1 hAllocRuns
              have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
                inst.bigAllocAdapted inst.bigAllocAt hLLt hAllocRuns
                (by unfold headerBytes naturalLimbBytes at hIn1; unfold headerBytes; rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega)
              refine Wasm.wp_call_tw hBigRuns ?_
              rintro _ _ ⟨rfl, rfl⟩
              refine wp_set_pow hSh5 (by decide) fun l6 hSh6 h6Raw h6O => ?_
              have hSubL1 : UInt32.ofNat L - 1 = UInt32.ofNat (L - 1) := by
                apply UInt32.toNat_inj.mp
                rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; simp [L]),
                  UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; simp
              simp only [Wasm.wp_localGet_cons, hGetV, h6O pPartCnt (by decide), h5PC,
                Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubL1]
              refine wp_set_pow hSh6 (by decide) fun l7 hSh7 h7Idx h7O => ?_
              simp only [Wasm.wp_const_cons]
              refine wp_set_pow hSh7 (by decide) fun l8 hSh8 h8PI h8O => ?_
              -- Zero-fill loop `0 .. L - 2`!
              set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
                bigNaturalMarker (UInt32.ofNat L) (UInt32.ofNat (headerBytes + naturalLimbBytes * L))
              have hHdrPg : hdrMem.pages = b1.mem.pages := writeHeader32_pages ..
              let InvZ : Wasm.AssertionF Unit := fun stZ lZ =>
                lZ.values = [] ∧ PowShape lZ ∧
                (∀ k, k ≠ pPartIdx → lZ.get k = l8.get k) ∧
                ∃ (memZ : Wasm.Mem) (i : Nat),
                  stZ = { b1 with mem := memZ } ∧
                  memZ.pages = b1.mem.pages ∧
                  i ≤ L - 1 ∧
                  lZ.get pPartIdx = some (.i32 (UInt32.ofNat i)) ∧
                  (∀ p, p < addr.value + headerBytes ∨ addr.value + headerBytes + 8 * (L - 1) ≤ p →
                    memZ.bytes p = hdrMem.bytes p) ∧
                  (∀ q, q < i → ∀ d, d < 8 → memZ.bytes (addr.value + headerBytes + 8 * q + d) = 0)
              let VZ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lZ =>
                match lZ.get pPartIdx with
                | some (.i32 w) => (L - 1) - w.toNat
                | _ => 0
              refine Wasm.wp_loop_cons InvZ VZ
                ⟨rfl, hSh8, fun _ _ => rfl, hdrMem, 0, rfl, hHdrPg, Nat.zero_le _, h8PI,
                  fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_
              · rintro stZ lZ ⟨hValsZ, hShZ, hKeepZ, memZ, i, hStZ, hPgZ, hiLe, hZPI, hFrZ, hZBelow⟩
                subst stZ
                have hLSZ : lZ = { lZ with values := [] } := by cases lZ; simp at hValsZ; subst hValsZ; rfl
                rw [hLSZ]
                simp only [Wasm.wp_localGet_cons, hGetV, hZPI, hKeepZ pIndex (by decide), h8O pIndex (by decide),
                  h7Idx, Wasm.wp_ltU_cons]
                apply Wasm.wp_iff_cons rfl
                by_cases hi : i < L - 1
                · have hLtW : UInt32.ofNat i < UInt32.ofNat (L - 1) := by
                    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                      UInt32.toNat_ofNat_of_lt' (by omega)]; exact hi
                  have hAddrI := hLimbAddr addr.value i (by unfold naturalLimbBytes at hFit1; omega)
                  have hInI : ¬ (memZ.pages * 65536 < (UInt32.ofNat (addr.value + headerBytes + 8 * i)).toNat + 8) := by
                    rw [hPgZ, UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)]
                    unfold wasmPageBytes naturalLimbBytes at hIn1; omega
                  have hAddI : (1 : UInt32) + UInt32.ofNat i = UInt32.ofNat (i + 1) := by
                    apply UInt32.toNat_inj.mp
                    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
                      UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega
                  rw [ite_eq_left hLtW, ite_eq_left (by decide)]
                  simp only [List.take_zero, List.drop_zero,
                    powLimbAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
                    hKeepZ pRaw (by decide), h8O pRaw (by decide), h7O pRaw (by decide), h6Raw,
                    hZPI, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons, hAddrI,
                    Wasm.wp_constI64_cons, Wasm.wp_store64_cons, UInt32.add_zero, UInt32.toNat_zero,
                    Nat.add_zero, ite_eq_right hInI, hAddI]
                  refine wp_set_pow hShZ (by decide) fun lN hShN hNPI hNO => ?_
                  rw [Wasm.wp_br_cons]
                  have hAddrN : (UInt32.ofNat (addr.value + headerBytes + 8 * i)).toNat = addr.value + headerBytes + 8 * i :=
                    UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)
                  refine ⟨⟨rfl, hShN, fun k hk => (hNO k hk).trans (hKeepZ k hk),
                    memZ.write64 (UInt32.ofNat (addr.value + headerBytes + 8 * i)) 0, i + 1,
                    rfl, hPgZ, by omega, hNPI,
                    fun p hp => (mem_write64_byte_outside (by rw [hAddrN]; rcases hp with h1 | h2; exact .inl (by omega); exact .inr (by omega))).trans (hFrZ p hp),
                    fun q hq d hd => ?_⟩, ?_⟩
                  · by_cases hEq : q = i
                    · subst hEq
                      have hC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
                      unfold Wasm.Mem.write64; simp only [hAddrN]
                      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
                    · rw [mem_write64_byte_outside (by rw [hAddrN]; omega)]
                      exact hZBelow q (by omega) d hd
                  · simp only [VZ, hGetV, hNPI, hZPI, UInt32.toNat_ofNat_of_lt' (by omega : i < UInt32.size),
                      UInt32.toNat_ofNat_of_lt' (by omega : i + 1 < UInt32.size)]; omega
                · -- Loop finished (`i = L - 1`): store top limb `1 <<< (r * y)` and return!
                  have hGeW : ¬ (UInt32.ofNat i < UInt32.ofNat (L - 1)) := by
                    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
                      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
                  have hiEq : i = L - 1 := by omega
                  subst hiEq
                  rw [ite_eq_right hGeW, ite_eq_right (by decide), Wasm.wp_nil]
                  dsimp only
                  rw [Wasm.wp_nil]
                  simp only [List.take_zero, List.drop_zero, List.nil_append]
                  have hAddrTop := hLimbAddr addr.value (L - 1) (by unfold naturalLimbBytes at hFit1; omega)
                  have hInTop : ¬ (memZ.pages * 65536 < (UInt32.ofNat (addr.value + headerBytes + 8 * (L - 1))).toNat + 8) := by
                    rw [hPgZ, UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)]
                    unfold wasmPageBytes naturalLimbBytes at hIn1; omega
                  have hRetId : (UInt64.ofNat (UInt32.ofNat addr.value).toNat).toUInt32 = UInt32.ofNat addr.value := by
                    apply UInt32.toNat_inj.mp
                    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))]
                    exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
                  have hShlTop : (1 : UInt64) <<< (UInt64.ofNat (r * y) % 64) =
                      (1 : UInt64) <<< UInt64.ofNat ((bit * y) % 64) := by
                    have hModEq : (r * y) % 64 = (bit * y) % 64 := by
                      unfold bit; have : (64 * (cx - 1) + r) * y = r * y + 64 * ((cx - 1) * y) := by ring
                      rw [this, Nat.add_mul_mod_self_left]
                    have hMod64 : UInt64.ofNat (r * y) % 64 = UInt64.ofNat ((bit * y) % 64) := by
                      apply UInt64.toNat_inj.mp
                      rw [UInt64.toNat_mod, UInt64.toNat_ofNat_of_lt' hRYLt,
                        UInt64.toNat_ofNat_of_lt' (by change _ < 18446744073709551616; omega), ← hModEq]; rfl
                    rw [hMod64]
                  simp only [powLimbAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
                    hKeepZ pRaw (by decide), h8O pRaw (by decide), h7O pRaw (by decide), h6Raw,
                    hKeepZ pIndex (by decide), h8O pIndex (by decide), h7Idx,
                    hKeepZ pValue64 (by decide), h8O pValue64 (by decide), h7O pValue64 (by decide),
                    h6O pValue64 (by decide), h5O pValue64 (by decide), h4O pValue64 (by decide), h3Val,
                    Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons, hAddrTop,
                    Wasm.wp_constI64_cons, Wasm.wp_shlI64_cons, hShlTop, Wasm.wp_store64_cons,
                    UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInTop,
                    Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hRetId, Wasm.wp_ret_cons, PowPost]
                  set topW := (1 : UInt64) <<< UInt64.ofNat ((bit * y) % 64)
                  set memFinal := memZ.write64 (UInt32.ofNat (addr.value + headerBytes + 8 * (L - 1))) topW
                  have hTopN : (UInt32.ofNat (addr.value + headerBytes + 8 * (L - 1))).toNat =
                      addr.value + headerBytes + 8 * (L - 1) :=
                    UInt32.toNat_ofNat_of_lt' (by unfold naturalLimbBytes at hFit1; omega)
                  have hMemEq := mem_eq_writeNaturalBytes_of_limbs (mem := memFinal) (baseMem := b1.mem)
                    (addr := addr.value) (v := x ^ y) hPgZ (by rw [hLenPow]; omega)
                    (fun p h1 h2 => by
                      rw [mem_write64_byte_outside (.inl (by rw [hTopN]; omega)),
                        hFrZ p (.inl h2), hLenPow])
                    (fun p hp => by
                      rw [hLenPow] at hp
                      rw [mem_write64_byte_outside (by rw [hTopN]; unfold headerBytes naturalLimbBytes at *; rcases hp with h1 | h2; exact .inl (by omega); exact .inr (by omega))]
                      rw [hFrZ p (by unfold headerBytes naturalLimbBytes at *; rcases hp with h1 | h2; exact .inl (by omega); exact .inr (by omega))]
                      exact writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
                        (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit1; unfold headerBytes; omega)
                        (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                            rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega)))
                    (fun q hq d hd => by
                      rw [hLenPow] at hq
                      have hAtQ : (naturalLimbs (x ^ y))[q]'(by rw [hLenPow]; exact hq) =
                          if q < L - 1 then 0 else topW := by
                        simp only [hLimbsPow]
                        by_cases hLt : q < L - 1
                        · rw [ite_eq_left hLt, List.getElem_append_left (by simp [L]; omega), List.getElem_replicate]
                        · rw [ite_eq_right hLt, List.getElem_append_right (by simp [L]; omega)]
                          have hEq0 : q - (bit * y) / 64 = 0 := by unfold L at *; omega
                          have hTopWEq : UInt64.ofNat (2 ^ ((bit * y) % 64)) = topW := by
                            apply UInt64.toNat_inj.mp
                            dsimp only [topW]
                            have hModLt : (bit * y) % 64 < 64 := Nat.mod_lt _ (by decide)
                            have hPowLt : 2 ^ ((bit * y) % 64) < UInt64.size :=
                              Nat.pow_lt_pow_right (by decide : 1 < 2) hModLt
                            rw [UInt64.toNat_ofNat_of_lt' hPowLt, UInt64.toNat_shiftLeft, UInt64.toNat_one,
                              UInt64.toNat_ofNat_of_lt' (by omega : (bit * y) % 64 < UInt64.size),
                              Nat.mod_eq_of_lt hModLt, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hPowLt]
                          simpa [hEq0] using hTopWEq
                      rw [hAtQ]
                      by_cases hLt : q < L - 1
                      · rw [ite_eq_left hLt, mem_write64_byte_outside (by rw [hTopN]; omega), hZBelow q hLt d hd]
                        have hC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
                        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
                      · rw [ite_eq_right hLt]
                        have hqEq : q = L - 1 := by omega
                        subst hqEq
                        have hMask : ∀ x : UInt8, x &&& 255 = x := by decide
                        have hC : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
                        unfold memFinal Wasm.Mem.write64; simp only [hTopN]
                        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hMask])
                  rw [hMemEq]
                  exact ⟨s', rest', addr, hAllocIn, hRel1, rfl⟩
            · -- OOM during `bigAllocate L`!
              rw [hAlL] at hAllocOom
              have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
                (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
                inst.bigAllocAdapted inst.bigAllocAt hLLt hAllocOom
              refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
                (fun c hc => by subst hc; exact ⟨.inr ⟨hNoTake, hNoFit⟩, id, hViewOom⟩)
                (wp_call_trap hBigOom rfl)
        · -- `j < cx - 1`: load limb `j` of heap-backed `wL` (`cx ≥ 2`)!
          have hjLt : j < cx - 1 := by omega
          have hNeW : ¬ (UInt32.ofNat j = UInt32.ofNat (cx - 1)) := by
            intro hE; have := congrArg UInt32.toNat hE
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this; omega
          have hXBig : maxImmediatePayload < x := by
            by_contra hSm
            have hCx1 : cx = 1 := by
              unfold cx; have := naturalLimbs_of_lt_u64 (by unfold maxImmediatePayload at hSm; omega : x < 2 ^ 64)
              rw [this]; rfl
            omega
          obtain ⟨hLIn, hLLimb⟩ := naturalRep_heap_limb hMem hRepL hXBig (by omega : j < cx)
          have hInJ : ¬ (b.mem.pages * 65536 < (UInt32.ofNat (wL.value + headerBytes + 8 * j)).toNat + 8) := by
            rw [UInt32.toNat_ofNat_of_lt' (by have := hLIn.1; unfold naturalLimbBytes at this; omega)]
            have := hLIn.2; unfold wasmPageBytes naturalLimbBytes at this; omega
          have hWAddr := hLimbAddr wL.value j (by
            have hFits := hLIn.1; unfold naturalLimbBytes at hFits; omega)
          rw [ite_eq_right hNeW, ite_eq_right (by decide), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          simp only [powLimbAddrProg, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
            hKeepS pLeft (by decide), hLeft, hSPI, Wasm.wp_const_cons, Wasm.wp_shl_cons, Wasm.wp_add_cons,
            hWAddr, Wasm.wp_load64_cons, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero,
            ite_eq_right hInJ, hLLimb, Wasm.wp_eqzI64_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hJZero : naturalLimbAt x j = 0
          · -- Limb `j` is `0`: increment `pPartIdx` and `.br 0`!
            have hAddJ : (1 : UInt32) + UInt32.ofNat j = UInt32.ofNat (j + 1) := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
                UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega
            rw [ite_eq_left hJZero, ite_eq_left (by decide), Wasm.wp_nil]
            simp only [List.take_zero, List.drop_zero, List.nil_append,
              Wasm.wp_localGet_cons, hGetV, hSPI, Wasm.wp_const_cons, Wasm.wp_add_cons, hAddJ]
            refine wp_set_pow hShS (by decide) fun lN hShN hNPI hNO => ?_
            rw [Wasm.wp_br_cons]
            refine ⟨⟨rfl, rfl, hShN, fun k hk => (hNO k hk).trans (hKeepS k hk),
              j + 1, by omega, hNPI, fun q hq => by
                by_cases hE : q = j; · subst hE; exact hJZero
                · exact hZeroBelow q (by omega)⟩, ?_⟩
            simp only [VScan, hGetV, hNPI, hSPI, UInt32.toNat_ofNat_of_lt' (by omega : j < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by omega : j + 1 < UInt32.size)]; omega
          · -- Limb `j ≠ 0`: `.br 3` exits OUTER `.block 0 0` → `hFall`!
            rw [ite_eq_right hJZero, ite_eq_right (by decide), Wasm.wp_br_cons]
            exact hFall lS hShS fun k hk => hKeepS k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
    · -- Top limb not a power of 2 → `.br 1` exits outer `.block 0 0` → `hFall`!
      rw [ite_eq_right hPow2Top, ite_eq_right (by decide), Wasm.wp_br_cons]
      exact hFall loc hSh (fun _ _ => rfl)
  · -- `wR` not tagged (`maxImmediatePayload < y`) → `.br 1` exits outer `.block 0 0` → `hFall`!
    have hAnd0 : (1 : UInt32) &&& UInt32.ofNat wR.value = 0 := by
      have hEv := naturalRep_heap_even hRepR (by omega)
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' wR.isLt,
        Nat.and_comm, Nat.and_one_is_mod, UInt32.toNat_zero]; exact hEv
    rw [hAnd0, ite_eq_left rfl]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide), Wasm.wp_br_cons]
    exact hFall loc hSh (fun _ _ => rfl)

/-- `wp_powGeneric`: executes `powGenericProg` for `x ≥ 2`, `y ≥ 1`, `maxImmediatePayload < x ^ y`,
closing `PowPost` across `rightCount > 1` (OOM), `exp64 ≥ 2^35` (OOM), `exp64 = 1` (copy), and
`2 ≤ exp64 < 2^35` (`wp_powComputeLimbBounds` → `wp_powSelectBuffer` → `wp_powCombaRun`). -/
theorem wp_powGeneric {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b : Store Unit} {t : MemoryState} {loc : Wasm.Locals}
    {rest : Wasm.Program} {wL wR : Word32} {x y : Nat}
    (alloc : Allocating n R view full ends start g)
    (hViewGrow : ∀ {b'}, b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (hCutOom : ∀ {a' b'}, R a' b' →
      cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore b' g oomFrontierMark))
    (inst : PowCoreInstalled sm n g)
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem) (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hxGe2 : 2 ≤ x) (hyGe1 : 1 ≤ y) (hLarge : maxImmediatePayload < x ^ y)
    (hSh : PowShape loc)
    (hLeft : loc.get pLeft = some (.i32 (UInt32.ofNat wL.value)))
    (hRight : loc.get pRight = some (.i32 (UInt32.ofNat wR.value)))
    (hLeftCnt : loc.get pLeftCnt = some (.i32 (UInt32.ofNat (naturalLimbs x).length)))
    (hIdx : loc.get pIndex = some (.i32 (UInt32.ofNat ((naturalLimbs x).length - 1))))
    (hBase64 : loc.get pBase64 = some (.i64 (naturalLimbAt x ((naturalLimbs x).length - 1)))) :
    Wasm.wp n (powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
        inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++ rest)
      (PowPost n R view cut g a b x y) b { loc with values := [] } {} := by
  have sv := alloc.store rel
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hGlAt : ∃ v, b.globals.globals[g]? = some v :=
    ⟨.i32 (UInt32.ofNat a.host.runtime.heap.heapCursor), sv.frontier⟩
  have hOomTrap := oomTrap_traps inst.closed inst.oomAdapted inst.oomAt hGlAt (args := [])
  set cx := (naturalLimbs x).length
  set cy := (naturalLimbs y).length
  have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
  have hCyLt : cy < 536870908 := naturalRep_limbCount_lt_max hMem hRepR
  unfold powGenericProg
  simp only [List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hRight]
  have hCallCy := inst.core.naturalCount (env := {}) (tail := []) hMem hRepR
  simp only [List.append_nil] at hCallCy
  refine Wasm.wp_call_tw hCallCy ?_
  rintro stCy _ ⟨hStCy, rfl⟩
  subst stCy
  refine wp_set_pow hSh (by decide) fun l1 hSh1 h1RC h1O => ?_
  simp only [Wasm.wp_localGet_cons, hGetV, h1RC, Wasm.wp_const_cons, Wasm.wp_gtU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hCyGt1 : 1 < cy
  · -- `cy > 1` → `y ≥ 2^64 ≥ 2^35` → OOM!
    have hGtW : UInt32.ofNat cy > (1 : UInt32) := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hCyGt1
    rw [ite_eq_left hGtW, ite_eq_left (by decide)]
    have hYBig : 34359738368 ≤ y := by
      have h264 : 2 ^ 64 ≤ y := by
        by_contra hLt
        have := naturalLimbs_of_lt_u64 (by omega : y < 2 ^ 64)
        have h1 : cy = 1 := by unfold cy; rw [this]; rfl
        omega
      omega
    have hLBig := pow_oom_of_large_exp hxGe2 hYBig
    refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
      (fun c hc => by
        subst hc
        exact ⟨oom_cond_of_limbs_ge_cutoff (L := (naturalLimbs (x ^ y)).length) sv alloc.startBase (alloc.startLe rel) (by omega),
          id, (alloc.oom rel).2⟩)
      (wp_call_trap hOomTrap rfl)
  · -- `cy = 1` (`y < 2^64`)! Load limb 0 of `wR` into `pExp64`!
    have hCy1 : cy = 1 := by have := NatPowMath.naturalLimbs_length_pos y; omega
    have hYLt64 : y < 2 ^ 64 := by
      have hEval := naturalLimbs_value y
      cases hLs : naturalLimbs y with
      | nil => exact absurd hLs (naturalLimbs_ne_nil y)
      | cons hd tl =>
        have hTl : tl = [] := by
          have : (hd :: tl).length = 1 := hLs ▸ hCy1
          cases tl
          · rfl
          · simp at this
        subst hTl
        rw [hLs] at hEval; simp [naturalLimbsValue] at hEval; rw [← hEval]; exact hd.toNat_lt
    have hLeW : ¬ (UInt32.ofNat cy > (1 : UInt32)) := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by omega)]; omega
    rw [ite_eq_right hLeW, ite_eq_right (by decide), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_const_cons]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Aux h2O => ?_
    -- Load `pExp64 := UInt64.ofNat y` (branch on `wR & 1`)!
    have hAfterLoadExp : ∀ l3 : Wasm.Locals, PowShape l3 →
        l3.get pExp64 = some (.i64 (UInt64.ofNat y)) →
        (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64, pRightCnt] → l3.get k = l2.get k) →
        Wasm.wp n ([.localGet pExp64, .constI64 34359738368, .geUI64, .iff 0 0 [.call inst.oomIdx] [],
          .localGet pExp64, .constI64 1, .eqI64,
          .iff 0 0 [
            .const ObjectKind.natural.code, .const bigNaturalMarker, .const 0,
            .localGet pLeftCnt, .call inst.bigAllocIdx, .localSet pRaw,
            .const 0, .localSet pAux,
            .loop 0 0 [
              .localGet pAux, .localGet pLeftCnt, .ltU,
              .iff 0 0 (powLimbAddrProg pRaw pAux ++ powLimbAddrProg pLeft pAux ++ [
                .load64 0, .store64 0,
                .localGet pAux, .const 1, .add, .localSet pAux,
                .br 1]) []],
            .localGet pRaw, .extendUI32, .wrapI64, .ret] []] ++
          powComputeLimbBoundsProg inst.oomIdx ++
          powSelectBufferProg inst.bigAllocIdx ++
          powCombaRunProg inst.core.naturalLowIdx inst.core.naturalHighIdx
            inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++
          powFinalizeProg inst.bigAllocIdx ++ rest)
          (PowPost n R view cut g a b x y) b { l3 with values := [] } {} := by
      intro l3 hSh3 h3Exp h3Keep
      have h3Get : ∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64] → l3.get k = loc.get k := fun k hk => by
        rw [h3Keep k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          exact (h2O _ (by decide)).trans (h1O _ (by decide))
      simp only [List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h3Exp, Wasm.wp_constI64_cons, Wasm.wp_geUI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hYGe35 : 34359738368 ≤ y
      · have hGeW : UInt64.ofNat y ≥ (34359738368 : UInt64) := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hYLt64]; exact hYGe35
        rw [ite_eq_left hGeW, ite_eq_left (by decide)]
        have hLBig := pow_oom_of_large_exp hxGe2 hYGe35
        refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
          (fun c hc => by
            subst hc
            exact ⟨oom_cond_of_limbs_ge_cutoff (L := (naturalLimbs (x ^ y)).length) sv alloc.startBase (alloc.startLe rel) (by omega),
              id, (alloc.oom rel).2⟩)
          (wp_call_trap hOomTrap rfl)
      · have hLtW : ¬ (UInt64.ofNat y ≥ (34359738368 : UInt64)) := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' hYLt64]; exact hYGe35
        rw [ite_eq_right hLtW, ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        simp only [Wasm.wp_localGet_cons, hGetV, h3Exp, Wasm.wp_constI64_cons, Wasm.wp_eqI64_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hY1 : y = 1
        · -- `y = 1`: `x ^ 1 = x > maxImmediatePayload` → allocate `cx` limbs and copy `wL`!
          subst hY1
          rw [ite_eq_left (show UInt64.ofNat 1 = (1 : UInt64) by decide), ite_eq_left (by decide)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, hGetV,
            h3Get pLeftCnt (by simp), hLeftCnt]
          have hXBig : maxImmediatePayload < x := by simpa using hLarge
          have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
            inst.memory32 hLarge (by simpa using hCxLt)
          have hAlX : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ 1)).length) =
              headerBytes + naturalLimbBytes * cx := by
            simp only [Nat.pow_one]; unfold cx align8 headerBytes naturalLimbBytes; omega
          rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFit1, hIn1, hPgLe1, _, hLiveF1, _, hWhere1, hAllocRuns, hRel1⟩ |
            ⟨hNoTake, hNoFit, hAllocOom, _, hViewOom⟩
          · rw [hAlX] at hFit1 hIn1 hLiveF1 hWhere1 hAllocRuns
            have hBigRuns := bigAllocate_nat_runs (tail := []) inst.closed inst.oomFound inst.allocFound
              inst.bigAllocAdapted inst.bigAllocAt hCxLt hAllocRuns
              (by unfold headerBytes naturalLimbBytes at hIn1; unfold headerBytes; rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; omega)
            refine Wasm.wp_call_tw hBigRuns ?_
            rintro _ _ ⟨rfl, rfl⟩
            refine wp_set_pow hSh3 (by decide) fun l4 hSh4 h4Raw h4O => ?_
            simp only [Wasm.wp_const_cons]
            refine wp_set_pow hSh4 (by decide) fun l5 hSh5 h5Aux h5O => ?_
            set hdrMem := writeHeader32 b1.mem (UInt32.ofNat addr.value) ObjectKind.natural.code
              bigNaturalMarker (UInt32.ofNat cx) (UInt32.ofNat (headerBytes + naturalLimbBytes * cx))
            have hHdrPg : hdrMem.pages = b1.mem.pages := writeHeader32_pages ..
            have hDisjL := live_disj_of_alloc_addr hBlkL hXBig hWhere1
            obtain ⟨hLIn, hLLimbAll⟩ := naturalRep_heap_bounds hMem hRepL hXBig
            have hCxEq : cx = (naturalLimbs x).length := rfl
            rw [← hCxEq] at hLIn hDisjL
            have hSrcHdrPres : ∀ p, wL.value + headerBytes ≤ p → p < wL.value + headerBytes + naturalLimbBytes * cx →
                hdrMem.bytes p = b.mem.bytes p := fun p hLo hHi => by
              have hOutH := writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value)
                ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat cx)
                (UInt32.ofNat (headerBytes + naturalLimbBytes * cx)) p
                (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit1; unfold headerBytes; omega)
                (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                    rcases hDisjL with h1 | h2; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega); exact .inl (by omega))
              rcases hBlkL with ⟨hF, _⟩ | ⟨hBaseL, hLimL, hDisjR⟩
              · omega
              · rw [← hCxEq] at hLimL hDisjR
                rcases hLiveF1 (addr.value + (headerBytes + naturalLimbBytes * cx)) with hBad | hPres
                · omega
                · exact hOutH.trans (hPres p (by omega) (by omega) fun r hr => by
                    rcases hDisjR r hr with h1 | h2; exact .inl (by omega); exact .inr (by omega))
            refine wp_powCopyLimbs (srcSlot := pLeft) (dstSlot := pRaw) (cntSlot := pLeftCnt)
              (srcAddr := wL.value) (dstAddr := addr.value) (count := cx)
              hSh5 (by decide) (by decide) (by decide)
              (by rw [h5O pLeft (by decide), h4O pLeft (by decide), hGetV, h3Get pLeft (by simp), hLeft])
              (by rw [h5O pRaw (by decide), h4Raw])
              (by rw [h5O pLeftCnt (by decide), h4O pLeftCnt (by decide), hGetV, h3Get pLeftCnt (by simp), hLeftCnt])
              h5Aux (by omega) (by rw [hHdrPg]; have := Nat.mul_le_mul_right wasmPageBytes hPgLe1; omega)
              (by omega) (by rw [hHdrPg]; omega)
              (by rcases hDisjL with h1 | h2; exact .inr (by unfold headerBytes at *; omega); exact .inl (by unfold headerBytes at *; omega))
              (by omega) fun mem2 l6 hSh6 hPg2 hFr2 hBytes2 h6O => ?_
            have hRetId : (UInt64.ofNat (UInt32.ofNat addr.value).toNat).toUInt32 = UInt32.ofNat addr.value := by
              apply UInt32.toNat_inj.mp
              rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))]
              exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
            simp only [Wasm.wp_localGet_cons, hGetV, h6O pRaw (by decide), h5O pRaw (by decide), h4Raw,
              Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hRetId, Wasm.wp_ret_cons, PowPost]
            have hMemEq := mem_eq_writeNaturalBytes_of_limbs (mem := mem2) (baseMem := b1.mem)
              (addr := addr.value) (v := x ^ 1) (hPg2.trans hHdrPg) (by simp only [Nat.pow_one, ← hCxEq]; omega)
              (fun p h1 h2 => by simp only [Nat.pow_one]; exact hFr2 p (.inl h2))
              (fun p hp => by
                simp only [Nat.pow_one] at hp
                rw [hFr2 p (by rcases hp with h1 | h2; exact .inl (by unfold headerBytes; omega); exact .inr h2)]
                exact writeHeader32_outside_block b1.mem (UInt32.ofNat addr.value) _ _ _ _ p
                  (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes at hFit1; unfold headerBytes; omega)
                  (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]
                      rcases hp with h1 | h2; exact .inl h1; exact .inr (by unfold headerBytes naturalLimbBytes at *; omega)))
              (fun i hi d hd => by
                simp only [Nat.pow_one] at hi ⊢
                rw [hBytes2 i hi d hd, hSrcHdrPres _ (by omega) (by unfold naturalLimbBytes; omega)]
                exact hLLimbAll i hi d hd)
            rw [hMemEq]
            exact ⟨s', rest', addr, hAllocIn, hRel1, rfl⟩
          · rw [hAlX] at hAllocOom
            have hBigOom := bigAllocate_oom_alloc_runs (k := ObjectKind.natural.code) (mk := bigNaturalMarker)
              (sg := 0) (tail := []) inst.closed inst.oomFound inst.allocFound
              inst.bigAllocAdapted inst.bigAllocAt hCxLt hAllocOom
            refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
              (fun c hc => by subst hc; exact ⟨.inr ⟨hNoTake, hNoFit⟩, id, hViewOom⟩)
              (wp_call_trap hBigOom rfl)
        · -- General case: `2 ≤ y < 34359738368`!
          have hNe1 : ¬ (UInt64.ofNat y = (1 : UInt64)) := by
            intro hE; have := congrArg UInt64.toNat hE
            rw [UInt64.toNat_ofNat_of_lt' hYLt64, UInt64.toNat_one] at this; exact hY1 this
          rw [ite_eq_right hNe1, ite_eq_right (by decide), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append]
          -- Run `wp_powComputeLimbBounds` → `wp_powSelectBuffer` → `wp_powCombaRun`!
          refine wp_powComputeLimbBounds hMem hRepL hxGe2 (by omega : 2 ≤ y) (by omega : y < 34359738368)
            hSh3 (by rw [h3Get pLeft (by simp), hLeft]) (by rw [h3Get pLeftCnt (by simp), hLeftCnt])
            (by rw [h3Get pBase64 (by simp), hBase64]) h3Exp
            (fun Q' lOom hTrap hLGe =>
              Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
                (fun c hc => by
                  subst hc
                  exact hTrap _ _ ⟨oom_cond_of_limbs_ge_cutoff (L := (naturalLimbs (x ^ y)).length) sv alloc.startBase (alloc.startLe rel) hLGe,
                    id, (alloc.oom rel).2⟩)
                (wp_call_trap hOomTrap rfl))
            fun l4 Llo Lhi hSh4 h4Lo h4Hi hLloPos hLoLe hHiGe hStr hLoBnd hHiBnd h4Keep => ?_
          refine wp_powSelectBuffer alloc inst rel hMem hRepL hBlkL hLarge hLloPos hLoLe hHiGe hStr hHiBnd
            hSh4 h4Lo h4Hi fun curSt l5 mode bufAddr capLimbs hSh5 hInv5 h5Mode h5Buf h5Cap h5CW h5Keep => ?_
          exact wp_powCombaRun alloc hViewGrow hCutOom inst rel hMem hRepL hBlkL hxGe2 (by omega)
            (by omega) hLarge hLloPos hLoLe hHiGe hStr hHiBnd hInv5 hSh5
            (by rw [h5Keep pLeft (by simp), h4Keep pLeft (by simp), h3Get pLeft (by simp), hLeft])
            (by rw [h5Keep pLeftCnt (by simp), h4Keep pLeftCnt (by simp), h3Get pLeftCnt (by simp), hLeftCnt])
            (by rw [h5Keep pExp64 (by simp), h4Keep pExp64 (by simp), h3Exp])
            (by rw [h5Keep pLoLimbs (by simp), h4Lo]) (by rw [h5Keep pHiLimbs (by simp), h4Hi])
            h5Mode h5Buf h5Cap h5CW
    -- Execute `loadNaturalLimb rightParam powAuxLocal powExp64Local`!
    simp only [Wasm.wp_localGet_cons, hGetV, h2O pRight (by decide), h1O pRight (by decide), hRight,
      Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hRTag : y ≤ maxImmediatePayload
    · have hWR := naturalRep_tagged_eq hRepR hRTag
      have hAnd1 : (1 : UInt32) &&& UInt32.ofNat wR.value = 1 := by
        rw [hWR]; apply UInt32.toNat_inj.mp; simp only [Word32.encodeImmediate]
        rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
        rw [Nat.and_comm, Nat.and_one_is_mod]; omega
      have hExtY : UInt64.ofNat (UInt32.ofNat wR.value >>> (1 % 32 : UInt32)).toNat = UInt64.ofNat y := by
        rw [hWR]; simp only [Word32.encodeImmediate]
        have hS : (UInt32.ofNat (y * 2 + 1) >>> (1 % 32 : UInt32)).toNat = y := by
          change (UInt32.ofNat (y * 2 + 1) >>> (1 : UInt32)).toNat = y
          rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
          simp [Nat.shiftRight_eq_div_pow]; omega
        rw [hS]
      rw [hAnd1, ite_eq_left (by decide)]
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2O pRight (by decide), h1O pRight (by decide), hRight]
      rw [Wasm.wp_const_cons, Wasm.wp_shrU_cons]; dsimp only
      rw [Wasm.wp_extendUI32_cons]; dsimp only
      rw [hExtY]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Exp h3O => ?_
      rw [Wasm.wp_nil]; dsimp only
      exact hAfterLoadExp l3 hSh3 h3Exp fun k hk => h3O k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    · have hAnd0 : (1 : UInt32) &&& UInt32.ofNat wR.value = 0 := by
        have hEv := naturalRep_heap_even hRepR (by omega)
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' wR.isLt,
          Nat.and_comm, Nat.and_one_is_mod, UInt32.toNat_zero]; exact hEv
      obtain ⟨hRIn, hRLimb0⟩ := naturalRep_heap_limb hMem hRepR (by omega) (by rw [hCy1]; omega : 0 < cy)
      have hLimb0Val : naturalLimbAt y 0 = UInt64.ofNat y := by
        have hEval := naturalLimbs_value y
        have hLs : naturalLimbs y = [UInt64.ofNat y] := naturalLimbs_of_lt_u64 hYLt64
        unfold naturalLimbAt; rw [hLs]; rfl
      have hIn0 : ¬ (b.mem.pages * 65536 < (UInt32.ofNat (wR.value + headerBytes + 8 * 0)).toNat + 8) := by
        have hF := hRIn.1; unfold naturalLimbBytes at hF
        have hW0Lt : wR.value + headerBytes + 8 * 0 < UInt32.size := by omega
        rw [UInt32.toNat_ofNat_of_lt' hW0Lt]
        have := hRIn.2; unfold wasmPageBytes naturalLimbBytes at this; omega
      have hAddr0 : ((0 : UInt32) <<< (3 % 32)) + (UInt32.ofNat headerBytes + UInt32.ofNat wR.value) =
          UInt32.ofNat (wR.value + headerBytes + 8 * 0) := by
        apply UInt32.toNat_inj.mp
        have hF := hRIn.1; unfold naturalLimbBytes at hF
        have hW0Lt : wR.value + headerBytes + 8 * 0 < UInt32.size := by omega
        have hMod1 : (headerBytes + wR.value) % UInt32.size = headerBytes + wR.value :=
          Nat.mod_eq_of_lt (by unfold headerBytes at *; omega)
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' wR.isLt, UInt32.toNat_ofNat_of_lt' hW0Lt]
        change (0 + (headerBytes + wR.value) % UInt32.size) % UInt32.size = _
        rw [hMod1, Nat.zero_add, Nat.mod_eq_of_lt (by unfold headerBytes at *; omega)]; omega
      rw [hAnd0, ite_eq_right (by decide)]
      unfold powLimbAddrProg
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.nil_append]
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2O pRight (by decide), h1O pRight (by decide), hRight]
      rw [Wasm.wp_const_cons, Wasm.wp_add_cons]; dsimp only
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2Aux]
      rw [Wasm.wp_const_cons, Wasm.wp_shl_cons]; dsimp only
      rw [Wasm.wp_add_cons]; dsimp only
      rw [hAddr0, Wasm.wp_load64_cons]; dsimp only
      rw [UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hIn0, hRLimb0, hLimb0Val]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Exp h3O => ?_
      rw [Wasm.wp_nil]; dsimp only
      exact hAfterLoadExp l3 hSh3 h3Exp fun k hk => h3O k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- End-to-end 3-arm allocating refinement for `ResidentNatArithmetic.powFunction` over `HelperStore`! -/
theorem pow_allocating_refines {V : Type} {sm : FwModule} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {start g powIdx : Nat} {actual : FwFunction} {fn : Wasm.Function}
    {a : Store Host} {b : Store Unit} {t : MemoryState} {wL wR : Word32} {x y : Nat}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (hViewGrow : ∀ {b'}, b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (hCutOom : ∀ {a' b'}, R a' b' →
      cut (setFrontierStore b g oomFrontierMark) → cut (setFrontierStore b' g oomFrontierMark))
    (inst : PowCoreInstalled sm n g)
    (hSame : Same ResidentNatArithmetic.powFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok fn)
    (hFound : n.funcs[powIdx]? = some fn)
    (rel : R a b)
    (hMem : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x) (hRepR : NaturalRep t wR y)
    (hBlkL : LiveNaturalBlock a.host.runtime.heap wL x) :
    PowAllocOutcome n R view cut g powIdx a b wL wR x y tail := by
  obtain ⟨hNP, hNR, hLocLen, hBody⟩ := powFunction_body_adapted inst hSame hAdapt
  have hGetV : ∀ (l : Wasm.Locals) k vs, ({ l with values := vs } : Wasm.Locals).get k = l.get k :=
    fun _ _ _ => rfl
  have hAllocNotImp : n.imports[inst.allocIdx]? = none := by simp [inst.closed]
  have hAllocFound : n.funcs[inst.allocIdx - n.imports.length]? = some inst.allocFn := by
    simpa [inst.closed] using inst.allocAt
  -- Initial locals shape (`PowShape`)
  set args := Wasm.Value.i32 (UInt32.ofNat wR.value) :: .i32 (UInt32.ofNat wL.value) :: tail
  set l0 := fn.toLocals (args.take fn.numParams).reverse
  have hL0Params : l0.params = [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)] := by
    dsimp only [l0, args, Wasm.Function.toLocals]; rw [hNP]; rfl
  have hL0Sh : PowShape l0 := ⟨by simp [hL0Params], by dsimp only [l0, Wasm.Function.toLocals]; rw [List.length_map, hLocLen]⟩
  have hL0Vals : l0.values = [] := by simp [l0, Wasm.Function.toLocals]
  have hL0Left : l0.get pLeft = some (.i32 (UInt32.ofNat wL.value)) := by
    simp [Wasm.Locals.get, hL0Params, pLeft]
  have hL0Right : l0.get pRight = some (.i32 (UInt32.ofNat wR.value)) := by
    simp [Wasm.Locals.get, hL0Params, pRight]
  have hL0Eq : l0 = { l0 with values := [] } := rfl
  -- Helper: `powTryWord` loop execution for `cx = 1` (`x < 2^64`), `2 ≤ x`, `1 ≤ y ≤ maxImmediatePayload`!
  have hTryWord : ∀ (Q : Wasm.Assertion Unit) (rest : Wasm.Program) (loc : Wasm.Locals),
      2 ≤ x → 1 ≤ y → (hRTag : y ≤ maxImmediatePayload) → (naturalLimbs x).length = 1 →
      PowShape loc →
      loc.get pRight = some (.i32 (UInt32.ofNat wR.value)) →
      loc.get pBase64 = some (.i64 (UInt64.ofNat x)) →
      (x ^ y < 2 ^ 64 →
        ∀ (Q' : Wasm.Assertion Unit) (loc' : Wasm.Locals),
        (∀ st vs, Q (.Return st vs) → Q' (.Return st vs)) →
        (∀ st msg, Q (.Trap st msg) → Q' (.Trap st msg)) →
        Wasm.wp n [.call inst.core.makeNaturalIdx, .extendUI32, .wrapI64, .ret] Q' b
          { loc' with values := [.i32 ((UInt64.ofNat (x ^ y) >>> 32).toUInt32),
                                 .i32 (UInt64.ofNat (x ^ y)).toUInt32] } {}) →
      (2 ^ 64 ≤ x ^ y →
        ∀ loc' : Wasm.Locals, PowShape loc' →
          (∀ k, k ≠ pWord → k ≠ pLimit64 → k ≠ pValue64 → loc'.get k = loc.get k) →
          Wasm.wp n rest Q b { loc' with values := [] } {}) →
      Wasm.wp n (powTryWordProg inst.core.makeNaturalIdx ++ rest) Q b { loc with values := [] } {} := by
    intro Q rest loc hx2 hy1 hRTag hCx1 hSh hLocR hLocB hFits64 hOver64
    have hXLt64 : x < 2 ^ 64 := by
      have hEval := naturalLimbs_value x
      cases hLs : naturalLimbs x with
      | nil => exact absurd hLs (naturalLimbs_ne_nil x)
      | cons hd tl =>
        have : tl = [] := by
          have h1 : (hd :: tl).length = 1 := hLs ▸ hCx1
          cases tl
          · rfl
          · simp at h1
        subst this; rw [hLs] at hEval; simp [naturalLimbsValue] at hEval; rw [← hEval]; exact hd.toNat_lt
    have hU32 : UInt32.size = 4294967296 := rfl
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    have hWR := naturalRep_tagged_eq hRepR hRTag
    have hShrR : UInt32.ofNat wR.value >>> (1 % 32 : UInt32) = UInt32.ofNat y := by
      apply UInt32.toNat_inj.mp; rw [hWR]; simp only [Word32.encodeImmediate]
      change (UInt32.ofNat (y * 2 + 1) >>> (1 : UInt32)).toNat = _
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega),
        UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
      simp [Nat.shiftRight_eq_div_pow]; omega
    have hXNe0 : UInt64.ofNat x ≠ 0 := by
      intro hZ; have := congrArg UInt64.toNat hZ; rw [UInt64.toNat_ofNat_of_lt' hXLt64, UInt64.toNat_zero] at this; omega
    set lim := (2 ^ 64 - 1) / x
    have hLimLt : lim < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    have hDivLim : (0xffffffffffffffff : UInt64) / UInt64.ofNat x = UInt64.ofNat lim := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_ofNat_of_lt' hXLt64,
        UInt64.toNat_ofNat_of_lt' (by omega)]; rfl
    unfold powTryWordProg
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hLocR,
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShrR]
    refine wp_set_pow hSh (by decide) fun l1 hSh1 h1W h1O => ?_
    simp only [Wasm.wp_constI64_cons, Wasm.wp_localGet_cons, hGetV, h1O pBase64 (by decide), hLocB,
      Wasm.wp_divUI64_cons, hXNe0, ↓reduceIte, hDivLim]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Lim h2O => ?_
    simp only [Wasm.wp_constI64_cons]
    refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3Val h3O => ?_
    let InvTW : Wasm.AssertionF Unit := fun stT lT =>
      stT = b ∧ lT.values = [] ∧ PowShape lT ∧
      (∀ k, k ≠ pWord → k ≠ pLimit64 → k ≠ pValue64 → lT.get k = loc.get k) ∧
      lT.get pLimit64 = some (.i64 (UInt64.ofNat lim)) ∧
      ∃ rem : Nat, 1 ≤ rem ∧ rem ≤ y ∧
        lT.get pWord = some (.i32 (UInt32.ofNat rem)) ∧
        x ^ (y - rem) < 2 ^ 64 ∧
        lT.get pValue64 = some (.i64 (UInt64.ofNat (x ^ (y - rem))))
    let VTW : Wasm.Store Unit → Wasm.Locals → Nat := fun _ lT =>
      match lT.get pWord with
      | some (.i32 w) => w.toNat
      | _ => 0
    refine Wasm.wp_loop_cons InvTW VTW
      ⟨rfl, rfl, hSh3, fun k hk1 hk2 hk3 => (h3O k hk3).trans ((h2O k hk2).trans (h1O k hk1)),
        (h3O pLimit64 (by decide)).trans h2Lim, y, hy1, Nat.le_refl _,
        (h3O pWord (by decide)).trans ((h2O pWord (by decide)).trans h1W),
        by simp, by simpa using h3Val⟩ ?_
    · rintro stT lT ⟨hStT, hValsT, hShT, hKeepT, hTLim, rem, hRemPos, hRemLe, hTW, hCurLt, hTV⟩
      subst stT
      have hLST : lT = { lT with values := [] } := by cases lT; simp at hValsT; subst hValsT; rfl
      rw [hLST]
      simp only [Wasm.wp_localGet_cons, hGetV, hTLim, hTV, Wasm.wp_ltUI64_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hOver : lim < x ^ (y - rem)
      · -- Overflow detected (`value64 * x ≥ 2^64`, so `x ^ y ≥ 2^64`)! Break out to `rest`!
        have hLtW : UInt64.ofNat lim < UInt64.ofNat (x ^ (y - rem)) := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by unfold lim; omega),
            UInt64.toNat_ofNat_of_lt' hCurLt]; exact hOver
        rw [ite_eq_left hLtW, ite_eq_left (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        rw [Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        have hGe64 : 2 ^ 64 ≤ x ^ y := by
          have hStep : 2 ^ 64 ≤ x ^ (y - rem) * x := by
            have h1 : (lim + 1) * x ≤ x ^ (y - rem) * x := Nat.mul_le_mul_right x hOver
            have h2 : 2 ^ 64 ≤ (lim + 1) * x := by
              have hdm : x * lim + (2 ^ 64 - 1) % x = 2 ^ 64 - 1 := Nat.div_add_mod (2 ^ 64 - 1) x
              have hml : (2 ^ 64 - 1) % x < x := Nat.mod_lt (2 ^ 64 - 1) (by omega)
              have hmul : (lim + 1) * x = x * lim + x := by ring
              omega
            exact Nat.le_trans h2 h1
          have hPowEq : x ^ (y - rem) * x = x ^ (y - rem + 1) := (Nat.pow_succ ..).symm
          rw [hPowEq] at hStep
          exact Nat.le_trans hStep (Nat.pow_le_pow_right (by omega) (by omega))
        exact hOver64 hGe64 lT hShT hKeepT
      · -- Fits: `value64 * x < 2^64`!
        have hNextLt : x ^ (y - rem + 1) < 2 ^ 64 := by
          rw [Nat.pow_succ]
          have h1 : x ^ (y - rem) * x ≤ lim * x := Nat.mul_le_mul_right x (by omega)
          have h2 : lim * x ≤ 2 ^ 64 - 1 := by unfold lim; rw [Nat.mul_comm]; exact Nat.mul_div_le ..
          omega
        have hNotLtW : ¬ (UInt64.ofNat lim < UInt64.ofNat (x ^ (y - rem))) := by
          rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by omega),
            UInt64.toNat_ofNat_of_lt' hCurLt]; exact hOver
        have hMulEq : UInt64.ofNat (x ^ (y - rem)) * UInt64.ofNat x = UInt64.ofNat (x ^ (y - rem + 1)) := by
          rw [← UInt64.ofNat_mul, ← Nat.pow_succ]
        have hSubRem : UInt32.ofNat rem - 1 = UInt32.ofNat (rem - 1) := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega), UInt32.toNat_one]; omega),
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega),
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega), UInt32.toNat_one]
        rw [ite_eq_right hNotLtW, ite_eq_right (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, hGetV, hTV, hKeepT pBase64 (by decide) (by decide) (by decide), hLocB,
          Wasm.wp_mulI64_cons, hMulEq]
        refine wp_set_pow hShT (by decide) fun lA hShA hAV hAO => ?_
        simp only [Wasm.wp_localGet_cons, hGetV, hAO pWord (by decide), hTW,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubRem]
        refine wp_set_pow hShA (by decide) fun lB hShB hBW hBO => ?_
        simp only [Wasm.wp_localGet_cons, hGetV, hBW]
        apply Wasm.wp_iff_cons rfl
        by_cases hRem1 : rem = 1
        · -- Done! `rem - 1 = 0`, `y - rem + 1 = y`, call `makeNatural`!
          have hExpEq : y - rem + 1 = y := by omega
          have hZero : rem - 1 = 0 := by omega
          rw [hZero, ite_eq_right (by decide)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, hGetV, hBO pValue64 (by decide), hAV, hExpEq,
            Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons]
          have hMod32 : (32 : UInt64) % 64 = 32 := rfl
          rw [hMod32]
          exact hFits64 (hExpEq ▸ hNextLt) _ lB (fun _ _ h => h) (fun _ _ h => h)
        · -- Continue loop with `rem - 1 ≥ 1`!
          have hNe0 : UInt32.ofNat (rem - 1) ≠ 0 := by
            intro hZ; have := congrArg UInt32.toNat hZ
            rw [UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega), UInt32.toNat_zero] at this; omega
          rw [ite_eq_left hNe0, Wasm.wp_br_cons]
          have hSubEq : y - (rem - 1) = y - rem + 1 := by omega
          refine ⟨⟨rfl, rfl, hShB,
            fun k hk1 hk2 hk3 => (hBO k hk1).trans ((hAO k hk3).trans (hKeepT k hk1 hk2 hk3)),
            (hBO pLimit64 (by decide)).trans ((hAO pLimit64 (by decide)).trans hTLim),
            rem - 1, by omega, by omega, hBW, hSubEq ▸ hNextLt,
            hSubEq ▸ (hBO pValue64 (by decide)).trans hAV⟩, ?_⟩
          simp only [VTW, hGetV, hBW, hTW,
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega : rem - 1 < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega : rem < UInt32.size)]; omega
  -- Split on `x ^ y ≤ maxImmediatePayload` (`.immediate`) vs `maxImmediatePayload < x ^ y` (`.allocated`/`.oom`)!
  by_cases hFits : x ^ y ≤ maxImmediatePayload
  · -- Immediate case: `y = 0`, `x < 2`, OR `x ≥ 2 ∧ y ≥ 1 ∧ x ^ y ≤ maxImmediatePayload` (handled by `powTryWord`)!
    refine .immediate hFits (terminatesWith_of_wp_closed inst.closed hFound ?_)
    have hU32 : UInt32.size = 4294967296 := rfl
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    rw [hBody]
    change Wasm.wp n _ _ b l0 {}
    rw [hL0Eq]
    unfold powDispatchProg
    simp only [List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hL0Left]
    have hValL := inst.core.validateNatural (env := {}) (tail := []) hMem hRepL
    simp only [List.append_nil] at hValL
    refine Wasm.wp_call_tw hValL ?_; rintro stV1 _ ⟨hStV1, rfl⟩; subst stV1
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Right]
    have hValR := inst.core.validateNatural (env := {}) (tail := []) hMem hRepR
    simp only [List.append_nil] at hValR
    refine Wasm.wp_call_tw hValR ?_; rintro stV2 _ ⟨hStV2, rfl⟩; subst stV2
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Right, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hy0 : y = 0
    · subst hy0
      have hWR1 : UInt32.ofNat wR.value = 1 := by
        rw [naturalRep_tagged_eq hRepR (by unfold maxImmediatePayload; omega)]; rfl
      rw [ite_eq_left hWR1, ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
      exact ⟨trivial, by simp [Word32.encodeImmediate]⟩
    · have hWRNe1 : ¬ (UInt32.ofNat wR.value = (1 : UInt32)) := by
        intro hE
        have hV1 : wR.value = 1 := by
          have := congrArg UInt32.toNat hE; rw [UInt32.toNat_ofNat_of_lt' wR.isLt, UInt32.toNat_one] at this; exact this
        have hY0 := naturalRep_eq_zero_of_val_one hRepR hV1; exact hy0 hY0
      rw [ite_eq_right hWRNe1, ite_eq_right (by decide), Wasm.wp_nil]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      simp only [Wasm.wp_localGet_cons, hGetV, hL0Left, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hxLt2 : x < 2
      · have hWLSmall : UInt32.ofNat wL.value < 5 := by
          have hW := naturalRep_tagged_eq hRepL (by unfold maxImmediatePayload; omega)
          rw [hW]; simp only [Word32.encodeImmediate]
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]
          change x * 2 + 1 < 5; omega
        rw [ite_eq_left hWLSmall, ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, hGetV, hL0Left, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR]
        refine ⟨trivial, ?_⟩
        have hPowEq : x ^ y = x := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show x < 2 from hxLt2) with h0 | h1
          · have : x = 0 := by omega
            subst this; exact Nat.zero_pow (by omega)
          · subst h1; exact Nat.one_pow y
        have hWL := naturalRep_tagged_eq hRepL (by unfold maxImmediatePayload; omega)
        simp [hWL, Word32.encodeImmediate, hPowEq]
      · -- `2 ≤ x`, `1 ≤ y`, `x ^ y ≤ maxImmediatePayload` → both `x` and `y` are tagged, `cx = 1`!
        have hx2 : 2 ≤ x := by omega
        have hy1 : 1 ≤ y := by omega
        have hXTag : x ≤ maxImmediatePayload := by
          have : x ≤ x ^ y := by simpa using Nat.pow_le_pow_right (by omega : 0 < x) hy1
          omega
        have hYTag : y ≤ maxImmediatePayload := by
          have : y < 2 ^ y := Nat.lt_two_pow_self
          have : 2 ^ y ≤ x ^ y := Nat.pow_le_pow_left hx2 y
          omega
        have hWL := naturalRep_tagged_eq hRepL hXTag
        have hWR := naturalRep_tagged_eq hRepR hYTag
        have hWLGe5 : ¬ (UInt32.ofNat wL.value < 5) := by
          rw [hWL]; simp only [Word32.encodeImmediate]
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
          change ¬ (x * 2 + 1 < 5); omega
        rw [ite_eq_right hWLGe5, ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        simp only [Wasm.wp_localGet_cons, hGetV, hL0Left]
        have hCallCx := inst.core.naturalCount (env := {}) (tail := []) hMem hRepL
        simp only [List.append_nil] at hCallCx
        refine Wasm.wp_call_tw hCallCx ?_; rintro stCx _ ⟨hStCx, rfl⟩; subst stCx
        have hCx1 : (naturalLimbs x).length = 1 := by
          rw [naturalLimbs_of_lt_u64 (by unfold maxImmediatePayload at hXTag; omega : x < 2 ^ 64)]; rfl
        rw [hCx1]
        refine wp_set_pow hL0Sh (by decide) fun l1 hSh1 h1LC h1O => ?_
        simp only [Wasm.wp_localGet_cons, hGetV, h1LC, Wasm.wp_const_cons, Wasm.wp_sub_cons]
        refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Idx h2O => ?_
        have hAnd1L : (1 : UInt32) &&& UInt32.ofNat wL.value = 1 := by
          rw [hWL]; apply UInt32.toNat_inj.mp; simp only [Word32.encodeImmediate]
          rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
          rw [Nat.and_comm, Nat.and_one_is_mod]; omega
        have hExtX : UInt64.ofNat (UInt32.ofNat wL.value >>> (1 % 32 : UInt32)).toNat = UInt64.ofNat x := by
          rw [hWL]; simp only [Word32.encodeImmediate]
          have hS : (UInt32.ofNat (x * 2 + 1) >>> (1 % 32 : UInt32)).toNat = x := by
            change (UInt32.ofNat (x * 2 + 1) >>> (1 : UInt32)).toNat = x
            rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
            simp [Nat.shiftRight_eq_div_pow]; omega
          rw [hS]
        simp only [Wasm.wp_localGet_cons, hGetV, h2O pLeft (by decide), h1O pLeft (by decide), hL0Left,
          Wasm.wp_const_cons, Wasm.wp_and_cons, hAnd1L]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2O pLeft (by decide), h1O pLeft (by decide), hL0Left]
        rw [Wasm.wp_const_cons, Wasm.wp_shrU_cons]; dsimp only
        rw [Wasm.wp_extendUI32_cons]; dsimp only
        rw [hExtX]
        refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3B64 h3O => ?_
        rw [Wasm.wp_nil]; dsimp only
        have hAndR : UInt32.ofNat wR.value &&& (1 : UInt32) = 1 := by
          rw [hWR]; apply UInt32.toNat_inj.mp; simp only [Word32.encodeImmediate]
          rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hYTag; omega)]
          rw [Nat.and_one_is_mod]; omega
        simp only [Wasm.wp_localGet_cons, hGetV, h3O pLeftCnt (by decide), h2O pLeftCnt (by decide), h1LC,
          Wasm.wp_const_cons, Wasm.wp_eq_cons,
          h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hL0Right,
          Wasm.wp_and_cons]
        rw [show (if UInt32.ofNat 1 = (1 : UInt32) then (1 : UInt32) else 0) = 1 by decide, hAndR]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        refine hTryWord _ [] l3 hx2 hy1 hYTag hCx1 hSh3
          (by rw [h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hGetV, hL0Right]) h3B64
          (fun _ Q' loc' hRet _ => ?_) (fun hOver => absurd hOver (by unfold maxImmediatePayload at hFits; omega))
        have hHi0 : (UInt64.ofNat (x ^ y) >>> 32).toUInt32 = 0 := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFits; omega)]
          simp [Nat.shiftRight_eq_div_pow]; unfold maxImmediatePayload at hFits; omega
        have hLoV : (UInt64.ofNat (x ^ y)).toUInt32 = UInt32.ofNat (x ^ y) := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFits; omega),
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFits; omega)]
          exact Nat.mod_eq_of_lt (by unfold maxImmediatePayload at hFits; omega)
        rw [hHi0, hLoV]
        have hMakeImm := inst.core.makeNatural_immediate (host := Unit) (env := {}) (store := b) (tail := []) hFits
        refine Wasm.wp_call_tw hMakeImm ?_
        rintro stM _ ⟨hStM, rfl⟩; subst stM
        have hRetId : (UInt64.ofNat (UInt32.ofNat (Word32.encodeImmediate (x ^ y) hFits).value).toNat).toUInt32 =
            UInt32.ofNat (Word32.encodeImmediate (x ^ y) hFits).value := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))]
          exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hRetId, Wasm.wp_ret_cons]
        exact hRet _ _ (by simp [FunctionBodyPost, hNP, hNR])
  · -- Large case (`maxImmediatePayload < x ^ y`): use `powOutcome_of_wp_large`!
    have hLarge : maxImmediatePayload < x ^ y := by omega
    have hy1 : 1 ≤ y := by
      by_contra h0; have : y = 0 := by omega
      subst this; unfold maxImmediatePayload at hLarge; simp at hLarge
    have hx2 : 2 ≤ x := by
      by_contra hSm
      have hPowLe1 : x ^ y ≤ 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : x < 2) with h0 | h1
        · have : x = 0 := by omega
          subst this; rw [Nat.zero_pow hy1]; omega
        · subst h1; simp
      unfold maxImmediatePayload at hLarge; omega
    refine powOutcome_of_wp_large inst.closed hFound hNP hNR hLarge ?_
    have hU32 : UInt32.size = 4294967296 := rfl
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    rw [hBody]
    change Wasm.wp n _ _ b l0 {}
    rw [hL0Eq]
    unfold powDispatchProg
    simp only [List.append_assoc, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV, hL0Left]
    have hValL := inst.core.validateNatural (env := {}) (tail := []) hMem hRepL
    simp only [List.append_nil] at hValL
    refine Wasm.wp_call_tw hValL ?_; rintro stV1 _ ⟨hStV1, rfl⟩; subst stV1
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Right]
    have hValR := inst.core.validateNatural (env := {}) (tail := []) hMem hRepR
    simp only [List.append_nil] at hValR
    refine Wasm.wp_call_tw hValR ?_; rintro stV2 _ ⟨hStV2, rfl⟩; subst stV2
    have hWRNe1 : ¬ (UInt32.ofNat wR.value = (1 : UInt32)) := by
      intro hE
      have hV1 : wR.value = 1 := by
        have := congrArg UInt32.toNat hE; rw [UInt32.toNat_ofNat_of_lt' wR.isLt, UInt32.toNat_one] at this; exact this
      have := naturalRep_eq_zero_of_val_one hRepR hV1; omega
    have hWLGe5 : ¬ (UInt32.ofNat wL.value < 5) := by
      by_cases hXTag : x ≤ maxImmediatePayload
      · rw [naturalRep_tagged_eq hRepL hXTag]; simp only [Word32.encodeImmediate]
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
        change ¬ (x * 2 + 1 < 5); omega
      · have hBase := naturalRep_heap_base hRepL (by omega)
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' wL.isLt]
        unfold heapBase at hBase; change ¬ (wL.value < 5); omega
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Right, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    rw [ite_eq_right hWRNe1]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Left, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
    rw [ite_eq_right hWLGe5]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide), Wasm.wp_nil]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    simp only [Wasm.wp_localGet_cons, hGetV, hL0Left]
    have hCallCx := inst.core.naturalCount (env := {}) (tail := []) hMem hRepL
    simp only [List.append_nil] at hCallCx
    refine Wasm.wp_call_tw hCallCx ?_; rintro stCx _ ⟨hStCx, rfl⟩; subst stCx
    set cx := (naturalLimbs x).length
    have hCxPos : 1 ≤ cx := NatPowMath.naturalLimbs_length_pos x
    have hCxLt : cx < 536870908 := naturalRep_limbCount_lt_max hMem hRepL
    refine wp_set_pow hL0Sh (by decide) fun l1 hSh1 h1LC h1O => ?_
    have hSubCx : UInt32.ofNat cx - 1 = UInt32.ofNat (cx - 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' (by omega)]; simp; omega),
        UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; simp
    simp only [Wasm.wp_localGet_cons, hGetV, h1LC, Wasm.wp_const_cons, Wasm.wp_sub_cons, hSubCx]
    refine wp_set_pow hSh1 (by decide) fun l2 hSh2 h2Idx h2O => ?_
    -- Continuation after `pBase64 := naturalLimbAt x (cx - 1)`!
    have hAfterBase64 : ∀ l3 : Wasm.Locals, PowShape l3 →
        l3.get pBase64 = some (.i64 (naturalLimbAt x (cx - 1))) →
        (∀ k, k ≠ pBase64 → l3.get k = l2.get k) →
        Wasm.wp n ([.localGet pLeftCnt, .const 1, .eq, .localGet pRight, .and,
          .iff 0 0 (powTryWordProg inst.core.makeNaturalIdx) []] ++
          (powSingleBitProg inst.bigAllocIdx ++
            (powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
              inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++
              FirTalos.functionTerminal sm actual)))
          (PowPost n R view cut g a b x y) b { l3 with values := [] } {} := by
      intro l3 hSh3 h3B64 h3O
      -- Continuation after `powTryWord` falls through: run `wp_powSingleBit` → `wp_powGeneric`!
      have hRunRest : ∀ l4 : Wasm.Locals, PowShape l4 →
          (∀ k, k ∈ [pLeft, pRight, pLeftCnt, pIndex, pBase64] → l4.get k = l3.get k) →
          Wasm.wp n (powSingleBitProg inst.bigAllocIdx ++
            (powGenericProg inst.core.naturalCountIdx inst.core.naturalLowIdx inst.core.naturalHighIdx
              inst.bigAllocIdx inst.frontierIdx inst.setFrontierIdx inst.oomIdx ++
              FirTalos.functionTerminal sm actual))
            (PowPost n R view cut g a b x y) b { l4 with values := [] } {} := by
        intro l4 hSh4 h4Keep
        refine wp_powSingleBit alloc inst rel hMem hRepL hRepR hx2 hy1 hLarge hSh4
          (by rw [h4Keep pLeft (by simp), h3O pLeft (by decide), h2O pLeft (by decide), h1O pLeft (by decide), hGetV, hL0Left])
          (by rw [h4Keep pRight (by simp), h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hGetV, hL0Right])
          (by rw [h4Keep pLeftCnt (by simp), h3O pLeftCnt (by decide), h2O pLeftCnt (by decide), h1LC])
          (by rw [h4Keep pIndex (by simp), h3O pIndex (by decide), h2Idx])
          (by rw [h4Keep pBase64 (by simp), h3B64]) fun l5 hSh5 h5Keep => ?_
        exact wp_powGeneric alloc hViewGrow hCutOom inst rel hMem hRepL hRepR hBlkL hx2 hy1 hLarge hSh5
          (by rw [h5Keep pLeft (by simp), h4Keep pLeft (by simp), h3O pLeft (by decide), h2O pLeft (by decide), h1O pLeft (by decide), hGetV, hL0Left])
          (by rw [h5Keep pRight (by simp), h4Keep pRight (by simp), h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hGetV, hL0Right])
          (by rw [h5Keep pLeftCnt (by simp), h4Keep pLeftCnt (by simp), h3O pLeftCnt (by decide), h2O pLeftCnt (by decide), h1LC])
          (by rw [h5Keep pIndex (by simp), h4Keep pIndex (by simp), h3O pIndex (by decide), h2Idx])
          (by rw [h5Keep pBase64 (by simp), h4Keep pBase64 (by simp), h3B64])
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, hGetV,
        h3O pLeftCnt (by decide), h2O pLeftCnt (by decide), h1LC, Wasm.wp_const_cons, Wasm.wp_eq_cons,
        h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hL0Right, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hTry : cx = 1 ∧ y ≤ maxImmediatePayload
      · obtain ⟨hCx1, hRTag⟩ := hTry
        have hEq1 : UInt32.ofNat cx = (1 : UInt32) := by rw [hCx1]; rfl
        have hAndR : UInt32.ofNat wR.value &&& (1 : UInt32) = 1 := by
          rw [naturalRep_tagged_eq hRepR hRTag]; apply UInt32.toNat_inj.mp; simp only [Word32.encodeImmediate]
          rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hRTag; omega)]
          rw [Nat.and_one_is_mod]; omega
        have hB64Eq : naturalLimbAt x (cx - 1) = UInt64.ofNat x := by
          have hEval := naturalLimbs_value x
          cases hLs : naturalLimbs x with
          | nil => exact absurd hLs (naturalLimbs_ne_nil x)
          | cons hd tl =>
            have : tl = [] := by
              have h1 : (hd :: tl).length = 1 := hLs ▸ hCx1
              cases tl
              · rfl
              · simp at h1
            subst this; rw [hLs] at hEval; simp [naturalLimbsValue] at hEval
            unfold naturalLimbAt; rw [hCx1, hLs]; simp [← hEval]
        rw [ite_eq_left hEq1, hAndR, ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        refine hTryWord _ [] l3 hx2 hy1 hRTag hCx1 hSh3
          (by rw [h3O pRight (by decide), h2O pRight (by decide), h1O pRight (by decide), hGetV, hL0Right])
          (by rw [h3B64, hB64Eq]) (fun hLt64 Q' loc' hRet hTrap => ?_) (fun _ l4 hSh4 h4Keep => ?_)
        · -- `x ^ y < 2^64` and `maxImmediatePayload < x ^ y`: `makeNatural` allocates 1-limb big nat (or OOMs)!
          have hLen1 : (naturalLimbs (x ^ y)).length = 1 := by
            rw [naturalLimbs_of_lt_u64 hLt64]; rfl
          have hDisp := natural_allocBlock_dispatch alloc rel inst.allocAdapted hAllocNotImp hAllocFound
            inst.memory32 hLarge (by rw [hLen1]; omega)
          have hAl1 : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x ^ y)).length) = 40 := by
            rw [hLen1]; rfl
          rcases hDisp with ⟨s', rest', addr, b1, hAllocIn, hFit1, hIn1, _, _, _, _, _, hAllocRuns, hRel1⟩ |
            ⟨hNoTake, hNoFit, hAllocOom, _, hViewOom⟩
          · rw [hAl1] at hFit1 hIn1 hAllocRuns
            have hMakeRuns := makeNatural_oneLimb_runs (value := x ^ y) (tail := [])
              inst.closed inst.oneLimbFound inst.allocFound inst.core.makeNaturalAdapted inst.core.makeNaturalAt
              inst.oneLimbAdapted inst.oneLimbAt hLarge hLt64 hAllocRuns
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes; omega)
              (by rw [UInt32.toNat_ofNat_of_lt' addr.isLt]; unfold headerBytes naturalLimbBytes; exact hIn1)
            simp only [inst.closed, List.length_nil, Nat.sub_zero, List.append_nil] at hMakeRuns
            refine Wasm.wp_call_tw hMakeRuns ?_
            rintro _ _ ⟨rfl, rfl⟩
            have hRetId : (UInt64.ofNat (UInt32.ofNat addr.value).toNat).toUInt32 = UInt32.ofNat addr.value := by
              apply UInt32.toNat_inj.mp
              rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (UInt32.toNat_lt _) (by decide))]
              exact Nat.mod_eq_of_lt (UInt32.toNat_lt _)
            simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u64_wrap_eq_toUInt32, hRetId, Wasm.wp_ret_cons]
            exact hRet _ _ ⟨s', rest', addr, hAllocIn, hRel1, rfl⟩
          · rw [hAl1] at hAllocOom
            have hMakeOom := makeNatural_oneLimb_oom_runs (value := x ^ y) (tail := [])
              inst.closed inst.oneLimbFound inst.allocFound inst.core.makeNaturalAdapted inst.core.makeNaturalAt
              inst.oneLimbAdapted inst.oneLimbAt hLarge hLt64 hAllocOom
            simp only [inst.closed, List.length_nil, Nat.sub_zero, List.append_nil] at hMakeOom
            refine Wasm.wp.conseq (Q := fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
              (fun c hc => by subst hc; exact hTrap _ _ ⟨.inr ⟨hNoTake, hNoFit⟩, id, hViewOom⟩)
              (wp_call_trap hMakeOom rfl)
        · rw [Wasm.wp_nil]; simp only [List.take_zero, List.drop_zero, List.nil_append]
          exact hRunRest l4 hSh4 fun k hk => h4Keep k (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
      · -- Skip `powTryWord`!
        have hCond0 : (UInt32.ofNat wR.value &&& (if UInt32.ofNat cx = (1 : UInt32) then 1 else 0)) = 0 := by
          by_cases hCx1 : cx = 1
          · have hRBig : maxImmediatePayload < y := by omega
            have hEv := naturalRep_heap_even hRepR hRBig
            have hEq1 : UInt32.ofNat cx = (1 : UInt32) := by rw [hCx1]; rfl
            rw [ite_eq_left hEq1]
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' wR.isLt,
              Nat.and_one_is_mod, UInt32.toNat_zero]; exact hEv
          · have hNe1 : ¬ (UInt32.ofNat cx = (1 : UInt32)) := by
              intro hE; have := congrArg UInt32.toNat hE
              rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_one] at this; exact hCx1 this
            rw [ite_eq_right hNe1]; simp
        rw [hCond0, ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append]
        exact hRunRest l3 hSh3 (fun _ _ => rfl)
    -- Execute `loadNaturalLimb leftParam indexLocal base64Local`!
    simp only [Wasm.wp_localGet_cons, hGetV, h2O pLeft (by decide), h1O pLeft (by decide), hL0Left,
      Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hXTag : x ≤ maxImmediatePayload
    · have hWL := naturalRep_tagged_eq hRepL hXTag
      have hAnd1 : (1 : UInt32) &&& UInt32.ofNat wL.value = 1 := by
        rw [hWL]; apply UInt32.toNat_inj.mp; simp only [Word32.encodeImmediate]
        rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
        rw [Nat.and_comm, Nat.and_one_is_mod]; omega
      have hExtX : UInt64.ofNat (UInt32.ofNat wL.value >>> (1 % 32 : UInt32)).toNat = naturalLimbAt x (cx - 1) := by
        have hLs : naturalLimbs x = [UInt64.ofNat x] := naturalLimbs_of_lt_u64 (by unfold maxImmediatePayload at hXTag; omega)
        have hLimb : naturalLimbAt x (cx - 1) = UInt64.ofNat x := by unfold cx naturalLimbAt; rw [hLs]; rfl
        rw [hLimb, hWL]; simp only [Word32.encodeImmediate]
        have hS : (UInt32.ofNat (x * 2 + 1) >>> (1 % 32 : UInt32)).toNat = x := by
          change (UInt32.ofNat (x * 2 + 1) >>> (1 : UInt32)).toNat = x
          rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hXTag; omega)]
          simp [Nat.shiftRight_eq_div_pow]; omega
        rw [hS]
      rw [hAnd1, ite_eq_left (by decide)]
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2O pLeft (by decide), h1O pLeft (by decide), hL0Left]
      rw [Wasm.wp_const_cons, Wasm.wp_shrU_cons]; dsimp only
      rw [Wasm.wp_extendUI32_cons]; dsimp only
      rw [hExtX]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3B64 h3O => ?_
      rw [Wasm.wp_nil]; dsimp only
      exact hAfterBase64 l3 hSh3 h3B64 h3O
    · have hAnd0 : (1 : UInt32) &&& UInt32.ofNat wL.value = 0 := by
        have hEv := naturalRep_heap_even hRepL (by omega)
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, UInt32.toNat_one, UInt32.toNat_ofNat_of_lt' wL.isLt,
          Nat.and_comm, Nat.and_one_is_mod, UInt32.toNat_zero]; exact hEv
      obtain ⟨hLIn, hLLimbTop⟩ := naturalRep_heap_limb hMem hRepL (by omega) (by omega : cx - 1 < cx)
      have hInTop : ¬ (b.mem.pages * 65536 < (UInt32.ofNat (wL.value + headerBytes + 8 * (cx - 1))).toNat + 8) := by
        rw [UInt32.toNat_ofNat_of_lt' (by have := hLIn.1; unfold naturalLimbBytes at this; omega)]
        have := hLIn.2; unfold wasmPageBytes naturalLimbBytes at this; omega
      have hAddrTop : (UInt32.ofNat (cx - 1) <<< (3 % 32)) + (UInt32.ofNat headerBytes + UInt32.ofNat wL.value) =
          UInt32.ofNat (wL.value + headerBytes + 8 * (cx - 1)) := by
        apply UInt32.toNat_inj.mp
        have hF := hLIn.1; unfold naturalLimbBytes at hF
        have hShl : (UInt32.ofNat (cx - 1) <<< (3 % 32)).toNat = 8 * (cx - 1) := by
          change (UInt32.ofNat (cx - 1) <<< (3 : UInt32)).toNat = 8 * (cx - 1)
          rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (by omega)]; simp [Nat.shiftLeft_eq]; omega
        rw [UInt32.toNat_add, UInt32.toNat_add, hShl, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' wL.isLt, UInt32.toNat_ofNat_of_lt' (by omega),
          Nat.mod_eq_of_lt (by unfold headerBytes at *; omega),
          Nat.mod_eq_of_lt (by unfold headerBytes at *; omega)]; omega
      rw [hAnd0, ite_eq_right (by decide)]
      unfold powLimbAddrProg
      rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
        List.cons_append, List.cons_append, List.nil_append]
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2O pLeft (by decide), h1O pLeft (by decide), hL0Left]
      rw [Wasm.wp_const_cons, Wasm.wp_add_cons]; dsimp only
      rw [Wasm.wp_localGet_cons]; simp only [hGetV, h2Idx]
      rw [Wasm.wp_const_cons, Wasm.wp_shl_cons]; dsimp only
      rw [Wasm.wp_add_cons]; dsimp only
      rw [hAddrTop, Wasm.wp_load64_cons]; dsimp only
      rw [UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero, ite_eq_right hInTop, hLLimbTop]
      refine wp_set_pow hSh2 (by decide) fun l3 hSh3 h3B64 h3O => ?_
      rw [Wasm.wp_nil]; dsimp only
      exact hAfterBase64 l3 hSh3 h3B64 h3O

end MainExecution

end FirTalos.Linking.Joint.NatPow
