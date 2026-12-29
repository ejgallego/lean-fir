import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerNatArith
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatSub
import FirTalos.Binary.ExternalContract
import FirTalos.Binary.ExternalCombined
import FirTalos.Binary.ExternalGuardTransport
import FirTalos.Binary.ExternalLiveGuard
import FirTalos.Binary.ExternalProbe
import FirTalos.Binary.ExternalWordSource
import FirTalos.Binary.ExternalNameSteps
import FirTalos.HostedValidate.Artifact

/-!
# All-`Nat` binary refinement, end-to-end contract, and compiled-binary probes for the remaining 6 `stringTable` primitives

Completes 100% (16/16) binary coverage of `stringTable` in `Fir/Compiler/PrimitiveTable.lean`
alongside `LinkerStringRead.lean`, upgraded to arbitrary canonical `Nat` positions (immediate,
1-limb, and multi-limb `p ≥ 2^64`) following the `ResidentString.lean` multi-limb fix
(`FIR-BUG-wasm-none-string-pos-raw-multilimb-trap`):

1. **`String.Pos.Raw.get`** (non-allocating, returns `Char`/`UInt32`):
   - `rawGet_runs`: exact refinement to `(String.Pos.Raw.get s ⟨p⟩).val` for ALL canonical `p : Nat` (including `p ≥ 2^64`, returning `'A'`).
2. **`String.Pos.Raw.isValid`** (non-allocating, returns `Bool`/`UInt8`):
   - `rawIsValid_runs`: exact refinement to `if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0` for ALL canonical `p : Nat` (including `p ≥ 2^64`, returning `false`).
3. **`String.Pos.Raw.next`** (returns `String.Pos.Raw`/`Nat`):
   - `next_general_runs`, `rawNext_of_next`: general all-`Nat` refinement parametric on `makeNatural32` / `Nat.add` (covers immediate, 1-limb, and multi-limb `p ≥ 2^64` → `p + 1`).
   - `next_immediate_runs`: non-allocating immediate refinement.
4. **`String.Pos.Raw.prev`** (returns `String.Pos.Raw`/`Nat`):
   - `rawPrev_general_runs`: general all-`Nat` refinement proving `stringPrevLoop` via `Wasm.wp_loop_cons` (covers immediate, 1-limb, and multi-limb `p ≥ 2^64` → `p - 1`).
   - `rawPrev_immediate_runs`: non-allocating immediate refinement.
5. **`String.Pos.Raw.extract`** (allocates `String`):
   - `extract_runs`, `rawExtract_of_extract`: exact UTF-8 header + copied payload refinement to
     `String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩` for ALL canonical `bp, ep : Nat` (including multi-limb `≥ 2^64`).
   - `rawExtract_trap_of_extract`: clean OOM trap propagation.
   - `extract_storeView_bump`: bump-allocation refinement over `StoreView`.
6. **`ByteArray.emptyWithCapacity`** (allocates `ByteArray`):
   - `byteArrayEmptyWithCapacity_runs`: exact header (`aux0 = byteArrayMarker, aux1 = 0, aux2 = cap`)
     and allocation (`align8 (32 + cap)`) for all `cap ≤ UInt32.size - 40`.
   - `byteArrayEmptyWithCapacity_oom_large_runs`: clean marked OOM (`setFrontierStore b g oomFrontierMark`)
     for ALL valid oversized `cap` (`UInt32.size - 40 < cap < 2^32`, `2^32 ≤ cap < 2^64`, and multi-limb).
   - `byteArrayEmptyWithCapacity_cellRel_any_cap`, `byteArrayEmptyWithCapacity_storeView_zero_bump`.
7. **End-to-end `ScalarHelperOperation` (all canonical `Nat` positions over `canonicalNatLiveTarget`)
   and `MeetsContract binaryModel` (`binaryMeetsContract_stringPosRawRead{,_of_binary}`)** for
   `{String.Pos.Raw.get, String.Pos.Raw.isValid}`, plus 16 executable compiled-binary `#guard` probes.
-/

set_option autoImplicit false

namespace FirTalos.Binary.StringPosRawContract

open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.HostedSteps
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerNatArith (NaturalRep CanonicalNaturalHeap CanonicalNatLiveCall
  canonicalNatLiveTarget canonicalNatLive_cursorGrow canonicalNatLive_of_return
  call_of_canonicalNatLive canonicalNatLive_observe_none naturalRep_of_specValueRel)
open FirTalos.ResidentArrayReads (HeaderAt headerAt LiveHeader wp_field wp_unless wp_when)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)
open FirTalos.Concrete.ResidentNat (retypeRawObjectResultProgram)
open Wasm (Store)
open FirTalos.Resident.Reuse (AtFrontier FreeLists bumped)
open private extractAliasFunction from Fir.Wasm.Emit.ResidentString

private theorem bigNatExtName_add :
    ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add := by
  have h0 := congrArg (fun a : Array Name => a[4]?) numericExternalNames_eq
  have h1 : ResidentNumeric.externalName `Nat.add = `fir_ext_Nat_add := by
    simpa [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
      ResidentNumeric.additionalExternalDeclarations] using h0
  have hStr : (`Nat.add : Name).toString.replace "." "_" = "Nat_add" := by
    unfold ResidentNumeric.externalName at h1
    have hEq : "fir_ext_" ++ (`Nat.add : Name).toString.replace "." "_" = "fir_ext_Nat_add" := by
      have := congrArg (fun n => match n with | .str _ s => s | _ => "") h1
      simpa [Name.mkSimple, toString] using this
    have hL := congrArg String.toList hEq
    simp only [String.toList_append] at hL
    have hDrop := congrArg (List.drop 8) hL
    have hTail : ((`Nat.add : Name).toString.replace "." "_").toList = "Nat_add".toList := by
      simpa using hDrop
    exact String.toList_inj.mp hTail
  unfold ResidentBigNumeric.externalName
  rw [hStr]; rfl

private theorem bigNatExtName_sub :
    ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub := by
  have h0 := congrArg (fun a : Array Name => a[6]?) numericExternalNames_eq
  have h1 : ResidentNumeric.externalName `Nat.sub = `fir_ext_Nat_sub := by
    simpa [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
      ResidentNumeric.additionalExternalDeclarations] using h0
  have hStr : (`Nat.sub : Name).toString.replace "." "_" = "Nat_sub" := by
    unfold ResidentNumeric.externalName at h1
    have hEq : "fir_ext_" ++ (`Nat.sub : Name).toString.replace "." "_" = "fir_ext_Nat_sub" := by
      have := congrArg (fun n => match n with | .str _ s => s | _ => "") h1
      simpa [Name.mkSimple, toString] using this
    have hL := congrArg String.toList hEq
    simp only [String.toList_append] at hL
    have hDrop := congrArg (List.drop 8) hL
    have hTail : ((`Nat.sub : Name).toString.replace "." "_").toList = "Nat_sub".toList := by
      simpa using hDrop
    exact String.toList_inj.mp hTail
  unfold ResidentBigNumeric.externalName
  rw [hStr]; rfl

private theorem tw_mono {host : Type} {env : Wasm.HostEnv host} {m : Wasm.Module}
    {id : Nat} {st : Wasm.Store host} {vs : List Wasm.Value}
    {P Q : Wasm.Store host → List Wasm.Value → Prop}
    (h : Wasm.TerminatesWith env m id st vs P)
    (hImp : ∀ st' out, P st' out → Q st' out) :
    Wasm.TerminatesWith env m id st vs Q := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st', hRun, hP⟩ := hN fuel hle
  exact ⟨out, st', hRun, hImp st' out hP⟩

private theorem utf8ByteSize_eq_toList_length (s : String) :
    s.toByteArray.data.toList.length = s.utf8ByteSize := by
  rw [Array.length_toList]
  exact String.size_toByteArray

private theorem nat_lt_u32_of_div_u32_zero {p : Nat} (hLt64 : p < 2 ^ 64)
    (hHighZ : UInt32.ofNat (p / UInt32.size) = 0) : p < UInt32.size := by
  have hU32 : UInt32.size = 4294967296 := rfl
  have hDivLt : p / UInt32.size < UInt32.size := by rw [hU32]; omega
  have h1 := congrArg UInt32.toNat hHighZ
  rw [UInt32.toNat_ofNat_of_lt' hDivLt] at h1
  change p / UInt32.size = 0 at h1
  rw [hU32] at h1 ⊢; omega

/-! ### Arbitrary-precision `Nat` position validation & decoding (`loadPositionParts`) -/

private theorem naturalLimbs_nonempty (n : Nat) : naturalLimbs n ≠ [] := by
  unfold naturalLimbs
  split <;> simp

private theorem naturalLimbs_length_eq_one_of_lt {n : Nat} (h : n < UInt64.size) :
    (naturalLimbs n).length = 1 := by
  rw [naturalLimbs]; simp [h]

private theorem naturalLimbs_length_ge_two_of_ge {n : Nat} (h : UInt64.size ≤ n) :
    2 ≤ (naturalLimbs n).length := by
  rw [naturalLimbs]
  have hNot : ¬ (n < UInt64.size) := by omega
  simp only [hNot, ↓reduceDIte, List.length_cons]
  have hNe := naturalLimbs_nonempty (n / UInt64.size)
  cases hL : naturalLimbs (n / UInt64.size) with
  | nil => exact absurd hL hNe
  | cons _ _ => simp

/-- Bridge any canonical `NaturalRep t w p` with `p < 2^64` directly to `Nat64At mem w p`. -/
theorem nat64At_of_naturalRep {t : MemoryState} {mem : Wasm.Mem} {w : Word32} {p : Nat}
    (hMem : ResidentMemoryRel t mem) (hRep : NaturalRep t w p) (hLt64 : p < 2 ^ 64) :
    Nat64At mem w p := by
  cases hRep with
  | immediate hFits hW => exact hW ▸ nat64At_of_immediate mem hFits
  | heap hdr hAdm =>
    have hU32 : UInt32.size = 2 ^ 32 := rfl
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    have hLimbsEq : naturalLimbs p = [UInt64.ofNat p] := by
      rw [naturalLimbs]
      exact dite_eq_left (by rw [hU64]; exact hLt64)
    have hLen1 : (naturalLimbs p).length = 1 := by rw [hLimbsEq]; rfl
    have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead
    have hAlign8 : w.value % 8 = 0 := by
      have hHeapW := hFacts.1
      unfold Word32.classify at hHeapW
      split at hHeapW
      · cases hHeapW
      · split at hHeapW
        · cases hHeapW
        · split at hHeapW
          · next h => exact h
          · cases hHeapW
    have hEven : w.value % 2 = 0 := by omega
    have hWToNat : (UInt32.ofNat w.value).toNat = w.value :=
      UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)
    have hAllocEq : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) := by
      apply UInt32.toNat_inj.mp
      rw [hAdm.allocationBytes, hLen1, Nat.mul_one]
      rfl
    have hAux1Eq : hdr.aux1 = 1 := by
      apply UInt32.toNat_inj.mp
      rw [hAdm.limbCount, hLen1]; rfl
    have hEndInMem : w.value + headerBytes + naturalLimbBytes ≤ t.memory.size := by
      have hExt := hFacts.2.2.2.2.2
      have hA := hAdm.allocationBytes
      rw [hLen1, Nat.mul_one] at hA
      omega
    have hLiveHdr : LiveHeader (UInt32.ofNat w.value) hdr := {
      base := by rw [hWToNat]; exact hAdm.addressBase
      aligned := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and, hWToNat]
        change w.value &&& 7 = 0
        have : w.value &&& 7 = w.value % 8 := by
          simpa using Nat.and_two_pow_sub_one_eq_mod w.value 3
        rw [this, hAlign8]
      live := hFacts.2.2.1
      count := by
        have hOwn := hAdm.ownership
        cases hPers : hdr.persistent with
        | true => simp [hPers] at hOwn ⊢; exact hOwn
        | false => simp [hPers] at hOwn ⊢; exact hOwn }
    have hLimbRd := hAdm.limbAt 0 (UInt64.ofNat p) (by rw [hLimbsEq]; rfl)
    rw [Nat.mul_zero, Nat.add_zero] at hLimbRd
    have hInLo : (w.value + headerBytes) + 3 < t.memory.size := by
      have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega
    have hInHi : (w.value + headerBytes + 4) + 3 < t.memory.size := by
      have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega
    set lo := mem.read32 (UInt32.ofNat (w.value + headerBytes))
    set hi := mem.read32 (UInt32.ofNat (w.value + headerBytes + 4))
    have hRd64' : t.memory.readUInt64 (w.value + headerBytes) =
        .ok (lo.toUInt64 + hi.toUInt64 * 4294967296) := by
      unfold LinearMemory.readUInt64
      rw [hMem.readUInt32_eq_read32 hInLo, hMem.readUInt32_eq_read32 hInHi]
      simp only [Bind.bind, Except.bind, pure, Except.pure]; rfl
    have hU64Eq : lo.toUInt64 + hi.toUInt64 * 4294967296 = UInt64.ofNat p :=
      Except.ok.inj (hRd64'.symm.trans hLimbRd)
    have hLoLt : lo.toNat < UInt32.size := UInt32.toNat_lt lo
    have hHiLt : hi.toNat < UInt32.size := UInt32.toNat_lt hi
    have hVSum : lo.toNat + UInt32.size * hi.toNat = p := by
      have hToNat := congrArg UInt64.toNat hU64Eq
      rw [UInt64.toNat_ofNat_of_lt' (by rw [hU64]; exact hLt64)] at hToNat
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.reduceToNat] at hToNat
      have hPow : (2 : Nat) ^ 32 = 4294967296 := rfl
      have hP64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
      rw [hU32] at hLoLt hHiLt ⊢
      omega
    have hLoEq : lo.toNat = p % UInt32.size := by
      rw [← hVSum, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLoLt]
    have hHiEq : hi.toNat = p / UInt32.size := by
      rw [← hVSum, Nat.mul_comm, Nat.add_mul_div_right _ _ (by rw [hU32]; decide),
        Nat.div_eq_of_lt hLoLt, Nat.zero_add]
    have hAddrLo : UInt32.ofNat w.value + UInt32.ofNat headerBytes = UInt32.ofNat (w.value + headerBytes) := by
      rw [← UInt32.ofNat_add]
    have hAddrHi : UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4) =
        UInt32.ofNat (w.value + headerBytes + 4) := by
      rw [← UInt32.ofNat_add, Nat.add_assoc]
    refine Or.inr ⟨hAdm.heapBacked, hLt64, hEven, hdr,
      headerAt hMem hAdm.rawHeader (by have hB : headerBytes = 32 := rfl; have hNL : naturalLimbBytes = 8 := rfl; omega),
      hLiveHdr, hAdm.headerKind, hAllocEq, hAdm.marker, hAux1Eq, hAdm.reserved3, ?_, ?_, ?_⟩
    · rw [hWToNat, ← hMem.size_eq]; exact hEndInMem
    · rw [hAddrLo]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (Nat.mod_lt _ (by rw [hU32]; decide))]
      exact hLoEq
    · rw [hAddrHi]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_ofNat_of_lt' (by rw [hU32] at *; omega)]
      exact hHiEq

/-- Bundle of the 5 `ResidentBigNumeric` helpers + 2 `ResidentNumeric` 64-bit limb extractors
needed to validate and decode any canonical arbitrary-precision `Nat` position (`NaturalRep`)
via `ResidentString.validateBigNatural` and `ResidentString.loadPositionParts`. -/
structure BigPosCallees (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  bigValCommonIdx : Nat
  bigValNatIdx : Nat
  bigCountIdx : Nat
  bigLowIdx : Nat
  bigHighIdx : Nat
  numLowIdx : Nat
  numHighIdx : Nat
  bigValCommonActual : Fir.Wasm.Function
  bigValNatActual : Fir.Wasm.Function
  bigLowActual : Fir.Wasm.Function
  bigHighActual : Fir.Wasm.Function
  bigValCommonFn : Wasm.Function
  bigValNatFn : Wasm.Function
  bigCountFn : Wasm.Function
  bigLowFn : Wasm.Function
  bigHighFn : Wasm.Function
  numLowFn : Wasm.Function
  numHighFn : Wasm.Function
  bigValCommonCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some bigValCommonIdx
  bigValNatCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some bigValNatIdx
  bigCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some bigCountIdx
  bigLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some bigLowIdx
  bigHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some bigHighIdx
  numLowCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalLowName) = some numLowIdx
  numHighCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalHighName) = some numHighIdx
  bigValCommonSame : FirTalos.Binary.HelperStays.Same ResidentBigNumeric.validateCommonFunction bigValCommonActual
  bigValNatSame : FirTalos.Binary.HelperStays.Same ResidentBigNumeric.validateNaturalFunction bigValNatActual
  bigLowSame : FirTalos.Binary.HelperStays.Same ResidentBigNumeric.naturalLowFunction bigLowActual
  bigHighSame : FirTalos.Binary.HelperStays.Same ResidentBigNumeric.naturalHighFunction bigHighActual
  bigValCommonAdapt : FirTalos.function sm bigValCommonActual = .ok bigValCommonFn
  bigValNatAdapt : FirTalos.function sm bigValNatActual = .ok bigValNatFn
  bigCountAdapt : FirTalos.function sm ResidentBigNumeric.naturalCountFunction = .ok bigCountFn
  bigLowAdapt : FirTalos.function sm bigLowActual = .ok bigLowFn
  bigHighAdapt : FirTalos.function sm bigHighActual = .ok bigHighFn
  numLowAdapt : FirTalos.function sm ResidentNumeric.naturalLowFunction = .ok numLowFn
  numHighAdapt : FirTalos.function sm ResidentNumeric.naturalHighFunction = .ok numHighFn
  bigValCommonAt : n.funcs[bigValCommonIdx]? = some bigValCommonFn
  bigValNatAt : n.funcs[bigValNatIdx]? = some bigValNatFn
  bigCountAt : n.funcs[bigCountIdx]? = some bigCountFn
  bigLowAt : n.funcs[bigLowIdx]? = some bigLowFn
  bigHighAt : n.funcs[bigHighIdx]? = some bigHighFn
  numLowAt : n.funcs[numLowIdx]? = some numLowFn
  numHighAt : n.funcs[numHighIdx]? = some numHighFn

theorem BigPosCallees.validateNatural {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (pos : BigPosCallees sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {w : Word32} {p : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t b.mem) (hRep : NaturalRep t w p) :
    Wasm.TerminatesWith {} n pos.bigValNatIdx b
      ([.i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values => final = b ∧ values = tail) :=
  FirTalos.Binary.LinkerNatArith.terminatesWith_validateNatural_of_same
    pos.bigValNatSame pos.bigValNatAdapt
    pos.bigValCommonCall pos.bigLowCall pos.bigHighCall
    (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigValNatAt)
    pos.bigValCommonSame pos.bigValCommonAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigValCommonAt)
    pos.bigLowSame pos.bigLowAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigLowAt)
    pos.bigHighSame pos.bigHighAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigHighAt)
    hMem hRep

theorem BigPosCallees.naturalCount {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (pos : BigPosCallees sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {w : Word32} {p : Nat} {tail : List Wasm.Value}
    (hMem : ResidentMemoryRel t b.mem) (hRep : NaturalRep t w p) :
    Wasm.TerminatesWith {} n pos.bigCountIdx b
      ([.i32 (UInt32.ofNat w.value)] ++ tail)
      (fun final values =>
        final = b ∧ values = .i32 (UInt32.ofNat (naturalLimbs p).length) :: tail) := by
  cases hRep with
  | immediate hFits hW =>
    have hLen : (naturalLimbs p).length = 1 := by
      rw [FirTalos.Binary.LinkerNatArith.NaturalRep.immediate_naturalLimbs hFits]; rfl
    rw [hLen]
    exact FirTalos.Concrete.ResidentBigNumeric.terminatesWith_naturalCountImmediate_of_adapted
      pos.bigCountAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigCountAt)
      (FirTalos.Binary.LinkerNatArith.NaturalRep.immediate_lowBit hFits hW)
  | heap hdr hAdm =>
    have hAux1 : hdr.aux1 = UInt32.ofNat (naturalLimbs p).length := by
      apply UInt32.toNat_inj.mp
      rw [hAdm.limbCount]
      have hLt : (naturalLimbs p).length < UInt32.size := by
        rw [← hAdm.limbCount]; exact hdr.aux1.toNat_lt
      exact (UInt32.toNat_ofNat_of_lt' hLt).symm
    rw [← hAux1]
    exact FirTalos.Concrete.ResidentBigNumeric.terminatesWith_naturalCount_of_liveHeader
      pos.bigCountAdapt (by rw [hClosed]; rfl) (by rw [hClosed]; simpa using pos.bigCountAt)
      hMem hAdm.headerRead

/-- Lowered Wasm instruction sequence for `ResidentString.loadPositionParts`. -/
def loadPositionPartsProg (bigCountIdx numLowIdx numHighIdx posIdx lowIdx highIdx : Nat) :
    Wasm.Program := [
  .const 1,
  .localGet posIdx,
  .call bigCountIdx,
  .ltU,
  .iff 0 0
    [.const 0, .localSet lowIdx, .const 1, .localSet highIdx]
    [.localGet posIdx, .call numLowIdx, .localSet lowIdx,
     .localGet posIdx, .call numHighIdx, .localSet highIdx]]

/-- Shared `wp` rule for `ResidentString.loadPositionParts`: handles ANY canonical `Nat`
position `NaturalRep t wp p` (immediate, 1-limb, or arbitrary multi-limb `p ≥ 2^64`) without
modifying the store, producing `(lowV, highV)` with `highV = 0 → p < 2^32 ∧ lowV = UInt32.ofNat p ∧ Nat64At b.mem wp p`
and `highV ≠ 0 → 2^32 ≤ p`. -/
private theorem wp_loadPositionParts {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (pos : BigPosCallees sm n) (hClosed : n.imports = [])
    {t : MemoryState} {b : Wasm.Store Unit} {wp : Word32} {p : Nat}
    {ps ls : List Wasm.Value} {posIdx lowIdx highIdx : Nat}
    {rest : Wasm.Program} {Q : Wasm.Assertion Unit}
    (hMem : ResidentMemoryRel t b.mem) (hRep : NaturalRep t wp p)
    (hPosLt : posIdx < ps.length)
    (hPosAt : ps[posIdx]? = some (.i32 (UInt32.ofNat wp.value)))
    (hLowGe : ¬ (lowIdx < ps.length)) (hLowLt : lowIdx < ps.length + ls.length)
    (hHighGe : ¬ (highIdx < ps.length)) (hHighLt : highIdx < ps.length + ls.length)
    (hCont : ∀ lowV highV : UInt32,
      (highV = 0 → p < UInt32.size ∧ lowV = UInt32.ofNat p ∧ Nat64At b.mem wp p) →
      (highV ≠ 0 → UInt32.size ≤ p) →
      Wasm.wp n rest Q b
        { params := ps,
          locals := (ls.set (lowIdx - ps.length) (.i32 lowV)).set (highIdx - ps.length) (.i32 highV),
          values := [] } {}) :
    Wasm.wp n (loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx posIdx lowIdx highIdx ++ rest)
      Q b { params := ps, locals := ls, values := [] } {} := by
  simp only [loadPositionPartsProg, List.cons_append, List.nil_append,
    Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, hPosLt, ↓reduceIte, hPosAt]
  refine Wasm.wp_call_tw (pos.naturalCount hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_ltU_cons]
  have hU32 : UInt32.size = 2 ^ 32 := rfl
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  by_cases hLt64 : p < 2 ^ 64
  · have hLen1 : (naturalLimbs p).length = 1 :=
      naturalLimbs_length_eq_one_of_lt (by rw [hU64]; exact hLt64)
    have hNotLt : ¬ ((1 : UInt32) < UInt32.ofNat (naturalLimbs p).length) := by
      rw [hLen1]; decide
    simp only [hNotLt, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    have hNat64 : Nat64At b.mem wp p := nat64At_of_naturalRep hMem hRep hLt64
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, hPosLt, ↓reduceIte, hPosAt]
    refine Wasm.wp_call_tw (naturalLow_runs hClosed pos.numLowAdapt pos.numLowAt hNat64) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    have hLowSetLen : (ls.set (lowIdx - ps.length) (.i32 (UInt32.ofNat (p % UInt32.size)))).length = ls.length :=
      List.length_set
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, hLowGe, hLowLt, ↓reduceIte,
      Wasm.wp_localGet_cons, Wasm.Locals.get, hPosLt, hPosAt]
    refine Wasm.wp_call_tw (naturalHigh_runs hClosed pos.numHighAdapt pos.numHighAt hNat64) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, hHighGe, hLowSetLen, hHighLt, ↓reduceIte]
    simp only [Wasm.wp_nil]
    refine hCont (UInt32.ofNat (p % UInt32.size)) (UInt32.ofNat (p / UInt32.size)) ?_ ?_
    · intro hZ
      have hLt32 := nat_lt_u32_of_div_u32_zero hLt64 hZ
      exact ⟨hLt32, by rw [Nat.mod_eq_of_lt hLt32], hNat64⟩
    · intro hNz
      by_contra hLt32; push Not at hLt32
      apply hNz; rw [Nat.div_eq_of_lt hLt32]; rfl
  · have hGe64 : 2 ^ 64 ≤ p := by omega
    have hLenGe2 : 2 ≤ (naturalLimbs p).length :=
      naturalLimbs_length_ge_two_of_ge (by rw [hU64]; exact hGe64)
    have hLenLtU32 : (naturalLimbs p).length < UInt32.size := by
      cases hRep with
      | immediate hFits _ =>
        unfold maxImmediatePayload at hFits; omega
      | heap hdr hAdm =>
        rw [← hAdm.limbCount]; exact hdr.aux1.toNat_lt
    have hLt1 : (1 : UInt32) < UInt32.ofNat (naturalLimbs p).length := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLtU32]
      change 1 < (naturalLimbs p).length; omega
    simp only [hLt1, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    have hLowSetLen : (ls.set (lowIdx - ps.length) (.i32 0)).length = ls.length := List.length_set
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, hLowGe, hLowLt, hHighGe, hLowSetLen, hHighLt, ↓reduceIte]
    simp only [Wasm.wp_nil]
    exact hCont 0 1 (fun h => absurd h (by decide)) (fun _ => by rw [hU32]; omega)

/-! ## Section 1: All-`Nat` Wasm execution proofs for the 4 `String.Pos.Raw` read/step helpers -/

section RawReadAndStep

/-- `ResidentString.rawGetFunction` executes on any valid `StringAt b.mem ws s` and ANY
canonical `NaturalRep t wp p` (immediate, 1-limb, or arbitrary multi-limb `p ≥ 2^64`),
preserving the store and returning `(String.Pos.Raw.get s ⟨p⟩).val`. -/
theorem rawGet_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx valNatIdx lenIdx bndIdx decIdx : Nat}
    {gf gValStr gValNat gLen gBnd gDec : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hValNatCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.validateNaturalName) = some valNatIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hDecCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.decodeChar)) = some decIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawGetFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hValNatA : FirTalos.function sm ResidentNumeric.validateNaturalFunction = .ok gValNat)
    (hValNatF : n.funcs[valNatIdx]? = some gValNat)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hDecA : FirTalos.function sm ResidentString.decodeCharFunction = .ok gDec)
    (hDecF : n.funcs[decIdx]? = some gDec)
    (hDecExp : ∃ expIdx gExp,
      FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp ∧
      n.funcs[expIdx]? = some gExp)
    (hDecW : ∃ wIdx gW,
      FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some wIdx ∧
      FirTalos.function sm ResidentString.utf8WidthFunction = .ok gW ∧
      n.funcs[wIdx]? = some gW)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (String.Pos.Raw.get s ⟨p⟩).val :: tail) := by
  obtain ⟨expIdx, gExp, hExpCall, hExpA, hExpF⟩ := hDecExp
  obtain ⟨wIdx, gW, hWCall, hWA, hWF⟩ := hDecW
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 3 4 ++
      [.localGet 4, .iff 0 0 [.const 65, .ret] [],
       .localGet 0, .call lenIdx, .localSet 2,
       .localGet 3, .localGet 2, .ltU, .eqz, .iff 0 0 [.const 65, .ret] [],
       .localGet 0, .localGet 2, .localGet 3, .call bndIdx, .eqz, .iff 0 0 [.const 65, .ret] [],
       .localGet 0, .localGet 1, .const 0, .call decIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.rawGetFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx),
      (ResidentString.externalName `String.decodeChar, decIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall, hDecCall])
      (by simp only [ResidentString.rawGetFunction, stringExtName_decodeChar]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawGetFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.rawGetFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.rawGetFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  have hGetEq : (String.Pos.Raw.get s ⟨p⟩).val = wasmRawGet s.toByteArray.data.toList p :=
    (wasmRawGet_eq_get s ⟨p⟩).symm
  have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
  rw [hGetEq]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show ¬ (4 < 2) by decide, show 4 < 2 + 3 by decide, show 4 - 2 = 2 by decide,
    show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hHighNz : highV ≠ 0
  · rw [ite_eq_left hHighNz]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    have hNotLt : ¬ (p < s.toByteArray.data.toList.length) := by omega
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, wasmRawGet, hNotLt]
    exact ⟨trivial, rfl⟩
  · push Not at hHighNz
    rw [ite_eq_right (by simp [hHighNz]), Wasm.wp_nil]; dsimp only
    obtain ⟨hPLtU32, hLowEq, hNat⟩ := hHighZ hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show ¬ (2 < 2) by decide, show 2 < 2 + 3 by decide,
      show 2 - 2 = 0 by decide, show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide,
      show 3 - 2 = 1 by decide, ↓reduceIte, List.set_cons_zero,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hLowEq, Wasm.wp_ltU_cons, Wasm.wp_eqz_cons]
    by_cases hPLtLen : p < s.utf8ByteSize
    · have hU32Lt : UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      simp only [hU32Lt, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (2 < 2) by decide, show 2 < 2 + 3 by decide, show 2 - 2 = 0 by decide,
        show ¬ (3 < 2) by decide, show 3 < 2 + 3 by decide, show 3 - 2 = 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hPLtU32) ?_
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_eqz_cons]
      cases hBnd : wasmIsBoundary s.toByteArray.data.toList p with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append, wasmRawGet, hBnd, Bool.and_false]
        exact ⟨trivial, rfl⟩
      | true =>
        simp only [↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 2 by decide,
          show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (decodeChar_runs hClosed hValStrCall hValNatCall pos.numLowCall pos.numHighCall
          hLenCall hWCall hDecA hDecF
          (fun vs => stringValidate_runs (tail := vs) hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt)
          hValNatA hValNatF pos.numLowAdapt pos.numLowAt pos.numHighAdapt pos.numHighAt
          hLenA hLenF hWA hWF hStrAt hNat hPLtLen hBnd) ?_
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        have hLtList : p < s.toByteArray.data.toList.length := by omega
        simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append, wasmRawGet, hLtList, hBnd]
        exact ⟨trivial, rfl⟩
    · have hNotU32Lt : ¬ (UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      have hNotLtList : ¬ (p < s.toByteArray.data.toList.length) := by omega
      simp only [hNotU32Lt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, wasmRawGet, hNotLtList]
      exact ⟨trivial, rfl⟩

/-- `ResidentString.rawIsValidFunction` executes on any valid `StringAt b.mem ws s` and ANY
canonical `NaturalRep t wp p` (immediate, 1-limb, or arbitrary multi-limb `p ≥ 2^64`) with
`0 < b.mem.pages`, preserving the store bit-for-bit and returning
`if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0`. -/
theorem rawIsValid_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx expIdx : Nat}
    {gf gValStr gLen gBnd gExp : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawIsValidFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hPages : 0 < b.mem.pages)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0) :: tail) := by
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 3 4 ++
      [.const 0, .localSet 5,
       .localGet 4, .eqz, .iff 0 0 [
         .localGet 0, .call lenIdx, .localSet 2,
         .localGet 3, .localGet 2, .eq, .iff 0 0
           [.const 1, .localSet 5]
           [.localGet 3, .localGet 2, .ltU, .iff 0 0
             [.localGet 0, .localGet 2, .localGet 3, .call bndIdx, .localSet 5] []]] [],
       .localGet 5] ++ retypeRawObjectResultProgram 5 6 7 ++
      FirTalos.functionTerminal sm ResidentString.rawIsValidFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawIsValidFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.rawIsValidFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, ResidentString.rawIsValidFunction, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  have hValidEq : String.Pos.Raw.isValid s ⟨p⟩ = wasmIsBoundary s.toByteArray.data.toList p :=
    (wasmIsBoundary_eq_isValid s ⟨p⟩).symm
  rw [hValidEq]
  have hRetype : ∀ (l2 l3 l4 res : UInt32),
      res = (if wasmIsBoundary s.toByteArray.data.toList p then 1 else 0) →
      Wasm.wp n (.localGet 5 :: retypeRawObjectResultProgram 5 6 7 ++
          FirTalos.functionTerminal sm ResidentString.rawIsValidFunction)
        (FunctionBodyPost gf ([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail)
          (fun b' out => b' = b ∧
            out = .i32 (if wasmIsBoundary s.toByteArray.data.toList p then 1 else 0) :: tail))
        b { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
            locals := [.i32 l2, .i32 l3, .i32 l4, .i32 res, .i32 0, .i32 0], values := [] } {} := by
    intro l2 l3 l4 res hRes
    subst hRes
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine wp_retypeRaw_append hPages rfl rfl rfl rfl rfl rfl ?_
    simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 6 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_eqz_cons]
  by_cases hHighNz : highV ≠ 0
  · simp only [hHighNz, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
    have hFalse : wasmIsBoundary s.toByteArray.data.toList p = false := by
      unfold wasmIsBoundary
      rw [hSize, ite_eq_right (by simp; omega), ite_eq_right (by omega)]
    exact hRetype _ _ _ 0 (by simp [hFalse])
  · push Not at hHighNz
    simp only [hHighNz, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
    obtain ⟨hPLtU32, hLowEq, _⟩ := hHighZ hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (2 < 2) by decide, show 2 < 2 + 6 by decide, show 2 - 2 = 0 by decide,
      show ¬ (3 < 2) by decide, show 3 < 2 + 6 by decide, show 3 - 2 = 1 by decide, ↓reduceIte,
      List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, hLowEq, Wasm.wp_eq_cons]
    have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
    by_cases hEqLen : p = s.utf8ByteSize
    · have hU32Eq : UInt32.ofNat p = UInt32.ofNat s.utf8ByteSize := congrArg UInt32.ofNat hEqLen
      simp only [hU32Eq, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero]
      simp only [Wasm.wp_nil]
      have hTrue : wasmIsBoundary s.toByteArray.data.toList p = true := by
        unfold wasmIsBoundary; rw [hSize, ite_eq_left (by simp [hEqLen])]
      simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using
        hRetype _ _ _ 1 (by simp [hTrue])
    · have hU32Ne : UInt32.ofNat p ≠ UInt32.ofNat s.utf8ByteSize := by
        intro hEq; apply hEqLen
        have := congrArg UInt32.toNat hEq
        rwa [UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt] at this
      simp only [hU32Ne, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (2 < 2) by decide, show 2 < 2 + 6 by decide, show 2 - 2 = 0 by decide,
        show ¬ (3 < 2) by decide, show 3 < 2 + 6 by decide, show 3 - 2 = 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_ltU_cons]
      by_cases hPLtLen : p < s.utf8ByteSize
      · have hU32Lt : UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hPLtLen
        simp only [hU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, show 0 < 2 by decide,
          show ¬ (2 < 2) by decide, show 2 < 2 + 6 by decide, show 2 - 2 = 0 by decide,
          show ¬ (3 < 2) by decide, show 3 < 2 + 6 by decide, show 3 - 2 = 1 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hPLtU32) ?_
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero]
        simp only [Wasm.wp_nil]
        simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using
          hRetype _ _ _ _ rfl
      · have hNotU32Lt : ¬ (UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hPLtLen
        simp only [hNotU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        simp only [Wasm.wp_nil]
        have hFalse : wasmIsBoundary s.toByteArray.data.toList p = false := by
          unfold wasmIsBoundary; rw [hSize, ite_eq_right (by simp [hEqLen]), ite_eq_right hPLtLen]
        simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using
          hRetype _ _ _ 0 (by simp [hFalse])

/-- General `ResidentString.nextFunction` execution on any valid `StringAt b.mem ws s` and ANY
canonical `NaturalRep t wp p` (immediate, 1-limb, or arbitrary multi-limb `p ≥ 2^64`),
parametric on the result of `makeNatural32` (in-bounds path) and `Nat.add(wp, 3)` (out-of-bounds path). -/
theorem next_general_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx wIdx mkNatIdx natAddIdx expIdx : Nat}
    {gf gValStr gLen gW gExp : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hWCall : FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some wIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hAddCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some natAddIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.nextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hWA : FirTalos.function sm ResidentString.utf8WidthFunction = .ok gW)
    (hWF : n.funcs[wIdx]? = some gW)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p)
    (hInBounds : p < s.utf8ByteSize →
      Wasm.TerminatesWith {} n mkNatIdx b
        [.i32 (UInt32.ofNat (String.Pos.Raw.next s ⟨p⟩).byteIdx)]
        (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail)))
    (hOutBounds : s.utf8ByteSize ≤ p →
      Wasm.TerminatesWith {} n natAddIdx b
        [.i32 3, .i32 (UInt32.ofNat wp.value)]
        (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) Post := by
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 6 7 ++
      [.localGet 0, .call lenIdx, .localSet 5,
       .localGet 7, .iff 0 0
         [.localGet 1, .const 3, .call natAddIdx, .ret]
         [.localGet 6, .localGet 5, .ltU, .iff 0 0
           [.localGet 0, .localGet 6, .add, .load8U (UInt32.ofNat headerBytes),
             .call wIdx, .localSet 8,
             .localGet 6, .localGet 8, .add, .call mkNatIdx, .ret]
           [.localGet 1, .const 3, .call natAddIdx, .ret]]] ++
      FirTalos.functionTerminal sm ResidentString.nextFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.utf8WidthName, wIdx),
      (ResidentString.makeNatural32Name, mkNatIdx),
      (ResidentBigNumeric.externalName `Nat.add, natAddIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hWCall, hMkNatCall, hAddCall])
      (by simp only [ResidentString.nextFunction, bigNatExtName_add]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.nextFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.nextFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 6 - 2 = 4 by decide, show 7 - 2 = 5 by decide,
    show 0 < 2 by decide, ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
    List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil,
    show ¬ (5 < 2) by decide, show 5 < 2 + 7 by decide, show 5 - 2 = 3 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 7 by decide, show 7 - 2 = 5 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hHighNz : highV ≠ 0
  · rw [ite_eq_left hHighNz]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (hOutBounds (by omega)) ?_
    rintro b' _ ⟨res, rfl, hPost⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact hPost
  · push Not at hHighNz
    rw [ite_eq_right (by simp [hHighNz])]
    obtain ⟨hPLtU32, hLowEq, _⟩ := hHighZ hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (5 < 2) by decide, show 5 < 2 + 7 by decide, show 5 - 2 = 3 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hLowEq, Wasm.wp_ltU_cons]
    by_cases hPLtLen : p < s.utf8ByteSize
    · have hU32Lt : UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      simp only [hU32Lt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      have hWToNat : (UInt32.ofNat ws.value).toNat = ws.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws.isLt)
      have hBaseAddNat : (UInt32.ofNat p + UInt32.ofNat ws.value).toNat = ws.value + p := by
        have hAllocGe := hSH.allocGe
        have hInAddr := hSH.inAddrSpace
        have hAlignGe : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
          unfold align8; omega
        rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' (by rw [hWToNat] at hInAddr; omega)]
        omega
      have hOffNat : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
      have hByteInPages : ¬ ((UInt32.ofNat p + UInt32.ofNat ws.value).toNat +
          (UInt32.ofNat headerBytes).toNat + 1 > b.mem.pages * 65536) := by
        have hAllocGe := hSH.allocGe
        have hInPages := hSH.inPages
        have hAlignGe : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
          unfold align8; omega
        rw [hBaseAddNat, hOffNat]
        unfold wasmPageBytes at hInPages; rw [hWToNat] at hInPages; omega
      have hAddrNat : (UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes).toNat =
          ws.value + headerBytes + p := by
        have hAllocGe := hSH.allocGe
        have hInAddr := hSH.inAddrSpace
        have hAlignGe : headerBytes + s.utf8ByteSize ≤ align8 (headerBytes + s.utf8ByteSize) := by
          unfold align8; omega
        rw [← UInt32.ofNat_add, ← UInt32.ofNat_add,
          UInt32.toNat_ofNat_of_lt' (by rw [hWToNat] at hInAddr; omega)]
        omega
      have hReadByte : b.mem.read8 (UInt32.ofNat p + UInt32.ofNat ws.value + UInt32.ofNat headerBytes) =
          s.toByteArray.data[p] := by
        unfold Wasm.Mem.read8; rw [hAddrNat, ← hWToNat]; exact hSH.byteAt p hPLtLen
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, Wasm.wp_load8U_cons,
        List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hByteInPages, hReadByte]
      refine Wasm.wp_call_tw (utf8Width_runs hClosed hWA hWF (byte := s.toByteArray.data[p])) ?_
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_add_cons, List.length_cons, List.length_nil,
        show ¬ (6 < 2) by decide, show 6 < 2 + 7 by decide, show 6 - 2 = 4 by decide,
        show ¬ (8 < 2) by decide, show 8 < 2 + 7 by decide, show 8 - 2 = 6 by decide, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hSumEq : UInt32.ofNat (wasmUtf8Width s.toByteArray.data[p]) + UInt32.ofNat p =
          UInt32.ofNat (String.Pos.Raw.next s ⟨p⟩).byteIdx := by
        rw [← UInt32.ofNat_add, Nat.add_comm, ← wasmRawNext_eq_next s ⟨p⟩]
        unfold wasmRawNext; dsimp only
        have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
        rw [stringUtf8Bytes_eq_toByteArray, ite_eq_left (by omega)]
        have hGetD : s.toByteArray.data.toList.getD p 0 = s.toByteArray.data[p] := by
          simp [List.getD, List.getElem?_eq_getElem (by omega : p < s.toByteArray.data.toList.length)]
        rw [hGetD]
      rw [hSumEq]
      refine Wasm.wp_call_tw (hInBounds hPLtLen) ?_
      rintro b' _ ⟨res, rfl, hPost⟩
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact hPost
    · have hNotU32Lt : ¬ (UInt32.ofNat p < UInt32.ofNat s.utf8ByteSize) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hPLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
        exact hPLtLen
      simp only [hNotU32Lt, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw (hOutBounds (by omega)) ?_
      rintro b' _ ⟨res, rfl, hPost⟩
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact hPost

/-- Non-allocating immediate path of `ResidentString.nextFunction`: when
`(String.Pos.Raw.next s ⟨p⟩).byteIdx ≤ maxImmediatePayload` (with `0 < b.mem.pages`),
returns the exact immediate tagged word `Word32.encodeImmediate (String.Pos.Raw.next s ⟨p⟩).byteIdx`
with unchanged store! -/
theorem next_immediate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx wIdx mkNatIdx natAddIdx expIdx makeNatIdx natSumIdx : Nat}
    {gf gValStr gLen gW gExp gMkNat gMakeNat gNatAdd gNatSum : Wasm.Function}
    {sourceFallback : List Fir.Wasm.Instruction} {targetFallback : Wasm.Program}
    {t : MemoryState} {b : Wasm.Store Unit} {ws : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hWCall : FirTalos.callIndex? sm (.declaration ResidentString.utf8WidthName) = some wIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hAddCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.add)) = some natAddIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hMakeNatCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx)
    (hNatSumCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalSumName) = some natSumIdx)
    (hAdapt : FirTalos.function sm ResidentString.nextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hWA : FirTalos.function sm ResidentString.utf8WidthFunction = .ok gW)
    (hWF : n.funcs[wIdx]? = some gW)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMkNatA : FirTalos.function sm ResidentString.makeNatural32Function = .ok gMkNat)
    (hMkNatF : n.funcs[mkNatIdx]? = some gMkNat)
    (hMakeNatA : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMakeNat)
    (hMakeNatF : n.funcs[makeNatIdx]? = some gMakeNat)
    (hNatAddA : FirTalos.function sm ResidentBigNumeric.natAddFunction = .ok gNatAdd)
    (hNatAddF : n.funcs[natAddIdx]? = some gNatAdd)
    (hNatSumA : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok gNatSum)
    (hNatSumF : n.funcs[natSumIdx]? = some gNatSum)
    (hAddShape : ResidentBigNumeric.natAddFunction.body =
      ResidentBigNumeric.withImmediateNaturalPair
        ResidentBigNumeric.natAddFunction.params[0]!.1
        ResidentBigNumeric.natAddFunction.params[1]!.1
        (FirTalos.Concrete.ResidentNat.immediateAddSource
          ResidentBigNumeric.natAddFunction.params[0]!.1
          ResidentBigNumeric.natAddFunction.params[1]!.1)
        sourceFallback)
    (hAddFb : FirTalos.instructions sm ResidentBigNumeric.natAddFunction [none] sourceFallback =
      .ok targetFallback)
    (hPages : 0 < b.mem.pages)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hOutLe : (String.Pos.Raw.next s ⟨p⟩).byteIdx ≤ maxImmediatePayload) :
    have hPLe : p ≤ maxImmediatePayload := by
      have hEq := (wasmRawNext_eq_next s ⟨p⟩).symm
      rw [hEq] at hOutLe; unfold wasmRawNext at hOutLe; dsimp only at hOutLe
      split at hOutLe <;> omega
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate p hPLe).value),
        .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat (Word32.encodeImmediate (String.Pos.Raw.next s ⟨p⟩).byteIdx hOutLe).value) :: tail) := by
  have hPLe : p ≤ maxImmediatePayload := by
    have hEq := (wasmRawNext_eq_next s ⟨p⟩).symm
    rw [hEq] at hOutLe; unfold wasmRawNext at hOutLe; dsimp only at hOutLe
    split at hOutLe <;> omega
  refine next_general_runs pos hClosed hValStrCall hLenCall hWCall
    hMkNatCall hAddCall hExpCall hAdapt hFound hValStrA hValStrF
    hLenA hLenF hWA hWF hExpA hExpF hMem hStr
    (NaturalRep.immediate hPLe rfl) ?_ ?_
  · intro _
    have hMk := makeNatural32_immediate_runs (tail := []) hClosed hMakeNatCall hMkNatA hMkNatF
      hMakeNatA hMakeNatF hOutLe hPages
    exact tw_mono hMk (by
      rintro b' vs ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, rfl⟩)
  · intro hGe
    have hNextEq : (String.Pos.Raw.next s ⟨p⟩).byteIdx = p + 1 := by
      rw [← wasmRawNext_eq_next s ⟨p⟩]; unfold wasmRawNext; dsimp only
      have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
      rw [stringUtf8Bytes_eq_toByteArray, ite_eq_right (by omega)]
    have h1Le : (1 : Nat) ≤ maxImmediatePayload := by decide
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    have hP64 : (UInt64.ofNat p).toNat = p :=
      UInt64.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hPLe; rw [hU64]; omega)
    have hPair : Fir.Wasm.Concrete.ImmediateNaturalPairRel
        (Word32.encodeImmediate p hPLe) (Word32.encodeImmediate 1 h1Le)
        (.tagged (UInt64.ofNat p)) (.tagged (UInt64.ofNat 1)) (UInt64.ofNat p) (UInt64.ofNat 1) := by
      refine ⟨rfl, rfl, by rw [hP64]; exact hPLe, by decide, ?_, ?_⟩
      · unfold Word32.encodeImmediate; congr 1; simp [hP64]
      · rfl
    have hSumFits : (UInt64.ofNat p).toNat + (UInt64.ofNat 1).toNat ≤ maxImmediatePayload := by
      rw [hP64]; change p + 1 ≤ maxImmediatePayload; omega
    have hAdd := FirTalos.Concrete.ResidentNat.terminatesWith_natAddFunctionImmediate_of_adapted
      (host := Unit) (env := {}) (store := b) (tail := []) hNatAddA (by rw [hClosed]; simp) (by rw [hClosed]; simpa using hNatAddF)
      hAddShape hNatSumCall hAddFb hNatSumA hMakeNatCall hMakeNatA
      (by rw [hClosed]; simp) (by rw [hClosed]; simpa using hNatSumF)
      (by rw [hClosed]; simp) (by rw [hClosed]; simpa using hMakeNatF) hPair hSumFits
    have hW1 : UInt32.ofNat (Word32.encodeImmediate 1 h1Le).value = 3 := rfl
    rw [hW1] at hAdd
    have hResEq : FirTalos.Concrete.ResidentNat.immediateSumWord hPair hSumFits =
        UInt32.ofNat (Word32.encodeImmediate (String.Pos.Raw.next s ⟨p⟩).byteIdx hOutLe).value := by
      unfold FirTalos.Concrete.ResidentNat.immediateSumWord
      have h164 : (UInt64.ofNat 1).toNat = 1 := rfl
      simp only [hP64, h164, hNextEq, Word32.encodeImmediate]
    rw [hResEq] at hAdd
    exact tw_mono hAdd (by
      rintro b' vs ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, rfl⟩)

/-- `ResidentString.rawNextFunction` delegates directly to `ResidentString.nextFunction`. -/
theorem rawNext_of_next {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx nextIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {ws wp : Word32} {tail : List Wasm.Value}
    {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    (hClosed : n.imports = [])
    (hNextCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.next)) = some nextIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawNextFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hNextRun : Wasm.TerminatesWith {} n nextIdx b
      [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)]
      (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) Post := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .call nextIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.rawNextFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.next, nextIdx)] hAdapt
      (by simp [hNextCall])
      (by simp only [ResidentString.rawNextFunction, stringExtName_internalNext]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawNextFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.rawNextFunction]
  have hLoc : gf.locals = [] := by simp [hSig.2.1, ResidentString.rawNextFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hNextRun ?_
  rintro b' _ ⟨res, rfl, hPost⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact hPost

/-- General `ResidentString.rawPrevFunction` execution on any valid `StringAt b.mem ws s` and ANY
canonical `NaturalRep t wp p` (immediate, 1-limb, or arbitrary multi-limb `p ≥ 2^64`), proving
termination of `stringPrevLoop` via `Wasm.wp_loop_cons` and exact equality with
`(String.Pos.Raw.prev s ⟨p⟩).byteIdx`! -/
theorem rawPrev_general_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx mkNatIdx natSubIdx expIdx : Nat}
    {gf gValStr gLen gBnd gExp : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws wp : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hSubCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some natSubIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawPrevFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hRep : NaturalRep t wp p)
    (hZero : p = 0 → Post b (.i32 1 :: tail))
    (hU32Pos : 0 < p → p < UInt32.size →
      Wasm.TerminatesWith {} n mkNatIdx b
        [.i32 (UInt32.ofNat (String.Pos.Raw.prev s ⟨p⟩).byteIdx)]
        (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail)))
    (hHighPos : UInt32.size ≤ p →
      Wasm.TerminatesWith {} n natSubIdx b
        [.i32 3, .i32 (UInt32.ofNat wp.value)]
        (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail) Post := by
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 6 7 ++
      [.localGet 7, .iff 0 0 [.localGet 1, .const 3, .call natSubIdx, .ret] [],
       .localGet 6, .eqz, .iff 0 0 [.const 1, .ret] [],
       .localGet 0, .call lenIdx, .localSet 5,
       .localGet 6, .localGet 5, .gtU, .iff 0 0
         [.localGet 6, .const 1, .sub, .call mkNatIdx, .ret] [],
       .localGet 6, .const 1, .sub, .localSet 6,
       .loop 0 0 [
         .localGet 0, .localGet 5, .localGet 6, .call bndIdx, .iff 0 0
           [.localGet 6, .call mkNatIdx, .ret]
           [.localGet 6, .const 1, .sub, .localSet 6, .br 1]]] ++
      FirTalos.functionTerminal sm ResidentString.rawPrevFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx),
      (ResidentString.makeNatural32Name, mkNatIdx),
      (ResidentBigNumeric.externalName `Nat.sub, natSubIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall, hMkNatCall, hSubCall])
      (by simp only [ResidentString.rawPrevFunction, bigNatExtName_sub]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawPrevFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.rawPrevFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hRep) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  refine wp_loadPositionParts pos hClosed hMem hRep (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro lowV highV hHighZ hHighNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 6 - 2 = 4 by decide, show 7 - 2 = 5 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 6 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hHighNz : highV ≠ 0
  · rw [ite_eq_left hHighNz]
    have hGeU32 : UInt32.size ≤ p := hHighNzImp hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (hHighPos hGeU32) ?_
    rintro b' _ ⟨res, rfl, hPost⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact hPost
  · push Not at hHighNz
    rw [ite_eq_right (by simp [hHighNz]), Wasm.wp_nil]; dsimp only
    obtain ⟨hPLtU32, hLowEq, _⟩ := hHighZ hHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
      List.getElem?_cons_succ, List.getElem?_cons_zero, hLowEq, Wasm.wp_eqz_cons]
    by_cases hPZero : p = 0
    · subst hPZero
      simp only [show (UInt32.ofNat 0 : UInt32) = 0 from rfl, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_ret_cons,
        FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact hZero rfl
    · have hPPos : 0 < p := Nat.pos_of_ne_zero hPZero
      have hU32Ne0 : UInt32.ofNat p ≠ 0 := by
        intro hEq; apply hPZero
        have := congrArg UInt32.toNat hEq
        rwa [UInt32.toNat_ofNat_of_lt' hPLtU32] at this
      simp only [hU32Ne0, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
      refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
      rintro st' _ ⟨hSt', rfl⟩; subst st'
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
        List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Wasm.wp_gtU_cons]
      have hSub1 : UInt32.ofNat p - 1 = UInt32.ofNat (p - 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hPLtU32,
          UInt32.toNat_ofNat_of_lt' (by omega : p - 1 < UInt32.size)]
        change (UInt32.size - 1 + p) % UInt32.size = p - 1
        rw [hU32] at hPLtU32 ⊢; omega
      by_cases hGtLen : s.utf8ByteSize < p
      · have hU32Gt : UInt32.ofNat s.utf8ByteSize < UInt32.ofNat p := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hPLtU32]
          exact hGtLen
        simp only [hU32Gt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, List.length_cons, List.length_nil,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.getElem?_cons_succ, List.getElem?_cons_zero, hSub1]
        have hPrevEq : p - 1 = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
          rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
          have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
          rw [stringUtf8Bytes_eq_toByteArray, ite_eq_right (by simp [hPZero]), ite_eq_left (by omega)]
        rw [hPrevEq]
        refine Wasm.wp_call_tw (hU32Pos hPPos hPLtU32) ?_
        rintro b' _ ⟨res, rfl, hPost⟩
        simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact hPost
      · have hPLeLen : p ≤ s.utf8ByteSize := by omega
        have hNotU32Gt : ¬ (UInt32.ofNat s.utf8ByteSize < UInt32.ofNat p) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hPLtU32]
          exact hGtLen
        simp only [hNotU32Gt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]; dsimp only
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          List.length_cons, List.length_nil,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
          hSub1, hHighNz]
        -- Loop invariant: local 6 holds `k < s.utf8ByteSize` with `wasmPrevScan s.toByteArray.data.toList k = (prev s ⟨p⟩).byteIdx`.
        let Inv : Wasm.AssertionF Unit := fun st loc =>
          st = b ∧ ∃ k : Nat, k < s.utf8ByteSize ∧
            wasmPrevScan s.toByteArray.data.toList k = (String.Pos.Raw.prev s ⟨p⟩).byteIdx ∧
            loc = { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)],
                    locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize),
                      .i32 (UInt32.ofNat k), .i32 0], values := [] }
        let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ loc =>
          match loc.get 6 with
          | some (.i32 v) => v.toNat
          | _ => 0
        have hPrevInit : wasmPrevScan s.toByteArray.data.toList (p - 1) = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
          rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
          have hSize : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
          rw [stringUtf8Bytes_eq_toByteArray, ite_eq_right (by simp [hPZero]), ite_eq_right (by omega)]
        refine Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
          ⟨rfl, p - 1, by omega, hPrevInit, rfl⟩ ?_
        rintro st loc ⟨rfl, k, hkLt, hScanEq, rfl⟩
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 2 by decide,
          show ¬ (5 < 2) by decide, show 5 < 2 + 6 by decide, show 5 - 2 = 3 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt (by omega : k < UInt32.size)) ?_
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        cases hBnd : wasmIsBoundary s.toByteArray.data.toList k with
        | true =>
          simp only [↓reduceIte]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          have hKEqPrev : k = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
            rw [← hScanEq]
            cases k with
            | zero => rfl
            | succ k' => unfold wasmPrevScan; rw [ite_eq_left hBnd]
          rw [hKEqPrev]
          refine Wasm.wp_call_tw (hU32Pos hPPos hPLtU32) ?_
          rintro b' _ ⟨res, rfl, hPost⟩
          simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          exact hPost
        | false =>
          have hKPos : 0 < k := by
            by_contra hK0; push Not at hK0
            have hEq0 : k = 0 := by omega
            subst hEq0
            have h0Valid : String.Pos.Raw.isValid s ⟨0⟩ = true :=
              decide_eq_true (String.Pos.Raw.isValid_zero (s := s))
            rw [← wasmIsBoundary_eq_isValid s ⟨0⟩] at h0Valid
            rw [stringUtf8Bytes_eq_toByteArray] at h0Valid
            rw [h0Valid] at hBnd; cases hBnd
          have hKSub1 : UInt32.ofNat k - 1 = UInt32.ofNat (k - 1) := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by omega : k - 1 < UInt32.size)]
            change (UInt32.size - 1 + k) % UInt32.size = k - 1
            rw [hU32] at hLenLt ⊢; omega
          have hScanStep : wasmPrevScan s.toByteArray.data.toList (k - 1) = (String.Pos.Raw.prev s ⟨p⟩).byteIdx := by
            rw [← hScanEq]
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            conv_rhs => unfold wasmPrevScan
            rw [ite_eq_right (by simp [hBnd])]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
            Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
            List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero,
            hKSub1]
          refine ⟨⟨rfl, k - 1, by omega, hScanStep, rfl⟩, ?_⟩
          simp only [μ, Wasm.Locals.get, List.length_cons, List.length_nil,
            show ¬ (6 < 2) by decide, show 6 < 2 + 6 by decide, show 6 - 2 = 4 by decide, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_cons_zero,
            UInt32.toNat_ofNat_of_lt' (by omega : k - 1 < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size)]
          omega

/-- Non-allocating immediate path of `ResidentString.rawPrevFunction`: whenever `p ≤ maxImmediatePayload`
(which automatically guarantees `(String.Pos.Raw.prev s ⟨p⟩).byteIdx ≤ maxImmediatePayload`),
returns the exact immediate tagged word with unchanged store! -/
theorem rawPrev_immediate_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx mkNatIdx natSubIdx expIdx makeNatIdx : Nat}
    {gf gValStr gLen gBnd gExp gMkNat gMakeNat : Wasm.Function}
    {t : MemoryState} {b : Wasm.Store Unit} {ws : Word32} {s : String} {p : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hMkNatCall : FirTalos.callIndex? sm (.declaration ResidentString.makeNatural32Name) = some mkNatIdx)
    (hSubCall : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Nat.sub)) = some natSubIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hMakeNatCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawPrevFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMkNatA : FirTalos.function sm ResidentString.makeNatural32Function = .ok gMkNat)
    (hMkNatF : n.funcs[mkNatIdx]? = some gMkNat)
    (hMakeNatA : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gMakeNat)
    (hMakeNatF : n.funcs[makeNatIdx]? = some gMakeNat)
    (hPages : 0 < b.mem.pages)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hPLe : p ≤ maxImmediatePayload) :
    have hOutLe : (String.Pos.Raw.prev s ⟨p⟩).byteIdx ≤ maxImmediatePayload := by
      have hScanLe : ∀ k, wasmPrevScan s.toByteArray.data.toList k ≤ k := fun k => by
        induction k with
        | zero => exact Nat.le_refl 0
        | succ k ih =>
          unfold wasmPrevScan
          split
          · exact Nat.le_refl _
          · exact Nat.le_trans ih (Nat.le_succ k)
      rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
      split
      · exact Nat.zero_le _
      · split
        · omega
        · exact Nat.le_trans (hScanLe (p - 1)) (by omega)
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat (Word32.encodeImmediate p hPLe).value),
        .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (UInt32.ofNat (Word32.encodeImmediate (String.Pos.Raw.prev s ⟨p⟩).byteIdx hOutLe).value) :: tail) := by
  have hOutLe : (String.Pos.Raw.prev s ⟨p⟩).byteIdx ≤ maxImmediatePayload := by
    have hScanLe : ∀ k, wasmPrevScan s.toByteArray.data.toList k ≤ k := fun k => by
      induction k with
      | zero => exact Nat.le_refl 0
      | succ k ih =>
        unfold wasmPrevScan
        split
        · exact Nat.le_refl _
        · exact Nat.le_trans ih (Nat.le_succ k)
    rw [← wasmRawPrev_eq_prev s ⟨p⟩]; unfold wasmRawPrev; dsimp only
    split
    · exact Nat.zero_le _
    · split
      · omega
      · exact Nat.le_trans (hScanLe (p - 1)) (by omega)
  refine rawPrev_general_runs pos hClosed hValStrCall hLenCall hBndCall
    hMkNatCall hSubCall hExpCall hAdapt hFound hValStrA hValStrF
    hLenA hLenF hBndA hBndF hExpA hExpF hMem hStr
    (NaturalRep.immediate hPLe rfl) ?_ ?_ ?_
  · intro h0
    subst h0
    have hPrev0 : (String.Pos.Raw.prev s ⟨0⟩).byteIdx = 0 := by
      rw [← wasmRawPrev_eq_prev s ⟨0⟩]; rfl
    refine ⟨rfl, ?_⟩
    simp only [hPrev0, Word32.encodeImmediate]; rfl
  · intro _ _
    have hMk := makeNatural32_immediate_runs (tail := []) hClosed hMakeNatCall hMkNatA hMkNatF
      hMakeNatA hMakeNatF hOutLe hPages
    exact tw_mono hMk (by
      rintro b' vs ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, rfl⟩)
  · intro hGe
    unfold maxImmediatePayload at hPLe
    have : UInt32.size = 4294967296 := rfl
    omega

end RawReadAndStep

/-! ## Section 2: `String.Pos.Raw.extract` all-`Nat` execution & `StoreView`/`CellRel` refinement -/

section RawExtract

/-- Pure byte-level decision matching `ResidentString.extractFunction`'s branches:
returns `(copyStart, copyLen)` such that the extracted string's UTF-8 bytes are
`((stringUtf8Bytes s).drop copyStart).take copyLen`. -/
def extractSliceBounds (s : String) (bp ep : Nat) : Nat × Nat :=
  if bp < ep && bp < s.utf8ByteSize && wasmIsBoundary s.toByteArray.data.toList bp then
    let effEnd :=
      if ep ≤ s.utf8ByteSize && wasmIsBoundary s.toByteArray.data.toList ep then ep else s.utf8ByteSize
    (bp, effEnd - bp)
  else (0, 0)

theorem extractSliceBounds_spec (s : String) (bp ep : Nat) :
    let out := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
    let (st, len) := extractSliceBounds s bp ep
    out.utf8ByteSize = len ∧
    (len > 0 → st = bp ∧ bp + len ≤ s.utf8ByteSize) ∧
    (∀ i, i < len → out.toByteArray.data[i]? = s.toByteArray.data[st + i]?) := by
  have hEx := wasmRawExtract_eq_extract s ⟨bp⟩ ⟨ep⟩
  have hSizeS : s.toByteArray.data.toList.length = s.utf8ByteSize := utf8ByteSize_eq_toList_length s
  have hOutBytes : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).toByteArray.data.toList =
      wasmRawExtract s.toByteArray.data.toList bp ep := by
    simpa [stringUtf8Bytes_eq_toByteArray] using hEx.symm
  have hOutLen : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize =
      (wasmRawExtract s.toByteArray.data.toList bp ep).length := by
    rw [← utf8ByteSize_eq_toList_length, hOutBytes]
  dsimp only
  unfold extractSliceBounds
  unfold wasmRawExtract at hOutLen hOutBytes
  rw [hSizeS] at hOutLen hOutBytes
  by_cases hCond : (decide (bp < ep) && decide (bp < s.utf8ByteSize) &&
      wasmIsBoundary s.toByteArray.data.toList bp) = true
  · simp only [hCond, ↓reduceIte] at hOutLen hOutBytes ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    obtain ⟨⟨hBpLtEp, hBpLtS⟩, hBpBnd⟩ := hCond
    set effEnd := if (decide (ep ≤ s.utf8ByteSize) && wasmIsBoundary s.toByteArray.data.toList ep) = true
      then ep else s.utf8ByteSize
    have hEffLe : effEnd ≤ s.utf8ByteSize := by
      dsimp only [effEnd]; split
      · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
      · exact Nat.le_refl _
    have hBpLeEff : bp ≤ effEnd := by
      dsimp only [effEnd]; split <;> omega
    have hLenEq : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize = effEnd - bp := by
      rw [hOutLen, List.length_take, List.length_drop, hSizeS]; omega
    refine ⟨hLenEq, fun _ => ⟨trivial, by omega⟩, fun i hi => ?_⟩
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, hOutBytes,
      List.getElem?_take_of_lt hi, List.getElem?_drop]
  · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hOutLen hOutBytes ⊢
    exact ⟨hOutLen, fun h0 => absurd h0 (by omega), fun i hi => absurd hi (by omega)⟩

/-- Zero the final 8-byte aligned payload word
`[addr + align8 (headerBytes + len) - 8 .. addr + align8 (headerBytes + len))`
written by `ResidentString.extractFunction` before `copyBytes` when `len > 0`. -/
def zeroTailWord8 (mem : Wasm.Mem) (addr : UInt32) (len : Nat) : Wasm.Mem :=
  let padBase := UInt32.ofNat ((len - 1) / 8 * 8) + (UInt32.ofNat headerBytes + addr)
  (mem.write32 padBase 0).write32 (padBase + 4) 0

theorem zeroTailWord8_pages (mem : Wasm.Mem) (addr : UInt32) (len : Nat) :
    (zeroTailWord8 mem addr len).pages = mem.pages := rfl

theorem zeroTailWord8_padBase_toNat {addr : UInt32} {len : Nat}
    (hPos : 0 < len) (hFit : addr.toNat + align8 (headerBytes + len) < UInt32.size) :
    (UInt32.ofNat ((len - 1) / 8 * 8) + (UInt32.ofNat headerBytes + addr)).toNat =
      addr.toNat + align8 (headerBytes + len) - 8 := by
  have hB : headerBytes = 32 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hAl : align8 (headerBytes + len) = headerBytes + (len - 1) / 8 * 8 + 8 := by
    unfold align8; omega
  rw [UInt32.toNat_add, UInt32.toNat_add,
    UInt32.toNat_ofNat_of_lt' (by omega : (len - 1) / 8 * 8 < UInt32.size),
    UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem zeroTailWord8_outside {mem : Wasm.Mem} {addr : UInt32} {len x : Nat}
    (hPos : 0 < len) (hFit : addr.toNat + align8 (headerBytes + len) < UInt32.size)
    (hOut : x < addr.toNat + align8 (headerBytes + len) - 8 ∨
      addr.toNat + align8 (headerBytes + len) ≤ x) :
    (zeroTailWord8 mem addr len).bytes x = mem.bytes x := by
  unfold zeroTailWord8
  dsimp only
  set padBase := UInt32.ofNat ((len - 1) / 8 * 8) + (UInt32.ofNat headerBytes + addr)
  have hPB : padBase.toNat = addr.toNat + align8 (headerBytes + len) - 8 :=
    zeroTailWord8_padBase_toNat hPos hFit
  have hB : headerBytes = 32 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hAlGe : 40 ≤ align8 (headerBytes + len) := by unfold align8; omega
  have hPB4 : (padBase + 4).toNat = padBase.toNat + 4 := by
    rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [mem_write32_byte_outside (by rw [hPB4, hPB]; omega),
    mem_write32_byte_outside (by rw [hPB]; omega)]

theorem zeroTailWord8_inside {mem : Wasm.Mem} {addr : UInt32} {len x : Nat}
    (hPos : 0 < len) (hFit : addr.toNat + align8 (headerBytes + len) < UInt32.size)
    (hGe : addr.toNat + align8 (headerBytes + len) - 8 ≤ x)
    (hLt : x < addr.toNat + align8 (headerBytes + len)) :
    (zeroTailWord8 mem addr len).bytes x = 0 := by
  unfold zeroTailWord8
  dsimp only
  set padBase := UInt32.ofNat ((len - 1) / 8 * 8) + (UInt32.ofNat headerBytes + addr)
  have hPB : padBase.toNat = addr.toNat + align8 (headerBytes + len) - 8 :=
    zeroTailWord8_padBase_toNat hPos hFit
  have hB : headerBytes = 32 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hAlGe : 40 ≤ align8 (headerBytes + len) := by unfold align8; omega
  have hPB4 : (padBase + 4).toNat = padBase.toNat + 4 := by
    rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hZeroByte : ∀ r < 4, LinearMemory.byte32 (0 : UInt32) (8 * r) = 0 := by
    intro r hr; interval_cases r <;> rfl
  by_cases hLo : x < padBase.toNat + 4
  · rw [mem_write32_byte_outside (by rw [hPB4]; omega)]
    have hEq : x = padBase.toNat + (x - padBase.toNat) := by omega
    rw [hEq, mem_write32_byte_inside (by omega), hZeroByte _ (by omega)]
  · have hEq : x = (padBase + 4).toNat + (x - (padBase + 4).toNat) := by rw [hPB4]; omega
    rw [hEq, mem_write32_byte_inside (by rw [hPB4]; omega), hZeroByte _ (by rw [hPB4]; omega)]

/-- `ResidentString.extractFunction` executes on any valid `StringAt b.mem ws s` and ANY
canonical `NaturalRep t wb bp`, `NaturalRep t we ep` (immediate, 1-limb, or arbitrary multi-limb
`≥ 2^64`).
When the resulting slice is empty, it calls `allocateFunction(0)` and retypes the raw address.
When non-empty, it calls `allocateFunction(out.utf8ByteSize)`, zeroes the final 8-byte aligned
payload word (`zeroTailWord8`), copies the exact slice bytes via `copyBytesFunction`, and retypes
the raw address! -/
theorem extract_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx allocIdx copyIdx expIdx : Nat}
    {gf gValStr gLen gBnd gCopy gExp : Wasm.Function}
    {t : MemoryState} {b b1 : Wasm.Store Unit} {ws wb we : Word32} {s : String} {bp ep : Nat}
    {addr : UInt32} {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.extractFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hCopyA : FirTalos.function sm ResidentString.copyBytesFunction = .ok gCopy)
    (hCopyF : n.funcs[copyIdx]? = some gCopy)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hBegin : NaturalRep t wb bp)
    (hEnd : NaturalRep t we ep)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize)]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hPages1 : 0 < b1.mem.pages)
    (hDstIn : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize > 0 →
      addr.toNat + align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) < UInt32.size ∧
      addr.toNat + align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) ≤
        b1.mem.pages * wasmPageBytes)
    (hSrcIn1 : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize > 0 →
      (UInt32.ofNat ws.value).toNat + headerBytes + bp +
        (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize < UInt32.size ∧
      (UInt32.ofNat ws.value).toNat + headerBytes + bp +
        (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize ≤ b1.mem.pages * wasmPageBytes)
    (hDisj : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize > 0 →
      addr.toNat + align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) ≤
        (UInt32.ofNat ws.value).toNat + headerBytes + bp ∨
      (UInt32.ofNat ws.value).toNat + headerBytes + bp +
        (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize ≤ addr.toNat + headerBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value),
        .i32 (UInt32.ofNat ws.value)] ++ tail)
      (fun b' out =>
        b' = (if (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize = 0 then b1
          else { b1 with mem := (copyMemBytes
            (zeroTailWord8 b1.mem addr (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize)
            (UInt32.ofNat headerBytes + addr)
            (fun i => b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
            (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) }) ∧
        out = .i32 addr :: tail) := by
  let emptyProg : Wasm.Program :=
    [.const 0, .call allocIdx] ++ retypeRawObjectResultProgram 3 4 5
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx,
       .localGet 2, .call pos.bigValNatIdx,
       .localGet 0, .call lenIdx, .localSet 6] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 12 8 ++
      [.localGet 8, .iff 0 0 emptyProg []] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 2 13 8 ++
      [.localGet 8, .const 0, .eq, .iff 0 0
         [.localGet 12, .localGet 13, .ltU, .const 0, .eq, .iff 0 0 emptyProg []] [],
       .localGet 12, .localGet 6, .ltU, .const 0, .eq, .iff 0 0 emptyProg [],
       .localGet 0, .localGet 6, .localGet 12, .call bndIdx, .const 0, .eq, .iff 0 0 emptyProg [],
       .localGet 8, .iff 0 0
         [.localGet 6, .localSet 9]
         [.localGet 6, .localGet 13, .ltU, .iff 0 0
           [.localGet 6, .localSet 9]
           [.localGet 0, .localGet 6, .localGet 13, .call bndIdx, .iff 0 0
             [.localGet 13, .localSet 9]
             [.localGet 6, .localSet 9]]],
       .localGet 9, .localGet 12, .sub, .localSet 10,
       .localGet 10, .call allocIdx, .localSet 11,
       .localGet 11, .const (UInt32.ofNat headerBytes), .add,
       .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
       .localSet 9,
       .localGet 9, .const 0, .store32 0,
       .localGet 9, .const 0, .store32 4,
       .localGet 11, .const (UInt32.ofNat headerBytes), .add,
       .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
       .localGet 10, .call copyIdx,
       .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
      FirTalos.functionTerminal sm ResidentString.extractFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx),
      (ResidentString.allocateName, allocIdx),
      (ResidentString.copyBytesName, copyIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall, hAllocCall, hCopyCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.extractFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.extractFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  have hSpec := extractSliceBounds_spec s bp ep
  dsimp only at hSpec
  obtain ⟨hOutLen, hPosBounds, _⟩ := hSpec
  set outStr := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
  let PostFn := FunctionBodyPost gf
    ([Wasm.Value.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value),
      .i32 (UInt32.ofNat ws.value)] ++ tail)
    (fun b' out =>
      b' = (if outStr.utf8ByteSize = 0 then b1
        else { b1 with mem := (copyMemBytes
          (zeroTailWord8 b1.mem addr outStr.utf8ByteSize)
          (UInt32.ofNat headerBytes + addr)
          (fun i => b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
          outStr.utf8ByteSize) }) ∧
      out = .i32 addr :: tail)
  have hEmptyArm : ∀ (ls : List Wasm.Value) (hLsLen : ls.length = 11)
      (hZero : outStr.utf8ByteSize = 0)
      (Q' : Wasm.Assertion Unit)
      (hQRet : ∀ st' vs', Q' (.Return st' vs') = PostFn (.Return st' vs')),
      Wasm.wp n emptyProg Q' b
        { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
            .i32 (UInt32.ofNat we.value)],
          locals := ls, values := [] } {} := by
    intro ls hLsLen hZero Q' hQRet
    obtain ⟨l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, rfl⟩ :
        ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10, ls = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] := by
      rcases ls with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hLsLen
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, rfl⟩
    simp only [emptyProg, List.cons_append, Wasm.wp_const_cons]
    have hAlloc0 : Wasm.TerminatesWith {} n allocIdx b [.i32 0] (fun st' vs => st' = b1 ∧ vs = [.i32 addr]) := by
      simpa [hZero] using hAllocRun
    refine Wasm.wp_call_tw hAlloc0 ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    have hRet := wp_retypeRaw_append (n := n) (rest := []) (Q := Q')
      (st := b1) (ps := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
        .i32 (UInt32.ofNat we.value)])
      (ls := [l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13])
      (rawIdx := 3) (savedIdx := 4) (resIdx := 5) (raw := addr) (tail := [])
      hPages1 rfl rfl rfl rfl rfl rfl (by
        rw [hQRet]
        simp only [PostFn, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hZero, ↓reduceIte]
        exact ⟨trivial, trivial⟩)
    simpa [List.append_nil] using hRet
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat we.value),
      .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat we.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hBegin) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hEnd) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero]
  refine wp_loadPositionParts pos hClosed hMem hBegin (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro bpLow bpHigh hBpZ hBpNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 12 - 3 = 9 by decide, show 8 - 3 = 5 by decide,
    show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hBpHighNz : bpHigh ≠ 0
  · rw [ite_eq_left hBpHighNz]
    have hBpGe : UInt32.size ≤ bp := hBpNzImp hBpHighNz
    have hZero : outStr.utf8ByteSize = 0 := by
      rw [hOutLen]; unfold extractSliceBounds
      rw [ite_eq_right (by simp; omega)]
    exact hEmptyArm _ rfl hZero _ (fun _ _ => rfl)
  · push Not at hBpHighNz
    rw [ite_eq_right (by simp [hBpHighNz]), Wasm.wp_nil]
    obtain ⟨hBpLtU32, hBpLow, _⟩ := hBpZ hBpHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, hBpLow]
    refine wp_loadPositionParts pos hClosed hMem hEnd (by simp) rfl (by simp) (by simp)
      (by simp) (by simp) ?_
    intro epLow epHigh hEpZ hEpNzImp
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show 13 - 3 = 10 by decide, show 8 - 3 = 5 by decide,
      show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, ↓reduceIte,
      List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
    -- Helper for the common post-`bp < ep` check: requires `bp < ep`.
    have hAfterOrder : ∀ (hBpLtEp : bp < ep),
        Wasm.wp n (
          [.localGet 12, .localGet 6, .ltU, .const 0, .eq, .iff 0 0 emptyProg [],
           .localGet 0, .localGet 6, .localGet 12, .call bndIdx, .const 0, .eq, .iff 0 0 emptyProg [],
           .localGet 8, .iff 0 0
             [.localGet 6, .localSet 9]
             [.localGet 6, .localGet 13, .ltU, .iff 0 0
               [.localGet 6, .localSet 9]
               [.localGet 0, .localGet 6, .localGet 13, .call bndIdx, .iff 0 0
                 [.localGet 13, .localSet 9]
                 [.localGet 6, .localSet 9]]],
           .localGet 9, .localGet 12, .sub, .localSet 10,
           .localGet 10, .call allocIdx, .localSet 11,
           .localGet 11, .const (UInt32.ofNat headerBytes), .add,
           .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
           .localSet 9,
           .localGet 9, .const 0, .store32 0,
           .localGet 9, .const 0, .store32 4,
           .localGet 11, .const (UInt32.ofNat headerBytes), .add,
           .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
           .localGet 10, .call copyIdx,
           .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
           FirTalos.functionTerminal sm ResidentString.extractFunction)
          PostFn b
          { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
              .i32 (UInt32.ofNat we.value)],
            locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize), .i32 0,
              .i32 epHigh, .i32 0, .i32 0, .i32 0,
              .i32 (UInt32.ofNat bp), .i32 epLow],
            values := [] } {} := by
      intro hBpLtEp
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
        show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      by_cases hBpLtS : bp < s.utf8ByteSize
      · have hU32Lt : UInt32.ofNat bp < UInt32.ofNat s.utf8ByteSize := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hBpLtS
        simp only [hU32Lt, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, show 0 < 3 by decide,
          show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
          show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hBpLtU32) ?_
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
        cases hBpBnd : wasmIsBoundary s.toByteArray.data.toList bp with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          have hZero : outStr.utf8ByteSize = 0 := by
            rw [hOutLen]; unfold extractSliceBounds; simp [hBpBnd]
          exact hEmptyArm _ rfl hZero _ (fun _ _ => rfl)
        | true =>
          simp only [↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, List.length_nil,
            show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, show 8 - 3 = 5 by decide, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          set effEnd := if (decide (ep ≤ s.utf8ByteSize) && wasmIsBoundary s.toByteArray.data.toList ep) = true
            then ep else s.utf8ByteSize
          have hEffLen : outStr.utf8ByteSize = effEnd - bp := by
            rw [hOutLen]; unfold extractSliceBounds
            simp [hBpLtEp, hBpLtS, hBpBnd, effEnd]
          have hEffLeS : effEnd ≤ s.utf8ByteSize := by
            dsimp only [effEnd]; split
            · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
            · exact Nat.le_refl _
          have hBpLtEff : bp < effEnd := by
            dsimp only [effEnd]; split <;> omega
          have hCopyPos : 0 < outStr.utf8ByteSize := by omega
          have hAfterEffEnd :
              Wasm.wp n (
                [.localGet 9, .localGet 12, .sub, .localSet 10,
                 .localGet 10, .call allocIdx, .localSet 11,
                 .localGet 11, .const (UInt32.ofNat headerBytes), .add,
                 .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
                 .localSet 9,
                 .localGet 9, .const 0, .store32 0,
                 .localGet 9, .const 0, .store32 4,
                 .localGet 11, .const (UInt32.ofNat headerBytes), .add,
                 .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
                 .localGet 10, .call copyIdx,
                 .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
                 FirTalos.functionTerminal sm ResidentString.extractFunction)
                PostFn b
                { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
                    .i32 (UInt32.ofNat we.value)],
                  locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize), .i32 0,
                    .i32 epHigh, .i32 (UInt32.ofNat effEnd), .i32 0, .i32 0,
                    .i32 (UInt32.ofNat bp), .i32 epLow],
                  values := [] } {} := by
            have hEffSub : UInt32.ofNat effEnd - UInt32.ofNat bp = UInt32.ofNat outStr.utf8ByteSize := by
              rw [hEffLen]
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega : effEnd < UInt32.size),
                UInt32.toNat_ofNat_of_lt' hBpLtU32,
                UInt32.toNat_ofNat_of_lt' (by omega : effEnd - bp < UInt32.size)]
              rw [hU32] at hLenLt hBpLtU32; omega
            simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons,
              Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
              show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide,
              show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
              show ¬ (10 < 3) by decide, show 10 < 3 + 11 by decide, show 10 - 3 = 7 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
              hEffSub]
            refine Wasm.wp_call_tw hAllocRun ?_
            rintro st' _ ⟨hSt', rfl⟩; subst st'
            obtain ⟨hDstAlU32, hDstAlPages⟩ := hDstIn hCopyPos
            obtain ⟨hSrcU32, hSrcPages⟩ := hSrcIn1 hCopyPos
            have hDisj' := hDisj hCopyPos
            have hAlGe : headerBytes + outStr.utf8ByteSize ≤ align8 (headerBytes + outStr.utf8ByteSize) := by
              unfold align8; omega
            have hOutLtU32 : outStr.utf8ByteSize < UInt32.size := by omega
            have hPadMul : (8 : UInt32) * ((UInt32.ofNat outStr.utf8ByteSize - 1) >>> ((3 : UInt32) % 32)) =
                UInt32.ofNat ((outStr.utf8ByteSize - 1) / 8 * 8) := by
              apply UInt32.toNat_inj.mp
              have hSub1 : (UInt32.ofNat outStr.utf8ByteSize - 1).toNat = outStr.utf8ByteSize - 1 := by
                rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hOutLtU32, show (1 : UInt32).toNat = 1 from rfl]
                omega
              have hShr : ((UInt32.ofNat outStr.utf8ByteSize - 1) >>> ((3 : UInt32) % 32)).toNat =
                  (outStr.utf8ByteSize - 1) / 8 := by
                rw [UInt32.toNat_shiftRight, hSub1,
                  show ((3 : UInt32) % 32).toNat % 32 = 3 by decide, Nat.shiftRight_eq_div_pow]
              rw [UInt32.toNat_mul, show (8 : UInt32).toNat = 8 from rfl, hShr,
                UInt32.toNat_ofNat_of_lt' (by omega : (outStr.utf8ByteSize - 1) / 8 * 8 < UInt32.size),
                Nat.mod_eq_of_lt (by omega)]
              omega
            set padBase := UInt32.ofNat ((outStr.utf8ByteSize - 1) / 8 * 8) +
              (UInt32.ofNat headerBytes + addr)
            have hPBToNat : padBase.toNat = addr.toNat + align8 (headerBytes + outStr.utf8ByteSize) - 8 :=
              zeroTailWord8_padBase_toNat hCopyPos hDstAlU32
            have hAlGe40 : 40 ≤ align8 (headerBytes + outStr.utf8ByteSize) := by
              have : headerBytes = 32 := rfl; unfold align8; omega
            have hWP : wasmPageBytes = 65536 := rfl
            have hOob0 : ¬ (padBase.toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536) := by
              rw [hWP] at hDstAlPages
              change ¬ (padBase.toNat + 0 + 4 > b1.mem.pages * 65536)
              rw [hPBToNat]; omega
            have hOob4 : ¬ (padBase.toNat + (4 : UInt32).toNat + 4 >
                (b1.mem.write32 (padBase + 0) 0).pages * 65536) := by
              rw [hWP] at hDstAlPages
              change ¬ (padBase.toNat + 4 + 4 > b1.mem.pages * 65536)
              rw [hPBToNat]; omega
            have hDstEq : (UInt32.ofNat headerBytes + addr).toNat = addr.toNat + headerBytes := by
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
                Nat.mod_eq_of_lt (by omega)]; omega
            have hSrcEq : (UInt32.ofNat bp + UInt32.ofNat headerBytes + UInt32.ofNat ws.value).toNat =
                (UInt32.ofNat ws.value).toNat + headerBytes + bp := by
              rw [UInt32.toNat_add, UInt32.toNat_add,
                UInt32.toNat_ofNat_of_lt' hBpLtU32,
                UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
              Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_mul_cons,
              Wasm.wp_store32_cons, List.length_cons, List.length_nil,
              show 0 < 3 by decide,
              show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide,
              show ¬ (10 < 3) by decide, show 10 < 3 + 11 by decide, show 10 - 3 = 7 by decide,
              show ¬ (11 < 3) by decide, show 11 < 3 + 11 by decide, show 11 - 3 = 8 by decide,
              show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
            rw [hPadMul]
            change (if padBase.toNat + (0 : UInt32).toNat + 4 > b1.mem.pages * 65536 then _ else _)
            rw [ite_eq_right hOob0, ite_eq_right hOob4, UInt32.add_zero]
            have hZeroMem : ((b1.mem.write32 padBase 0).write32 (padBase + 4) 0) =
                zeroTailWord8 b1.mem addr outStr.utf8ByteSize := rfl
            let bZero : Wasm.Store Unit := { b1 with mem := zeroTailWord8 b1.mem addr outStr.utf8ByteSize }
            have hCopyRun := copyBytes_runs (tail := []) hClosed hCopyA hCopyF
              (b := bZero)
              (dst := UInt32.ofNat headerBytes + addr)
              (src := UInt32.ofNat bp + UInt32.ofNat headerBytes + UInt32.ofNat ws.value)
              (cnt := outStr.utf8ByteSize)
              (by omega)
              (by rw [hDstEq]; change addr.toNat + headerBytes + outStr.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes; omega)
              (by rw [hSrcEq]; exact hSrcPages)
              (by rw [hDstEq]; omega)
              (by rw [hSrcEq]; exact hSrcU32)
              (by rw [hDstEq, hSrcEq]; omega)
            rw [hZeroMem]
            refine Wasm.wp_call_tw hCopyRun ?_
            rintro st' _ ⟨hSt', rfl⟩; subst st'
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
              show ¬ (11 < 3) by decide, show 11 < 3 + 11 by decide, show 11 - 3 = 8 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero]
            have hSrcUnchanged : ∀ i, i < outStr.utf8ByteSize →
                bZero.mem.bytes ((UInt32.ofNat bp + UInt32.ofNat headerBytes + UInt32.ofNat ws.value).toNat + i) =
                b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i) := by
              intro i hi
              rw [hSrcEq]
              have hB : headerBytes = 32 := rfl
              refine zeroTailWord8_outside hCopyPos hDstAlU32 ?_
              rcases hDisj' with h1 | h2
              · exact Or.inr (by omega)
              · exact Or.inl (by omega)
            have hMemExt : ∀ (m1 m2 : Wasm.Mem), m1.pages = m2.pages →
                (∀ x, m1.bytes x = m2.bytes x) → m1 = m2 := by
              rintro ⟨p1, bs1⟩ ⟨p2, bs2⟩ hp hb
              cases hp; congr 1; funext x; exact hb x
            have hCopyEq : copyMemBytes bZero.mem (UInt32.ofNat headerBytes + addr)
                (fun i => bZero.mem.bytes ((UInt32.ofNat bp + UInt32.ofNat headerBytes + UInt32.ofNat ws.value).toNat + i))
                outStr.utf8ByteSize =
                copyMemBytes (zeroTailWord8 b1.mem addr outStr.utf8ByteSize)
                (UInt32.ofNat headerBytes + addr)
                (fun i => b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
                outStr.utf8ByteSize := by
              refine hMemExt _ _ (by simp [copyMemBytes_pages, bZero]) fun x => ?_
              by_cases hIn : (UInt32.ofNat headerBytes + addr).toNat ≤ x ∧
                  x < (UInt32.ofNat headerBytes + addr).toNat + outStr.utf8ByteSize
              · have hFitC : (UInt32.ofNat headerBytes + addr).toNat + outStr.utf8ByteSize ≤ UInt32.size := by
                  rw [hDstEq]; omega
                have hI : x - (UInt32.ofNat headerBytes + addr).toNat < outStr.utf8ByteSize := by omega
                have hXEq : x = (UInt32.ofNat headerBytes + addr).toNat +
                    (x - (UInt32.ofNat headerBytes + addr).toNat) := by omega
                rw [hXEq, copyMemBytes_inside _ hFitC hI, copyMemBytes_inside _ hFitC hI]
                exact hSrcUnchanged _ hI
              · have hFitC : (UInt32.ofNat headerBytes + addr).toNat + outStr.utf8ByteSize ≤ UInt32.size := by
                  rw [hDstEq]; omega
                rw [copyMemBytes_outside _ hFitC (by omega), copyMemBytes_outside _ hFitC (by omega)]
            have hPagesCopy : 0 < (copyMemBytes bZero.mem (UInt32.ofNat headerBytes + addr)
                (fun i => bZero.mem.bytes ((UInt32.ofNat bp + UInt32.ofNat headerBytes + UInt32.ofNat ws.value).toNat + i))
                outStr.utf8ByteSize).pages := by
              rw [copyMemBytes_pages]; exact hPages1
            refine wp_retypeRaw_append hPagesCopy rfl rfl rfl rfl rfl rfl ?_
            simp only [PostFn, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
              List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
              show ¬ (outStr.utf8ByteSize = 0) by omega, ↓reduceIte, hCopyEq]
            exact ⟨rfl, trivial⟩
          apply Wasm.wp_iff_cons rfl
          by_cases hEpHighNz : epHigh ≠ 0
          · rw [ite_eq_left hEpHighNz]
            have hEpGe : UInt32.size ≤ ep := hEpNzImp hEpHighNz
            have hEffEq : effEnd = s.utf8ByteSize := by
              dsimp only [effEnd]; rw [ite_eq_right (by simp; omega)]
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
              Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
              show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
              show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
            simp only [Wasm.wp_nil]; rw [hEffEq] at hAfterEffEnd
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
          · push Not at hEpHighNz
            rw [ite_eq_right (by simp [hEpHighNz])]
            obtain ⟨hEpLtU32, hEpLow, _⟩ := hEpZ hEpHighNz
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
              Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
              show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
              show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, hEpLow]
            by_cases hSLtEp : s.utf8ByteSize < ep
            · have hU32SLt : UInt32.ofNat s.utf8ByteSize < UInt32.ofNat ep := by
                rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hEpLtU32]
                exact hSLtEp
              have hEffEq : effEnd = s.utf8ByteSize := by
                dsimp only [effEnd]; rw [ite_eq_right (by simp; omega)]
              simp only [hU32SLt, ↓reduceIte]
              apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
              simp only [Wasm.wp_nil]
              rw [hEffEq, hEpLow] at hAfterEffEnd
              simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
            · have hNotU32SLt : ¬ (UInt32.ofNat s.utf8ByteSize < UInt32.ofNat ep) := by
                rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hEpLtU32]
                exact hSLtEp
              simp only [hNotU32SLt, ↓reduceIte]
              apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                List.length_cons, List.length_nil, show 0 < 3 by decide,
                show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
                List.getElem?_cons_zero, List.getElem?_cons_succ]
              refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hEpLtU32) ?_
              rintro st' _ ⟨hSt', rfl⟩; subst st'
              cases hEpBnd : wasmIsBoundary s.toByteArray.data.toList ep with
              | true =>
                simp only [↓reduceIte]
                apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
                have hEffEq : effEnd = ep := by
                  dsimp only [effEnd]; rw [ite_eq_left (by simp [hEpBnd]; omega)]
                simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                  Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                  show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide,
                  show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
                simp only [Wasm.wp_nil]
                rw [hEffEq, hEpLow] at hAfterEffEnd
                simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
                have hEffEq : effEnd = s.utf8ByteSize := by
                  dsimp only [effEnd]; rw [ite_eq_right (by simp [hEpBnd])]
                simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                  Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                  show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                  show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
                simp only [Wasm.wp_nil]
                rw [hEffEq, hEpLow] at hAfterEffEnd
                simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
      · have hNotU32Lt : ¬ (UInt32.ofNat bp < UInt32.ofNat s.utf8ByteSize) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hBpLtS
        simp only [hNotU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        have hZero : outStr.utf8ByteSize = 0 := by
          rw [hOutLen]; unfold extractSliceBounds; rw [ite_eq_right (by simp; omega)]
        exact hEmptyArm _ rfl hZero _ (fun _ _ => rfl)
    by_cases hEpHighZ : epHigh = 0
    · simp only [hEpHighZ, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      obtain ⟨hEpLtU32, hEpLow, _⟩ := hEpZ hEpHighZ
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_ltU_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
        show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, hEpLow]
      by_cases hBpLtEp : bp < ep
      · have hU32Lt : UInt32.ofNat bp < UInt32.ofNat ep := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hEpLtU32]
          exact hBpLtEp
        simp only [hU32Lt, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; simp only [Wasm.wp_nil]
        rw [hEpHighZ, hEpLow] at hAfterOrder
        simpa only [PostFn, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_ltU_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons] using hAfterOrder hBpLtEp
      · have hNotU32Lt : ¬ (UInt32.ofNat bp < UInt32.ofNat ep) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hEpLtU32]
          exact hBpLtEp
        simp only [hNotU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        have hZero : outStr.utf8ByteSize = 0 := by
          rw [hOutLen]; unfold extractSliceBounds; rw [ite_eq_right (by simp; omega)]
        exact hEmptyArm _ rfl hZero _ (fun _ _ => rfl)
    · simp only [hEpHighZ, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
      have hEpGe : UInt32.size ≤ ep := hEpNzImp hEpHighZ
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterOrder (by omega)

/-- OOM trap propagation through `ResidentString.extractFunction`: whenever
`ResidentString.allocateFunction(out.utf8ByteSize)` traps in `bOom`, `extractFunction`
traps cleanly in `bOom` on both empty (`out.utf8ByteSize = 0`) and non-empty slices. -/
theorem extract_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx valStrIdx lenIdx bndIdx allocIdx copyIdx expIdx : Nat}
    {gf gValStr gLen gBnd gExp : Wasm.Function}
    {t : MemoryState} {b bOom : Wasm.Store Unit} {ws wb we : Word32} {s : String} {bp ep : Nat}
    {tail : List Wasm.Value}
    (pos : BigPosCallees sm n)
    (hClosed : n.imports = [])
    (hValStrCall : FirTalos.callIndex? sm (.declaration ResidentString.validateName) = some valStrIdx)
    (hLenCall : FirTalos.callIndex? sm (.declaration ResidentString.byteLengthName) = some lenIdx)
    (hBndCall : FirTalos.callIndex? sm (.declaration ResidentString.isBoundaryName) = some bndIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentString.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentString.copyBytesName) = some copyIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentString.expectedAllocationName) = some expIdx)
    (hAdapt : FirTalos.function sm ResidentString.extractFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hValStrA : FirTalos.function sm ResidentString.validateFunction = .ok gValStr)
    (hValStrF : n.funcs[valStrIdx]? = some gValStr)
    (hLenA : FirTalos.function sm ResidentString.byteLengthFunction = .ok gLen)
    (hLenF : n.funcs[lenIdx]? = some gLen)
    (hBndA : FirTalos.function sm ResidentString.isBoundaryFunction = .ok gBnd)
    (hBndF : n.funcs[bndIdx]? = some gBnd)
    (hExpA : FirTalos.function sm ResidentString.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hMem : ResidentMemoryRel t b.mem)
    (hStr : StringAt b.mem ws s)
    (hBegin : NaturalRep t wb bp)
    (hEnd : NaturalRep t we ep)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b
        [.i32 (UInt32.ofNat (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize)] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
        .Trap bOom "unreachable" := by
  let emptyProg : Wasm.Program :=
    [.const 0, .call allocIdx] ++ retypeRawObjectResultProgram 3 4 5
  have hBody : gf.body =
      [.localGet 0, .call valStrIdx,
       .localGet 1, .call pos.bigValNatIdx,
       .localGet 2, .call pos.bigValNatIdx,
       .localGet 0, .call lenIdx, .localSet 6] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 1 12 8 ++
      [.localGet 8, .iff 0 0 emptyProg []] ++
      loadPositionPartsProg pos.bigCountIdx pos.numLowIdx pos.numHighIdx 2 13 8 ++
      [.localGet 8, .const 0, .eq, .iff 0 0
         [.localGet 12, .localGet 13, .ltU, .const 0, .eq, .iff 0 0 emptyProg []] [],
       .localGet 12, .localGet 6, .ltU, .const 0, .eq, .iff 0 0 emptyProg [],
       .localGet 0, .localGet 6, .localGet 12, .call bndIdx, .const 0, .eq, .iff 0 0 emptyProg [],
       .localGet 8, .iff 0 0
         [.localGet 6, .localSet 9]
         [.localGet 6, .localGet 13, .ltU, .iff 0 0
           [.localGet 6, .localSet 9]
           [.localGet 0, .localGet 6, .localGet 13, .call bndIdx, .iff 0 0
             [.localGet 13, .localSet 9]
             [.localGet 6, .localSet 9]]],
       .localGet 9, .localGet 12, .sub, .localSet 10,
       .localGet 10, .call allocIdx, .localSet 11,
       .localGet 11, .const (UInt32.ofNat headerBytes), .add,
       .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
       .localSet 9,
       .localGet 9, .const 0, .store32 0,
       .localGet 9, .const 0, .store32 4,
       .localGet 11, .const (UInt32.ofNat headerBytes), .add,
       .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
       .localGet 10, .call copyIdx,
       .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
      FirTalos.functionTerminal sm ResidentString.extractFunction :=
    adapted_body_of_map [
      (ResidentString.validateName, valStrIdx),
      (ResidentBigNumeric.validateNaturalName, pos.bigValNatIdx),
      (ResidentBigNumeric.naturalCountName, pos.bigCountIdx),
      (ResidentNumeric.naturalLowName, pos.numLowIdx),
      (ResidentNumeric.naturalHighName, pos.numHighIdx),
      (ResidentString.byteLengthName, lenIdx),
      (ResidentString.isBoundaryName, bndIdx),
      (ResidentString.allocateName, allocIdx),
      (ResidentString.copyBytesName, copyIdx)] hAdapt
      (by simp [hValStrCall, pos.bigValNatCall, pos.bigCountCall, pos.numLowCall, pos.numHighCall,
        hLenCall, hBndCall, hAllocCall, hCopyCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.extractFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  obtain ⟨hdrS, hSH⟩ := hStr
  have hStrAt : StringAt b.mem ws s := ⟨hdrS, hSH⟩
  have hLenLt : s.utf8ByteSize < UInt32.size := by
    have := hSH.lenFits; have hB : headerBytes = 32 := rfl; have hA : target.heapAlignment = 8 := rfl; omega
  have hSpec := extractSliceBounds_spec s bp ep
  dsimp only at hSpec
  obtain ⟨hOutLen, _, _⟩ := hSpec
  set outStr := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
  let PostTrap : Wasm.Assertion Unit := fun r => r = .Trap bOom "unreachable"
  have hEmptyTrap : ∀ (ls : List Wasm.Value) (hZero : outStr.utf8ByteSize = 0)
      (Q' : Wasm.Assertion Unit)
      (hQTrap : Q' (.Trap bOom "unreachable")),
      Wasm.wp n emptyProg Q' b
        { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
            .i32 (UInt32.ofNat we.value)],
          locals := ls, values := [] } {} := by
    intro ls hZero Q' hQTrap
    simp only [emptyProg, List.cons_append, Wasm.wp_const_cons]
    have hAlloc0 : ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n allocIdx b [.i32 0] {} = .Trap bOom "unreachable" := by
      simpa [hZero] using hAllocOom
    exact wp_call_trap hAlloc0 hQTrap
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat we.value),
      .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat we.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc, List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (stringValidate_runs hClosed hExpCall hValStrA hValStrF hExpA hExpF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hBegin) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 2 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (pos.validateNatural hClosed hMem hEnd) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (byteLength_runs hClosed hLenA hLenF hStrAt) ?_
  rintro st' _ ⟨hSt', rfl⟩; subst st'
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero]
  refine wp_loadPositionParts pos hClosed hMem hBegin (by simp) rfl (by simp) (by simp)
    (by simp) (by simp) ?_
  intro bpLow bpHigh hBpZ hBpNzImp
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 12 - 3 = 9 by decide, show 8 - 3 = 5 by decide,
    show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, ↓reduceIte,
    List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  by_cases hBpHighNz : bpHigh ≠ 0
  · rw [ite_eq_left hBpHighNz]
    have hBpGe : UInt32.size ≤ bp := hBpNzImp hBpHighNz
    have hZero : outStr.utf8ByteSize = 0 := by
      rw [hOutLen]; unfold extractSliceBounds; rw [ite_eq_right (by simp; omega)]
    exact hEmptyTrap _ hZero _ rfl
  · push Not at hBpHighNz
    rw [ite_eq_right (by simp [hBpHighNz]), Wasm.wp_nil]
    obtain ⟨hBpLtU32, hBpLow, _⟩ := hBpZ hBpHighNz
    simp only [List.take_zero, List.drop_zero, List.nil_append, hBpLow]
    refine wp_loadPositionParts pos hClosed hMem hEnd (by simp) rfl (by simp) (by simp)
      (by simp) (by simp) ?_
    intro epLow epHigh hEpZ hEpNzImp
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show 13 - 3 = 10 by decide, show 8 - 3 = 5 by decide,
      show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, ↓reduceIte,
      List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hAfterOrder : ∀ (hBpLtEp : bp < ep),
        Wasm.wp n (
          [.localGet 12, .localGet 6, .ltU, .const 0, .eq, .iff 0 0 emptyProg [],
           .localGet 0, .localGet 6, .localGet 12, .call bndIdx, .const 0, .eq, .iff 0 0 emptyProg [],
           .localGet 8, .iff 0 0
             [.localGet 6, .localSet 9]
             [.localGet 6, .localGet 13, .ltU, .iff 0 0
               [.localGet 6, .localSet 9]
               [.localGet 0, .localGet 6, .localGet 13, .call bndIdx, .iff 0 0
                 [.localGet 13, .localSet 9]
                 [.localGet 6, .localSet 9]]],
           .localGet 9, .localGet 12, .sub, .localSet 10,
           .localGet 10, .call allocIdx, .localSet 11,
           .localGet 11, .const (UInt32.ofNat headerBytes), .add,
           .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
           .localSet 9,
           .localGet 9, .const 0, .store32 0,
           .localGet 9, .const 0, .store32 4,
           .localGet 11, .const (UInt32.ofNat headerBytes), .add,
           .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
           .localGet 10, .call copyIdx,
           .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
           FirTalos.functionTerminal sm ResidentString.extractFunction)
          PostTrap b
          { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
              .i32 (UInt32.ofNat we.value)],
            locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize), .i32 0,
              .i32 epHigh, .i32 0, .i32 0, .i32 0,
              .i32 (UInt32.ofNat bp), .i32 epLow],
            values := [] } {} := by
      intro hBpLtEp
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
        Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
        show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero]
      by_cases hBpLtS : bp < s.utf8ByteSize
      · have hU32Lt : UInt32.ofNat bp < UInt32.ofNat s.utf8ByteSize := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hBpLtS
        simp only [hU32Lt, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, show 0 < 3 by decide,
          show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
          show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hBpLtU32) ?_
        rintro st' _ ⟨hSt', rfl⟩; subst st'
        simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
        cases hBpBnd : wasmIsBoundary s.toByteArray.data.toList bp with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
          have hZero : outStr.utf8ByteSize = 0 := by
            rw [hOutLen]; unfold extractSliceBounds; simp [hBpBnd]
          exact hEmptyTrap _ hZero _ rfl
        | true =>
          simp only [↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
          apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
          simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons, List.length_nil,
            show ¬ (8 < 3) by decide, show 8 < 3 + 11 by decide, show 8 - 3 = 5 by decide, ↓reduceIte,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          set effEnd := if (decide (ep ≤ s.utf8ByteSize) && wasmIsBoundary s.toByteArray.data.toList ep) = true
            then ep else s.utf8ByteSize
          have hEffLen : outStr.utf8ByteSize = effEnd - bp := by
            rw [hOutLen]; unfold extractSliceBounds
            simp [hBpLtEp, hBpLtS, hBpBnd, effEnd]
          have hEffLeS : effEnd ≤ s.utf8ByteSize := by
            dsimp only [effEnd]; split
            · next h => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
            · exact Nat.le_refl _
          have hBpLtEff : bp < effEnd := by dsimp only [effEnd]; split <;> omega
          have hAfterEffEnd :
              Wasm.wp n (
                [.localGet 9, .localGet 12, .sub, .localSet 10,
                 .localGet 10, .call allocIdx, .localSet 11,
                 .localGet 11, .const (UInt32.ofNat headerBytes), .add,
                 .localGet 10, .const 1, .sub, .const 3, .shrU, .const 8, .mul, .add,
                 .localSet 9,
                 .localGet 9, .const 0, .store32 0,
                 .localGet 9, .const 0, .store32 4,
                 .localGet 11, .const (UInt32.ofNat headerBytes), .add,
                 .localGet 0, .const (UInt32.ofNat headerBytes), .localGet 12, .add, .add,
                 .localGet 10, .call copyIdx,
                 .localGet 11] ++ retypeRawObjectResultProgram 3 4 5 ++
                 FirTalos.functionTerminal sm ResidentString.extractFunction)
                PostTrap b
                { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
                    .i32 (UInt32.ofNat we.value)],
                  locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat s.utf8ByteSize), .i32 0,
                    .i32 epHigh, .i32 (UInt32.ofNat effEnd), .i32 0, .i32 0,
                    .i32 (UInt32.ofNat bp), .i32 epLow],
                  values := [] } {} := by
            have hEffSub : UInt32.ofNat effEnd - UInt32.ofNat bp = UInt32.ofNat outStr.utf8ByteSize := by
              rw [hEffLen]
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega : effEnd < UInt32.size),
                UInt32.toNat_ofNat_of_lt' hBpLtU32,
                UInt32.toNat_ofNat_of_lt' (by omega : effEnd - bp < UInt32.size)]
              rw [hU32] at hLenLt hBpLtU32; omega
            simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons,
              Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
              show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide,
              show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
              show ¬ (10 < 3) by decide, show 10 < 3 + 11 by decide, show 10 - 3 = 7 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
              hEffSub]
            exact wp_call_trap hAllocOom rfl
          apply Wasm.wp_iff_cons rfl
          by_cases hEpHighNz : epHigh ≠ 0
          · rw [ite_eq_left hEpHighNz]
            have hEpGe : UInt32.size ≤ ep := hEpNzImp hEpHighNz
            have hEffEq : effEnd = s.utf8ByteSize := by
              dsimp only [effEnd]; rw [ite_eq_right (by simp; omega)]
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
              Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
              show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
              show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
            simp only [Wasm.wp_nil]; rw [hEffEq] at hAfterEffEnd
            simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
          · push Not at hEpHighNz
            rw [ite_eq_right (by simp [hEpHighNz])]
            obtain ⟨hEpLtU32, hEpLow, _⟩ := hEpZ hEpHighNz
            simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
              Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
              show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
              show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
              List.getElem?_cons_succ, List.getElem?_cons_zero, hEpLow]
            by_cases hSLtEp : s.utf8ByteSize < ep
            · have hU32SLt : UInt32.ofNat s.utf8ByteSize < UInt32.ofNat ep := by
                rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hEpLtU32]
                exact hSLtEp
              have hEffEq : effEnd = s.utf8ByteSize := by
                dsimp only [effEnd]; rw [ite_eq_right (by simp; omega)]
              simp only [hU32SLt, ↓reduceIte]
              apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
              simp only [Wasm.wp_nil]
              rw [hEffEq, hEpLow] at hAfterEffEnd
              simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
            · have hNotU32SLt : ¬ (UInt32.ofNat s.utf8ByteSize < UInt32.ofNat ep) := by
                rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt, UInt32.toNat_ofNat_of_lt' hEpLtU32]
                exact hSLtEp
              simp only [hNotU32SLt, ↓reduceIte]
              apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
              simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                List.length_cons, List.length_nil, show 0 < 3 by decide,
                show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
                List.getElem?_cons_zero, List.getElem?_cons_succ]
              refine Wasm.wp_call_tw (isBoundary_runs hClosed hBndA hBndF hStrAt hEpLtU32) ?_
              rintro st' _ ⟨hSt', rfl⟩; subst st'
              cases hEpBnd : wasmIsBoundary s.toByteArray.data.toList ep with
              | true =>
                simp only [↓reduceIte]
                apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
                have hEffEq : effEnd = ep := by
                  dsimp only [effEnd]; rw [ite_eq_left (by simp [hEpBnd]; omega)]
                simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                  Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                  show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide,
                  show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
                simp only [Wasm.wp_nil]
                rw [hEffEq, hEpLow] at hAfterEffEnd
                simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
                have hEffEq : effEnd = s.utf8ByteSize := by
                  dsimp only [effEnd]; rw [ite_eq_right (by simp [hEpBnd])]
                simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
                  Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
                  show ¬ (6 < 3) by decide, show 6 < 3 + 11 by decide, show 6 - 3 = 3 by decide,
                  show ¬ (9 < 3) by decide, show 9 < 3 + 11 by decide, show 9 - 3 = 6 by decide, ↓reduceIte,
                  List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
                simp only [Wasm.wp_nil]
                rw [hEffEq, hEpLow] at hAfterEffEnd
                simpa only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterEffEnd
      · have hNotU32Lt : ¬ (UInt32.ofNat bp < UInt32.ofNat s.utf8ByteSize) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hLenLt]
          exact hBpLtS
        simp only [hNotU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        have hZero : outStr.utf8ByteSize = 0 := by
          rw [hOutLen]; unfold extractSliceBounds; rw [ite_eq_right (by simp; omega)]
        exact hEmptyTrap _ hZero _ rfl
    by_cases hEpHighZ : epHigh = 0
    · simp only [hEpHighZ, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      obtain ⟨hEpLtU32, hEpLow, _⟩ := hEpZ hEpHighZ
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_ltU_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (12 < 3) by decide, show 12 < 3 + 11 by decide, show 12 - 3 = 9 by decide,
        show ¬ (13 < 3) by decide, show 13 < 3 + 11 by decide, show 13 - 3 = 10 by decide, ↓reduceIte,
        List.getElem?_cons_succ, List.getElem?_cons_zero, hEpLow]
      by_cases hBpLtEp : bp < ep
      · have hU32Lt : UInt32.ofNat bp < UInt32.ofNat ep := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hEpLtU32]
          exact hBpLtEp
        simp only [hU32Lt, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; simp only [Wasm.wp_nil]
        rw [hEpHighZ, hEpLow] at hAfterOrder
        simpa only [PostTrap, List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_ltU_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons] using hAfterOrder hBpLtEp
      · have hNotU32Lt : ¬ (UInt32.ofNat bp < UInt32.ofNat ep) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hBpLtU32, UInt32.toNat_ofNat_of_lt' hEpLtU32]
          exact hBpLtEp
        simp only [hNotU32Lt, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        have hZero : outStr.utf8ByteSize = 0 := by
          rw [hOutLen]; unfold extractSliceBounds; rw [ite_eq_right (by simp; omega)]
        exact hEmptyTrap _ hZero _ rfl
    · simp only [hEpHighZ, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide), Wasm.wp_nil]
      have hEpGe : UInt32.size ≤ ep := hEpNzImp hEpHighZ
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact hAfterOrder (by omega)

/-- `ResidentString.rawExtractFunction` delegates directly to `ResidentString.extractFunction`. -/
theorem rawExtract_of_extract {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx extIdx : Nat} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {ws wb we : Word32} {tail : List Wasm.Value}
    {Post : Wasm.Store Unit → List Wasm.Value → Prop}
    (hClosed : n.imports = [])
    (hExtCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.extract)) = some extIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawExtractFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExtRun : Wasm.TerminatesWith {} n extIdx b
      [.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)]
      (fun b' vs => ∃ res, vs = [.i32 res] ∧ Post b' (.i32 res :: tail))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value),
        .i32 (UInt32.ofNat ws.value)] ++ tail) Post := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .localGet 2, .call extIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.rawExtractFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.extract, extIdx)] hAdapt
      (by simp [hExtCall])
      (by simp only [ResidentString.rawExtractFunction, extractAliasFunction, stringExtName_internalExtract]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawExtractFunction, extractAliasFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentString.rawExtractFunction, extractAliasFunction]
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat we.value),
      .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat we.value)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hExtRun ?_
  rintro b' _ ⟨res, rfl, hPost⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact hPost

/-- OOM trap propagation through `ResidentString.rawExtractFunction`. -/
theorem rawExtract_trap_of_extract {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx extIdx : Nat} {gf : Wasm.Function}
    {b b' : Wasm.Store Unit} {ws wb we : Word32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hExtCall : FirTalos.callIndex? sm (.declaration (ResidentString.externalName `String.Internal.extract)) = some extIdx)
    (hAdapt : FirTalos.function sm ResidentString.rawExtractFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hExtTrap : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n extIdx b
        [.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)] {} =
        .Trap b' "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat we.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat ws.value)] ++ tail) {} =
        .Trap b' "unreachable" := by
  have hBody : gf.body = [.localGet 0, .localGet 1, .localGet 2, .call extIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentString.rawExtractFunction :=
    adapted_body_of_map [(ResidentString.externalName `String.Internal.extract, extIdx)] hAdapt
      (by simp [hExtCall])
      (by simp only [ResidentString.rawExtractFunction, extractAliasFunction, stringExtName_internalExtract]; rfl)
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 3 := by simp [Wasm.Function.numParams, hSig.1, ResidentString.rawExtractFunction, extractAliasFunction]
  have hLoc : gf.locals = [] := by rw [hSig.2.1]; rfl
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat we.value),
      .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat ws.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value),
          .i32 (UInt32.ofNat we.value)],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  exact wp_call_trap hExtTrap rfl

/-- Byte-level memory equivalence between `writeStringBytes` after `allocateObject .string`
and the Wasm sequence `writeHeader32Aux2` + `copyMemBytes` of `extract_runs`!
Directly bridges `extract_runs` into `storeView_after_block_bump` and `storeView_after_block_reuse`. -/
theorem writeStringBytes_facts {m m' : LinearMemory} {base idx : Nat} {bs : List UInt8}
    (hWr : writeStringBytes m base idx bs = .ok m') :
    m'.size = m.size ∧
    (∀ x, x < base + headerBytes + idx ∨ base + headerBytes + idx + bs.length ≤ x →
      m'[x]? = m[x]?) ∧
    (∀ i (hi : i < bs.length), m'[base + headerBytes + idx + i]? = some bs[i]) := by
  induction bs generalizing m idx with
  | nil =>
    cases hWr
    exact ⟨rfl, fun _ _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons b bs ih =>
    unfold writeStringBytes at hWr
    cases hOne : m.writeByte (base + headerBytes + idx) b with
    | error e => rw [hOne] at hWr; cases hWr
    | ok m1 =>
      rw [hOne] at hWr
      simp only [Bind.bind, Except.bind] at hWr
      have hStep : base + headerBytes + idx < m.size ∧ m1.size = m.size ∧
          m1[base + headerBytes + idx]? = some b ∧
          (∀ x, x ≠ base + headerBytes + idx → m1[x]? = m[x]?) := by
        unfold LinearMemory.writeByte at hOne
        split at hOne
        · next hLt =>
          cases hOne
          refine ⟨hLt, by simp, by simp [hLt], fun x hx => ?_⟩
          by_cases hxLt : x < m.size
          · rw [Array.getElem?_eq_getElem (by simpa using hxLt), Array.getElem?_eq_getElem hxLt,
              Array.getElem_set_ne hLt hxLt (Ne.symm hx)]
          · rw [Array.getElem?_eq_none (by simpa using hxLt), Array.getElem?_eq_none (by omega)]
        · cases hOne
      obtain ⟨hSz, hOut, hIn⟩ := ih hWr
      refine ⟨hSz.trans hStep.2.1, fun x hx => ?_, fun i hi => ?_⟩
      · have hOut1 : x < base + headerBytes + (idx + 1) ∨
            base + headerBytes + (idx + 1) + bs.length ≤ x := by
          simp only [List.length_cons] at hx; omega
        rw [hOut x hOut1, hStep.2.2.2 x (by simp only [List.length_cons] at hx; omega)]
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [hOut (base + headerBytes + idx) (Or.inl (by omega)), hStep.2.2.1]
        | succ i' =>
          simp only [List.getElem_cons_succ]
          have hIdx : base + headerBytes + idx + (i' + 1) = base + headerBytes + (idx + 1) + i' := by omega
          rw [hIdx]
          exact hIn i' (by simp only [List.length_cons] at hi; omega)

/-- Bump-allocation `StoreView` refinement for `String.Pos.Raw.extract`: when
`s.released.takeExact (align8 (32 + out.utf8ByteSize)) = none` and `allocateString` succeeds
on the hosted heap (with memory room), `writeHeader32Aux2` + `copyMemBytes` produces the
EXACT hosted `MemoryState` bytes and preserves `StoreView start g` and `ZeroTail`! -/
theorem extract_storeView_bump {start g : Nat} {a : Store Host} {b : Store Unit}
    {s' : MemoryState} {addrW : Word32} {ws : Word32} {s : String} {bp ep : Nat}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroAbove : ZeroTail b)
    (hStr : StringAt b.mem ws s)
    (hSrcBelow : (UInt32.ofNat ws.value).toNat + headerBytes + s.utf8ByteSize ≤
      a.host.runtime.heap.heapCursor)
    (hFits : a.host.runtime.heap.heapCursor +
      align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) < UInt32.size)
    (hAllocS : allocateString a.host.runtime.heap (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩) = .ok (s', addrW))
    (hHere1 : AtFrontier
      (bumped b g (a.host.runtime.heap.heapCursor +
        align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize))) g
      (a.host.runtime.heap.heapCursor +
        align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize)))
    (hLists1 : FreeLists
      (bumped b g (a.host.runtime.heap.heapCursor +
        align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize))).mem
      (a.host.runtime.heap.heapCursor +
        align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize))
      a.host.runtime.heap.released) :
    let out := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
    let bytes := align8 (headerBytes + out.utf8ByteSize)
    let frontier := a.host.runtime.heap.heapCursor
    let b1 := bumped b g (frontier + bytes)
    let mHdr := writeHeader32Aux2 b1.mem (UInt32.ofNat frontier) ObjectKind.string.code
      stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) 0 (UInt32.ofNat bytes)
    let mem2 := if out.utf8ByteSize = 0 then mHdr
      else copyMemBytes mHdr (UInt32.ofNat headerBytes + UInt32.ofNat frontier)
        (fun i => mHdr.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
        out.utf8ByteSize
    addrW.value = frontier ∧
    s'.memory.size % wasmPageBytes = 0 ∧
    ZeroTail { b1 with mem := mem2 } ∧
    StoreView start g (setHeap a s' a.host.runtime.heap.released) { b1 with mem := mem2 } := by
  set out := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
  set bytes := align8 (headerBytes + out.utf8ByteSize)
  set frontier := a.host.runtime.heap.heapCursor
  set b1 := bumped b g (frontier + bytes)
  set mHdr := writeHeader32Aux2 b1.mem (UInt32.ofNat frontier) ObjectKind.string.code
    stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) 0 (UInt32.ofNat bytes)
  set mem2 := if out.utf8ByteSize = 0 then mHdr
    else copyMemBytes mHdr (UInt32.ofNat headerBytes + UInt32.ofNat frontier)
      (fun i => mHdr.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
      out.utf8ByteSize
  rw [allocateString_eq (allocateString_small hAllocS)] at hAllocS
  dsimp only at hAllocS
  cases hCnt : checkedPayloadCount a.host.runtime.heap (stringUtf8Bytes out).length
      "string UTF-8 byte count" (stringUtf8Bytes out).length with
  | error e => rw [hCnt] at hAllocS; simp [Bind.bind, Except.bind] at hAllocS
  | ok bc =>
    rw [hCnt] at hAllocS; simp only [Bind.bind, Except.bind] at hAllocS
    cases hObj : a.host.runtime.heap.allocateObject .string (stringUtf8Bytes out).length false
        stringUtf8Marker bc with
    | error e => rw [hObj] at hAllocS; simp [liftMemory] at hAllocS
    | ok pair =>
      obtain ⟨sMid, addr'⟩ := pair
      rw [hObj] at hAllocS; simp only [liftMemory] at hAllocS
      cases hWr : writeStringBytes sMid.memory addr'.value 0 (stringUtf8Bytes out) with
      | error e => rw [hWr] at hAllocS; cases hAllocS
      | ok memS =>
        rw [hWr] at hAllocS; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAllocS
        obtain ⟨rfl, rfl⟩ := hAllocS
        have hOutBytesLen : (stringUtf8Bytes out).length = out.utf8ByteSize := utf8ByteSize_eq_toList_length out
        have hBcEq : bc = UInt32.ofNat out.utf8ByteSize := by
          unfold checkedPayloadCount uint32Field at hCnt
          split at hCnt
          · simp only [Except.mapError, Except.ok.injEq] at hCnt; rw [← hCnt, hOutBytesLen]
          · simp only [Except.mapError] at hCnt; cases hCnt
        subst hBcEq
        have hAddrEq : addr'.value = frontier := hInvS.allocateObject_address hObj
        -- Unpack `allocateObject` into `allocate` + `Header.write`
        unfold MemoryState.allocateObject at hObj
        dsimp only at hObj
        rw [hOutBytesLen] at hObj
        cases hAllocRaw : a.host.runtime.heap.allocate bytes with
        | error e => rw [hAllocRaw] at hObj; cases hObj
        | ok pairA =>
          obtain ⟨sAlloc, addrA⟩ := pairA
          rw [hAllocRaw] at hObj; simp only [Bind.bind, Except.bind] at hObj
          cases hHdrWr : (Header.forAllocation .string bytes false stringUtf8Marker
              (UInt32.ofNat out.utf8ByteSize) 0 0).write sAlloc.memory addrA with
          | error e => rw [hHdrWr] at hObj; cases hObj
          | ok memH =>
            rw [hHdrWr] at hObj; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObj
            obtain ⟨rfl, rfl⟩ := hObj
            -- Unpack `MemoryState.allocate`
            have hAlignFront : align8 frontier = frontier := by
              have hA := hInvS.cursorAligned
              have hT : target.heapAlignment = 8 := rfl
              rw [hT] at hA; unfold align8; omega
            have hAlignBytes : align8 bytes = bytes := by unfold bytes align8; omega
            have hAllocFacts : sAlloc.heapCursor = frontier + bytes ∧
                sAlloc.memory = a.host.runtime.heap.memory.growToFit (frontier + bytes) := by
              unfold MemoryState.allocate at hAllocRaw
              dsimp only at hAllocRaw
              rw [hAlignFront, hAlignBytes] at hAllocRaw
              split at hAllocRaw
              · cases hAllocRaw
              · split at hAllocRaw
                · cases hAllocRaw
                · cases hW : Word32.ofNat? frontier with
                  | none => rw [hW] at hAllocRaw; cases hAllocRaw
                  | some aw =>
                    rw [hW] at hAllocRaw
                    by_cases hCls : aw.classify = ObjectWordClass.heap
                    · simp only [hCls, ↓reduceIte, pure, Except.pure,
                        Except.ok.injEq, Prod.mk.injEq] at hAllocRaw
                      obtain ⟨hS, _⟩ := hAllocRaw
                      rw [← hS]; exact ⟨rfl, rfl⟩
                    · simp only [hCls, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                        Bind.bind, Except.bind] at hAllocRaw; cases hAllocRaw
            obtain ⟨hCurAlloc, hMemAlloc⟩ := hAllocFacts
            have hWrFacts := writeStringBytes_facts hWr
            have hHdrFacts := writeUInt32s_facts hHdrWr
            have hAligned : bytes % 8 = 0 := by unfold bytes align8; omega
            have hB : headerBytes = 32 := rfl
            have hU32 : UInt32.size = 4294967296 := rfl
            have hAlignGe : headerBytes + out.utf8ByteSize ≤ bytes := by unfold bytes align8; omega
            have hFrontToNat : (UInt32.ofNat frontier).toNat = frontier :=
              UInt32.toNat_ofNat_of_lt' (by omega)
            have hDstToNat : (UInt32.ofNat headerBytes + UInt32.ofNat frontier).toNat = frontier + headerBytes := by
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
                hFrontToNat, Nat.mod_eq_of_lt (by omega)]; omega
            have hDstFitU32 : (UInt32.ofNat headerBytes + UInt32.ofNat frontier).toNat + out.utf8ByteSize ≤ UInt32.size := by
              rw [hDstToNat]; omega
            have hMem2Pages : mem2.pages = b1.mem.pages := by
              dsimp only [mem2]; split
              · exact writeHeader32Aux2_pages ..
              · rw [copyMemBytes_pages, writeHeader32Aux2_pages]
            have hMem2Out : ∀ x, x < frontier ∨ frontier + bytes ≤ x → mem2.bytes x = b.mem.bytes x := by
              intro x hx
              have hHdrOut : mHdr.bytes x = b1.mem.bytes x :=
                writeHeader32Aux2_outside b1.mem (by rw [hFrontToNat]; omega) (by rw [hFrontToNat]; omega)
              dsimp only [mem2]; split
              · exact hHdrOut
              · rw [copyMemBytes_outside mHdr hDstFitU32 (by rw [hDstToNat]; omega), hHdrOut]; rfl
            have hGrowSize : frontier + bytes ≤ sAlloc.memory.size := by
              rw [hMemAlloc]; unfold LinearMemory.growToFit; split
              · omega
              · simp only [Array.size_append, Array.size_replicate]; unfold wasmPageBytes; omega
            have hGrowBelow : ∀ x, x < frontier → sAlloc.memory[x]? = a.host.runtime.heap.memory[x]? := by
              intro x hx
              have hLtS : x < a.host.runtime.heap.memory.size := Nat.lt_of_lt_of_le hx hInvS.cursorInBounds
              rw [hMemAlloc]; unfold LinearMemory.growToFit; split
              · rfl
              · rw [Array.getElem?_append_left hLtS]
            have hGrowAbove : ∀ x, frontier ≤ x → x < sAlloc.memory.size → sAlloc.memory[x]? = some 0 := by
              intro x hGe hLt
              rw [hMemAlloc] at hLt ⊢
              by_cases hOld : x < a.host.runtime.heap.memory.size
              · unfold LinearMemory.growToFit; split
                · exact hInvS.unusedZero x hGe hOld
                · rw [Array.getElem?_append_left hOld]; exact hInvS.unusedZero x hGe hOld
              · unfold LinearMemory.growToFit at hLt ⊢
                split at hLt
                · omega
                · split
                  · omega
                  · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
                    simp only [Array.size_append, Array.size_replicate] at hLt
                    simp [show x - a.host.runtime.heap.memory.size <
                      (frontier + bytes - a.host.runtime.heap.memory.size + wasmPageBytes - 1) /
                        wasmPageBytes * wasmPageBytes by omega]
            have hBelow' : ∀ x, x < frontier → memS[x]? = a.host.runtime.heap.memory[x]? := by
              intro x hx
              rw [hWrFacts.2.1 x (Or.inl (by omega)), hHdrFacts.2.1 x (Or.inl (by omega)), hGrowBelow x hx]
            have hAbove' : ∀ x, frontier + bytes ≤ x → x < memS.size → memS[x]? = some 0 := by
              intro x hGe hLt
              have hLtA : x < sAlloc.memory.size := by rw [hWrFacts.1, hHdrFacts.1] at hLt; exact hLt
              rw [hWrFacts.2.1 x (Or.inr (by rw [hOutBytesLen]; omega)),
                hHdrFacts.2.1 x (Or.inr (by simp [Header.words, Header.forAllocation]; omega)),
                hGrowAbove x (by omega) hLtA]
            obtain ⟨hdrS, hSH⟩ := hStr
            have hSpec := extractSliceBounds_spec s bp ep
            dsimp only at hSpec
            obtain ⟨hSpecLen, hSpecPos, hSpecByte⟩ := hSpec
            have hIn' : ∀ off, off < bytes → memS[frontier + off]? = some (mem2.bytes (frontier + off)) := by
              intro off hoff
              by_cases hInHdr : off < headerBytes
              · have hJ : off / 4 < 8 := by omega
                have hR : off % 4 < 4 := by omega
                have hOffSplit : frontier + off = frontier + 4 * (off / 4) + (off % 4) := by omega
                rw [hWrFacts.2.1 (frontier + off) (Or.inl (by omega)), hOffSplit]
                have hH := hHdrFacts.2.2 (off / 4) (by simp [Header.words, Header.forAllocation]; exact hJ) (off % 4) hR
                rw [hAddrEq] at hH
                rw [hH]
                have hM2 : mem2.bytes (frontier + 4 * (off / 4) + off % 4) =
                    mHdr.bytes (frontier + 4 * (off / 4) + off % 4) := by
                  dsimp only [mem2]; split
                  · rfl
                  · exact copyMemBytes_outside mHdr hDstFitU32 (Or.inl (by rw [hDstToNat]; omega))
                rw [hM2]
                have hW := writeHeader32Aux2_inside b1.mem (addr := UInt32.ofNat frontier)
                  (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker)
                  (aux1 := UInt32.ofNat out.utf8ByteSize) (aux2 := 0) (allocBytes := UInt32.ofNat bytes)
                  (by rw [hFrontToNat]; omega) hJ hR
                rw [hFrontToNat] at hW
                rw [hW]
                have hHdrWords : (Header.forAllocation .string bytes false stringUtf8Marker
                    (UInt32.ofNat out.utf8ByteSize) 0 0).words =
                    [ObjectKind.string.code, liveFlag, 1, UInt32.ofNat bytes,
                      stringUtf8Marker, UInt32.ofNat out.utf8ByteSize, 0, 0] := by
                  simp [Header.words, Header.forAllocation, Header.flags, liveFlag]
                simp [hHdrWords]
              · by_cases hInPay : off < headerBytes + out.utf8ByteSize
                · have hPosOut : 0 < out.utf8ByteSize := by omega
                  have hI : off - headerBytes < out.utf8ByteSize := by omega
                  have hWrB := hWrFacts.2.2 (off - headerBytes) (by rw [hOutBytesLen]; exact hI)
                  rw [hAddrEq, Nat.add_zero, show frontier + headerBytes + (off - headerBytes) = frontier + off by omega] at hWrB
                  rw [hWrB]
                  dsimp only [mem2]
                  rw [ite_eq_right (by omega : ¬ out.utf8ByteSize = 0)]
                  have hCp := copyMemBytes_inside mHdr
                    (dst := UInt32.ofNat headerBytes + UInt32.ofNat frontier)
                    (f := fun i => mHdr.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
                    (k := out.utf8ByteSize) (i := off - headerBytes) hDstFitU32 hI
                  rw [hDstToNat, show frontier + headerBytes + (off - headerBytes) = frontier + off by omega] at hCp
                  rw [hCp]
                  have hPosBnd : (extractSliceBounds s bp ep).2 > 0 := by
                    change out.utf8ByteSize = (extractSliceBounds s bp ep).2 at hSpecLen
                    omega
                  have ⟨hStEq, hBpPlusLe⟩ := hSpecPos hPosBnd
                  change out.utf8ByteSize = (extractSliceBounds s bp ep).2 at hSpecLen
                  rw [← hSpecLen] at hBpPlusLe
                  have hSrcLtFront : (UInt32.ofNat ws.value).toNat + headerBytes + bp + (off - headerBytes) < frontier := by
                    dsimp only [frontier]; omega
                  rw [writeHeader32Aux2_outside b1.mem (by rw [hFrontToNat]; omega) (Or.inl (by rw [hFrontToNat]; exact hSrcLtFront))]
                  have hB1 : b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + (off - headerBytes)) =
                      b.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + (off - headerBytes)) := rfl
                  rw [hB1, show (UInt32.ofNat ws.value).toNat + headerBytes + bp + (off - headerBytes) =
                      (UInt32.ofNat ws.value).toNat + headerBytes + (bp + (off - headerBytes)) by omega]
                  rw [hSH.byteAt (bp + (off - headerBytes)) (by omega)]
                  have hB := hSpecByte (off - headerBytes) (by omega)
                  rw [hStEq] at hB
                  have hIdxS : bp + (off - headerBytes) < s.toByteArray.data.size := by
                    have hSz : s.toByteArray.data.size = s.utf8ByteSize := String.size_toByteArray (s := s)
                    omega
                  have hIdxO : off - headerBytes < out.toByteArray.data.size := by
                    have hSz : out.toByteArray.data.size = out.utf8ByteSize := String.size_toByteArray (s := out)
                    omega
                  rw [Array.getElem?_eq_getElem hIdxO, Array.getElem?_eq_getElem hIdxS] at hB
                  have hEqByte := Option.some.inj hB
                  rw [← hEqByte]
                  simp [stringUtf8Bytes_eq_toByteArray]
                · -- Padding bytes in `[headerBytes + out.utf8ByteSize, bytes)` are all `0`!
                  rw [hWrFacts.2.1 (frontier + off) (Or.inr (by rw [hOutBytesLen]; omega)),
                    hHdrFacts.2.1 (frontier + off) (Or.inr (by simp [Header.words, Header.forAllocation]; omega)),
                    hGrowAbove (frontier + off) (by omega) (by omega)]
                  dsimp only [mem2]
                  have hZeroPad : mHdr.bytes (frontier + off) = 0 := by
                    rw [writeHeader32Aux2_outside b1.mem (by rw [hFrontToNat]; omega) (Or.inr (by rw [hFrontToNat]; omega))]
                    have hB1 : b1.mem.bytes (frontier + off) = b.mem.bytes (frontier + off) := rfl
                    rw [hB1]
                    by_cases hOld : frontier + off < b.mem.pages * wasmPageBytes
                    · obtain ⟨t0, hRel0, hMir0⟩ := sv.memory
                      have hLtT0 : frontier + off < t0.memory.size := by rwa [hRel0.size_eq]
                      have hZ0 := hMir0.frontier.unusedZero (frontier + off) (by rw [hMir0.cursor]; omega) hLtT0
                      rw [Array.getElem?_eq_getElem hLtT0] at hZ0
                      rw [hRel0.byte_eq _ hLtT0]; exact Option.some.inj hZ0
                    · exact hZeroAbove _ (by omega)
                  split
                  · exact congrArg some hZeroPad.symm
                  · rw [copyMemBytes_outside mHdr hDstFitU32 (Or.inr (by rw [hDstToNat]; omega)), hZeroPad]
            have hSv := storeView_after_block_bump
              (s' := { memory := memS, heapCursor := sAlloc.heapCursor, released := sAlloc.released })
              sv hBase hStartLe hInvS hPageAligned hZeroAbove
              hAligned hFits hHere1 hLists1 hMem2Pages hMem2Out hCurAlloc
              (by rw [hWrFacts.1, hHdrFacts.1, hMemAlloc]) hBelow' hAbove' hIn'
            exact ⟨hAddrEq, hSv.1, hSv.2.1, hSv.2.2⟩

end RawExtract

/-! ## Section 3: `ByteArray.emptyWithCapacity` execution, OOM, `CellRel`, and `StoreView` refinement -/

section ByteArrayEmptyWithCapacity

/-- `ResidentByteArray.emptyWithCapacityFunction` executes on ANY valid `Nat64At b.mem wc cap`
with `cap ≤ UInt32.size - 40` (covering both immediate and 1-limb heap natural capacities),
allocating `align8 (32 + cap)` bytes and initializing `aux0 = byteArrayMarker, aux1 = 0, aux2 = cap`. -/
theorem byteArrayEmptyWithCapacity_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx baAllocIdx allocIdx retypeIdx : Nat}
    {gf gBaAlloc gExp gRetype : Wasm.Function}
    {b b1 : Wasm.Store Unit} {wc : Word32} {cap : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hBaAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.emptyWithCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hBaAllocA : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc)
    (hBaAllocF : n.funcs[baAllocIdx]? = some gBaAlloc)
    (hExpA : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hRetypeA : FirTalos.function sm ResidentByteArray.retypeObjectFunction = .ok gRetype)
    (hRetypeF : n.funcs[retypeIdx]? = some gRetype)
    (hNat : Nat64At b.mem wc cap)
    (hCapFits : cap ≤ UInt32.size - (headerBytes + target.heapAlignment))
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (align8 (headerBytes + cap)))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hPages1 : 0 < b1.mem.pages)
    (hAddrIn : addr.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b (.i32 (UInt32.ofNat wc.value) :: tail)
      (fun b' out =>
        b' = { b1 with mem := (writeHeader32Aux2 b1.mem addr ObjectKind.byteArray.code
          ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
          (UInt32.ofNat (align8 (headerBytes + cap)))) } ∧
        out = .i32 addr :: tail) := by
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
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentByteArray.allocateName, baAllocIdx),
      (ResidentByteArray.retypeObjectName, retypeIdx)] hAdapt
      (by simp [hOomCall, hBaAllocCall, hRetypeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.emptyWithCapacityFunction]
  have hNR : gf.results.length = 1 := by simp [hSig.2.2, ResidentByteArray.emptyWithCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  let PostFn := FunctionBodyPost gf (.i32 (UInt32.ofNat wc.value) :: tail)
    (fun b' out =>
      b' = { b1 with mem := (writeHeader32Aux2 b1.mem addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap)))) } ∧
      out = .i32 addr :: tail)
  have hAfterCap :
      Wasm.wp n ([.const 0, .localGet 1, .call baAllocIdx, .call retypeIdx, .ret] ++
          FirTalos.functionTerminal sm ResidentByteArray.emptyWithCapacityFunction)
        PostFn b
        { params := [.i32 (UInt32.ofNat wc.value)],
          locals := [.i32 (UInt32.ofNat cap), .i32 0, .i32 0, .i32 0, .i32 0], values := [] } {} := by
    simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide,
      show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw (byteArrayAllocate_runs (tail := []) (size := 0) (cap := cap)
      hClosed hOomCall hExpCall hAllocCall hBaAllocA hBaAllocF hExpA hExpF
      (Nat.zero_le cap) hCapFits hAllocRun hAddrIn) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    have hPagesHdr : 0 < (writeHeader32Aux2 b1.mem addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap)))).pages := by
      rw [writeHeader32Aux2_pages]; exact hPages1
    refine Wasm.wp_call_tw (byteArrayRetypeObject_runs (tail := []) hClosed hRetypeA hRetypeF hPagesHdr) ?_
    rintro st' _ ⟨hSt', rfl⟩; subst st'
    simp only [Wasm.wp_ret_cons, PostFn, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨rfl, trivial⟩
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat wc.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wc.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
    List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rcases hNat with ⟨hLe, rfl⟩ | ⟨hGt, hLt64, hEven, hdr, hAt, hLive, hKind, hAlloc, hAux0, hAux1, hAux3, hPages, hLow, hHigh⟩
  · -- Immediate capacity branch
    have hOdd : (1 &&& UInt32.ofNat (Word32.encodeImmediate cap hLe).value) ≠ 0 := by
      rw [UInt32.and_comm, Word32.encodeImmediate_and_one]; decide
    have hShr : UInt32.ofNat (Word32.encodeImmediate cap hLe).value >>> (1 % 32) = UInt32.ofNat cap := by
      rw [show (1 : UInt32) % 32 = 1 by decide]
      exact Word32.encodeImmediate_shr_one cap hLe
    rw [ite_eq_left hOdd]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
      List.length_cons, List.length_nil, show 0 < 1 by decide,
      show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.set_cons_zero, hShr]
    simp only [Wasm.wp_nil]
    simpa only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterCap
  · -- 1-limb canonical heap natural branch (`maxImmediatePayload < cap ≤ UInt32.size - 40`)
    set a := UInt32.ofNat wc.value
    have hBit0 : (1 &&& a) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using wc.isLt)]
      change 1 &&& wc.value = 0; rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
    rw [ite_eq_right (by simp [hBit0])]
    have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
      have hBase := hLive.base; have hHB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
      rw [UInt32.lt_iff_toNat_lt, hHB]; omega
    have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& a) = 0 := by
      rw [UInt32.and_comm]; exact hLive.aligned
    have hW0 : hdr.words[0]? = some hdr.kind.code := rfl
    have hW1 : hdr.words[1]? = some hdr.flags := rfl
    have hW2 : hdr.words[2]? = some hdr.refCount := rfl
    have hW3 : hdr.words[3]? = some hdr.allocationBytes := rfl
    have hW4 : hdr.words[4]? = some hdr.aux0 := rfl
    have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
    have hW7 : hdr.words[7]? = some hdr.aux3 := rfl
    have hKindCode : hdr.kind.code = ObjectKind.natural.code := congrArg ObjectKind.code hKind
    have hCapLtU32 : cap < UInt32.size := by omega
    have hDivZ : cap / UInt32.size = 0 := Nat.div_eq_of_lt hCapLtU32
    have hModEq : cap % UInt32.size = cap := Nat.mod_eq_of_lt hCapLtU32
    have hInLo : ¬ (a.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
      have hHB : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
      unfold wasmPageBytes naturalLimbBytes at hPages; rw [hHB]; omega
    have hInHi : ¬ (a.toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 > b.mem.pages * 65536) := by
      have hHB : (UInt32.ofNat (headerBytes + 4)).toNat = headerBytes + 4 := by decide
      unfold wasmPageBytes naturalLimbBytes at hPages; rw [hHB]; omega
    have hGtImmU32 : UInt32.ofNat maxImmediatePayload < UInt32.ofNat cap := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide : maxImmediatePayload < UInt32.size),
        UInt32.toNat_ofNat_of_lt' hCapLtU32]
      exact hGt
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
      show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, ite_eq_right hNotLtBase]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons,
      List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hAligned]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 1) hAt rfl hW1 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    have hAfterRC : ∀ (Q : Wasm.Continuation Unit → Prop),
        Q (.Fallthrough b
          { params := [.i32 a],
            locals := [.i32 (UInt32.ofNat cap), .i32 0, .i32 0, .i32 0, .i32 0],
            values := [] }) →
        Wasm.wp n [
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
              [.call oomIdx]]
          Q b { params := [.i32 a], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } {} := by
      intro Q hQ
      refine wp_field_eq (i := 0) hAt rfl hW0 ?_
      simp only [hKindCode, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 4) hAt rfl hW4 ?_
      simp only [hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 7) hAt rfl hW7 ?_
      rw [hAux3]; refine wp_when_eq ?_
      refine wp_field_eq (i := 5) hAt rfl hW5 ?_
      simp only [hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons, show (1 : UInt32) ≠ 0 by decide, ↓reduceIte]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 5) hAt rfl hW5 ?_
      simp only [hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 3) hAt rfl hW3 ?_
      simp only [hAlloc, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, ite_eq_right hInHi, hHigh, hDivZ]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_ltU_cons, Wasm.wp_eq_cons,
        List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero,
        ite_eq_right hInLo, hLow, hModEq, hGtImmU32, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
        Wasm.Locals.set?, List.length_cons, List.length_nil, show 0 < 1 by decide,
        show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.set_cons_zero, ite_eq_right hInLo, hLow, hModEq, Wasm.wp_nil]
      exact hQ
    cases hp : hdr.persistent
    · have hF : hdr.flags = liveFlag := by unfold Header.flags; rw [hLive.live, hp]; decide
      have hRcNe : hdr.refCount ≠ 0 := by
        intro hZ; have := hLive.count.mpr hZ; rw [hp] at this; cases this
      simp only [hF, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 2) hAt rfl hW2 ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hRcNe, ↓reduceIte]
      refine wp_when_eq ?_
      simp only [Wasm.wp_nil]
      refine hAfterRC _ ?_
      simpa only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterCap
    · have hF : hdr.flags = persistentFlag + liveFlag := by unfold Header.flags; rw [hLive.live, hp]; decide
      have hFNe : hdr.flags ≠ liveFlag := by rw [hF]; decide
      have hRcZ : hdr.refCount = 0 := hLive.count.mp hp
      simp only [hFNe, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 1) hAt rfl hW1 ?_
      simp only [hF, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 2) hAt rfl hW2 ?_
      rw [hRcZ]; refine wp_when_eq ?_
      simp only [Wasm.wp_nil]
      refine hAfterRC _ ?_
      simpa only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get] using hAfterCap

/-- Clean marked OOM trap of `ResidentByteArray.emptyWithCapacityFunction` for ALL oversized
valid natural capacities (`cap > UInt32.size - 40`), including BOTH 1-limb capacities
(`UInt32.size - 40 < cap < 2^32` and `2^32 ≤ cap < 2^64`) AND multi-limb capacities (`cap ≥ 2^64`)!
Unlike the 5 `String.Pos.Raw.*` helpers, `ByteArray.emptyWithCapacity` handles multi-limb
capacities cleanly through `ResidentAllocator.oomTrapName` (setting `oomFrontierMark`). -/
theorem byteArrayEmptyWithCapacity_oom_large_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx expIdx baAllocIdx allocIdx retypeIdx g : Nat}
    {gf gBaAlloc gOom : Wasm.Function}
    {b : Wasm.Store Unit} {wc : Word32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hBaAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (hRetypeCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx)
    (hAdapt : FirTalos.function sm ResidentByteArray.emptyWithCapacityFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hBaAllocA : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc)
    (hBaAllocF : n.funcs[baAllocIdx]? = some gBaAlloc)
    (hOomA : FirTalos.function sm (ResidentAllocator.oomTrapFunction g) = .ok gOom)
    (hOomF : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hOversized :
      (∃ cap, Nat64At b.mem wc cap ∧ UInt32.size - (headerBytes + target.heapAlignment) < cap) ∨
      (wc.value % 2 = 0 ∧ ∃ hdr : Header,
        HeaderAt b.mem (UInt32.ofNat wc.value) hdr ∧ LiveHeader (UInt32.ofNat wc.value) hdr ∧
        hdr.kind = .natural ∧ hdr.aux0 = bigNaturalMarker ∧ hdr.aux3 = 0 ∧ 2 ≤ hdr.aux1.toNat)) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b (.i32 (UInt32.ofNat wc.value) :: tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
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
      (ResidentAllocator.oomTrapName, oomIdx),
      (ResidentByteArray.allocateName, baAllocIdx),
      (ResidentByteArray.retypeObjectName, retypeIdx)] hAdapt
      (by simp [hOomCall, hBaAllocCall, hRetypeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 1 := by simp [Wasm.Function.numParams, hSig.1, ResidentByteArray.emptyWithCapacityFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hSig.2.1]; rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hOomTrap := oomTrap_traps hClosed hOomA hOomF
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals ((.i32 (UInt32.ofNat wc.value) :: tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wc.value)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  set a := UInt32.ofNat wc.value
  have hPrefix : ∀ (hdr : Header),
      wc.value % 2 = 0 → HeaderAt b.mem a hdr → LiveHeader a hdr →
      hdr.kind = .natural → hdr.aux0 = bigNaturalMarker → hdr.aux3 = 0 → hdr.aux1 ≠ 0 →
      (∀ (Q : Wasm.Continuation Unit → Prop),
        (∀ st' s',
          Wasm.wp n ([.const 0, .localGet 1, .call baAllocIdx, .call retypeIdx, .ret] ++
              FirTalos.functionTerminal sm ResidentByteArray.emptyWithCapacityFunction)
            (fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
            st' { params := s'.params, locals := s'.locals, values := [] } {} →
          Q (.Fallthrough st' s')) →
        Q (.Trap (setFrontierStore b g oomFrontierMark) "unreachable") →
        Wasm.wp n [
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
              [.call oomIdx]]
          Q b { params := [.i32 a], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } {}) →
      Wasm.wp n (
        [.localGet 0, .const 1, .and, .iff 0 0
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
        FirTalos.functionTerminal sm ResidentByteArray.emptyWithCapacityFunction)
        (fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable") b
        { params := [.i32 a], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } {} := by
    intro hdr hEven hAt hLive hKind hAux0 hAux3 hAux1Ne hCont
    have hBit0 : (1 &&& a) = 0 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using wc.isLt)]
      change 1 &&& wc.value = 0; rw [Nat.and_comm, Nat.and_one_is_mod]; exact hEven
    have hNotLtBase : ¬ (a < UInt32.ofNat heapBase) := by
      have hBase := hLive.base; have hHB : (UInt32.ofNat heapBase).toNat = heapBase := by decide
      rw [UInt32.lt_iff_toNat_lt, hHB]; omega
    have hAligned : (UInt32.ofNat (target.heapAlignment - 1) &&& a) = 0 := by
      rw [UInt32.and_comm]; exact hLive.aligned
    have hW0 : hdr.words[0]? = some hdr.kind.code := rfl
    have hW1 : hdr.words[1]? = some hdr.flags := rfl
    have hW2 : hdr.words[2]? = some hdr.refCount := rfl
    have hW4 : hdr.words[4]? = some hdr.aux0 := rfl
    have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
    have hW7 : hdr.words[7]? = some hdr.aux3 := rfl
    have hKindCode : hdr.kind.code = ObjectKind.natural.code := congrArg ObjectKind.code hKind
    have hRest : ∀ (Q : Wasm.Continuation Unit → Prop),
        (∀ st' s',
          Wasm.wp n ([.const 0, .localGet 1, .call baAllocIdx, .call retypeIdx, .ret] ++
              FirTalos.functionTerminal sm ResidentByteArray.emptyWithCapacityFunction)
            (fun c => c = .Trap (setFrontierStore b g oomFrontierMark) "unreachable")
            st' { params := s'.params, locals := s'.locals, values := [] } {} →
          Q (.Fallthrough st' s')) →
        Q (.Trap (setFrontierStore b g oomFrontierMark) "unreachable") →
        Wasm.wp n [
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
            [.call oomIdx]]
        Q b { params := [.i32 a], locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } {} := by
      intro Q hQF hQT
      refine wp_field_eq (i := 0) hAt rfl hW0 ?_
      simp only [hKindCode, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 4) hAt rfl hW4 ?_
      simp only [hAux0, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 7) hAt rfl hW7 ?_
      rw [hAux3]; refine wp_when_eq ?_
      refine wp_field_eq (i := 5) hAt rfl hW5 ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hAux1Ne, ↓reduceIte]
      refine wp_when_eq (hCont Q hQF hQT)
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      Wasm.wp_and_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
      List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp [hBit0])]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
      show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, ite_eq_right hNotLtBase]
    refine wp_when_eq ?_
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_and_cons,
      List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero, hAligned]
    refine wp_when_eq ?_
    refine wp_field_eq (i := 1) hAt rfl hW1 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
    cases hp : hdr.persistent
    · have hF : hdr.flags = liveFlag := by unfold Header.flags; rw [hLive.live, hp]; decide
      have hRcNe : hdr.refCount ≠ 0 := by
        intro hZ; have := hLive.count.mpr hZ; rw [hp] at this; cases this
      simp only [hF, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 2) hAt rfl hW2 ?_
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hRcNe, ↓reduceIte]
      refine wp_when_eq ?_; simp only [Wasm.wp_nil]
      exact hRest _ (fun st' s' hW => by
        simpa only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get] using hW) rfl
    · have hF : hdr.flags = persistentFlag + liveFlag := by unfold Header.flags; rw [hLive.live, hp]; decide
      have hFNe : hdr.flags ≠ liveFlag := by rw [hF]; decide
      have hRcZ : hdr.refCount = 0 := hLive.count.mp hp
      simp only [hFNe, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 1) hAt rfl hW1 ?_
      simp only [hF, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      refine wp_field_eq (i := 2) hAt rfl hW2 ?_
      rw [hRcZ]; refine wp_when_eq ?_; simp only [Wasm.wp_nil]
      exact hRest _ (fun st' s' hW => by
        simpa only [List.cons_append, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get] using hW) rfl
  rcases hOversized with ⟨cap, hNat, hCapBig⟩ | ⟨hEven, hdr, hAt, hLive, hKind, hAux0, hAux3, hLimbsGe2⟩
  · rcases hNat with ⟨hLe, _⟩ | ⟨hGt, hLt64, hEven, hdr, hAt, hLive, hKind, hAlloc, hAux0, hAux1, hAux3, hPages, hLow, hHigh⟩
    · unfold maxImmediatePayload at hLe; omega
    · refine hPrefix hdr hEven hAt hLive hKind hAux0 hAux3 (by rw [hAux1]; decide) (fun Q hQF hQT => ?_)
      have hW3 : hdr.words[3]? = some hdr.allocationBytes := rfl
      have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
      have hInLo : ¬ (a.toNat + (UInt32.ofNat headerBytes).toNat + 4 > b.mem.pages * 65536) := by
        have hHB : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
        dsimp only [a]; unfold wasmPageBytes naturalLimbBytes at hPages; rw [hHB]; omega
      have hInHi : ¬ (a.toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 > b.mem.pages * 65536) := by
        have hHB : (UInt32.ofNat (headerBytes + 4)).toNat = headerBytes + 4 := by decide
        dsimp only [a]; unfold wasmPageBytes naturalLimbBytes at hPages; rw [hHB]; omega
      have hHighA : b.mem.read32 (a + UInt32.ofNat (headerBytes + 4)) = UInt32.ofNat (cap / UInt32.size) := hHigh
      have hLowA : b.mem.read32 (a + UInt32.ofNat headerBytes) = UInt32.ofNat (cap % UInt32.size) := hLow
      refine wp_field_eq (i := 5) hAt rfl hW5 ?_
      simp only [hAux1, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
      apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine wp_field_eq (i := 3) hAt rfl hW3 ?_
      simp only [hAlloc, Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide]
      refine wp_when_eq ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte,
        List.getElem?_cons_zero, ite_eq_right hInHi, hHighA]
      by_cases hCapLtU32 : cap < UInt32.size
      · -- Case 1: `UInt32.size - 40 < cap < 2^32` → passes decode, OOM-traps inside `ResidentByteArray.allocateFunction`!
        have hDivZ : cap / UInt32.size = 0 := Nat.div_eq_of_lt hCapLtU32
        have hModEq : cap % UInt32.size = cap := Nat.mod_eq_of_lt hCapLtU32
        have hGtImmU32 : UInt32.ofNat maxImmediatePayload < UInt32.ofNat cap := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide : maxImmediatePayload < UInt32.size),
            UInt32.toNat_ofNat_of_lt' hCapLtU32]; exact hGt
        simp only [hDivZ]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_left (by decide)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons,
          Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_ltU_cons, Wasm.wp_eq_cons,
          List.length_cons, List.length_nil, show 0 < 1 by decide, ↓reduceIte, List.getElem?_cons_zero,
          ite_eq_right hInLo, hLowA, hModEq, hGtImmU32, show (1 : UInt32) ≠ 0 by decide]
        refine wp_when_eq ?_
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons, Wasm.wp_localSet_cons,
          Wasm.Locals.set?, List.length_cons, List.length_nil, show 0 < 1 by decide,
          show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide, show 1 - 1 = 0 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.set_cons_zero, ite_eq_right hInLo, hLowA, hModEq]
        simp only [Wasm.wp_nil]
        refine hQF _ _ ?_
        simp only [List.cons_append, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 5 by decide,
          show 1 - 1 = 0 by decide, ↓reduceIte, List.getElem?_cons_zero]
        exact wp_call_trap (byteArrayAllocate_oom_cap_runs (tail := []) (size := 0) (cap := cap)
          hClosed hOomCall hExpCall hAllocCall hBaAllocA hBaAllocF hOomA hOomF hGlobal
          (Nat.zero_le cap) hCapBig hCapLtU32) rfl
      · -- Case 2: `2^32 ≤ cap < 2^64` → high word ≠ 0 → OOM-traps directly in `decodeRequestedCapacity`!
        have hHighNz : UInt32.ofNat (cap / UInt32.size) ≠ 0 := by
          intro hZ
          have := nat_lt_u32_of_div_u32_zero hLt64 hZ
          exact hCapLtU32 this
        simp only [hHighNz, ↓reduceIte]
        apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
        exact wp_call_trap hOomTrap hQT
  · -- Case 3: Multi-limb `cap ≥ 2^64` (`aux1 ≥ 2`) → `aux1 ≠ 1` → OOM-traps directly in `decodeRequestedCapacity`!
    have hAux1Ne0 : hdr.aux1 ≠ 0 := by
      intro hZ; have := congrArg UInt32.toNat hZ; change hdr.aux1.toNat = 0 at this; omega
    have hAux1Ne1 : hdr.aux1 ≠ 1 := by
      intro hZ; have := congrArg UInt32.toNat hZ; change hdr.aux1.toNat = 1 at this; omega
    refine hPrefix hdr hEven hAt hLive hKind hAux0 hAux3 hAux1Ne0 (fun Q _ hQT => ?_)
    have hW5 : hdr.words[5]? = some hdr.aux1 := rfl
    refine wp_field_eq (i := 5) hAt rfl hW5 ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, hAux1Ne1, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    exact wp_call_trap hOomTrap hQT

/-- Bump-allocation `StoreView` refinement for `ByteArray.emptyWithCapacity 0`:
matches `Fir.Compiler.Primitives.allocateByteArray s ByteArray.empty` (`leafHost`) bit-for-bit
and preserves `StoreView start g` and `ZeroTail`! -/
theorem byteArrayEmptyWithCapacity_storeView_zero_bump {start g : Nat} {a : Store Host} {b : Store Unit}
    {s' : MemoryState} {addrW : Word32}
    (sv : StoreView start g a b)
    (hBase : heapBase ≤ a.host.runtime.heap.heapCursor)
    (hStartLe : start ≤ a.host.runtime.heap.heapCursor)
    (hInvS : a.host.runtime.heap.FrontierInvariant)
    (hPageAligned : a.host.runtime.heap.memory.size % wasmPageBytes = 0)
    (hZeroAbove : ZeroTail b)
    (hFits : a.host.runtime.heap.heapCursor + headerBytes < UInt32.size)
    (hAllocS : allocateByteArray a.host.runtime.heap ByteArray.empty = .ok (s', addrW))
    (hHere1 : AtFrontier (bumped b g (a.host.runtime.heap.heapCursor + headerBytes)) g
      (a.host.runtime.heap.heapCursor + headerBytes))
    (hLists1 : FreeLists (bumped b g (a.host.runtime.heap.heapCursor + headerBytes)).mem
      (a.host.runtime.heap.heapCursor + headerBytes) a.host.runtime.heap.released) :
    let frontier := a.host.runtime.heap.heapCursor
    let b1 := bumped b g (frontier + headerBytes)
    let mem2 := writeHeader32Aux2 b1.mem (UInt32.ofNat frontier) ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker 0 0 (UInt32.ofNat headerBytes)
    addrW.value = frontier ∧
    s'.memory.size % wasmPageBytes = 0 ∧
    ZeroTail { b1 with mem := mem2 } ∧
    StoreView start g (setHeap a s' a.host.runtime.heap.released) { b1 with mem := mem2 } := by
  set frontier := a.host.runtime.heap.heapCursor
  set b1 := bumped b g (frontier + headerBytes)
  set mem2 := writeHeader32Aux2 b1.mem (UInt32.ofNat frontier) ObjectKind.byteArray.code
    ResidentByteArray.byteArrayMarker 0 0 (UInt32.ofNat headerBytes)
  unfold allocateByteArray at hAllocS
  have hEmptyLen : ByteArray.empty.data.toList = [] := rfl
  have hEmptySz : ByteArray.empty.size = 0 := rfl
  simp only [hEmptyLen, hEmptySz, List.length_nil, show containerExtent 0 = 0 from rfl] at hAllocS
  cases hObj : a.host.runtime.heap.allocateObject .byteArray 0 false
      ResidentContainerLayout.byteArrayMarker (UInt32.ofNat 0) (UInt32.ofNat 0) with
  | error e => rw [hObj] at hAllocS; simp [liftMemory, Bind.bind, Except.bind] at hAllocS
  | ok pair =>
    obtain ⟨sMid, addr'⟩ := pair
    rw [hObj] at hAllocS
    simp only [liftMemory, writeStringBytes, Bind.bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hAllocS
    obtain ⟨rfl, rfl⟩ := hAllocS
    have hAddrEq : addr'.value = frontier := hInvS.allocateObject_address hObj
    unfold MemoryState.allocateObject at hObj
    have hAlign32 : align8 (headerBytes + 0) = headerBytes := by decide
    dsimp only at hObj
    rw [hAlign32] at hObj
    cases hAllocRaw : a.host.runtime.heap.allocate headerBytes with
    | error e => rw [hAllocRaw] at hObj; cases hObj
    | ok pairA =>
      obtain ⟨sAlloc, addrA⟩ := pairA
      rw [hAllocRaw] at hObj; simp only [Bind.bind, Except.bind] at hObj
      cases hHdrWr : (Header.forAllocation .byteArray headerBytes false
          ResidentContainerLayout.byteArrayMarker (UInt32.ofNat 0) (UInt32.ofNat 0)).write sAlloc.memory addrA with
      | error e => rw [hHdrWr] at hObj; cases hObj
      | ok memH =>
        rw [hHdrWr] at hObj; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObj
        obtain ⟨rfl, rfl⟩ := hObj
        have hAlignFront : align8 frontier = frontier := by
          have hA := hInvS.cursorAligned
          have hT : target.heapAlignment = 8 := rfl
          rw [hT] at hA; unfold align8; omega
        have hAlignH : align8 headerBytes = headerBytes := by decide
        have hAllocFacts : sAlloc.heapCursor = frontier + headerBytes ∧
            sAlloc.memory = a.host.runtime.heap.memory.growToFit (frontier + headerBytes) := by
          unfold MemoryState.allocate at hAllocRaw
          dsimp only at hAllocRaw
          rw [hAlignFront, hAlignH] at hAllocRaw
          split at hAllocRaw
          · cases hAllocRaw
          · split at hAllocRaw
            · cases hAllocRaw
            · cases hW : Word32.ofNat? frontier with
              | none => rw [hW] at hAllocRaw; cases hAllocRaw
              | some aw =>
                rw [hW] at hAllocRaw
                by_cases hCls : aw.classify = ObjectWordClass.heap
                · simp only [hCls, ↓reduceIte, pure, Except.pure,
                    Except.ok.injEq, Prod.mk.injEq] at hAllocRaw
                  obtain ⟨hS, _⟩ := hAllocRaw
                  rw [← hS]; exact ⟨rfl, rfl⟩
                · simp only [hCls, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                    Bind.bind, Except.bind] at hAllocRaw; cases hAllocRaw
        obtain ⟨hCurAlloc, hMemAlloc⟩ := hAllocFacts
        have hHdrFacts := writeUInt32s_facts hHdrWr
        have hB : headerBytes = 32 := rfl
        have hFrontToNat : (UInt32.ofNat frontier).toNat = frontier :=
          UInt32.toNat_ofNat_of_lt' (by omega)
        have hBelow' : ∀ x, x < frontier → memH[x]? = a.host.runtime.heap.memory[x]? := by
          intro x hx
          have hLtS : x < a.host.runtime.heap.memory.size := Nat.lt_of_lt_of_le hx hInvS.cursorInBounds
          rw [hHdrFacts.2.1 x (Or.inl (by omega)), hMemAlloc]
          unfold LinearMemory.growToFit; split
          · rfl
          · rw [Array.getElem?_append_left hLtS]
        have hAbove' : ∀ x, frontier + headerBytes ≤ x → x < memH.size → memH[x]? = some 0 := by
          intro x hGe hLt
          have hLtA : x < sAlloc.memory.size := by rw [hHdrFacts.1] at hLt; exact hLt
          rw [hHdrFacts.2.1 x (Or.inr (by simp [Header.words, Header.forAllocation]; omega)), hMemAlloc]
          rw [hMemAlloc] at hLtA
          by_cases hOld : x < a.host.runtime.heap.memory.size
          · unfold LinearMemory.growToFit; split
            · exact hInvS.unusedZero x (by omega) hOld
            · rw [Array.getElem?_append_left hOld]; exact hInvS.unusedZero x (by omega) hOld
          · unfold LinearMemory.growToFit at hLtA ⊢
            split at hLtA
            · omega
            · split
              · omega
              · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
                simp only [Array.size_append, Array.size_replicate] at hLtA
                simp [show x - a.host.runtime.heap.memory.size <
                  (frontier + headerBytes - a.host.runtime.heap.memory.size + wasmPageBytes - 1) /
                    wasmPageBytes * wasmPageBytes by omega]
        have hIn' : ∀ off, off < headerBytes → memH[frontier + off]? = some (mem2.bytes (frontier + off)) := by
          intro off hoff
          have hJ : off / 4 < 8 := by unfold headerBytes at hoff; omega
          have hR : off % 4 < 4 := by omega
          have hOffSplit : frontier + off = frontier + 4 * (off / 4) + (off % 4) := by omega
          rw [hOffSplit]
          have hH := hHdrFacts.2.2 (off / 4) (by simp [Header.words, Header.forAllocation]; exact hJ) (off % 4) hR
          rw [hAddrEq] at hH; rw [hH]
          have hW := writeHeader32Aux2_inside b1.mem (addr := UInt32.ofNat frontier)
            (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
            (aux1 := 0) (aux2 := 0) (allocBytes := UInt32.ofNat headerBytes)
            (by rw [hFrontToNat]; omega) hJ hR
          rw [hFrontToNat] at hW; rw [hW]
          have hMarker : ResidentContainerLayout.byteArrayMarker = ResidentByteArray.byteArrayMarker := rfl
          have hHdrWords : (Header.forAllocation .byteArray headerBytes false
              ResidentContainerLayout.byteArrayMarker (UInt32.ofNat 0) (UInt32.ofNat 0)).words =
              [ObjectKind.byteArray.code, liveFlag, 1, UInt32.ofNat headerBytes,
                ResidentByteArray.byteArrayMarker, 0, 0, 0] := by
            simp [Header.words, Header.forAllocation, Header.flags, hMarker, liveFlag]
          have hElemEq : ∀ (l1 l2 : List UInt32) (hEq : l1 = l2) (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length),
              l1[k]'h1 = l2[k]'h2 := fun _ _ h _ _ _ => by subst h; rfl
          exact congrArg some (congrArg (fun x => LinearMemory.byte32 x (8 * (off % 4)))
            (hElemEq _ _ hHdrWords (off / 4) _ _))
        have hSv := storeView_after_block_bump
          (s' := { memory := memH, heapCursor := sAlloc.heapCursor, released := sAlloc.released })
          sv hBase hStartLe hInvS hPageAligned hZeroAbove
          (by decide : headerBytes % 8 = 0) hFits hHere1 hLists1
          (writeHeader32Aux2_pages ..)
          (fun x hx => writeHeader32Aux2_outside b1.mem (by rw [hFrontToNat]; omega)
            (by rw [hFrontToNat]; exact hx))
          hCurAlloc (by rw [hHdrFacts.1, hMemAlloc]) hBelow' hAbove' hIn'
        exact ⟨hAddrEq, hSv.1, hSv.2.1, hSv.2.2⟩

/-- For ANY requested capacity `cap ≤ maxImmediatePayload` (even `cap > 0`, where Wasm
allocates spare capacity `align8 (32 + cap)` beyond `leafHost`'s 32 bytes — cf.
`bugs/FIR-BUG-wasm-none-array-capacity-uncharged.md`), the concrete object written by
`ResidentByteArray.emptyWithCapacityFunction` into `[addr, addr + align8 (32 + cap))`
satisfies `CellRel tables t' am addr { object := .byteArray ByteArray.empty }`! -/
theorem byteArrayEmptyWithCapacity_cellRel_any_cap {tables : ClosureTables} {am : AddrMap}
    {t' : MemoryState} {addr : Word32} {cap : Nat}
    (hHeapAddr : addr.classify = .heap)
    (hCapFits : cap ≤ maxImmediatePayload)
    (hEndLe : addr.value + align8 (headerBytes + cap) ≤ t'.heapCursor)
    (hCurLe : t'.heapCursor ≤ t'.memory.size)
    (hHdr : Header.read t'.memory addr = .ok
      (Header.forAllocation .byteArray (align8 (headerBytes + cap)) false
        ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap) 0)) :
    CellRel tables t' am addr { object := .byteArray ByteArray.empty } := by
  set bytes := align8 (headerBytes + cap)
  set hdr := Header.forAllocation .byteArray bytes false
    ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap) 0
  have hU32 : UInt32.size = 4294967296 := rfl
  have hMax : maxImmediatePayload = 2147483647 := rfl
  have hB : headerBytes = 32 := rfl
  have hA : target.heapAlignment = 8 := rfl
  have hBytesLt : bytes < UInt32.size := by unfold bytes align8; omega
  have hAllocNat : hdr.allocationBytes.toNat = bytes := by
    simp [hdr, Header.forAllocation, UInt32.toNat_ofNat_of_lt' hBytesLt]
  have hBytesGe : headerBytes ≤ bytes := by unfold bytes align8; omega
  have hBytesAl : bytes % target.heapAlignment = 0 := by rw [hA]; unfold bytes align8; omega
  have hReadLive : t'.readLiveHeader addr = .ok hdr := by
    unfold MemoryState.readLiveHeader
    simp only [hHeapAddr, ↓reduceIte, hHdr, Bind.bind, Except.bind, pure, Except.pure,
      show hdr.live = true from rfl, hAllocNat, hBytesGe, hBytesAl,
      Nat.le_trans hEndLe hCurLe, Bool.and_self, decide_true]
  refine ⟨hdr, hReadLive, by rw [hAllocNat]; exact hEndLe, ?_, ?_⟩
  · simp [SpecRcRel, hdr, Header.forAllocation]
  · simp only [ObjectRel, ByteArray.size, hdr, Header.forAllocation]
    have hCapNat : (UInt32.ofNat cap).toNat = cap := UInt32.toNat_ofNat_of_lt' (by omega)
    refine ⟨trivial, rfl, rfl, Nat.zero_le _, by rw [hCapNat]; exact hCapFits, trivial, ?_,
      fun i b hi => by simp at hi⟩
    rw [hCapNat, UInt32.toNat_ofNat_of_lt' hBytesLt]; unfold bytes align8; omega

end ByteArrayEmptyWithCapacity

/-! ## Section 4: End-to-end `ScalarHelperOperation` and `MeetsContract binaryModel` for `{String.Pos.Raw.get, String.Pos.Raw.isValid}` -/

section EndToEndContract

open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalWords
open private compiled_code_entry from FirTalos.HostedVoidEntry

/-- The non-allocating `String.Pos.Raw` read subset `{String.Pos.Raw.get, String.Pos.Raw.isValid}`. -/
def posRawReadExt (n : Name) : Prop :=
  n = ``String.Pos.Raw.get ∨ n = ``String.Pos.Raw.isValid

/-- Neither `String.Pos.Raw.get` nor `String.Pos.Raw.isValid` ever returns a heap leaf. -/
theorem posRawRead_noLeaf : ScalarExternalNoLeaf posRawReadExt := by
  intro name hMem args c hAns o
  rcases hMem with rfl | rfl
  · have hAns' : fn2 String.Pos.Raw.get args = some c := by
      simpa [scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
        word64Table, usizeTable, stringTable] using hAns
    rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
    · simp [fn2, fn2?] at hAns'
    · simp [fn2, fn2?] at hAns'
    · cases h1 : Leaf.read (α := String) a1 with
      | none => simp [fn2, fn2?, h1] at hAns'
      | some s =>
        cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
        | none => simp [fn2, fn2?, h1, h2] at hAns'
        | some p =>
          simp [fn2, fn2?, h1, h2, Leaf.give] at hAns'
          subst c; simp
    · simp [fn2, fn2?] at hAns'
  · have hAns' : fn2 String.Pos.Raw.isValid args = some c := by
      simpa [scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
        word64Table, usizeTable, stringTable] using hAns
    rcases args with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
    · simp [fn2, fn2?] at hAns'
    · simp [fn2, fn2?] at hAns'
    · cases h1 : Leaf.read (α := String) a1 with
      | none => simp [fn2, fn2?, h1] at hAns'
      | some s =>
        cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
        | none => simp [fn2, fn2?, h1, h2] at hAns'
        | some p =>
          simp [fn2, fn2?, h1, h2, Leaf.give] at hAns'
          subst c; simp
    · simp [fn2, fn2?] at hAns'

/-- Cursor-monotonicity premise for headroom on `posRawReadExt`. -/
theorem posRawRead_cursorGrow (mod : Spec.Module) :
    ExternalCallCursorGrow posRawReadExt
      (hostedServices.externals (scalarExternalTarget mod)) :=
  hostedScalar_cursorGrow (mod := mod) posRawRead_noLeaf

/-- Every well-formed live source call whose heap satisfies `MemRel true tables` also has
canonical heap-`Natural` representations (`CanonicalNaturalHeap`), enabling
`canonicalNatLiveTarget` for ALL canonical `Nat` positions including multi-limb `p ≥ 2^64`. -/
def CanonicalNatRequests (m : Spec.Module) (tables : ClosureTables) : Prop :=
  ∀ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (s : MemoryState) (am : AddrMap)
    (args : Array ConcreteValue),
    q.wellFormed m → LiveArgs h q.args →
    MemRel true tables h s am → TraceRel (SpecValueRel am) args q.args →
    CanonicalNaturalHeap h s am

theorem canonicalNatLive_oracleRel {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}
    (hCanon : CanonicalNatRequests m tables)
    (rel : OracleRel m (MemRel true tables) src tgt) :
    OracleRel m (MemRel true tables) src (canonicalNatLiveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalNatLiveCall m tables q.name args s :=
    ⟨q, h, am, rfl, wf, live, mem, hCanon q h s am args wf live mem vals, vals⟩
  simpa only [canonicalNatLiveTarget, ok, ↓reduceIte] using rel q h s am args w wf typed live mem vals

theorem canonicalNatLive_frugal {m : Spec.Module} {tables : ClosureTables}
    {tgt : TargetOracle} {src : Spec.ExternalOracle .bits32}
    (hCanon : CanonicalNatRequests m tables)
    (cost : Frugal m (MemRel true tables) src tgt) :
    Frugal m (MemRel true tables) src (canonicalNatLiveTarget m tables tgt) := by
  intro q h s am args w wf typed live mem vals
  have ok : CanonicalNatLiveCall m tables q.name args s :=
    ⟨q, h, am, rfl, wf, live, mem, hCanon q h s am args wf live mem vals, vals⟩
  simpa only [canonicalNatLiveTarget, ok, ↓reduceIte] using cost q h s am args w wf typed live mem vals

/-- A helper with no local variables is preserved identically by `HelperStays.Same`. -/
private theorem eq_of_same_no_locals {f k : Fir.Wasm.Function}
    (hSame : Same f k) (hNoLoc : f.locals = #[]) : k = f := by
  have hL : k.locals = #[] := by
    have hS := hSame.locals
    rw [hNoLoc] at hS
    simp only [Linker.slots, List.map_nil, List.map_eq_nil_iff, Array.toList_eq_nil_iff] at hS
    exact hS
  have hN := hSame.name
  have hP := hSame.params
  have hR := hSame.results
  have hB := hSame.body
  cases f; cases k
  dsimp only at hN hP hR hB hL hNoLoc
  subst hN hP hR hB hL hNoLoc
  rfl

/-- Decode a helper in `linked.functions` (up to `Same`) into `(idx, g, callIndex?, adapt, funcs[idx]?)`
when either `f.body.getLast? = some .ret`, `f.locals = #[]`, or `f` passes `checkInstructions`. -/
private theorem decoded_helper_of_kept {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {f : Fir.Wasm.Function}
    (d : Decoded linked bytes rows decoded)
    (hMem : ∃ k ∈ linked.functions, Same f k)
    (hKind : f.body.getLast? = some .ret ∨ f.locals = #[] ∨
      ∃ flow, Fir.Wasm.checkInstructions
        { module := linked, function := f, locals := (f.params ++ f.locals).toList } (some []) f.body =
        .ok flow) :
    ∃ idx g,
      FirTalos.callIndex? linked (.declaration f.name) = some idx ∧
      FirTalos.function linked f = .ok g ∧
      (translated linked rows).funcs[idx]? = some g := by
  obtain ⟨k, hkMem, hSame⟩ := hMem
  obtain ⟨idx, gk, hCallK, _, hAdaptK, hFuncAt⟩ := decoded_func_of_mem d hkMem
  rw [hSame.name] at hCallK
  refine ⟨idx, gk, hCallK, ?_, hFuncAt⟩
  rcases hKind with hRet | hNoLoc | hChk
  · exact function_of_same_last_ret d.valid hkMem hSame hAdaptK hRet
  · rw [eq_of_same_no_locals hSame hNoLoc] at hAdaptK; exact hAdaptK
  · exact function_of_same_checked d.valid hkMem hSame hAdaptK hChk

private theorem kept_has_member {fs : Array Fir.Wasm.Function} {gs : List Fir.Wasm.Function}
    {f : Fir.Wasm.Function}
    (hKept : Kept fs gs) (hf : f ∈ gs) (hReach : ∃ k ∈ fs, k.name = f.name) :
    ∃ k ∈ fs, Same f k := by
  obtain ⟨k, hk, hSame⟩ := hKept f hf hReach
  exact ⟨k, hk, hSame⟩

private theorem callSignature?_of_closed_same {linked : Fir.Wasm.Module} {f k : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule linked = .ok ())
    (hClosed : linked.imports = #[])
    (hMem : k ∈ linked.functions)
    (hSame : Same f k) :
    Fir.Wasm.Module.callSignature? linked (.declaration f.name) = some f.signature := by
  obtain ⟨j, hFind, hAt, _⟩ := Linker.find_name hValid hMem
  have hFindEq : linked.functions.find? (·.name == k.name) = some k := by
    obtain ⟨hLt, hName, hFirst⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
    rw [Array.find?_eq_some_iff_getElem]
    exact ⟨by simp, j, hLt, Option.some.inj ((Array.getElem?_eq_getElem hLt).symm.trans hAt),
      fun i hi => by simpa using hFirst i hi⟩
  have hSigEq : k.signature = f.signature := by
    simp [Fir.Wasm.Function.signature, hSame.params, hSame.results]
  rw [← hSame.name, ← hSigEq]
  simp [Fir.Wasm.Module.callSignature?, hClosed, hFindEq]

open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  from Fir.Wasm.Validate
open private u32 requireHeapAddress load32 dynamicByteLoad equalsConst trapWhenTrue trapUnlessTrue
  validateNatural loadNaturalParts loadDecodeByte doubleDecodedCodePoint
  scaleDecodedCodePointBy64 appendContinuationByte
  decodeWidthBranch decodeTwoBytes decodeThreeBytes decodeFourBytes
  sourceParam positionParam proofParam sourceLengthLocal lowLocal highLocal
  decodeIndexLocal widthLocal byte0Local byte1Local byte2Local byte3Local decodedCodePointLocal
  from Fir.Wasm.Emit.ResidentString

private theorem checkInstructions_append {ctx : Fir.Wasm.CheckContext}
    {s : Option Fir.Wasm.OperandStack}
    {xs ys : List Fir.Wasm.Instruction} {f1 f2 : Fir.Wasm.Flow}
    (h1 : Fir.Wasm.checkInstructions ctx s xs = .ok f1)
    (h2 : Fir.Wasm.checkInstructions ctx f1.fallthrough ys = .ok f2) :
    Fir.Wasm.checkInstructions ctx s (xs ++ ys) =
      .ok { fallthrough := f2.fallthrough, branches := f1.branches ++ f2.branches } := by
  induction xs generalizing s f1 with
  | nil =>
      rw [Fir.Wasm.checkInstructions] at h1; cases h1
      simp [h2]
  | cons x xs ih =>
      rw [List.cons_append, Fir.Wasm.checkInstructions_cons]
      rw [Fir.Wasm.checkInstructions_cons] at h1
      obtain ⟨fa, ha, h1⟩ := Linker.bind_ok h1
      obtain ⟨fb, hb, h1⟩ := Linker.bind_ok h1
      cases h1
      simp only [ha, ih hb h2, Bind.bind, Except.bind, pure, Except.pure, List.append_assoc]

private theorem valueType_beq_refl (t : Fir.Wasm.ValueType) : (t == t) = true := by
  cases t <;> rfl

private theorem checkInstructions_trapWhenTrue {ctx : Fir.Wasm.CheckContext}
    {cond : List Fir.Wasm.Instruction}
    (hCond : Fir.Wasm.checkInstructions ctx (some []) cond = .ok { fallthrough := some [.uint32] }) :
    Fir.Wasm.checkInstructions ctx (some []) (trapWhenTrue cond) = .ok { fallthrough := some [] } := by
  unfold trapWhenTrue
  refine checkInstructions_append hCond (f2 := { fallthrough := some [] }) ?_
  simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, Fir.Wasm.popKinds,
    Fir.Wasm.AbiKind.refines, Fir.Wasm.mergeFallthrough, Option.mapM,
    Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.stackEquivalent,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem checkInstructions_equalsConst {ctx : Fir.Wasm.CheckContext} {v : UInt32} :
    Fir.Wasm.checkInstructions ctx (some [.uint32]) (equalsConst .uint32 v) =
      .ok { fallthrough := some [.uint32] } := by
  simp only [equalsConst, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
    Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem checkInstructions_trapUnlessTrue {ctx : Fir.Wasm.CheckContext}
    {cond : List Fir.Wasm.Instruction}
    (hCond : Fir.Wasm.checkInstructions ctx (some []) cond = .ok { fallthrough := some [.uint32] }) :
    Fir.Wasm.checkInstructions ctx (some []) (trapUnlessTrue cond) = .ok { fallthrough := some [] } := by
  unfold trapUnlessTrue
  exact checkInstructions_trapWhenTrue (checkInstructions_append hCond checkInstructions_equalsConst)

private theorem checkInstructions_load32 {ctx : Fir.Wasm.CheckContext} {obj : FVarId} {off : Nat}
    (hMem : ctx.module.memory.isSome = true)
    (hObj : ctx.localKind? obj = some .object) :
    Fir.Wasm.checkInstructions ctx (some []) (load32 obj off) =
      .ok { fallthrough := some [.uint32] } := by
  simp only [load32, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
    checkLoadPhysical, hMem, hObj, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem checkInstructions_requireHeapAddress {ctx : Fir.Wasm.CheckContext} {obj : FVarId}
    (hObj : ctx.localKind? obj = some .object) :
    Fir.Wasm.checkInstructions ctx (some []) (requireHeapAddress obj) =
      .ok { fallthrough := some [] } := by
  unfold requireHeapAddress
  have h1 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet obj, .i32Const .uint32 (u32 heapBase), .i32LtU] =
      .ok { fallthrough := some [.uint32] } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hObj, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have h2 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet obj, .i32Const .uint32 (u32 (target.heapAlignment - 1)), .i32And] =
      .ok { fallthrough := some [.uint32] } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hObj, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  exact checkInstructions_append (checkInstructions_trapWhenTrue h1) (checkInstructions_trapWhenTrue h2)

private theorem checkInstructions_validate {linked : Fir.Wasm.Module}
    (hMem : linked.memory.isSome = true)
    (hExp : Fir.Wasm.Module.callSignature? linked (.declaration ResidentString.expectedAllocationName) =
      some ResidentString.expectedAllocationFunction.signature) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := linked, function := ResidentString.validateFunction,
        locals := (ResidentString.validateFunction.params ++ ResidentString.validateFunction.locals).toList }
      (some []) ResidentString.validateFunction.body = .ok flow := by
  let ctx : Fir.Wasm.CheckContext := {
    module := linked, function := ResidentString.validateFunction,
    locals := (ResidentString.validateFunction.params ++ ResidentString.validateFunction.locals).toList }
  have hMemC : ctx.module.memory.isSome = true := hMem
  have hSrc : ctx.localKind? sourceParam = some .object := rfl
  have hLen : ctx.localKind? sourceLengthLocal = some .uint32 := rfl
  have hExpC : ctx.callSignature? (.declaration ResidentString.expectedAllocationName) =
      some ResidentString.expectedAllocationFunction.signature := hExp
  have hRes : ctx.function.results = #[] := rfl
  refine ⟨{ fallthrough := none }, ?_⟩
  change Fir.Wasm.checkInstructions ctx (some []) ResidentString.validateFunction.body = _
  unfold ResidentString.validateFunction
  dsimp only
  have hStep1 := checkInstructions_requireHeapAddress hSrc
  have hStep2 := checkInstructions_trapUnlessTrue
    (checkInstructions_append (checkInstructions_load32 (off := headerKindOffset) hMemC hSrc)
      (checkInstructions_equalsConst (v := ObjectKind.string.code)))
  have hStep3 := checkInstructions_trapUnlessTrue
    (checkInstructions_append (checkInstructions_load32 (off := headerAux0Offset) hMemC hSrc)
      (checkInstructions_equalsConst (v := stringUtf8Marker)))
  have hStep4 := checkInstructions_trapWhenTrue (checkInstructions_load32 (off := headerAux2Offset) hMemC hSrc)
  have hStep5 := checkInstructions_trapWhenTrue (checkInstructions_load32 (off := headerAux3Offset) hMemC hSrc)
  have hStep6 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet sourceParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sourceLengthLocal] =
      .ok { fallthrough := some [] } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkLoadPhysical,
      hMemC, hSrc, hLen, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hStep7 : Fir.Wasm.checkInstructions ctx (some [])
      (trapWhenTrue [.localGet sourceParam, .i32Load .uint32 (u32 headerAllocationBytesOffset),
        .localGet sourceLengthLocal, .call (.declaration ResidentString.expectedAllocationName), .i32LtU]) =
      .ok { fallthrough := some [] } := by
    refine checkInstructions_trapWhenTrue ?_
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkLoadPhysical,
      checkBinaryPhysical, hMemC, hSrc, hLen, hExpC, ResidentString.expectedAllocationFunction,
      Fir.Wasm.Function.signature, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType,
      Option.mapM, valueType_beq_refl, Bind.bind, Except.bind, pure, Except.pure]
  have hStep8a := checkInstructions_load32 (off := headerFlagsOffset) hMemC hSrc
  have hStep8b := checkInstructions_equalsConst (ctx := ctx) (v := liveFlag)
  have hRet : Fir.Wasm.checkInstructions ctx (some []) [.ret] = .ok { fallthrough := none } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hRes, Fir.Wasm.stackMatches,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hThen : Fir.Wasm.checkInstructions ctx (some [])
      (trapUnlessTrue (load32 sourceParam headerRefCountOffset ++ equalsConst .uint32 0 ++
        equalsConst .uint32 0) ++ [.ret]) = .ok { fallthrough := none } :=
    checkInstructions_append
      (checkInstructions_trapUnlessTrue
        (checkInstructions_append
          (checkInstructions_append (checkInstructions_load32 (off := headerRefCountOffset) hMemC hSrc)
            (checkInstructions_equalsConst (v := 0)))
          (checkInstructions_equalsConst (v := 0))))
      hRet
  have hElse : Fir.Wasm.checkInstructions ctx (some [])
      (trapUnlessTrue (load32 sourceParam headerFlagsOffset ++ equalsConst .uint32 (liveFlag + persistentFlag)) ++
        trapWhenTrue (load32 sourceParam headerRefCountOffset) ++ [.ret]) = .ok { fallthrough := none } :=
    checkInstructions_append
      (checkInstructions_append
        (checkInstructions_trapUnlessTrue
          (checkInstructions_append (checkInstructions_load32 (off := headerFlagsOffset) hMemC hSrc)
            (checkInstructions_equalsConst (v := liveFlag + persistentFlag))))
        (checkInstructions_trapWhenTrue (checkInstructions_load32 (off := headerRefCountOffset) hMemC hSrc)))
      hRet
  have hIf : Fir.Wasm.checkInstructions ctx (some [.uint32])
      [.ifElse
        (trapUnlessTrue (load32 sourceParam headerRefCountOffset ++ equalsConst .uint32 0 ++
          equalsConst .uint32 0) ++ [.ret])
        (trapUnlessTrue (load32 sourceParam headerFlagsOffset ++ equalsConst .uint32 (liveFlag + persistentFlag)) ++
          trapWhenTrue (load32 sourceParam headerRefCountOffset) ++ [.ret])] =
      .ok { fallthrough := none } := by
    rw [List.append_assoc] at hThen hElse
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
      hThen, hElse, Fir.Wasm.mergeFallthrough, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  exact checkInstructions_append
    (checkInstructions_append
      (checkInstructions_append
        (checkInstructions_append
          (checkInstructions_append
            (checkInstructions_append
              (checkInstructions_append
                (checkInstructions_append
                  (checkInstructions_append hStep1 hStep2) hStep3) hStep4) hStep5) hStep6) hStep7) hStep8a) hStep8b) hIf

private theorem checkInstructions_loadDecodeByte {ctx : Fir.Wasm.CheckContext}
    {off : UInt32} {tgt : FVarId}
    (hMem : ctx.module.memory.isSome = true)
    (hSrc : ctx.localKind? sourceParam = some .object)
    (hLen : ctx.localKind? sourceLengthLocal = some .uint32)
    (hLow : ctx.localKind? lowLocal = some .uint32)
    (hIdx : ctx.localKind? decodeIndexLocal = some .uint32)
    (hTgt : ctx.localKind? tgt = some .uint32) :
    Fir.Wasm.checkInstructions ctx (some []) (loadDecodeByte off tgt) =
      .ok { fallthrough := some [] } := by
  unfold loadDecodeByte
  have h1 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet lowLocal, .i32Const .uint32 off, .i32Add, .localSet decodeIndexLocal] =
      .ok { fallthrough := some [] } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hLow, hIdx, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have h2 : Fir.Wasm.checkInstructions ctx (some [])
      (trapUnlessTrue [.localGet decodeIndexLocal, .localGet sourceLengthLocal, .i32LtU]) =
      .ok { fallthrough := some [] } := by
    refine checkInstructions_trapUnlessTrue ?_
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hIdx, hLen, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have h3 : Fir.Wasm.checkInstructions ctx (some []) (dynamicByteLoad sourceParam decodeIndexLocal ++ [.localSet tgt]) =
      .ok { fallthrough := some [] } := by
    simp only [dynamicByteLoad, List.cons_append, List.nil_append,
      Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical, checkLoadPhysical,
      hMem, hSrc, hIdx, hTgt, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  exact checkInstructions_append (checkInstructions_append h1 h2) h3

private theorem checkInstructions_appendContinuationByte {ctx : Fir.Wasm.CheckContext}
    {byte : FVarId}
    (hCP : ctx.localKind? decodedCodePointLocal = some .uint32)
    (hByte : ctx.localKind? byte = some .uint32) :
    Fir.Wasm.checkInstructions ctx (some []) (appendContinuationByte byte) =
      .ok { fallthrough := some [] } := by
  unfold appendContinuationByte scaleDecodedCodePointBy64
  have hDbl : Fir.Wasm.checkInstructions ctx (some []) doubleDecodedCodePoint =
      .ok { fallthrough := some [] } := by
    simp only [doubleDecodedCodePoint, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      checkBinaryPhysical, hCP, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hTail : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet decodedCodePointLocal, .localGet byte, .i32Const .uint32 63, .i32And, .i32Add,
        .localSet decodedCodePointLocal] = .ok { fallthrough := some [] } := by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hCP, hByte, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  exact checkInstructions_append
    (checkInstructions_append (checkInstructions_append (checkInstructions_append
      (checkInstructions_append (checkInstructions_append hDbl hDbl) hDbl) hDbl) hDbl) hDbl)
    hTail

private theorem checkInstructions_decodeWidthBranch {ctx : Fir.Wasm.CheckContext}
    {w : UInt32} {tBranch fBranch : List Fir.Wasm.Instruction}
    (hW : ctx.localKind? widthLocal = some .uint32)
    (hT : Fir.Wasm.checkInstructions ctx (some []) tBranch = .ok { fallthrough := none })
    (hF : Fir.Wasm.checkInstructions ctx (some []) fBranch = .ok { fallthrough := none }) :
    Fir.Wasm.checkInstructions ctx (some []) (decodeWidthBranch w tBranch fBranch) =
      .ok { fallthrough := none } := by
  simp [decodeWidthBranch, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
    hW, hT, hF, Fir.Wasm.popKinds, Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible,
    Fir.Wasm.AbiKind.refines, Fir.Wasm.AbiKind.valueType, Fir.Wasm.mergeFallthrough, Option.mapM,
    valueType_beq_refl, Bind.bind, Except.bind, pure, Except.pure]

private theorem checkInstructions_decodeChar {linked : Fir.Wasm.Module}
    (hMem : linked.memory.isSome = true)
    (hS1 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentString.validateName) =
      some ResidentString.validateFunction.signature)
    (hS2 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentNumeric.validateNaturalName) =
      some ResidentNumeric.validateNaturalFunction.signature)
    (hS3 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentNumeric.naturalLowName) =
      some ResidentNumeric.naturalLowFunction.signature)
    (hS4 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentNumeric.naturalHighName) =
      some ResidentNumeric.naturalHighFunction.signature)
    (hS5 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentString.byteLengthName) =
      some ResidentString.byteLengthFunction.signature)
    (hS6 : Fir.Wasm.Module.callSignature? linked (.declaration ResidentString.utf8WidthName) =
      some ResidentString.utf8WidthFunction.signature) :
    ∃ flow, Fir.Wasm.checkInstructions
      { module := linked, function := ResidentString.decodeCharFunction,
        locals := (ResidentString.decodeCharFunction.params ++ ResidentString.decodeCharFunction.locals).toList }
      (some []) ResidentString.decodeCharFunction.body = .ok flow := by
  let ctx : Fir.Wasm.CheckContext := {
    module := linked, function := ResidentString.decodeCharFunction,
    locals := (ResidentString.decodeCharFunction.params ++ ResidentString.decodeCharFunction.locals).toList }
  have hMemC : ctx.module.memory.isSome = true := hMem
  have hSrc : ctx.localKind? sourceParam = some .object := rfl
  have hPos : ctx.localKind? positionParam = some .tobject := rfl
  have hLen : ctx.localKind? sourceLengthLocal = some .uint32 := rfl
  have hLow : ctx.localKind? lowLocal = some .uint32 := rfl
  have hHigh : ctx.localKind? highLocal = some .uint32 := rfl
  have hIdx : ctx.localKind? decodeIndexLocal = some .uint32 := rfl
  have hW : ctx.localKind? widthLocal = some .uint32 := rfl
  have hB0 : ctx.localKind? byte0Local = some .uint32 := rfl
  have hB1 : ctx.localKind? byte1Local = some .uint32 := rfl
  have hB2 : ctx.localKind? byte2Local = some .uint32 := rfl
  have hB3 : ctx.localKind? byte3Local = some .uint32 := rfl
  have hCP : ctx.localKind? decodedCodePointLocal = some .uint32 := rfl
  have hRes : ctx.function.results = #[.uint32] := rfl
  have hC1 : ctx.callSignature? (.declaration ResidentString.validateName) =
      some ResidentString.validateFunction.signature := hS1
  have hC2 : ctx.callSignature? (.declaration ResidentNumeric.validateNaturalName) =
      some ResidentNumeric.validateNaturalFunction.signature := hS2
  have hC3 : ctx.callSignature? (.declaration ResidentNumeric.naturalLowName) =
      some ResidentNumeric.naturalLowFunction.signature := hS3
  have hC4 : ctx.callSignature? (.declaration ResidentNumeric.naturalHighName) =
      some ResidentNumeric.naturalHighFunction.signature := hS4
  have hC5 : ctx.callSignature? (.declaration ResidentString.byteLengthName) =
      some ResidentString.byteLengthFunction.signature := hS5
  have hC6 : ctx.callSignature? (.declaration ResidentString.utf8WidthName) =
      some ResidentString.utf8WidthFunction.signature := hS6
  refine ⟨{ fallthrough := none }, ?_⟩
  change Fir.Wasm.checkInstructions ctx (some []) ResidentString.decodeCharFunction.body = _
  unfold ResidentString.decodeCharFunction
  dsimp only
  have hPre1 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet sourceParam, .call (.declaration ResidentString.validateName)] =
      .ok { fallthrough := some [] } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hSrc, hC1,
      ResidentString.validateFunction, Fir.Wasm.Function.signature, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre2 : Fir.Wasm.checkInstructions ctx (some []) (validateNatural positionParam) =
      .ok { fallthrough := some [] } := by
    simp [validateNatural, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hPos, hC2,
      ResidentNumeric.validateNaturalFunction, Fir.Wasm.Function.signature, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre3 : Fir.Wasm.checkInstructions ctx (some []) (loadNaturalParts positionParam) =
      .ok { fallthrough := some [] } := by
    simp [loadNaturalParts, Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hPos, hLow, hHigh, hC3, hC4,
      ResidentNumeric.naturalLowFunction, ResidentNumeric.naturalHighFunction,
      Fir.Wasm.Function.signature, Fir.Wasm.popKinds, Fir.Wasm.stackMatches,
      Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre4 : Fir.Wasm.checkInstructions ctx (some [])
      (trapUnlessTrue [.localGet highLocal, .i32Const .uint32 0, .i32Eq]) =
      .ok { fallthrough := some [] } := by
    refine checkInstructions_trapUnlessTrue ?_
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction,
      hHigh, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hPre5 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet sourceParam, .call (.declaration ResidentString.byteLengthName),
        .localSet sourceLengthLocal] = .ok { fallthrough := some [] } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hSrc, hLen, hC5,
      ResidentString.byteLengthFunction, Fir.Wasm.Function.signature, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre6 := checkInstructions_loadDecodeByte (off := 0) hMemC hSrc hLen hLow hIdx hB0
  have hPre7 : Fir.Wasm.checkInstructions ctx (some [])
      [.localGet byte0Local, .call (.declaration ResidentString.utf8WidthName),
        .localSet widthLocal] = .ok { fallthrough := some [] } := by
    simp [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hB0, hW, hC6,
      ResidentString.utf8WidthFunction, Fir.Wasm.Function.signature, Fir.Wasm.popKinds,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  have hMaskInit : ∀ m : UInt32, Fir.Wasm.checkInstructions ctx (some [])
      [.localGet byte0Local, .i32Const .uint32 m, .i32And, .localSet decodedCodePointLocal] =
      .ok { fallthrough := some [] } := fun m => by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, checkBinaryPhysical,
      hB0, hCP, Fir.Wasm.AbiKind.valueType, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hRetLocal : ∀ v : FVarId, ctx.localKind? v = some .uint32 →
      Fir.Wasm.checkInstructions ctx (some []) [.localGet v, .ret] =
      .ok { fallthrough := none } := fun v hv => by
    simp only [Fir.Wasm.checkInstructions, Fir.Wasm.checkInstruction, hv, hRes,
      Fir.Wasm.stackMatches, Fir.Wasm.AbiKind.leanCompatible, Fir.Wasm.AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hBr1 := hRetLocal byte0Local hB0
  have hBr2 : Fir.Wasm.checkInstructions ctx (some []) decodeTwoBytes = .ok { fallthrough := none } :=
    checkInstructions_append
      (checkInstructions_append
        (checkInstructions_append (hMaskInit 31)
          (checkInstructions_loadDecodeByte (off := 1) hMemC hSrc hLen hLow hIdx hB1))
        (checkInstructions_appendContinuationByte hCP hB1))
      (hRetLocal decodedCodePointLocal hCP)
  have hBr3 : Fir.Wasm.checkInstructions ctx (some []) decodeThreeBytes = .ok { fallthrough := none } :=
    checkInstructions_append
      (checkInstructions_append
        (checkInstructions_append
          (checkInstructions_append
            (checkInstructions_append (hMaskInit 15)
              (checkInstructions_loadDecodeByte (off := 1) hMemC hSrc hLen hLow hIdx hB1))
            (checkInstructions_appendContinuationByte hCP hB1))
          (checkInstructions_loadDecodeByte (off := 2) hMemC hSrc hLen hLow hIdx hB2))
        (checkInstructions_appendContinuationByte hCP hB2))
      (hRetLocal decodedCodePointLocal hCP)
  have hBr4 : Fir.Wasm.checkInstructions ctx (some []) decodeFourBytes = .ok { fallthrough := none } :=
    checkInstructions_append
      (checkInstructions_append
        (checkInstructions_append
          (checkInstructions_append
            (checkInstructions_append
              (checkInstructions_append
                (checkInstructions_append (hMaskInit 7)
                  (checkInstructions_loadDecodeByte (off := 1) hMemC hSrc hLen hLow hIdx hB1))
                (checkInstructions_appendContinuationByte hCP hB1))
              (checkInstructions_loadDecodeByte (off := 2) hMemC hSrc hLen hLow hIdx hB2))
            (checkInstructions_appendContinuationByte hCP hB2))
          (checkInstructions_loadDecodeByte (off := 3) hMemC hSrc hLen hLow hIdx hB3))
        (checkInstructions_appendContinuationByte hCP hB3))
      (hRetLocal decodedCodePointLocal hCP)
  have hUnreach : Fir.Wasm.checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none } := rfl
  have hDispatch :=
    checkInstructions_decodeWidthBranch (w := 1) hW hBr1
      (checkInstructions_decodeWidthBranch (w := 2) hW hBr2
        (checkInstructions_decodeWidthBranch (w := 3) hW hBr3
          (checkInstructions_decodeWidthBranch (w := 4) hW hBr4 hUnreach)))
  exact checkInstructions_append
    (checkInstructions_append
      (checkInstructions_append
        (checkInstructions_append
          (checkInstructions_append
            (checkInstructions_append
              (checkInstructions_append hPre1 hPre2) hPre3) hPre4) hPre5) hPre6) hPre7) hDispatch

/-- Extract all callees of `rawGetFunction` and `rawIsValidFunction` (including `BigPosCallees`
for arbitrary-precision `Nat` position validation/decoding) from
`Kept linked.functions stringPosRawReadGroup` when every callee survives in `linked.functions`. -/
private theorem decode_rawGet_callees {linked : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded linked bytes rows decoded)
    (hKept : Kept linked.functions stringPosRawReadGroup)
    (hPresent : ∀ f ∈ stringPosRawReadGroup, ∃ k ∈ linked.functions, k.name = f.name) :
    ∃ (_ : BigPosCallees linked (translated linked rows)),
      ∃ valStrIdx valNatIdx lenIdx bndIdx decIdx expIdx widthIdx
      gValStr gValNat gLen gBnd gDec gExp gWidth,
      FirTalos.callIndex? linked (.declaration ResidentString.validateName) = some valStrIdx ∧
      FirTalos.callIndex? linked (.declaration ResidentNumeric.validateNaturalName) = some valNatIdx ∧
      FirTalos.callIndex? linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
      FirTalos.callIndex? linked (.declaration ResidentString.isBoundaryName) = some bndIdx ∧
      FirTalos.callIndex? linked (.declaration (ResidentString.externalName `String.decodeChar)) = some decIdx ∧
      FirTalos.callIndex? linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.callIndex? linked (.declaration ResidentString.utf8WidthName) = some widthIdx ∧
      FirTalos.function linked ResidentString.validateFunction = .ok gValStr ∧
      (translated linked rows).funcs[valStrIdx]? = some gValStr ∧
      FirTalos.function linked ResidentNumeric.validateNaturalFunction = .ok gValNat ∧
      (translated linked rows).funcs[valNatIdx]? = some gValNat ∧
      FirTalos.function linked ResidentString.byteLengthFunction = .ok gLen ∧
      (translated linked rows).funcs[lenIdx]? = some gLen ∧
      FirTalos.function linked ResidentString.isBoundaryFunction = .ok gBnd ∧
      (translated linked rows).funcs[bndIdx]? = some gBnd ∧
      FirTalos.function linked ResidentString.decodeCharFunction = .ok gDec ∧
      (translated linked rows).funcs[decIdx]? = some gDec ∧
      FirTalos.function linked ResidentString.expectedAllocationFunction = .ok gExp ∧
      (translated linked rows).funcs[expIdx]? = some gExp ∧
      FirTalos.function linked ResidentString.utf8WidthFunction = .ok gWidth ∧
      (translated linked rows).funcs[widthIdx]? = some gWidth := by
  have getM : ∀ f, f ∈ stringPosRawReadGroup → ∃ k ∈ linked.functions, Same f k :=
    fun f hf => kept_has_member hKept hf (hPresent f hf)
  have sigOf : ∀ f, f ∈ stringPosRawReadGroup →
      Fir.Wasm.Module.callSignature? linked (.declaration f.name) = some f.signature := by
    intro f hf
    obtain ⟨k, hk, hSame⟩ := getM f hf
    exact callSignature?_of_closed_same d.valid d.closed hk hSame
  have hValChk := checkInstructions_validate d.hasMemory
    (sigOf ResidentString.expectedAllocationFunction (by simp [stringPosRawReadGroup]))
  obtain ⟨valStrIdx, gValStr, h1, h1a, h1f⟩ := decoded_helper_of_kept (f := ResidentString.validateFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inr hValChk))
  obtain ⟨valNatIdx, gValNat, h2, h2a, h2f⟩ := decoded_helper_of_kept (f := ResidentNumeric.validateNaturalFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨lowIdx, gLow, h3, h3a, h3f⟩ := decoded_helper_of_kept (f := ResidentNumeric.naturalLowFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨highIdx, gHigh, h4, h4a, h4f⟩ := decoded_helper_of_kept (f := ResidentNumeric.naturalHighFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨lenIdx, gLen, h5, h5a, h5f⟩ := decoded_helper_of_kept (f := ResidentString.byteLengthFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨bndIdx, gBnd, h6, h6a, h6f⟩ := decoded_helper_of_kept (f := ResidentString.isBoundaryFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨expIdx, gExp, h8, h8a, h8f⟩ := decoded_helper_of_kept (f := ResidentString.expectedAllocationFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inl rfl)
  obtain ⟨widthIdx, gWidth, h9, h9a, h9f⟩ := decoded_helper_of_kept (f := ResidentString.utf8WidthFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  have hDecChk := checkInstructions_decodeChar d.hasMemory
    (sigOf ResidentString.validateFunction (by simp [stringPosRawReadGroup]))
    (sigOf ResidentNumeric.validateNaturalFunction (by simp [stringPosRawReadGroup]))
    (sigOf ResidentNumeric.naturalLowFunction (by simp [stringPosRawReadGroup]))
    (sigOf ResidentNumeric.naturalHighFunction (by simp [stringPosRawReadGroup]))
    (sigOf ResidentString.byteLengthFunction (by simp [stringPosRawReadGroup]))
    (sigOf ResidentString.utf8WidthFunction (by simp [stringPosRawReadGroup]))
  obtain ⟨decIdx, gDec, h7, h7a, h7f⟩ := decoded_helper_of_kept (f := ResidentString.decodeCharFunction) d
    (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inr hDecChk))
  obtain ⟨bigCountIdx, gBigCount, hBC, hBCa, hBCf⟩ :=
    decoded_helper_of_kept (f := ResidentBigNumeric.naturalCountFunction) d
      (getM _ (by simp [stringPosRawReadGroup])) (.inr (.inl rfl))
  obtain ⟨kBVC, hkBVCMem, hBVCSame⟩ :=
    getM ResidentBigNumeric.validateCommonFunction (by simp [stringPosRawReadGroup])
  obtain ⟨bvcIdx, gBVC, hBVCCall, _, hBVCAdapt, hBVCAt⟩ := decoded_func_of_mem d hkBVCMem
  rw [hBVCSame.name] at hBVCCall
  obtain ⟨kBVN, hkBVNMem, hBVNSame⟩ :=
    getM ResidentBigNumeric.validateNaturalFunction (by simp [stringPosRawReadGroup])
  obtain ⟨bvnIdx, gBVN, hBVNCall, _, hBVNAdapt, hBVNAt⟩ := decoded_func_of_mem d hkBVNMem
  rw [hBVNSame.name] at hBVNCall
  obtain ⟨kBLo, hkBLoMem, hBLoSame⟩ :=
    getM ResidentBigNumeric.naturalLowFunction (by simp [stringPosRawReadGroup])
  obtain ⟨bLoIdx, gBLo, hBLoCall, _, hBLoAdapt, hBLoAt⟩ := decoded_func_of_mem d hkBLoMem
  rw [hBLoSame.name] at hBLoCall
  obtain ⟨kBHi, hkBHiMem, hBHiSame⟩ :=
    getM ResidentBigNumeric.naturalHighFunction (by simp [stringPosRawReadGroup])
  obtain ⟨bHiIdx, gBHi, hBHiCall, _, hBHiAdapt, hBHiAt⟩ := decoded_func_of_mem d hkBHiMem
  rw [hBHiSame.name] at hBHiCall
  let pos : BigPosCallees linked (translated linked rows) := {
    bigValCommonIdx := bvcIdx
    bigValNatIdx := bvnIdx
    bigCountIdx := bigCountIdx
    bigLowIdx := bLoIdx
    bigHighIdx := bHiIdx
    numLowIdx := lowIdx
    numHighIdx := highIdx
    bigValCommonActual := kBVC
    bigValNatActual := kBVN
    bigLowActual := kBLo
    bigHighActual := kBHi
    bigValCommonFn := gBVC
    bigValNatFn := gBVN
    bigCountFn := gBigCount
    bigLowFn := gBLo
    bigHighFn := gBHi
    numLowFn := gLow
    numHighFn := gHigh
    bigValCommonCall := hBVCCall
    bigValNatCall := hBVNCall
    bigCountCall := hBC
    bigLowCall := hBLoCall
    bigHighCall := hBHiCall
    numLowCall := h3
    numHighCall := h4
    bigValCommonSame := hBVCSame
    bigValNatSame := hBVNSame
    bigLowSame := hBLoSame
    bigHighSame := hBHiSame
    bigValCommonAdapt := hBVCAdapt
    bigValNatAdapt := hBVNAdapt
    bigCountAdapt := hBCa
    bigLowAdapt := hBLoAdapt
    bigHighAdapt := hBHiAdapt
    numLowAdapt := h3a
    numHighAdapt := h4a
    bigValCommonAt := hBVCAt
    bigValNatAt := hBVNAt
    bigCountAt := hBCf
    bigLowAt := hBLoAt
    bigHighAt := hBHiAt
    numLowAt := h3f
    numHighAt := h4f }
  exact ⟨pos, valStrIdx, valNatIdx, lenIdx, bndIdx, decIdx, expIdx, widthIdx,
    gValStr, gValNat, gLen, gBnd, gDec, gExp, gWidth,
    h1, h2, h5, h6, h7, h8, h9,
    h1a, h1f, h2a, h2f, h5a, h5f, h6a, h6f, h7a, h7f, h8a, h8f, h9a, h9f⟩

/-- Helper: decode two i32-typed physical Wasm arguments (e.g. `[.object, .tobject]` or
`[.object, .object]`) into `Word32`s. -/
private theorem decodePhysicalLanes_two_i32 {k1 : AbiKind} {args : List Wasm.Value}
    {lanes : List LaneValue}
    (hk1 : k1.valueType = .i32)
    (hDec : decodePhysicalLanes 0 [AbiKind.object, k1] args = .ok lanes) :
    ∃ ws wp : Word32,
      args = [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wp.value)] ∧
      lanes = [.word32 ws, .word32 wp] := by
  have hLane0 : ∀ v, decodePhysicalLane AbiKind.object v =
      match v with
      | .i32 bits => .ok (.word32 (Word32.ofUInt32 bits))
      | _ => .error (.laneMismatch 0 .i32) := by
    intro v; cases v <;> rfl
  have hLane1 : ∀ v, decodePhysicalLane k1 v =
      match v with
      | .i32 bits => .ok (.word32 (Word32.ofUInt32 bits))
      | _ => .error (.laneMismatch 0 .i32) := by
    intro v; unfold decodePhysicalLane; rw [hk1]; cases v <;> rfl
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp [decodePhysicalLanes] at hDec
  · unfold decodePhysicalLanes at hDec; rw [hLane0] at hDec
    cases v0 <;> simp [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
  · unfold decodePhysicalLanes at hDec; rw [hLane0] at hDec
    cases v0 with
    | i32 u0 =>
      simp only [Bind.bind, Except.bind] at hDec
      unfold decodePhysicalLanes at hDec; rw [hLane1] at hDec
      cases v1 with
      | i32 u1 =>
        simp only [decodePhysicalLanes, Bind.bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at hDec
        refine ⟨Word32.ofUInt32 u0, Word32.ofUInt32 u1, ?_, hDec.symm⟩
        simp [Word32.ofUInt32, UInt32.ofNat_toNat]
      | _ => simp [Bind.bind, Except.bind] at hDec
    | _ => simp [Bind.bind, Except.bind] at hDec
  · unfold decodePhysicalLanes at hDec; rw [hLane0] at hDec
    cases v0 with
    | i32 u0 =>
      simp only [Bind.bind, Except.bind] at hDec
      unfold decodePhysicalLanes at hDec; rw [hLane1] at hDec
      cases v1 with
      | i32 u1 => simp [decodePhysicalLanes, Bind.bind, Except.bind] at hDec
      | _ => simp [Bind.bind, Except.bind] at hDec
    | _ => simp [Bind.bind, Except.bind] at hDec

/-- Helper: unpack `SpecValueRel` + `CanonicalNaturalHeap` + `Mirrors` on a string heap `Word32`
and ANY canonical `Nat` position `Word32` (immediate tagged `< 2^31`, 1-limb heap, OR arbitrary
multi-limb heap `p ≥ 2^64`) when `contents h qArgs` produces `[.leaf (.string str), cPos]` with
`Leaf.read cPos = some ⟨p⟩`. -/
private theorem unpack_string_and_canonical_pos {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat}
    {ws wp : Word32} {qArgs : Array (Spec.Value .bits32)} {cs : List Content}
    {str : String} {p : Nat}
    (hView : Mirrors start s t) (hRel : HeapRel tables h s am)
    (hFree : Blocks s.released h s am) (hCanon : CanonicalNaturalHeap h s am)
    (hLive : LiveArgs h qArgs)
    (hVals : TraceRel (SpecValueRel am) #[.word32 ws, .word32 wp] qArgs)
    (hContents : contents h qArgs = some cs)
    (hCs : ∃ c2, cs = [.leaf (.string str), c2] ∧ Leaf.read (α := String.Pos.Raw) c2 = some ⟨p⟩) :
    ∃ l c,
      h[l]? = some c ∧ c.live = true ∧ c.object = .string str ∧ am l = some ws ∧
      NaturalRep t wp p := by
  obtain ⟨c2, rfl, hReadP⟩ := hCs
  have hSz : qArgs.size = 2 := by simpa using hVals.1.symm
  have hRel0 := hVals.2 0 (by simp) (by omega)
  have hRel1 := hVals.2 1 (by simp) (by omega)
  have hList : qArgs.toList = [qArgs[0]'(by omega), qArgs[1]'(by omega)] := by
    cases hQ : qArgs.toList with
    | nil => simp [Array.size_eq_length_toList, hQ] at hSz
    | cons a as =>
      cases as with
      | nil => simp [Array.size_eq_length_toList, hQ] at hSz
      | cons b bs =>
        cases bs with
        | nil => simp [← Array.getElem_toList, hQ]
        | cons _ _ => simp [Array.size_eq_length_toList, hQ] at hSz
  unfold contents at hContents
  rw [hList] at hContents
  simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, pure] at hContents
  cases hC0 : content h (qArgs[0]'(by omega)) with
  | none => rw [hC0] at hContents; cases hContents
  | some v0 =>
    rw [hC0] at hContents
    cases hC1 : content h (qArgs[1]'(by omega)) with
    | none => rw [hC1] at hContents; cases hContents
    | some v1 =>
      rw [hC1] at hContents
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hContents
      obtain ⟨rfl, rfl⟩ := hContents
      have hArg0 : ∃ l c, h[l]? = some c ∧ c.live = true ∧ c.object = .string str ∧ am l = some ws := by
        cases hV0 : qArgs[0]'(by omega) with
        | erased => simp [content, hV0] at hC0
        | scalar _ => simp [content, hV0] at hC0
        | object ref =>
          cases ref with
          | tagged _ _ => simp [content, hV0] at hC0
          | heap l =>
            rw [hV0] at hC0 hRel0
            dsimp only [content] at hC0
            cases hCell : h[l]? with
            | none => rw [hCell] at hC0; simp at hC0
            | some cell =>
              rw [hCell] at hC0
              cases hLv : cell.live with
              | false => simp [hLv] at hC0
              | true =>
                simp only [Bind.bind, Option.bind, hLv, Bool.true_and] at hC0
                split at hC0
                · have hObj : cell.object = .string str := Content.leaf.inj (Option.some.inj hC0)
                  cases hRel0 with
                  | heap _ _ hMap _ => exact ⟨l, cell, hCell, hLv, hObj, hMap⟩
                · cases hC0
      have hArg1Dec : (∃ hb, qArgs[1]'(by omega) = .object (.tagged p hb)) ∨
          (∃ l c, qArgs[1]'(by omega) = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural p) := by
        cases hV1 : qArgs[1]'(by omega) with
        | erased =>
          rw [hV1] at hC1; simp only [content, Option.some.injEq] at hC1
          rw [← hC1] at hReadP; simp [Leaf.read] at hReadP
        | scalar sc =>
          rw [hV1] at hC1; simp only [content, Option.some.injEq] at hC1
          rw [← hC1] at hReadP; simp [Leaf.read] at hReadP
        | object ref =>
          cases ref with
          | tagged n hn =>
            rw [hV1] at hC1; simp only [content, Option.some.injEq] at hC1
            rw [← hC1] at hReadP; simp only [Leaf.read] at hReadP; cases hReadP
            exact .inl ⟨hn, rfl⟩
          | heap l1 =>
            rw [hV1] at hC1; dsimp only [content] at hC1
            cases hCell1 : h[l1]? with
            | none => rw [hCell1] at hC1; simp at hC1
            | some c1 =>
              rw [hCell1] at hC1
              cases hLv1 : c1.live with
              | false => simp [hLv1] at hC1
              | true =>
                simp only [Bind.bind, Option.bind, hLv1, Bool.true_and] at hC1
                split at hC1
                · have hLeaf1 := Option.some.inj hC1
                  rw [← hLeaf1] at hReadP
                  cases hObj1 : c1.object with
                  | natural n1 =>
                    rw [hObj1] at hReadP; simp only [Leaf.read] at hReadP; cases hReadP
                    exact .inr ⟨l1, c1, rfl, hCell1, hObj1⟩
                  | _ => rw [hObj1] at hReadP; simp [Leaf.read] at hReadP
                · cases hC1
      have hLive1 : LiveValue h (qArgs[1]'(by omega)) :=
        LiveArgs.value hLive (Array.getElem_mem _)
      have hRep : NaturalRep t wp p :=
        naturalRep_of_specValueRel hView hRel hFree hCanon hRel1 hLive1 hArg1Dec
      obtain ⟨l, c, hCell, hLv, hObj, hMap⟩ := hArg0
      exact ⟨l, c, hCell, hLv, hObj, hMap, hRep⟩

private theorem decodePhysicalLanes_error_not_runtime :
    ∀ {idx : Nat} {ks : List AbiKind} {vs : List Wasm.Value} {err : HostFailure},
      decodePhysicalLanes idx ks vs = .error err → ∀ t, err ≠ .runtime t
  | _, [], [], _, h => by simp [decodePhysicalLanes] at h
  | _, k :: ks, [], _, h => by simp [decodePhysicalLanes] at h; subst h; intro _ hc; cases hc
  | _, [], v :: vs, _, h => by simp [decodePhysicalLanes] at h; subst h; intro _ hc; cases hc
  | idx, k :: ks, v :: vs, err, h => by
      unfold decodePhysicalLanes at h
      cases h1 : decodePhysicalLane k v with
      | error e1 =>
        have hNotRt : ∀ t, e1 ≠ .runtime t := by
          unfold decodePhysicalLane at h1
          cases hK : k.valueType <;> cases v <;> simp [hK] at h1 <;> (subst h1; intro _ hc; cases hc)
        rw [h1] at h
        cases e1 with
        | laneMismatch _ _ => simp [Bind.bind, Except.bind] at h; subst h; intro _ hc; cases hc
        | _ =>
          simp [Bind.bind, Except.bind] at h; subst h
          exact hNotRt
      | ok l1 =>
        rw [h1] at h
        simp only [Bind.bind, Except.bind] at h
        cases h2 : decodePhysicalLanes (idx + 1) ks vs with
        | ok _ => rw [h2] at h; simp [pure, Except.pure] at h
        | error e2 =>
          rw [h2] at h; simp only [Except.error.injEq] at h; subst h
          exact decodePhysicalLanes_error_not_runtime h2

/-- Neither `String.Pos.Raw.get` nor `String.Pos.Raw.isValid` can ever produce a `HostedExhausted` trap
under `canonicalNatLiveTarget mod tables (scalarExternalTarget mod)`. -/
private theorem posRawRead_no_exhausted_trap {mod : Spec.Module} {tables : ClosureTables}
    {op : ExternalOperation} {resultKind : AbiKind}
    {a a' : Store Host} {args : List Wasm.Value} {msg : String}
    (hPriv : PrivateScalarImports mod)
    (hMem : posRawReadExt op.name)
    (hOrd : op.isPanicCore = false)
    (hPin : a.host.externals = hostedServices.externals
      (canonicalNatLiveTarget mod tables (scalarExternalTarget mod)))
    (hTrap : (externalFn op resultKind).invoke a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  intro hExh
  unfold externalFn externalStep at hTrap
  dsimp only at hTrap
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error err =>
    rw [hDec] at hTrap
    simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
    rcases hTrap with ⟨rfl, _⟩
    have hNotRt := decodePhysicalLanes_error_not_runtime hDec
    rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> (simp at hF; exact hNotRt _ hF)
  | ok lanes =>
    rw [hDec] at hTrap
    dsimp only at hTrap
    cases hInv : a.host.externals.invoke (concreteExternalRequest op resultKind lanes.toArray)
        a.host.runtime with
    | ok pair =>
      rw [hInv] at hTrap
      dsimp only at hTrap
      split at hTrap
      · cases hTrap
      · simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
        rcases hTrap with ⟨rfl, _⟩
        rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> simp at hF
    | error err =>
      rw [hInv] at hTrap
      simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
      rcases hTrap with ⟨rfl, _⟩
      unfold ConcreteExternalImpl.invoke at hInv
      cases hCall : a.host.externals.call (concreteExternalRequest op resultKind lanes.toArray)
          a.host.runtime with
      | ok _ => rw [hCall] at hInv; cases hInv
      | error callErr =>
        rw [hCall] at hInv; simp only [Bind.bind, Except.bind, Except.error.injEq] at hInv; subst callErr
        rw [hPin] at hCall
        simp only [hostedServices, concreteExternalRequest, hOrd, Bool.false_eq_true, ↓reduceIte,
          ExternalOracleReply, canonicalNatLiveTarget] at hCall
        by_cases hLiveCall : CanonicalNatLiveCall mod tables op.name
            (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
        · simp only [hLiveCall, ↓reduceIte] at hCall
          obtain ⟨q, h, am, hName, hWf, hLive, hMemRel, _, hVals⟩ := hLiveCall
          have hLeafEq : scalarExternalTarget mod op.name
              (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world =
              leafHost mod scalarTable q.name
                (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world := by
            rw [hName]
            have hP := privateScalarImports_request_private hPriv hWf
            have hIO : (mod.metaOf q.name).publicIO = false := by
              obtain ⟨_, _, _, _, _, _, hPub, _, _⟩ := hWf; rw [hPub, hP]
            simp [scalarExternalTarget, withPublicHost, hIO]
          rw [hLeafEq] at hCall
          rcases leafHost_agrees mod scalarTable a.host.runtime.world hWf hLive hMemRel.1 hVals with
            ⟨r, _, hRef⟩ | ⟨c, _, hOk, hAns⟩
          · rw [hRef] at hCall; simp only [Except.error.injEq] at hCall; subst err
            rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> simp [ConcreteError.toTrap] at hF
          · rw [hAns] at hCall
            obtain ⟨_, _, ⟨cArgs, tableVal, _, hTab, _, _, _, hHeapEq, _, _⟩⟩ := leafMeaning_ok hOk
            have hNotLeaf : ∀ o, c ≠ .leaf o := by
              intro o hc; subst c
              have hSz := congrArg Array.size hHeapEq
              cases tableVal with
              | erased | scalar _ | tagged _ _ => simp [build, Spec.alloc] at hSz
              | leaf lo => exact posRawRead_noLeaf op.name hMem cArgs (.leaf lo) (hName ▸ hTab) lo rfl
            cases c with
            | erased | scalar _ | tagged _ _ => simp [answer] at hCall
            | leaf o => exact (hNotLeaf o rfl).elim
        · rw [ite_eq_right hLiveCall] at hCall
          simp only [Except.error.injEq] at hCall; subst err
          rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> simp [ConcreteError.toTrap] at hF

/-- End-to-end all-`Nat` `ScalarHelperOperation` for `String.Pos.Raw.get` against
`canonicalNatLiveTarget mod tables (scalarExternalTarget mod)` (covering immediate, 1-limb,
and arbitrary multi-limb `Nat` positions `p ≥ 2^64`). Plugs directly into the joint
`ExternalOperations` table. -/
theorem scalarHelperOperation_rawGet {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hPriv : PrivateScalarImports mod)
    (hKept : Kept art.linked.functions stringPosRawReadGroup)
    (hPresent : ∀ f ∈ stringPosRawReadGroup, ∃ k ∈ art.linked.functions, k.name = f.name)
    (hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external ``String.Pos.Raw.get →
      (∃ k1, srcImp.signature.params = #[.object, k1] ∧ k1.valueType = .i32) ∧
      srcImp.signature.results = #[.uint32] ∧
      (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false)) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.Pos.Raw.get l ResidentString.rawGetFunction := by
  intro rows decoded hosts d hSame hRes imp srcImp hOrig hAdaptImp hKey i actual adapted
    hSameFn hAdaptActual hFuncAt g hHeapStart R ends store V view full z
  obtain ⟨types, resOpt, host, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at hRes hOrig hKey
  obtain ⟨⟨k1, hParams, hk1⟩, hResults, hNotPanic⟩ := hSigImp srcImp hOrig hKey
  have hResSome : resOpt = some .uint32 := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := ``String.Pos.Raw.get
    paramTypes := types.params
    resultType := types.result
    signature := srcImp.signature
    isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .uint32) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]
    simp only [Option.map_some, hHostFn]
    rfl
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  obtain ⟨pos, valStrIdx, valNatIdx, lenIdx, bndIdx, decIdx, expIdx, widthIdx,
    gValStr, gValNat, gLen, gBnd, gDec, gExp, gWidth,
    hC1, hC2, hC5, hC6, hC7, hC8, hC9,
    hA1, hF1, hA2, hF2, hA5, hF5, hA6, hF6, hA7, hF7, hA8, hF8, hA9, hF9⟩ :=
    decode_rawGet_callees d hKept hPresent
  have hRawGetAdapt : FirTalos.function art.linked ResidentString.rawGetFunction = .ok adapted := by
    have hTermOfRet : ∀ (f : Fir.Wasm.Function), f.body.getLast? = some .ret →
        FirTalos.functionTerminal art.linked f = [] := by
      intro f hLast
      unfold FirTalos.functionTerminal; dsimp only
      cases hChk : Fir.Wasm.checkInstructions
          { module := art.linked, function := f, locals := (f.params ++ f.locals).toList }
          (some []) f.body with
      | error _ => rfl
      | ok flow =>
        have hEq := Linker.functionTerminal_eq (m := art.linked) (f := f) ⟨flow, hChk⟩
        unfold FirTalos.functionTerminal at hEq; dsimp only at hEq
        rw [hChk] at hEq
        rw [hEq, Linker.terminal_eq, hLast]; simp [Linker.ends]
    have hTermActual := hTermOfRet actual (by rw [hSameFn.body]; rfl)
    have hTermRaw := hTermOfRet ResidentString.rawGetFunction rfl
    exact function_of_same hSameFn hAdaptActual (hTermRaw.trans hTermActual.symm)
  have hImpResultsLen : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, hOrig] at hAdaptImp
    cases Option.some.inj hAdaptImp
    simp [FirTalos.importDecl, hResults]
  refine operation_helper hClosed (translated_emitted d) hFuncAt hAdaptImp hEnvAt ?_ ?_
  · intro a a' b args vs tail rel hInv
    left
    have hInvCopy := hInv
    unfold externalFn externalStep at hInv
    dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      have hDecObj : decodePhysicalLanes 0 [AbiKind.object, k1] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 hk1 hDecObj
      have hLiveCall := canonicalNatLive_of_return (m := mod)
        (tables := ClosureTables.ofModule hosted.symbolic)
        (store.pinned rel) hOrd hDec hInvCopy
      obtain ⟨q, h, am, hNameEq, hWf, hLive, hMemRel, hCanonNat, hVals⟩ := hLiveCall
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest op .uint32 lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · next hTyOk =>
          simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest op .uint32 lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            have hCallBase := call_of_canonicalNatLive (m := mod)
              (tables := ClosureTables.ofModule hosted.symbolic)
              (by rwa [store.pinned rel] at hCall)
            have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
              rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
            simp only [hostedServices, concreteExternalRequest, op, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCallBase
            have hTargetEq : scalarExternalTarget mod ``String.Pos.Raw.get
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                leafHost mod scalarTable q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world := by
              have hQN : ``String.Pos.Raw.get = q.name := hNameEq
              rw [hQN]
              have hP := privateScalarImports_request_private hPriv hWf
              have hIO : (mod.metaOf q.name).publicIO = false := by
                obtain ⟨_, _, _, _, _, _, hPub, _, _⟩ := hWf; rw [hPub, hP]
              simp [scalarExternalTarget, withPublicHost, hIO]
            rw [hTargetEq] at hCallBase
            rcases leafHost_agrees mod scalarTable a.host.runtime.world hWf hLive hMemRel.heap hVals with
              ⟨r, _, hRef⟩ | ⟨c, _, hOk, hAns⟩
            · rw [hRef] at hCallBase; cases hCallBase
            · rw [hAns] at hCallBase
              obtain ⟨_, _, ⟨cArgs, tableVal, hContents, hTab, _, _, hValEq, hHeapEq, _, _⟩⟩ := leafMeaning_ok hOk
              have hTabGet : fn2 String.Pos.Raw.get cArgs = some tableVal := by
                have hQN : q.name = ``String.Pos.Raw.get := hNameEq.symm
                simpa [hQN, scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
                  word64Table, usizeTable, stringTable] using hTab
              have hArgsExtract : ∃ s p c2,
                  cArgs = [.leaf (.string s), c2] ∧
                  Leaf.read (α := String.Pos.Raw) c2 = some ⟨p⟩ ∧
                  tableVal = .scalar (.uint32 (String.Pos.Raw.get s ⟨p⟩).val) := by
                rcases cArgs with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
                · simp [fn2, fn2?] at hTabGet
                · simp [fn2, fn2?] at hTabGet
                · cases h1 : Leaf.read (α := String) a1 with
                  | none => simp [fn2, fn2?, h1] at hTabGet
                  | some s =>
                    cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
                    | none => simp [fn2, fn2?, h1, h2] at hTabGet
                    | some pr =>
                      simp [fn2, fn2?, h1, h2, Leaf.give] at hTabGet
                      cases a1 with
                      | leaf lo =>
                        cases lo with
                        | string s' =>
                          simp [Leaf.read] at h1; subst h1
                          exact ⟨s', pr.byteIdx, a2, rfl, h2, hTabGet.symm⟩
                        | _ => simp [Leaf.read] at h1
                      | _ => simp [Leaf.read] at h1
                · simp [fn2, fn2?] at hTabGet
              obtain ⟨s, p, c2, hCArgsEq, hReadP, hTabValEq⟩ := hArgsExtract
              have hCVal : c = .scalar (.uint32 (String.Pos.Raw.get s ⟨p⟩).val) := by
                rw [hTabValEq] at hValEq hHeapEq
                cases c with
                | scalar sc =>
                  simp only [build] at hValEq
                  have := Spec.Value.scalar.inj hValEq; subst this; rfl
                | erased | tagged _ _ => simp [build] at hValEq
                | leaf o =>
                  have hSz := congrArg Array.size hHeapEq
                  simp [build, Spec.alloc] at hSz
              subst hCVal
              simp only [answer, lane, Except.ok.injEq] at hCallBase
              subst resp
              rw [hArrEq] at hVals
              obtain ⟨t, hResMem, hMir⟩ := store.mirror rel
              obtain ⟨loc, cell, hCell, hLv, hObjStr, hMap, hRep⟩ :=
                unpack_string_and_canonical_pos hMir hMemRel.1 hMemRel.2.blocks hCanonNat hLive
                  hVals hContents ⟨c2, hCArgsEq, hReadP⟩
              have hStrAt : StringAt b.mem ws s :=
                stringAt_of_heapRel (linkedReportFinish_ge_heapBase art.linked)
                  hResMem hMir hMemRel.2 hMemRel.1 hCell hLv hObjStr hMap
              have hRun := rawGet_runs (tail := tail) pos hClosed
                hC1 hC2 hC5 hC6 hC7
                hRawGetAdapt hFuncAt hA1 hF1 hA2 hF2 hA5 hF5 hA6 hF6 hA7 hF7
                ⟨expIdx, gExp, hC8, hA8, hF8⟩ ⟨widthIdx, gWidth, hC9, hA9, hF9⟩
                hResMem hStrAt hRep
              have hArgsRev : args.reverse ++ tail =
                  [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
                rw [hArgsEq]; rfl
              rw [hArgsRev]
              obtain ⟨N, hN⟩ := hRun
              refine ⟨N, fun fuel hFuel => ?_⟩
              obtain ⟨out, b', hRunEq, rfl, rfl⟩ := hN fuel hFuel
              refine ⟨_, b', hRunEq, ?_, ?_⟩
              · simp [hImpResultsLen, ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt32]
              · refine store.response rel rfl rfl ?_
                refine canonicalNatLive_observe_none ?_
                have hObs : hostedServices.observe (scalarExternalTarget mod)
                    ((concreteExternalRequest op .uint32 lanes.toArray).event
                      a.host.runtime.heap a.host.runtime.world
                      (ConcreteValue.word32 (Word32.ofUInt32 (String.Pos.Raw.get s ⟨p⟩).val)).toLaneValue
                      a.host.runtime.world) = none := by
                  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest,
                    op, hOrd, Bool.false_eq_true, ↓reduceIte]
                  rw [hTargetEq, hAns]
                  rfl
                exact hObs
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hTrap hEnds
    exact (posRawRead_no_exhausted_trap hPriv (.inl rfl) hOrd (store.pinned rel) hTrap
      (store.exhausted a' hEnds)).elim

/-- End-to-end all-`Nat` `ScalarHelperOperation` for `String.Pos.Raw.isValid` against
`canonicalNatLiveTarget mod tables (scalarExternalTarget mod)` (covering immediate, 1-limb,
and arbitrary multi-limb `Nat` positions `p ≥ 2^64`). Plugs directly into the joint
`ExternalOperations` table. -/
theorem scalarHelperOperation_rawIsValid {mod : Spec.Module} {art : BinaryArtifact}
    {hosted : HostedArtifact} {l : Nat}
    (hPriv : PrivateScalarImports mod)
    (hKept : Kept art.linked.functions stringPosRawReadGroup)
    (hPresent : ∀ f ∈ stringPosRawReadGroup, ∃ k ∈ art.linked.functions, k.name = f.name)
    (hSigImp : ∀ srcImp, hosted.symbolic.imports[l]? = some srcImp →
      srcImp.key = .external ``String.Pos.Raw.isValid →
      (∃ k1, srcImp.signature.params = #[.object, k1] ∧ k1.valueType = .i32) ∧
      srcImp.signature.results = #[.uint8] ∧
      (∀ t, srcImp.externalTypes? = some t → t.isPanicCore = false)) :
    ScalarHelperOperation art hosted
      (canonicalNatLiveTarget mod (ClosureTables.ofModule hosted.symbolic)
        (scalarExternalTarget mod))
      ``String.Pos.Raw.isValid l ResidentString.rawIsValidFunction := by
  intro rows decoded hosts d hSame hRes imp srcImp hOrig hAdaptImp hKey i actual adapted
    hSameFn hAdaptActual hFuncAt g hHeapStart R ends store V view full z
  obtain ⟨types, resOpt, host, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at hRes hOrig hKey
  obtain ⟨⟨k1, hParams, hk1⟩, hResults, hNotPanic⟩ := hSigImp srcImp hOrig hKey
  have hResSome : resOpt = some .uint8 := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := ``String.Pos.Raw.isValid
    paramTypes := types.params
    resultType := types.result
    signature := srcImp.signature
    isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .uint8) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]
    simp only [Option.map_some, hHostFn]
    rfl
  have hClosed : (translated art.linked rows).imports = [] := by
    simp [translated, d.closed]
  obtain ⟨pos, valStrIdx, _, lenIdx, bndIdx, _, expIdx, _,
    gValStr, _, gLen, gBnd, _, gExp, _,
    hC1, _, hC5, hC6, _, hC8, _,
    hA1, hF1, _, _, hA5, hF5, hA6, hF6, _, _, hA8, hF8, _, _⟩ :=
    decode_rawGet_callees d hKept hPresent
  have hRawIsValidAdapt : FirTalos.function art.linked ResidentString.rawIsValidFunction = .ok adapted := by
    have hTermOfRet : ∀ (f : Fir.Wasm.Function), f.body.getLast? = some .ret →
        FirTalos.functionTerminal art.linked f = [] := by
      intro f hLast
      unfold FirTalos.functionTerminal; dsimp only
      cases hChk : Fir.Wasm.checkInstructions
          { module := art.linked, function := f, locals := (f.params ++ f.locals).toList }
          (some []) f.body with
      | error _ => rfl
      | ok flow =>
        have hEq := Linker.functionTerminal_eq (m := art.linked) (f := f) ⟨flow, hChk⟩
        unfold FirTalos.functionTerminal at hEq; dsimp only at hEq
        rw [hChk] at hEq
        rw [hEq, Linker.terminal_eq, hLast]; simp [Linker.ends]
    have hTermActual := hTermOfRet actual (by rw [hSameFn.body]; rfl)
    have hTermRaw := hTermOfRet ResidentString.rawIsValidFunction rfl
    exact function_of_same hSameFn hAdaptActual (hTermRaw.trans hTermActual.symm)
  have hImpResultsLen : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, hOrig] at hAdaptImp
    cases Option.some.inj hAdaptImp
    simp [FirTalos.importDecl, hResults]
  refine operation_helper hClosed (translated_emitted d) hFuncAt hAdaptImp hEnvAt ?_ ?_
  · intro a a' b args vs tail rel hInv
    left
    have hInvCopy := hInv
    unfold externalFn externalStep at hInv
    dsimp only at hInv
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error _ => rw [hDec] at hInv; simp [trap] at hInv
    | ok lanes =>
      rw [hDec] at hInv; dsimp only at hInv
      have hDecObj : decodePhysicalLanes 0 [AbiKind.object, k1] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wp, hArgsEq, hLanesEq⟩ := decodePhysicalLanes_two_i32 hk1 hDecObj
      have hLiveCall := canonicalNatLive_of_return (m := mod)
        (tables := ClosureTables.ofModule hosted.symbolic)
        (store.pinned rel) hOrd hDec hInvCopy
      obtain ⟨q, h, am, hNameEq, hWf, hLive, hMemRel, hCanonNat, hVals⟩ := hLiveCall
      cases hCallInv : a.host.externals.invoke (concreteExternalRequest op .uint8 lanes.toArray)
          a.host.runtime with
      | error _ => rw [hCallInv] at hInv; simp [trap] at hInv
      | ok pair =>
        obtain ⟨rt', resLane⟩ := pair
        rw [hCallInv] at hInv; dsimp only at hInv
        split at hInv
        · next hTyOk =>
          simp only [Wasm.HostResult.Return.injEq] at hInv
          obtain ⟨rfl, rfl⟩ := hInv
          unfold ConcreteExternalImpl.invoke at hCallInv
          cases hCall : a.host.externals.call (concreteExternalRequest op .uint8 lanes.toArray)
              a.host.runtime with
          | error _ => rw [hCall] at hCallInv; simp at hCallInv
          | ok resp =>
            rw [hCall] at hCallInv
            simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCallInv
            obtain ⟨rfl, rfl⟩ := hCallInv
            have hCallBase := call_of_canonicalNatLive (m := mod)
              (tables := ClosureTables.ofModule hosted.symbolic)
              (by rwa [store.pinned rel] at hCall)
            have hArrEq : lanes.toArray.map ConcreteValue.ofLaneValue = #[.word32 ws, .word32 wp] := by
              rw [hLanesEq]; simp [ConcreteValue.ofLaneValue]
            simp only [hostedServices, concreteExternalRequest, op, hOrd, Bool.false_eq_true, ↓reduceIte,
              ExternalOracleReply] at hCallBase
            have hTargetEq : scalarExternalTarget mod ``String.Pos.Raw.isValid
                (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world =
                leafHost mod scalarTable q.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                  a.host.runtime.heap a.host.runtime.world := by
              have hQN : ``String.Pos.Raw.isValid = q.name := hNameEq
              rw [hQN]
              have hP := privateScalarImports_request_private hPriv hWf
              have hIO : (mod.metaOf q.name).publicIO = false := by
                obtain ⟨_, _, _, _, _, _, hPub, _, _⟩ := hWf; rw [hPub, hP]
              simp [scalarExternalTarget, withPublicHost, hIO]
            rw [hTargetEq] at hCallBase
            rcases leafHost_agrees mod scalarTable a.host.runtime.world hWf hLive hMemRel.heap hVals with
              ⟨r, _, hRef⟩ | ⟨c, _, hOk, hAns⟩
            · rw [hRef] at hCallBase; cases hCallBase
            · rw [hAns] at hCallBase
              obtain ⟨_, _, ⟨cArgs, tableVal, hContents, hTab, _, _, hValEq, hHeapEq, _, _⟩⟩ := leafMeaning_ok hOk
              have hTabValid : fn2 String.Pos.Raw.isValid cArgs = some tableVal := by
                have hQN : q.name = ``String.Pos.Raw.isValid := hNameEq.symm
                simpa [hQN, scalarTable, leafTable, natTable, intTable, byteTable, word32Table,
                  word64Table, usizeTable, stringTable] using hTab
              have hArgsExtract : ∃ s p c2,
                  cArgs = [.leaf (.string s), c2] ∧
                  Leaf.read (α := String.Pos.Raw) c2 = some ⟨p⟩ ∧
                  tableVal = .scalar (.uint8 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0)) := by
                rcases cArgs with _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩
                · simp [fn2, fn2?] at hTabValid
                · simp [fn2, fn2?] at hTabValid
                · cases h1 : Leaf.read (α := String) a1 with
                  | none => simp [fn2, fn2?, h1] at hTabValid
                  | some s =>
                    cases h2 : Leaf.read (α := String.Pos.Raw) a2 with
                    | none => simp [fn2, fn2?, h1, h2] at hTabValid
                    | some pr =>
                      simp [fn2, fn2?, h1, h2, Leaf.give] at hTabValid
                      cases a1 with
                      | leaf lo =>
                        cases lo with
                        | string s' =>
                          simp [Leaf.read] at h1; subst h1
                          exact ⟨s', pr.byteIdx, a2, rfl, h2, by
                            rw [← hTabValid]
                            simp [String.Pos.Raw.isValid_eq_true_iff]⟩
                        | _ => simp [Leaf.read] at h1
                      | _ => simp [Leaf.read] at h1
                · simp [fn2, fn2?] at hTabValid
              obtain ⟨s, p, c2, hCArgsEq, hReadP, hTabValEq⟩ := hArgsExtract
              have hCVal : c = .scalar (.uint8 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0)) := by
                rw [hTabValEq] at hValEq hHeapEq
                cases c with
                | scalar sc =>
                  simp only [build] at hValEq
                  have := Spec.Value.scalar.inj hValEq; subst this; rfl
                | erased | tagged _ _ => simp [build] at hValEq
                | leaf o =>
                  have hSz := congrArg Array.size hHeapEq
                  simp [build, Spec.alloc] at hSz
              subst hCVal
              simp only [answer, lane, Except.ok.injEq] at hCallBase
              subst resp
              rw [hArrEq] at hVals
              obtain ⟨t, hResMem, hMir⟩ := store.mirror rel
              obtain ⟨loc, cell, hCell, hLv, hObjStr, hMap, hRep⟩ :=
                unpack_string_and_canonical_pos hMir hMemRel.1 hMemRel.2.blocks hCanonNat hLive
                  hVals hContents ⟨c2, hCArgsEq, hReadP⟩
              have hStrAt : StringAt b.mem ws s :=
                stringAt_of_heapRel (linkedReportFinish_ge_heapBase art.linked)
                  hResMem hMir hMemRel.2 hMemRel.1 hCell hLv hObjStr hMap
              have hPages : 0 < b.mem.pages := by
                obtain ⟨_, hSH⟩ := hStrAt
                have hIn := hSH.inPages
                have hA := hSH.allocGe
                have hPB : wasmPageBytes = 65536 := rfl
                rw [hPB] at hIn
                unfold align8 headerBytes at hA
                omega
              have hRun := rawIsValid_runs (tail := tail) pos hClosed
                hC1 hC5 hC6 hC8
                hRawIsValidAdapt hFuncAt hA1 hF1 hA5 hF5 hA6 hF6 hA8 hF8
                hPages hResMem hStrAt hRep
              have hArgsRev : args.reverse ++ tail =
                  [.i32 (UInt32.ofNat wp.value), .i32 (UInt32.ofNat ws.value)] ++ tail := by
                rw [hArgsEq]; rfl
              rw [hArgsRev]
              obtain ⟨N, hN⟩ := hRun
              refine ⟨N, fun fuel hFuel => ?_⟩
              obtain ⟨out, b', hRunEq, rfl, rfl⟩ := hN fuel hFuel
              refine ⟨_, b', hRunEq, ?_, ?_⟩
              · cases String.Pos.Raw.isValid s ⟨p⟩ <;>
                  simp [hImpResultsLen, ConcreteValue.toLaneValue, physicalOfLane, Word32.ofUInt8]
              · refine store.response rel rfl rfl ?_
                refine canonicalNatLive_observe_none ?_
                have hObs : hostedServices.observe (scalarExternalTarget mod)
                    ((concreteExternalRequest op .uint8 lanes.toArray).event
                      a.host.runtime.heap a.host.runtime.world
                      (ConcreteValue.word32 (Word32.ofUInt8 (if String.Pos.Raw.isValid s ⟨p⟩ then 1 else 0))).toLaneValue
                      a.host.runtime.world) = none := by
                  simp only [hostedServices, ConcreteExternalRequest.event, concreteExternalRequest,
                    op, hOrd, Bool.false_eq_true, ↓reduceIte]
                  rw [hTargetEq, hAns]
                  rfl
                exact hObs
        · simp [trap] at hInv
  · intro a a' b args tail msg rel hTrap hEnds
    exact (posRawRead_no_exhausted_trap hPriv (.inr rfl) hOrd (store.pinned rel) hTrap
      (store.exhausted a' hEnds)).elim

set_option maxHeartbeats 1200000 in
/-- End-to-end all-`Nat` `MeetsContract binaryModel` theorem for the non-allocating `String.Pos.Raw`
read subset `{String.Pos.Raw.get, String.Pos.Raw.isValid}`!
When a module's external imports are drawn from `posRawReadExt` and live heap `Natural`s at
external calls are canonical (`CanonicalNatRequests`, covering ALL `Nat` positions including
immediate, 1-limb, and arbitrary multi-limb `p ≥ 2^64`), the compiled binary satisfies all three
clauses of `MeetsContract binaryModel` against `scalarExternalTarget mod`. -/
theorem binaryMeetsContract_stringPosRawRead
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → posRawReadExt f)
    (canonNat : CanonicalNatRequests mod (ClosureTables.ofModule h.artifact.symbolic))
    (imports : ExternalImports posRawReadExt artifact.artifact.source)
    (fresh : ∀ name, posRawReadExt name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : MixedPlacement posRawReadExt entries artifact.artifact h.artifact
      (canonicalNatLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
        (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  let tables := ClosureTables.ofModule h.artifact.symbolic
  let tgt := canonicalNatLiveTarget mod tables (scalarExternalTarget mod)
  have noPanic : ¬ posRawReadExt ResidentPanicReport.panicFunction.name := by
    rintro (hEq | hEq) <;> cases hEq
  have calls : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ClosedSource.PrivatePureScalarCallsFrom mod (Spec.stickyRcPolicy .bits32) src entry input := by
    intro input legal n st atState f xs call d attr found value _
    exact (handled input legal).invoke privateImports agrees atState call found value accepted
  have noLeaf : ModuleScalarNoLeaf mod := by
    intro req wf
    obtain ⟨_, d, found, external, _⟩ := wf
    exact posRawRead_noLeaf req.name (covered _ d found _ external)
  have compiled := (Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled).1
  obtain ⟨c, ρ, layout, external, runtime⟩ :=
    placed.resolve compiled empty imports noPanic fresh
  obtain ⟨link, _, _⟩ := EntryLink.compiled compiled h empty
  have hOracleRel : OracleRel mod (MemRel true tables) src tgt :=
    canonicalNatLive_oracleRel canonNat
      (privateScalarLeaf_oracleRel (tables := tables) privateImports noLeaf agrees)
  have hFrugal : Frugal mod (MemRel true tables) src tgt :=
    canonicalNatLive_frugal canonNat (privateScalarLeaf_frugal (tables := tables) privateImports agrees)
  have hCursor : ExternalCallCursorGrow posRawReadExt (hostedServices.externals tgt) :=
    canonicalNatLive_cursorGrow (posRawRead_cursorGrow mod)
  have hosted : MeetsContract (hostedModelIn (.lists CallGuard.strict) hostedServices)
      h src tgt := by
    rcases kind with regular | ground
    · exact compiled_meetsContract_of_protocol h src tgt accepted (closuresReady_of_compile h) admissible hOracleRel
        (.inl regular)
    · have unslotted : entry ∉ instanceSlots h.artifact := by
        unfold instanceSlots
        rw [cacheDeclarationNames h.artifact, link.empty]
        simp
      obtain ⟨d, body, t, found, code, repr⟩ := compiled_code_entry h accepted
      have nullary : d.params = #[] := by
        cases emptyParams : d.params.isEmpty with
        | true => simpa using emptyParams
        | false =>
          have reg := regular_of_nonempty_params accepted found emptyParams
          rw [ground] at reg; cases reg
      exact compiled_meetsContract_of_simpleGround h src tgt accepted (closuresReady_of_compile h) admissible
        hOracleRel (.inr unslotted) found nullary ground code repr
  have hSupp : SupportedExternalKeys posRawReadExt artifact.artifact.source := by
    intro i mem
    rcases imports i mem with ⟨op, eq, _⟩ | sup
    · exact .inl ⟨op, eq⟩
    · exact .inr sup
  have hNoFail : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ∀ n tr world why,
        Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
          (Spec.start mod entry input.args input.rt) n ≠ .inl (.definedFail tr world why) :=
    fun input legal =>
      ClosedSource.noDefinedFailAtTime (accepted_start accepted).2 legal.trace privateImports
        (calls input legal)
  refine ⟨?_, ?_, binaryModel_validCutIsReal artifact src (scalarExternalTarget mod)⟩
  · exact binaryArtifactRefines_of_pinned (tgt := tgt) artifact h accepted empty layout
      (fun same tables hosts resolved rows decoded d input init _ _ =>
        (external.operations compiled imports runtime same tables resolved d init).1)
      (fun input legal u run =>
        ClosedSource.outcome_privateScalar (accepted_start accepted).2 privateImports
          (calls input legal) run)
      hosted.1
  · intro input init valid start room tr w ev behavior
    obtain ⟨out, run, matchOut⟩ := behavior
    cases out <;> cases matchOut
    obtain ⟨compiled', bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
      typedExportLookup artifact.compiled
    obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes compiled'
    obtain ⟨link', same, tables'⟩ := EntryLink.compiled compiled' h empty
    obtain ⟨_, resolve⟩ := HostedCompileResolves.resolveHosts_of_hostedBackend_accepted accepted h
    obtain ⟨hosts, resolved⟩ := resolveHosts_reuse (reuse := .lists CallGuard.strict) resolve
    have importsH : SupportedExternalKeys posRawReadExt h.artifact.symbolic := same.symm ▸ hSupp
    have route : RoutedEntryGrowth h hosts tgt := by
      intro m n r mid order adapted calls resolution
      have resolvedN : resolveHostsIn (.lists calls) n = .ok hosts := by
        rwa [order.output, FirTalos.TailCallRefinement.resolveHostsIn_eliminateDirectSelfCalls _ order.elim] at resolution
      have importsN : SupportedExternalKeys posRawReadExt n := by
        obtain ⟨_, _, moduleEq⟩ := FirTalos.TailCallRefinement.eliminateDirectSelfCalls_module_eq order.elim
        unfold SupportedExternalKeys at importsH
        rw [order.output, moduleEq] at importsH
        exact importsH
      intro c trap i s t fixed step
      exact growingAt_of_importedCallsGrowAt
        (importedCallsGrowAt_of_resolved_externalImports adapted resolvedN importsN hCursor) fixed step
    obtain ⟨bound, prims, oracle, host, cost, small⟩ := room
    have smallSrc := transfer input init valid start bound prims oracle host cost small
    have operations := (external.operations compiled' imports runtime same tables' resolved d init).2
    obtain ⟨_, _, _, found, isCode, repr⟩ := compiled_code_entry h accepted
    have requested := Binary.CompiledAbi.requested_of_resolved bytes artifact.exported
    obtain ⟨live, target, localFn, offset, f, row, params, _⟩ :=
      requested_entry (code := c) (ρ := ρ) compiled' d requested link' artifact.exported
    obtain ⟨world, am, state, args⟩ := start
    obtain ⟨blocks, related⟩ := state.heap
    let initial := binaryHostedInit artifact.artifact rows blocks init
    have startH := binaryHostedInit_related (blocks := blocks) (input := input) (init := init)
      artifact h same d ⟨world, am, ⟨related, state.caches, state.host⟩, args⟩
    have count : init.args.size = f.numParams :=
      args.1.trans ((binary_entry_arity compiled' link' artifact.exported valid).trans params.symm)
    have body := entry_bounded_with_externals (init := initial) (tgt := tgt) h accepted link'.empty
      found kind isCode repr valid (by change entry ∉ binarySlots artifact.artifact; rw [binarySlots_empty empty]; simp)
      startH resolved row count bound admissible hOracleRel hFrugal smallSrc (hNoFail input valid) route
    have realRow := offset.symm ▸ row
    have growth : GrowingAt h.artifact.adapted.wasmModule hosts.env (hostedServices.externals tgt) :=
      growingAt_of_importedCallsGrowAt (importedCallsGrowAt_of_resolved_externalImports
        h.artifact.adaptedFromSource resolved importsH hCursor)
    have outer := hostedCall_bounded_external (hosted := h.artifact) (tgt := tgt)
      (a := entryStore h.artifact initial (hostedServices.externals tgt))
      resolved localFn realRow count rfl growth body
    exact pinned_binary_excludes (init := init) (tgt := tgt) compiled' d link' layout resolved related
      localFn realRow count operations (binarySlots_empty empty) live outer (target.symm ▸ run) tr w ev rfl

/-- `HostedValidate`-backed corollary of `binaryMeetsContract_stringPosRawRead` that
recovers the hosted artifact directly from the checked binary (dropping the explicit
`h : CompiledArtifact FirTalos.hostedBackend ...` premise) for ALL canonical `Nat` positions
including multi-limb `p ≥ 2^64`. -/
theorem binaryMeetsContract_stringPosRawRead_of_binary
    {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround)
    (privateImports : PrivateScalarImports mod)
    (admissible : Spec.ExternalOracle.Admissible mod src)
    (agrees : Interprets mod scalarPrimitives src)
    (covered : ∀ f d, mod.program.findDecl? f = some d → ∀ attr, d.value = .extern attr → posRawReadExt f)
    (canonNat : ∀ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      CanonicalNatRequests mod (ClosureTables.ofModule h.artifact.symbolic))
    (imports : ExternalImports posRawReadExt artifact.artifact.source)
    (fresh : ∀ name, posRawReadExt name → ∀ f ∈ artifact.artifact.source.functions,
      name ≠ BinaryNames.reference artifact.artifact.source f.name)
    (placed : ∀ h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry,
      MixedPlacement posRawReadExt entries artifact.artifact h.artifact
        (canonicalNatLiveTarget mod (ClosureTables.ofModule h.artifact.symbolic)
          (scalarExternalTarget mod)))
    (handled : ∀ input, LegalInput mod entry (binarySlots artifact.artifact) src
      (binaryHeapRel artifact.artifact) HostedAbiMatches artifact.abi input →
      ScalarHandled mod src entry input)
    (transfer : ScalarWitnessTransfer artifact src) :
    MeetsContract binaryModel artifact src (scalarExternalTarget mod) := by
  obtain ⟨compiled, bytes⟩ := Binary.CompilerImports.binaryBackend_compile_ok_decomp
    typedExportLookup artifact.compiled
  obtain ⟨h⟩ := HostedValidate.artifacts_of_checked_binary compiled
    (accepted_start accepted).1 entry (Binary.CompiledAbi.requested_of_resolved bytes artifact.exported)
  exact binaryMeetsContract_stringPosRawRead artifact h accepted empty kind privateImports
    admissible agrees covered (canonNat h) imports fresh (placed h) handled transfer

end EndToEndContract

/-! ## Section 5: Multi-limb `Nat` reference theorem & executable binary probes -/

section CounterexampleAndProbes

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder

/-- Exact Lean / `scalarPrimitives` outputs on the concrete multi-limb input `s = "a"`,
`p = 2^64` across all 6 remaining `stringTable` primitives.
With `ResidentString.validateBigNatural` + `loadPositionParts` fixed
(cf. `bugs/FIR-BUG-wasm-none-string-pos-raw-multilimb-trap.md`, `status: fixed`),
all 5 `String.Pos.Raw.*` Wasm helpers now match these exact values on `p = 2^64`
without trapping (verified both by our all-`Nat` theorems in Sections 1–2 and the
compiled-binary `#guard` probes below), while `ByteArray.emptyWithCapacity (2^64)`
traps cleanly through `ResidentAllocator.oomTrapName` (setting `oomFrontierMark`). -/
theorem rawPos_multilimb_lean_values :
    String.Pos.Raw.get "a" ⟨2 ^ 64⟩ = 'A' ∧
    String.Pos.Raw.isValid "a" ⟨2 ^ 64⟩ = false ∧
    String.Pos.Raw.next "a" ⟨2 ^ 64⟩ = ⟨2 ^ 64 + 1⟩ ∧
    String.Pos.Raw.prev "a" ⟨2 ^ 64⟩ = ⟨2 ^ 64 - 1⟩ ∧
    String.Pos.Raw.extract "a" ⟨0⟩ ⟨2 ^ 64⟩ = "a" ∧
    String.Pos.Raw.extract "a" ⟨2 ^ 64⟩ ⟨2 ^ 64⟩ = "" ∧
    ByteArray.emptyWithCapacity (2 ^ 64) = ByteArray.empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rfl

/-! ### Executable compiled-binary Talos probes for all 6 primitives -/

private def borrowedExternProgram (name : Name) (params : List Expr) (result : Expr) :
    ImpureProgram :=
  let ps := (params.mapIdx fun i t =>
    (⟨⟨.num `x i⟩, `x, t, true⟩ : LCNF.Param .impure)).toArray
  let call := LCNF.LetValue.fap name (ps.map fun p => .fvar p.fvarId)
  let y : FVarId := ⟨`y⟩
  ⟨#[{ name := `entry, params := ps, levelParams := [], type := result, inlineAttr? := none,
        value := .code (.let ⟨y, `y, result, call⟩ (.return y)) },
     { name, params := ps, levelParams := [], type := result, inlineAttr? := none,
        value := .extern ⟨[]⟩ }]⟩

/-- Compile `p`, decode its closed Wasm binary, construct a `TargetInit` containing live `"a"`
(at `strAddr`) and live 2-limb `2^64` (at `bigAddr`) above `linkedReportFinish art.linked`,
and execute `entry` via `binaryInitialStore` + `Wasm.run 50000`. -/
private def runBinaryProbe (p : ImpureProgram) (makeArgs : Word32 → Word32 → Array ConcreteValue)
    (check : Wasm.Module → BinaryArtifact → Nat → Wasm.Result Unit → Bool) : Bool := Id.run do
  let .ok art := typedBinaryBackend.compile p #[`entry] | return false
  let .ok d := decodeWasmModule art.bytes | return false
  let some (exp, _) := typedBinaryBackend.lookupExport art `entry | return false
  let base := linkedReportFinish art.linked
  let s0 : MemoryState := { memory := Array.replicate (2 * wasmPageBytes) 0, heapCursor := base }
  let .ok (s1, strAddr) := allocateString s0 "a" | return false
  let .ok (s2, bigAddr) := allocateNatural s1 (2 ^ 64) | return false
  let init : TargetInit := {
    args := makeArgs strAddr bigAddr
    hostAddrs := []
    world := 0
    state := { mem := s2, caches := [] } }
  let st0 := binaryInitialStore d (binarySlots art) init
  let res := Wasm.run 50000 d exp st0 (binaryEntryArgs init) {}
  return check d art s2.heapCursor res

private def immWord (n : Nat) : ConcreteValue :=
  .word32 (Word32.ofUInt32 (UInt32.ofNat (2 * n + 1)))

open LCNF.ImpureType (object tobject uint32 uint8)

-- Probe 1: `String.Pos.Raw.get "a" 0` → `'a'` (`97`); `get "a" 1` → `'A'` (`65`);
-- `get "a" (2^64)` → `'A'` (`65`) without trapping!
#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.get [object, tobject] uint32)
  (fun s _ => #[.word32 s, immWord 0])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 97 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.get [object, tobject] uint32)
  (fun s _ => #[.word32 s, immWord 1])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 65 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.get [object, tobject] uint32)
  (fun s b => #[.word32 s, .word32 b])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 65 | _ => false)

-- Probe 2: `String.Pos.Raw.isValid "a" 0` → `1`; `isValid "a" 2` → `0`;
-- `isValid "a" (2^64)` → `0` (`false`) without trapping!
#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.isValid [object, tobject] uint8)
  (fun s _ => #[.word32 s, immWord 0])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 1 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.isValid [object, tobject] uint8)
  (fun s _ => #[.word32 s, immWord 2])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 0 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.isValid [object, tobject] uint8)
  (fun s b => #[.word32 s, .word32 b])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 0 | _ => false)

-- Probe 3: `String.Pos.Raw.next "a" 0` → tagged `1` (`3`);
-- `next "a" (2^64)` → fresh 2-limb `Nat` `2^64 + 1` (limbs `[1, 1]`)!
#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.next [object, tobject] tobject)
  (fun s _ => #[.word32 s, immWord 0])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 3 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.next [object, tobject] tobject)
  (fun s b => #[.word32 s, .word32 b])
  (fun _ _ _ r => match r with
    | .Success [.i32 addr] st =>
        st.mem.read32 (addr + 20) == 2 &&
        st.mem.read32 (addr + 32) == 1 && st.mem.read32 (addr + 36) == 0 &&
        st.mem.read32 (addr + 40) == 1 && st.mem.read32 (addr + 44) == 0
    | _ => false)

-- Probe 4: `String.Pos.Raw.prev "a" 1` → tagged `0` (`1`);
-- `prev "a" (2^64)` → fresh 1-limb `Nat` `2^64 - 1` (`0xFFFFFFFF_FFFFFFFF`)!
#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.prev [object, tobject] tobject)
  (fun s _ => #[.word32 s, immWord 1])
  (fun _ _ _ r => match r with | .Success [.i32 v] _ => v == 1 | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.prev [object, tobject] tobject)
  (fun s b => #[.word32 s, .word32 b])
  (fun _ _ _ r => match r with
    | .Success [.i32 addr] st =>
        st.mem.read32 (addr + 20) == 1 &&
        st.mem.read32 (addr + 32) == 0xFFFFFFFF && st.mem.read32 (addr + 36) == 0xFFFFFFFF
    | _ => false)

-- Probe 5: `String.Pos.Raw.extract "a" 0 1` → `"a"`;
-- `extract "a" 0 (2^64)` → `"a"`; `extract "a" (2^64) (2^64)` → `""`!
#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.extract [object, tobject, tobject] object)
  (fun s _ => #[.word32 s, immWord 0, immWord 1])
  (fun _ _ cur r => match r with
    | .Success [.i32 addr] st =>
        addr == UInt32.ofNat cur && st.mem.read32 (addr + 20) == 1 && st.mem.bytes (addr.toNat + 32) == 97
    | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.extract [object, tobject, tobject] object)
  (fun s b => #[.word32 s, immWord 0, .word32 b])
  (fun _ _ cur r => match r with
    | .Success [.i32 addr] st =>
        addr == UInt32.ofNat cur && st.mem.read32 (addr + 20) == 1 && st.mem.bytes (addr.toNat + 32) == 97
    | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``String.Pos.Raw.extract [object, tobject, tobject] object)
  (fun s b => #[.word32 s, .word32 b, .word32 b])
  (fun _ _ cur r => match r with
    | .Success [.i32 addr] st =>
        addr == UInt32.ofNat cur && st.mem.read32 (addr + 20) == 0
    | _ => false)

-- Probe 6: `ByteArray.emptyWithCapacity 0` → fresh `ByteArray` at `cur` (`aux1 = 0, aux2 = 0`);
-- `ByteArray.emptyWithCapacity 16` → fresh `ByteArray` at `cur` (`aux1 = 0, aux2 = 16`);
-- `ByteArray.emptyWithCapacity (2^64)` → CLEAN marked OOM trap (`frontier == 0xFFFFFFFF`)!
#guard runBinaryProbe (borrowedExternProgram ``ByteArray.emptyWithCapacity [tobject] object)
  (fun _ _ => #[immWord 0])
  (fun _ _ cur r => match r with
    | .Success [.i32 addr] st =>
        addr == UInt32.ofNat cur && st.mem.read32 (addr + 20) == 0 && st.mem.read32 (addr + 24) == 0
    | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``ByteArray.emptyWithCapacity [tobject] object)
  (fun _ _ => #[immWord 16])
  (fun _ _ cur r => match r with
    | .Success [.i32 addr] st =>
        addr == UInt32.ofNat cur && st.mem.read32 (addr + 20) == 0 && st.mem.read32 (addr + 24) == 16
    | _ => false)

#guard runBinaryProbe (borrowedExternProgram ``ByteArray.emptyWithCapacity [tobject] object)
  (fun _ b => #[.word32 b])
  (fun d _ _ r => match r with
    | .Trap st "unreachable" => readFrontier d st 0 == oomFrontierMark.toNat
    | _ => false)

end CounterexampleAndProbes

end FirTalos.Binary.StringPosRawContract
