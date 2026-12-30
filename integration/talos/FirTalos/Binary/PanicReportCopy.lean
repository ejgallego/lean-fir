import FirTalos.Binary.PanicReportProof
import FirTalos.Binary.LinkerStringPosRaw

set_option autoImplicit false

/-!
# Dynamic UTF-8 copy loop in the panic-report appender

This file proves the byte-copy loop emitted by `ResidentPanicReport.appendFunction`.
The loop reads the UTF-8 payload after a live String header and writes it after the
panic-record header.  The caller supplies the range and separation facts established
by the panic-report descriptor and the String object.
-/

namespace FirTalos.Binary.PanicReportCopy

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport
open FirTalos.Binary.LinkerStringPosRaw

open private u32 messageParam usedLocal remainingLocal lengthLocal recordLocal indexLocal
  copyLoop appendLocals appendRecord requireField from Fir.Wasm.Emit.ResidentPanicReport
open private byteArray_toList_eq_data_toList from FirTalos.Binary.PanicReportProof

private theorem toNat_add_of_lt (a : UInt32) (n : Nat)
    (h : a.toNat + n < UInt32.size) :
    (a + UInt32.ofNat n).toNat = a.toNat + n := by
  rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt h]

/-- The actual Talos loop produced for `appendFunction`. -/
def appendCopyLoopProgram : Wasm.Program := [
  .loop 0 0 [
    .localGet 5,
    .localGet 4,
    .ltU,
    .iff 0 0 [
      .localGet 3,
      .localGet 5,
      .add,
      .localGet 0,
      .localGet 5,
      .add,
      .load8U (UInt32.ofNat headerBytes),
      .store8 (UInt32.ofNat recordHeaderBytes),
      .localGet 5,
      .const 1,
      .add,
      .localSet 5,
      .br 1] []]]

/-- The symbolic body of the loop, before the adapter resolves locals. -/
private def appendCopyLoop : List Fir.Wasm.Instruction := [
  .localGet indexLocal,
  .localGet lengthLocal,
  .i32LtU,
  .ifElse [
    .localGet recordLocal,
    .localGet indexLocal,
    .i32Add,
    .localGet messageParam,
    .localGet indexLocal,
    .i32Add,
    .i32Load8U .uint32 (u32 headerBytes),
    .i32Store8 .uint32 (u32 recordHeaderBytes),
    .localGet indexLocal,
    .i32Const .uint32 1,
    .i32Add,
    .localSet indexLocal,
    .br copyLoop] []]

private theorem copyMemBytes_eq_writeBytes (mem : Wasm.Mem) {dst : UInt32}
    (f : Nat → UInt8) (bytes : List UInt8)
    (fit : dst.toNat + bytes.length ≤ UInt32.size)
    (hByte : ∀ i (hi : i < bytes.length), f i = bytes[i]'hi) :
    LinkerStringPosRaw.copyMemBytes mem dst f bytes.length =
      mem.writeBytes dst.toNat bytes := by
  cases mem with
  | mk pages old =>
    cases hCopy : LinkerStringPosRaw.copyMemBytes ⟨pages, old⟩ dst f bytes.length with
    | mk pages' copied =>
      have hPage : pages' = pages := by
        have h := congrArg Wasm.Mem.pages hCopy
        simpa [LinkerStringPosRaw.copyMemBytes_pages] using h.symm
      have hBytesEq : copied = (Wasm.Mem.writeBytes ⟨pages, old⟩ dst.toNat bytes).bytes := by
        funext x
        have hProj : (LinkerStringPosRaw.copyMemBytes ⟨pages, old⟩ dst f bytes.length).bytes x =
            copied x := by
          simpa using congrArg (fun m : Wasm.Mem => m.bytes x) hCopy
        calc
          copied x = (LinkerStringPosRaw.copyMemBytes ⟨pages, old⟩ dst f bytes.length).bytes x :=
            hProj.symm
          _ = (Wasm.Mem.writeBytes ⟨pages, old⟩ dst.toNat bytes).bytes x := by
            by_cases hIn : dst.toNat ≤ x ∧ x < dst.toNat + bytes.length
            · let i := x - dst.toNat
              have hi : i < bytes.length := by dsimp [i]; omega
              have hx : dst.toNat + i = x := by dsimp [i]; omega
              rw [← hx, LinkerStringPosRaw.copyMemBytes_inside ⟨pages, old⟩ fit hi,
                FirTalos.Binary.PanicReportProof.writeBytes_bytes_inside ⟨pages, old⟩
                  dst.toNat bytes i hi,
                hByte i hi]
            · have hOut : x < dst.toNat ∨ dst.toNat + bytes.length ≤ x := by omega
              rw [LinkerStringPosRaw.copyMemBytes_outside ⟨pages, old⟩ fit hOut,
                FirTalos.Binary.PanicReportProof.writeBytes_bytes_outside ⟨pages, old⟩
                  dst.toNat bytes x hOut]
      subst pages'
      change Wasm.Mem.mk pages copied =
        Wasm.Mem.mk pages (Wasm.Mem.writeBytes ⟨pages, old⟩ dst.toNat bytes).bytes
      rw [Wasm.Mem.mk.injEq]
      exact ⟨rfl, hBytesEq⟩

/-- Loop WP for the byte-copy portion of the actual panic-report appender.

The function has one pointer parameter and five locals in emitter order.
`message` and `record` point at the object and record headers; the loop copies
the payload after each header.  All other store fields and the arbitrary
value-stack tail are preserved. -/
theorem appendFunction_copyLoop_wp {host : Type} {env : Wasm.HostEnv host}
    {module : Wasm.Module} {st : Wasm.Store host} {desc : Descriptor}
    {w : Fir.Wasm.Concrete.Word32} {msg : String} {hdr : Header}
    {used remaining : UInt32} {record : UInt32} {tail : List Wasm.Value}
    (hStr : StringHeaderAt st.mem w msg hdr)
    (hDescU32 : desc.finish ≤ UInt32.size)
    (hDescPages : desc.finish ≤ st.mem.pages * wasmPageBytes)
    (hDestInReport : record.toNat + recordHeaderBytes + msg.utf8ByteSize ≤ desc.finish)
    (hSourceAfter : desc.finish ≤ w.value) :
    Wasm.wp module appendCopyLoopProgram
      (fun c =>
        c = .Fallthrough
          { st with mem := (st.mem.writeBytes
              (record.toNat + recordHeaderBytes) msg.toUTF8.toList) }
          { params := [.i32 (UInt32.ofNat w.value)],
            locals := [.i32 used, .i32 remaining, .i32 record,
              .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 (UInt32.ofNat msg.utf8ByteSize)],
            values := tail })
      st
      { params := [.i32 (UInt32.ofNat w.value)],
        locals := [.i32 used, .i32 remaining, .i32 record,
          .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 0],
        values := tail } env := by
  have hU32 : UInt32.size = 4294967296 := rfl
  have hw : (UInt32.ofNat w.value).toNat = w.value := by
    apply UInt32.toNat_ofNat_of_lt'
    rw [hU32, ← Fir.Wasm.Bits32.wordModulus_eq]
    exact w.isLt
  have hBytesList : msg.toByteArray.toList = msg.toUTF8.toList := by
    exact congrArg ByteArray.toList String.toUTF8_eq_toByteArray.symm
  have hDataBytesList : msg.toByteArray.data.toList = msg.toUTF8.toList := by
    exact (byteArray_toList_eq_data_toList _).symm.trans hBytesList
  have hLenEq : msg.toByteArray.toList.length = msg.utf8ByteSize := by
    rw [byteArray_toList_eq_data_toList, Array.length_toList]
    exact String.size_toByteArray
  have hListData : msg.toByteArray.toList = msg.toByteArray.data.toList :=
    byteArray_toList_eq_data_toList _
  have hLenData : msg.toByteArray.data.toList.length = msg.utf8ByteSize := by
    calc
      msg.toByteArray.data.toList.length = msg.toByteArray.toList.length :=
        congrArg List.length hListData.symm
      _ = msg.utf8ByteSize := hLenEq
  have hLen : msg.utf8ByteSize < UInt32.size := by
    have hFit := hStr.lenFits
    rw [hU32] at hFit
    have hHeader : 0 < headerBytes + target.heapAlignment := by decide
    omega
  have hSrcBytesInAddr : (UInt32.ofNat w.value).toNat + headerBytes + msg.utf8ByteSize ≤ UInt32.size := by
    rw [hw]
    have hPayload : headerBytes + msg.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
      Nat.le_trans (Fir.Wasm.Concrete.align8_ge _) hStr.allocGe
    have hIn : w.value + hdr.allocationBytes.toNat ≤ UInt32.size := by
      simpa [hw] using hStr.inAddrSpace
    simpa [Nat.add_assoc] using Nat.le_trans (Nat.add_le_add_left hPayload w.value) hIn
  have hSrcBytesInPages : (UInt32.ofNat w.value).toNat + headerBytes + msg.utf8ByteSize ≤
      st.mem.pages * wasmPageBytes := by
    rw [hw]
    have hPayload : headerBytes + msg.utf8ByteSize ≤ hdr.allocationBytes.toNat :=
      Nat.le_trans (Fir.Wasm.Concrete.align8_ge _) hStr.allocGe
    have hIn : w.value + hdr.allocationBytes.toNat ≤ st.mem.pages * wasmPageBytes := by
      simpa [hw] using hStr.inPages
    simpa [Nat.add_assoc] using Nat.le_trans (Nat.add_le_add_left hPayload w.value) hIn
  have hDestBytesInAddr : record.toNat + recordHeaderBytes + msg.utf8ByteSize ≤ UInt32.size :=
    Nat.le_trans hDestInReport hDescU32
  have hDestBytesInPages : record.toNat + recordHeaderBytes + msg.utf8ByteSize ≤
      st.mem.pages * wasmPageBytes := Nat.le_trans hDestInReport hDescPages
  have hDataDisj : record.toNat + recordHeaderBytes + msg.utf8ByteSize ≤
      (UInt32.ofNat w.value).toNat + headerBytes := by
    rw [hw]
    have : record.toNat + recordHeaderBytes + msg.utf8ByteSize ≤ desc.finish := hDestInReport
    omega
  have hSourceByte : ∀ i (hi : i < msg.utf8ByteSize),
      st.mem.bytes ((UInt32.ofNat w.value).toNat + headerBytes + i) =
        msg.toByteArray.data.toList[i]'(by rw [hLenData]; exact hi) := by
    intro i hi
    have hb := hStr.byteAt i hi
    have hiData : i < msg.toByteArray.data.toList.length := by
      rw [hLenData]
      exact hi
    have hiArr : i < msg.toByteArray.data.size := by
      simpa [Array.length_toList] using hiData
    calc
      st.mem.bytes ((UInt32.ofNat w.value).toNat + headerBytes + i) =
          msg.toByteArray.data[i]'hiArr := hb
      _ = msg.toByteArray.data.toList[i]'hiData := (Array.getElem_toList hiData).symm
  let dst : UInt32 := record + UInt32.ofNat recordHeaderBytes
  have hDstPos : 0 < msg.utf8ByteSize → dst.toNat = record.toNat + recordHeaderBytes := by
    intro hPos
    dsimp [dst]
    exact toNat_add_of_lt record recordHeaderBytes (by omega)
  let f : Nat → UInt8 := fun i => st.mem.bytes ((UInt32.ofNat w.value).toNat + headerBytes + i)
  have hFitCopy : dst.toNat + msg.utf8ByteSize ≤ UInt32.size := by
    by_cases hZero : msg.utf8ByteSize = 0
    · simp [hZero]
      exact Nat.le_of_lt dst.toNat_lt_size
    · rw [hDstPos (Nat.pos_of_ne_zero hZero)]
      exact hDestBytesInAddr
  have hBytes : LinkerStringPosRaw.copyMemBytes st.mem dst f msg.utf8ByteSize =
      st.mem.writeBytes (record.toNat + recordHeaderBytes) msg.toUTF8.toList := by
    have hAt : ∀ i (hi : i < msg.toByteArray.data.toList.length),
        f i = msg.toByteArray.data.toList[i]'hi := by
      intro i hi
      have hiUtf : i < msg.utf8ByteSize := by
        calc i < msg.toByteArray.data.toList.length := hi
             _ = msg.utf8ByteSize := hLenData
      exact hSourceByte i hiUtf
    have hFitCopyList : dst.toNat + msg.toByteArray.data.toList.length ≤ UInt32.size := by
      rw [hLenData]
      exact hFitCopy
    have hEq := copyMemBytes_eq_writeBytes st.mem (dst := dst) f
      msg.toByteArray.data.toList hFitCopyList hAt
    by_cases hZero : msg.utf8ByteSize = 0
    · have hNil : msg.toByteArray.data.toList = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [hLenData]
        exact hZero
      have hNilBytes : msg.toByteArray.toList = [] := by
        rw [hListData]
        exact hNil
      simp [hZero, hNilBytes, LinkerStringPosRaw.copyMemBytes]
    · have hPos : 0 < msg.utf8ByteSize := Nat.pos_of_ne_zero hZero
      rw [hDataBytesList] at hEq
      simpa [hDstPos hPos, hLenEq] using hEq
  let Inv : Wasm.AssertionF host := fun cur s =>
    ∃ k, k ≤ msg.utf8ByteSize ∧
      cur = { st with mem := LinkerStringPosRaw.copyMemBytes st.mem dst f k } ∧
      s = { params := [.i32 (UInt32.ofNat w.value)],
            locals := [.i32 used, .i32 remaining, .i32 record,
              .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 (UInt32.ofNat k)],
            values := tail }
  let μ : Wasm.Store host → Wasm.Locals → Nat := fun _ s =>
    match s.locals with
    | [_, _, _, _, .i32 index] => msg.utf8ByteSize - index.toNat
    | _ => 0
  refine Wasm.wp_loop_cons Inv μ ⟨0, Nat.zero_le _, rfl, by simp⟩ ?_
  rintro cur s ⟨k, hk, rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ 5 < 1 by decide, show 5 < 6 by decide,
    show ¬ 4 < 1 by decide, show 4 < 6 by decide, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero,
    Wasm.wp_ltU_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hDone : k = msg.utf8ByteSize
  · subst hDone
    simp [Wasm.wp_nil, hBytes]
  · have hklt : k < msg.utf8ByteSize := by omega
    have hLenPos : 0 < msg.utf8ByteSize := by omega
    have hkU32 : k < UInt32.size := by omega
    have hIdxLt : UInt32.ofNat k < UInt32.ofNat msg.utf8ByteSize := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hkU32,
        UInt32.toNat_ofNat_of_lt' hLen]
      exact hklt
    have hDstK : (dst + UInt32.ofNat k).toNat = dst.toNat + k :=
      toNat_add_of_lt dst k (by omega)
    have hSrcPart : ((UInt32.ofNat w.value) + UInt32.ofNat k).toNat =
        (UInt32.ofNat w.value).toNat + k :=
      toNat_add_of_lt (UInt32.ofNat w.value) k (by omega)
    have hSrcK : ((UInt32.ofNat w.value) + UInt32.ofNat k + UInt32.ofNat headerBytes).toNat =
        (UInt32.ofNat w.value).toNat + headerBytes + k := by
      rw [toNat_add_of_lt (UInt32.ofNat w.value + UInt32.ofNat k) headerBytes]
      · rw [hSrcPart]
        omega
      · rw [hSrcPart]
        omega
    have hRecK : (record + UInt32.ofNat k).toNat = record.toNat + k := by
      exact toNat_add_of_lt record k (by omega)
    have hDstStep : (record + UInt32.ofNat k + UInt32.ofNat recordHeaderBytes).toNat =
        dst.toNat + k := by
      rw [toNat_add_of_lt (record + UInt32.ofNat k) recordHeaderBytes]
      · rw [hRecK, hDstPos hLenPos]
        omega
      · rw [hRecK]
        omega
    have hSrcLoadBound : (UInt32.ofNat w.value).toNat + k + headerBytes + 1 ≤
        st.mem.pages * wasmPageBytes := by
      omega
    have hDstStoreBound : record.toNat + k + recordHeaderBytes + 1 ≤
        st.mem.pages * wasmPageBytes := by
      omega
    have hHeaderNat : (UInt32.ofNat headerBytes).toNat = headerBytes :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hRecordHeaderNat : (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hPageBytes : wasmPageBytes = 65536 := rfl
    have hSrcLoadBound' : (UInt32.ofNat w.value).toNat + k + headerBytes + 1 ≤
        st.mem.pages * 65536 := by simpa [hPageBytes] using hSrcLoadBound
    have hDstStoreBound' : record.toNat + k + recordHeaderBytes + 1 ≤
        st.mem.pages * 65536 := by simpa [hPageBytes] using hDstStoreBound
    have hDstAddress : record + UInt32.ofNat k + UInt32.ofNat recordHeaderBytes =
        dst + UInt32.ofNat k := by
      apply UInt32.toNat_inj.mp
      rw [hDstStep, hDstK]
    have hSrcComm : UInt32.ofNat k + UInt32.ofNat w.value =
        UInt32.ofNat w.value + UInt32.ofNat k := UInt32.add_comm _ _
    have hSrcLoadIn : ¬ ((UInt32.ofNat k + UInt32.ofNat w.value).toNat +
        (UInt32.ofNat headerBytes).toNat + 1 >
        (LinkerStringPosRaw.copyMemBytes st.mem dst f k).pages * 65536) := by
      rw [hSrcComm]
      rw [hHeaderNat]
      rw [LinkerStringPosRaw.copyMemBytes_pages]
      rw [hSrcPart]
      exact Nat.not_lt.mpr hSrcLoadBound'
    have hDstComm : UInt32.ofNat k + record = record + UInt32.ofNat k := UInt32.add_comm _ _
    have hDstStoreIn : ¬ ((UInt32.ofNat k + record).toNat +
        (UInt32.ofNat recordHeaderBytes).toNat + 1 >
        (LinkerStringPosRaw.copyMemBytes st.mem dst f k).pages * 65536) := by
      rw [hDstComm]
      rw [hRecordHeaderNat]
      rw [hRecK]
      rw [LinkerStringPosRaw.copyMemBytes_pages]
      exact Nat.not_lt.mpr hDstStoreBound'
    have hReadSrc : (LinkerStringPosRaw.copyMemBytes st.mem dst f k).read8
        (UInt32.ofNat w.value + UInt32.ofNat k + UInt32.ofNat headerBytes) = f k := by
      unfold Wasm.Mem.read8
      rw [hSrcK]
      apply LinkerStringPosRaw.copyMemBytes_outside st.mem (by omega)
      right
      have : dst.toNat + msg.utf8ByteSize ≤ (UInt32.ofNat w.value).toNat + headerBytes := by
        rw [hDstPos hLenPos]
        exact hDataDisj
      omega
    have hReadSrcActual : (LinkerStringPosRaw.copyMemBytes st.mem dst f k).read8
        (UInt32.ofNat k + UInt32.ofNat w.value + UInt32.ofNat headerBytes) = f k := by
      rw [hSrcComm]
      exact hReadSrc
    have hByteRt : ∀ x : UInt8, x.toUInt32.toUInt8 = x := fun x => by
      apply UInt8.toNat_inj.mp
      simp
    have hNextIdx : (UInt32.ofNat k) + (1 : UInt32) = UInt32.ofNat (k + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hkU32,
        show (1 : UInt32).toNat = 1 by decide,
        UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]
    have hIndexNat : ((1 : UInt32) + UInt32.ofNat k).toNat = k + 1 := by
      rw [UInt32.add_comm, hNextIdx, UInt32.toNat_ofNat_of_lt' (by omega)]
    have hNextIdxActual : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
      rw [UInt32.add_comm, hNextIdx]
    simp
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show ¬ 3 < 1 by decide, show 3 < 6 by decide,
      show ¬ 5 < 1 by decide, show 5 < 6 by decide,
      show 0 < 1 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_add_cons, Wasm.wp_load8U_cons, Wasm.wp_store8_cons,
      Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
      ite_eq_right hSrcLoadIn, ite_eq_right hDstStoreIn,
      hReadSrcActual, hByteRt, hIdxLt]
    refine ⟨⟨k + 1, by omega, ?_, ?_⟩, ?_⟩
    · simp only [LinkerStringPosRaw.copyMemBytes, hDstComm, hDstAddress]
    · simp only [List.set_cons_succ, List.set_cons_zero, hNextIdxActual]
    · dsimp [μ]
      rw [hIndexNat, UInt32.toNat_ofNat_of_lt' (by omega)]
      omega

/-- The adapter output for the loop in `appendFunction` is the program proved below. -/
theorem appendFunction_adapted_loop {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    {desc : Descriptor}
    (adapted : FirTalos.function sm (appendFunction desc) = .ok tf) :
    ∃ pre post, tf.body = pre ++ appendCopyLoopProgram ++ post := by
  have hBody := FirTalos.Binary.LinkerStringPosRaw.adapted_body_of_map [] adapted (by simp) rfl
  simp only [appendFunction, appendRecord] at hBody
  simp [u32, messageParam, usedLocal, remainingLocal, lengthLocal, recordLocal, indexLocal,
    copyLoop, appendLocals, requireField] at hBody
  have hLoopMem : Wasm.Instruction.loop 0 0 [
      .localGet 5, .localGet 4, .ltU,
      .iff 0 0 [.localGet 3, .localGet 5, .add, .localGet 0, .localGet 5, .add,
        .load8U (UInt32.ofNat headerBytes), .store8 (UInt32.ofNat recordHeaderBytes),
        .localGet 5, .const 1, .add, .localSet 5, .br 1] []] ∈ tf.body := by
    rw [hBody]
    simp
  rcases List.mem_iff_append.mp hLoopMem with ⟨pre, post, hSplit⟩
  refine ⟨pre, post, ?_⟩
  simpa [appendCopyLoopProgram] using hSplit

end FirTalos.Binary.PanicReportCopy
