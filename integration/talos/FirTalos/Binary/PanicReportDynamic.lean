import FirTalos.Binary.PanicReportProof
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.PanicReportCopy

set_option autoImplicit false

namespace FirTalos.Binary.PanicReportDynamic

open Lean (FVarId)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport
open Fir.Compiler.Contract
open FirTalos.Concrete
open FirTalos.Binary.BinaryModel FirTalos.Binary.PanicReportProof
open FirTalos.Binary.LinkerStringPosRaw

open private messageParam usedLocal remainingLocal lengthLocal recordLocal indexLocal copyLoop
  appendLocals appendRecord requireField u32 from Fir.Wasm.Emit.ResidentPanicReport

/-- Exact decoded effect of calling the resident dynamic panic report appender. -/
def PanicAppendNext (desc : Descriptor) (msgs : Array Observed) (overflow : Bool)
    (used : Nat) (msg : String) (mem' : Wasm.Mem) : Prop :=
  if overflow then
    readPanicReports mem' desc = .ok (msgs, true)
  else if used + recordHeaderBytes + msg.utf8ByteSize ≤ desc.capacity then
    readPanicReports mem' desc = .ok (msgs.push (.report msg), false)
  else
    readPanicReports mem' desc = .ok (msgs, true)

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction h : bs.size - i using Nat.strong_induction_on generalizing i r with
  | _ d ih =>
    rw [ByteArray.toList.loop.eq_def]
    by_cases hi : i < bs.size
    · rw [ite_eq_left hi]
      rw [ih (bs.size - (i + 1)) (by omega) (i + 1) (bs.get! i :: r) rfl]
      have hiData : i < bs.data.size := hi
      have hDrop : bs.data.toList.drop i = bs.data[i] :: bs.data.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hiData)]
        simp
      have hGet : bs.get! i = bs.data[i] := by
        change bs.data[i]! = bs.data[i]
        exact getElem!_pos bs.data i hiData
      rw [hDrop, hGet, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [ite_eq_right hi]
      have hGeData : bs.data.toList.length ≤ i := by
        rw [Array.length_toList]; exact Nat.le_of_not_lt hi
      rw [List.drop_eq_nil_of_le hGeData, List.append_nil]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs 0 []

private theorem message_bytes_length (msg : String) :
    msg.toUTF8.toList.length = msg.utf8ByteSize := by
  rw [byteArray_toList_eq_data_toList, Array.length_toList]
  simp [String.toUTF8_eq_toByteArray]

private theorem message_fromUTF8 (msg : String) :
    String.fromUTF8? msg.toUTF8 = some msg := by
  simp [String.fromUTF8?, msg.isValidUTF8]

private theorem stringHeaderReads {mem : Wasm.Mem} {w : Fir.Wasm.Concrete.Word32}
    {msg : String} {hdr : Header} (hStr : StringHeaderAt mem w msg hdr) :
    mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerKindOffset) = ObjectKind.string.code ∧
    mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAux0Offset) = stringUtf8Marker ∧
    mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAux1Offset) =
      UInt32.ofNat msg.utf8ByteSize := by
  have hKind := hStr.headerAt.word 0 hdr.kind.code rfl
  have hMarker := hStr.headerAt.word 4 hdr.aux0 rfl
  have hLength := hStr.headerAt.word 5 hdr.aux1 rfl
  constructor
  · simpa [headerKindOffset, hStr.kind] using hKind
  constructor
  · simpa [headerAux0Offset, hStr.marker] using hMarker
  · simpa [headerAux1Offset, hStr.len] using hLength

private theorem wp_requireField_passed {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {Q : Wasm.Assertion host} {st : Wasm.Store host}
    {locals : Wasm.Locals} {rest : Wasm.Program} {vs : List Wasm.Value}
    {x i : Nat} {a : UInt32} {hdr : Header} {expected : UInt32}
    (at_ : FirTalos.ResidentArrayReads.HeaderAt st.mem a hdr)
    (local_ : locals.get x = some (.i32 a))
    (word : hdr.words[i]? = some expected)
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module
      ([.localGet x, .load32 (u32 (4 * i)), .const expected, .ne,
        .iff 0 0 [.unreachable] []] ++ rest)
      Q st { locals with values := vs } env := by
  refine FirTalos.ResidentArrayReads.wp_field at_ local_ word ?_
  change Wasm.wp module
    (.const expected :: .ne :: .iff 0 0 [.unreachable] [] :: rest)
    Q st { locals with values := .i32 expected :: vs } env
  rw [Wasm.wp_const_cons, Wasm.wp_ne_cons]
  simpa using FirTalos.ResidentArrayReads.wp_when next

private theorem wp_append_after_fallthrough {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {code suffix : Wasm.Program}
    {st st' : Wasm.Store host} {s s' : Wasm.Locals} {Q : Wasm.Assertion host}
    (hCode : Wasm.wp module code (fun c => c = .Fallthrough st' s') st s env)
    (hSuffix : Wasm.wp module suffix Q st' s' env) :
    Wasm.wp module (code ++ suffix) Q st s env := by
  have execAppend : ∀ fuel initialStore initialLocals,
      Wasm.exec fuel module initialStore initialLocals (code ++ suffix) env =
        match Wasm.exec fuel module initialStore initialLocals code env with
        | .Fallthrough nextStore nextLocals =>
            Wasm.exec fuel module nextStore nextLocals suffix env
        | other => other := by
    intro fuel initialStore initialLocals
    clear hCode hSuffix
    induction code generalizing initialStore initialLocals with
    | nil => simp [Wasm.exec]
    | cons instruction rest ih =>
      simp only [List.cons_append, Wasm.exec]
      cases hOne : Wasm.execOne fuel module initialStore initialLocals instruction env <;>
        simp [hOne, ih]
  unfold Wasm.wp at hCode hSuffix ⊢
  obtain ⟨nCode, hCode⟩ := hCode
  obtain ⟨nSuffix, hSuffix⟩ := hSuffix
  refine ⟨max nCode nSuffix, fun fuel hFuel => ?_⟩
  have hCodeRun := hCode fuel (le_trans (le_max_left nCode nSuffix) hFuel)
  have hSuffixRun := hSuffix fuel (le_trans (le_max_right nCode nSuffix) hFuel)
  rw [execAppend, hCodeRun]
  exact hSuffixRun

private def requireFieldProgram (offset : Nat) (expected : UInt32) : Wasm.Program :=
  [.localGet 0, .load32 (u32 offset), .const expected, .ne,
   .iff 0 0 [.unreachable] []]

private def appendRecordPrefixSource (desc : Descriptor) : List Fir.Wasm.Instruction :=
  let header := Fir.Wasm.Instruction.i32Const .uint32 (u32 desc.start)
  let setOverflow := [header, .i32Const .uint32 1,
    .i32Store .uint32 (u32 overflowOffset), .ret]
  let overflowWhen (condition : List Fir.Wasm.Instruction) :=
    condition ++ [.ifElse setOverflow []]
  [header, .i32Load .uint32 (u32 overflowOffset), .ifElse [.ret] [],
   header, .i32Load .uint32 (u32 usedOffset), .localSet usedLocal,
   .i32Const .uint32 (u32 desc.capacity), .localGet usedLocal, .i32Sub,
   .localSet remainingLocal] ++
  overflowWhen [.localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes), .i32LtU] ++
  overflowWhen [.localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes), .i32Sub,
    .localGet lengthLocal, .i32LtU] ++
  [.localGet usedLocal,
   .i32Const .uint32 (u32 (desc.start + reportHeaderBytes)), .i32Add,
   .localSet recordLocal]

private def appendFunctionPrefixSource (desc : Descriptor) : List Fir.Wasm.Instruction :=
  requireField headerKindOffset ObjectKind.string.code ++
  requireField headerAux0Offset stringUtf8Marker ++
  [.localGet messageParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet lengthLocal] ++
  appendRecordPrefixSource desc

private def appendFunctionCopySource : List Fir.Wasm.Instruction :=
  [.i32Const .uint32 0, .localSet indexLocal,
   .loop copyLoop [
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
       .br copyLoop] []]]

private def appendFunctionSuffixSource (desc : Descriptor) : List Fir.Wasm.Instruction :=
  [.localGet recordLocal, .localGet lengthLocal, .i32Store .uint32 0,
   .i32Const .uint32 (u32 desc.start), .localGet usedLocal,
   .i32Const .uint32 (u32 recordHeaderBytes), .i32Add,
   .localGet lengthLocal, .i32Add,
   .i32Store .uint32 (u32 usedOffset), .ret]

private def appendRecordPrefixProgram (desc : Descriptor) : Wasm.Program :=
  let header : Wasm.Instruction := .const (u32 desc.start)
  let setOverflow : Wasm.Program :=
    [header, .const 1, .store32 (u32 overflowOffset), .ret]
  let overflowWhen (condition : Wasm.Program) : Wasm.Program :=
    condition ++ [.iff 0 0 setOverflow []]
  [header, .load32 (u32 overflowOffset), .iff 0 0 [.ret] [],
   header, .load32 (u32 usedOffset), .localSet 1,
   .const (u32 desc.capacity), .localGet 1, .sub, .localSet 2] ++
  overflowWhen [.localGet 2, .const (u32 recordHeaderBytes), .ltU] ++
  overflowWhen [.localGet 2, .const (u32 recordHeaderBytes), .sub,
    .localGet 4, .ltU] ++
  [.localGet 1, .const (u32 (desc.start + reportHeaderBytes)), .add, .localSet 3]

private def appendFunctionPrefixProgram (desc : Descriptor) : Wasm.Program :=
  requireFieldProgram headerKindOffset ObjectKind.string.code ++
  requireFieldProgram headerAux0Offset stringUtf8Marker ++
  [.localGet 0, .load32 (u32 headerAux1Offset), .localSet 4] ++
  appendRecordPrefixProgram desc

private def appendFunctionCopyProgram : Wasm.Program :=
  [.const 0, .localSet 5] ++ FirTalos.Binary.PanicReportCopy.appendCopyLoopProgram

private def appendFunctionSuffixProgram (desc : Descriptor) : Wasm.Program :=
  [.localGet 3, .localGet 4, .store32 0,
   .const (u32 desc.start), .localGet 1, .const (u32 recordHeaderBytes), .add,
   .localGet 4, .add, .store32 (u32 usedOffset), .ret]

private def appendFunctionHeaderProgram : Wasm.Program :=
  requireFieldProgram headerKindOffset ObjectKind.string.code ++
  requireFieldProgram headerAux0Offset stringUtf8Marker ++
  [.localGet 0, .load32 (u32 headerAux1Offset), .localSet 4]

private def appendFunctionInitialLocals (w : Fir.Wasm.Concrete.Word32) : Wasm.Locals :=
  { params := [.i32 (UInt32.ofNat w.value)]
    locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0]
    values := [] }

private def appendFunctionLengthLocals (w : Fir.Wasm.Concrete.Word32) (msg : String) : Wasm.Locals :=
  { params := [.i32 (UInt32.ofNat w.value)]
    locals := [.i32 0, .i32 0, .i32 0, .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 0]
    values := [] }

private theorem wp_appendFunctionHeader {host : Type} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {Q : Wasm.Assertion host} {st : Wasm.Store host}
    {rest : Wasm.Program} {w : Fir.Wasm.Concrete.Word32} {msg : String} {hdr : Header}
    (hStr : StringHeaderAt st.mem w msg hdr)
    (next : Wasm.wp module rest Q st (appendFunctionLengthLocals w msg) env) :
    Wasm.wp module (appendFunctionHeaderProgram ++ rest) Q st
      (appendFunctionInitialLocals w) env := by
  have local_ : (appendFunctionInitialLocals w).get 0 =
      some (.i32 (UInt32.ofNat w.value)) := rfl
  have hKindWord : hdr.words[0]? = some ObjectKind.string.code := by
    simp [Header.words, hStr.kind]
  have hMarkerWord : hdr.words[4]? = some stringUtf8Marker := by
    simp [Header.words, hStr.marker]
  have hLengthSet : Wasm.wp module
      ([.localGet 0, .load32 (u32 headerAux1Offset), .localSet 4] ++ rest)
      Q st (appendFunctionInitialLocals w) env := by
    refine FirTalos.ResidentArrayReads.wp_field
      (locals := appendFunctionInitialLocals w) (vs := []) (i := 5) (w := hdr.aux1)
      hStr.headerAt local_ ?_ ?_
    · simpa [Header.words, hStr.len] using (show hdr.words[5]? = some hdr.aux1 from rfl)
    · have hSet :
          ({appendFunctionInitialLocals w with values := [.i32 hdr.aux1]} : Wasm.Locals).set?
            4 (.i32 hdr.aux1) =
            some {appendFunctionLengthLocals w msg with values := [.i32 hdr.aux1]} := by
        simp [appendFunctionInitialLocals, appendFunctionLengthLocals,
          Wasm.Locals.set?, List.set, hStr.len]
      change Wasm.wp module (.localSet 4 :: rest) Q st
        {appendFunctionInitialLocals w with values := [.i32 hdr.aux1]} env
      simp only [Wasm.wp_localSet_cons, hSet]
      simpa [appendFunctionLengthLocals, hStr.len] using next
  have hMarker := wp_requireField_passed hStr.headerAt local_ hMarkerWord hLengthSet
  exact wp_requireField_passed hStr.headerAt local_ hKindWord hMarker

/-- Exact wasm body for `appendFunction`, with `loop 0` corresponding to the
emitter's `copyLoop` label. -/
def appendFunctionProgram (desc : Descriptor) : Wasm.Program :=
  appendFunctionPrefixProgram desc ++ appendFunctionCopyProgram ++
    appendFunctionSuffixProgram desc

private theorem appendFunction_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    {desc : Descriptor}
    (adapted : FirTalos.function sm (appendFunction desc) = .ok tf) :
    tf.body = appendFunctionProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc) := by
  have hLocs : (appendFunction desc).params.toList ++ (appendFunction desc).locals.toList =
      [(messageParam, .object), (usedLocal, .uint32), (remainingLocal, .uint32),
        (recordLocal, .uint32), (lengthLocal, .uint32), (indexLocal, .uint32)] := rfl
  have l0 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) messageParam = some 0 := by rw [hLocs]; decide
  have l1 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) usedLocal = some 1 := by rw [hLocs]; decide
  have l2 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) remainingLocal = some 2 := by rw [hLocs]; decide
  have l3 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) recordLocal = some 3 := by rw [hLocs]; decide
  have l4 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) lengthLocal = some 4 := by rw [hLocs]; decide
  have l5 : FirTalos.findFVar? ((appendFunction desc).params.toList ++
      (appendFunction desc).locals.toList) indexLocal = some 5 := by rw [hLocs]; decide
  have hBody : (appendFunction desc).body =
      appendFunctionPrefixSource desc ++ appendFunctionCopySource ++
        appendFunctionSuffixSource desc := by
    simp [appendFunction, appendRecord, appendLocals, requireField,
      appendFunctionPrefixSource, appendFunctionCopySource,
      appendFunctionSuffixSource, appendRecordPrefixSource,
      appendRecord.header, appendRecord.overflowWhen]
  have hPrefix : FirTalos.instructions sm (appendFunction desc) []
      (appendFunctionPrefixSource desc) = .ok (appendFunctionPrefixProgram desc) := by
    simp [appendFunctionPrefixSource, appendFunctionPrefixProgram,
      appendRecordPrefixSource, appendRecordPrefixProgram,
      requireField, requireFieldProgram, u32, FirTalos.instructions,
      FirTalos.instruction, l0, l1, l2, l3, l4, l5,
      Bind.bind, Except.bind, pure, Except.pure]
  have hCopy : FirTalos.instructions sm (appendFunction desc) []
      appendFunctionCopySource = .ok appendFunctionCopyProgram := by
    simp [appendFunctionCopySource, appendFunctionCopyProgram,
      FirTalos.Binary.PanicReportCopy.appendCopyLoopProgram,
      u32, FirTalos.instructions, FirTalos.instruction, FirTalos.findLabel?,
      l0, l1, l2, l3, l4, l5, Bind.bind, Except.bind, pure, Except.pure]
  have hSuffix : FirTalos.instructions sm (appendFunction desc) []
      (appendFunctionSuffixSource desc) = .ok (appendFunctionSuffixProgram desc) := by
    simp [appendFunctionSuffixSource, appendFunctionSuffixProgram, u32,
      FirTalos.instructions, FirTalos.instruction, l0, l1, l2, l3, l4, l5,
      Bind.bind, Except.bind, pure, Except.pure]
  have hAdapt : FirTalos.instructions sm (appendFunction desc) []
      (appendFunction desc).body = .ok (appendFunctionProgram desc) := by
    rw [hBody]
    exact FirTalos.Correctness.instructions_append_of_success
      (FirTalos.Correctness.instructions_append_of_success hPrefix hCopy) hSuffix
  exact ResidentPrimitives.adaptedFunction_body_of_exact adapted hAdapt

/-- The actual dynamic panic appender terminates for every valid live String
argument and updates the report decoder according to whether the new record
fits. The copy loop is the emitted byte loop, not a pure model of it. -/
theorem appendFunction_runs {host : Type} {env : Wasm.HostEnv host} {module : Wasm.Module}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat} {desc : Descriptor}
    {st : Wasm.Store host} {tail : List Wasm.Value} {w : Word32} {msg : String}
    {hdr : Header} {msgs : Array Observed} {overflow : Bool}
    (adapted : FirTalos.function sm (appendFunction desc) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (hU32 : desc.finish ≤ UInt32.size)
    (hRead : readPanicReports st.mem desc = .ok (msgs, overflow))
    (hStr : StringHeaderAt st.mem w msg hdr)
    (hSourceAfter : desc.finish ≤ w.value) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat w.value) :: tail)
      (fun final values =>
        values = tail ∧
        ∃ mem',
          final = { st with mem := mem' } ∧
          mem'.pages = st.mem.pages ∧
          (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
            mem'.bytes addr = st.mem.bytes addr) ∧
          (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
            mem'.read8 a = st.mem.read8 a) ∧
          PanicAppendNext desc msgs overflow
            (st.mem.read32 (UInt32.ofNat desc.start)).toNat msg mem') := by
  have hv := reportHeaderValid_of_readPanicReports hRead
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hParams : tf.params.length = 1 := by rw [paramsEq]; rfl
  have hLocals : tf.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hResults : tf.results.length = 0 := by rw [resultsEq]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [appendFunction_adapted adapted]
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.drop_succ_cons, List.drop_zero, List.nil_append]
  have hBody : Wasm.wp module
      (appendFunctionProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc))
      (FirTalos.Correctness.FunctionBodyPost tf
        (.i32 (UInt32.ofNat w.value) :: tail)
        (fun final values =>
          values = tail ∧
          ∃ mem',
            final = { st with mem := mem' } ∧
            mem'.pages = st.mem.pages ∧
            (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
              mem'.bytes addr = st.mem.bytes addr) ∧
            (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
              mem'.read8 a = st.mem.read8 a) ∧
            PanicAppendNext desc msgs overflow
              (st.mem.read32 (UInt32.ofNat desc.start)).toNat msg mem'))
      st (appendFunctionInitialLocals w) env := by
    have hAfterHeader : Wasm.wp module
        (appendRecordPrefixProgram desc ++ appendFunctionCopyProgram ++
          appendFunctionSuffixProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc))
        (FirTalos.Correctness.FunctionBodyPost tf
          (.i32 (UInt32.ofNat w.value) :: tail)
          (fun final values =>
            values = tail ∧
            ∃ mem',
              final = { st with mem := mem' } ∧
              mem'.pages = st.mem.pages ∧
              (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                mem'.bytes addr = st.mem.bytes addr) ∧
              (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                mem'.read8 a = st.mem.read8 a) ∧
              PanicAppendNext desc msgs overflow
                (st.mem.read32 (UInt32.ofNat desc.start)).toNat msg mem'))
        st (appendFunctionLengthLocals w msg) env := by
      have hStartNat : (UInt32.ofNat desc.start).toNat = desc.start := by
        apply UInt32.toNat_ofNat_of_lt'
        have := hv.headerRoom
        unfold Descriptor.finish reportHeaderBytes at *
        omega
      have hFlagNat : (UInt32.ofNat (desc.start + overflowOffset)).toNat =
          desc.start + overflowOffset := by
        apply UInt32.toNat_ofNat_of_lt'
        have := hv.headerRoom
        unfold Descriptor.finish reportHeaderBytes overflowOffset at *
        omega
      have hBound4 : ¬ (UInt32.ofNat desc.start).toNat +
          (UInt32.ofNat overflowOffset).toNat + 4 > st.mem.pages * 65536 := by
        rw [hStartNat, show (UInt32.ofNat overflowOffset).toNat = 4 from rfl]
        have := hv.fits
        have := hv.headerRoom
        unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *
        omega
      have hAdd4 : UInt32.ofNat desc.start + UInt32.ofNat overflowOffset =
          UInt32.ofNat (desc.start + overflowOffset) :=
        (UInt32.ofNat_add desc.start overflowOffset).symm
      unfold appendRecordPrefixProgram
      simp only [u32, wasmPageBytes, List.append_assoc, List.cons_append, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_load32_cons, hBound4, ite_false, hAdd4]
      apply Wasm.wp_iff_cons rfl
      cases overflow with
      | true =>
        have hFlagOne : st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 1 := by
          have hOv := hv.overflowEq
          rw [eq_comm, beq_iff_eq] at hOv
          apply UInt32.toNat_inj.mp
          simpa using hOv
        rw [hFlagOne, ite_eq_left (by decide)]
        simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
          Wasm.Function.numParams, hParams, hResults, List.take_zero, List.drop_zero,
          List.nil_append]
        refine ⟨rfl, st.mem, rfl, rfl, ?_, ?_, ?_⟩
        · intro _ _
          rfl
        · intro _ _
          rfl
        · simpa [PanicAppendNext] using hRead
      | false =>
        have hFlagZero : st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset)) = 0 := by
          have hOv := hv.overflowEq
          have hLe := hv.flagLe
          apply UInt32.toNat_inj.mp
          simp only [UInt32.toNat_zero]
          by_cases h1 : (st.mem.read32 (UInt32.ofNat (desc.start + overflowOffset))).toNat = 1
          · rw [h1] at hOv
            cases hOv
          · omega
        rw [hFlagZero, ite_eq_right (by decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        set usedW := st.mem.read32 (UInt32.ofNat desc.start)
        set used := usedW.toNat
        have hCapNat : (UInt32.ofNat desc.capacity).toNat = desc.capacity := by
          apply UInt32.toNat_ofNat_of_lt'
          have := hv.headerRoom
          unfold Descriptor.finish Descriptor.capacity reportHeaderBytes at *
          omega
        have hUsedLe : used ≤ desc.capacity := hv.usedLe
        have hRemNat : (UInt32.ofNat desc.capacity - usedW).toNat =
            desc.capacity - used := by
          have hLe : usedW ≤ UInt32.ofNat desc.capacity := by
            rw [UInt32.le_iff_toNat_le, hCapNat]
            exact hUsedLe
          rw [UInt32.toNat_sub_of_le (UInt32.ofNat desc.capacity) usedW hLe, hCapNat]
        have hSub4_lt_iff :
            (UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes) ↔
              desc.capacity - used < recordHeaderBytes := by
          rw [UInt32.lt_iff_toNat_lt, hRemNat,
            show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl]
        have hAdd0 : UInt32.ofNat desc.start + UInt32.ofNat usedOffset =
            UInt32.ofNat desc.start := by simp [usedOffset]
        have hBound0 : ¬ (UInt32.ofNat desc.start).toNat +
            (UInt32.ofNat usedOffset).toNat + 4 > st.mem.pages * 65536 := by
          rw [hStartNat, show (UInt32.ofNat usedOffset).toNat = 0 from rfl]
          have := hv.fits
          have := hv.headerRoom
          unfold Descriptor.finish reportHeaderBytes wasmPageBytes at *
          omega
        simp only [u32, Wasm.wp_const_cons, Wasm.wp_load32_cons,
          hBound0, ite_false, hAdd0,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, appendFunctionLengthLocals,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_ltU_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hLt4 : desc.capacity - used < recordHeaderBytes
        · have hLt4W : UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes :=
              hSub4_lt_iff.mpr hLt4
          change Wasm.wp module
            (if (if UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes then
                (1 : UInt32) else 0) ≠ 0 then _ else _) _ _ _ _
          rw [ite_eq_left (c := UInt32.ofNat desc.capacity - usedW <
              UInt32.ofNat recordHeaderBytes) hLt4W, ite_eq_left (by decide)]
          simp only [Wasm.wp_const_cons, Wasm.wp_store32_cons, hBound4, ite_false, hAdd4,
            Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
            Wasm.Function.numParams, hParams, hResults, List.take_zero, List.drop_zero,
            List.nil_append]
          set mem' := st.mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1
          have hFrameNat : ∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
              mem'.bytes addr = st.mem.bytes addr := by
            intro addr hOut
            apply ResidentMemoryRel.bytes_write32_of_disjoint
            rw [hFlagNat]
            have := hv.headerRoom
            unfold Descriptor.finish reportHeaderBytes overflowOffset at *
            omega
          refine ⟨rfl, mem', rfl, rfl, hFrameNat,
            fun a hOut => hFrameNat a.toNat hOut, ?_⟩
          have hNoFit : ¬ (used + recordHeaderBytes + msg.utf8ByteSize ≤ desc.capacity) := by
            omega
          simp only [PanicAppendNext, Bool.false_eq_true, ↓reduceIte, hNoFit]
          exact readPanicReports_set_overflow hRead hU32
        · have hGe4W : ¬ (UInt32.ofNat desc.capacity - usedW <
              UInt32.ofNat recordHeaderBytes) := fun h => hLt4 (hSub4_lt_iff.mp h)
          change Wasm.wp module
            (if (if UInt32.ofNat desc.capacity - usedW < UInt32.ofNat recordHeaderBytes then
                (1 : UInt32) else 0) ≠ 0 then _ else _) _ _ _ _
          rw [ite_eq_right (c := UInt32.ofNat desc.capacity - usedW <
              UInt32.ofNat recordHeaderBytes) hGe4W, ite_eq_right (by decide)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
          have hLe4 : UInt32.ofNat recordHeaderBytes ≤
              UInt32.ofNat desc.capacity - usedW := by
            rw [UInt32.le_iff_toNat_le, hRemNat,
              show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl]
            omega
          have hRem4Nat :
              (UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes).toNat =
                desc.capacity - used - recordHeaderBytes := by
            rw [UInt32.toNat_sub_of_le (UInt32.ofNat desc.capacity - usedW)
              (UInt32.ofNat recordHeaderBytes) hLe4, hRemNat,
              show (UInt32.ofNat recordHeaderBytes).toNat = recordHeaderBytes from rfl]
          have hLenNat : (UInt32.ofNat msg.utf8ByteSize).toNat = msg.utf8ByteSize := by
            apply UInt32.toNat_ofNat_of_lt'
            have hHeaderPos : 0 < headerBytes + target.heapAlignment := by
              decide
            have hSizePos : 0 < UInt32.size := by decide
            have := hStr.lenFits
            omega
          have hLtMsg_iff :
              (UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
                UInt32.ofNat msg.utf8ByteSize) ↔
                desc.capacity - used - recordHeaderBytes < msg.utf8ByteSize := by
            rw [UInt32.lt_iff_toNat_lt, hRem4Nat, hLenNat]
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_nil,
            List.length_cons, Nat.zero_add, Nat.sub_zero, Nat.not_lt_zero,
            Nat.zero_lt_succ, Nat.succ_lt_succ_iff, Wasm.wp_const_cons,
            Wasm.wp_sub_cons, Wasm.wp_ltU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hLtMsg : desc.capacity - used - recordHeaderBytes < msg.utf8ByteSize
          · have hLtMsgW : UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
                UInt32.ofNat msg.utf8ByteSize := hLtMsg_iff.mpr hLtMsg
            change Wasm.wp module
              (if (if UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
                    UInt32.ofNat msg.utf8ByteSize then (1 : UInt32) else 0) ≠ 0 then _ else _) _ _ _ _
            rw [ite_eq_left (c := UInt32.ofNat desc.capacity - usedW -
                UInt32.ofNat recordHeaderBytes < UInt32.ofNat msg.utf8ByteSize) hLtMsgW,
              ite_eq_left (by decide)]
            simp only [Wasm.wp_const_cons, Wasm.wp_store32_cons, hBound4, ite_false, hAdd4,
              Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
              Wasm.Function.numParams, hParams, hResults, List.take_zero, List.drop_zero,
              List.nil_append]
            set mem' := st.mem.write32 (UInt32.ofNat (desc.start + overflowOffset)) 1
            have hFrameNat : ∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                mem'.bytes addr = st.mem.bytes addr := by
              intro addr hOut
              apply ResidentMemoryRel.bytes_write32_of_disjoint
              rw [hFlagNat]
              have := hv.headerRoom
              unfold Descriptor.finish reportHeaderBytes overflowOffset at *
              omega
            refine ⟨rfl, mem', rfl, rfl, hFrameNat,
              fun a hOut => hFrameNat a.toNat hOut, ?_⟩
            have hNoFit : ¬ (used + recordHeaderBytes + msg.utf8ByteSize ≤ desc.capacity) := by
              omega
            simp only [PanicAppendNext, Bool.false_eq_true, ↓reduceIte, hNoFit]
            exact readPanicReports_set_overflow hRead hU32
          · have hGeMsgW : ¬ (UInt32.ofNat desc.capacity - usedW -
                UInt32.ofNat recordHeaderBytes < UInt32.ofNat msg.utf8ByteSize) :=
                fun h => hLtMsg (hLtMsg_iff.mp h)
            change Wasm.wp module
              (if (if UInt32.ofNat desc.capacity - usedW - UInt32.ofNat recordHeaderBytes <
                    UInt32.ofNat msg.utf8ByteSize then (1 : UInt32) else 0) ≠ 0 then _ else _) _ _ _ _
            rw [ite_eq_right (c := UInt32.ofNat desc.capacity - usedW -
                UInt32.ofNat recordHeaderBytes < UInt32.ofNat msg.utf8ByteSize) hGeMsgW,
              ite_eq_right (by decide)]
            simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
            have hRoom : used + recordHeaderBytes + msg.utf8ByteSize ≤ desc.capacity := by
              omega
            let bs := msg.toUTF8.toList
            have hBytesLength : bs.length = msg.utf8ByteSize := by
              exact message_bytes_length msg
            have hRoomBytes : used + recordHeaderBytes + bs.length ≤ desc.capacity := by
              rw [hBytesLength]
              exact hRoom
            have hCapacityFinish :
                desc.start + reportHeaderBytes + desc.capacity = desc.finish := by
              have hHeaderRoom := hv.headerRoom
              unfold Descriptor.finish Descriptor.capacity
              omega
            have hCapLt : desc.capacity < UInt32.size := by
              have hHeaderPos : 0 < desc.start + reportHeaderBytes := by
                unfold reportHeaderBytes
                omega
              have hCapFinish : desc.capacity < desc.finish := by
                rw [← hCapacityFinish]
                omega
              exact lt_of_lt_of_le hCapFinish hU32
            have hRecSumLt : desc.start + reportHeaderBytes + used < UInt32.size := by
              have hUsedLtCap : used < desc.capacity := by
                have hRecHeaderPos : 0 < recordHeaderBytes := by decide
                omega
              have hRecBeforeFinish : desc.start + reportHeaderBytes + used < desc.finish := by
                rw [← hCapacityFinish]
                exact Nat.add_lt_add_left hUsedLtCap _
              exact lt_of_lt_of_le hRecBeforeFinish hU32
            let recAddr := UInt32.ofNat (desc.start + reportHeaderBytes + used)
            let recordW := UInt32.ofNat (desc.start + reportHeaderBytes) + usedW
            have hUsedW : usedW = UInt32.ofNat used := by
              simpa [used] using (UInt32.ofNat_toNat usedW).symm
            have hRecEq : recordW = recAddr := by
              change UInt32.ofNat (desc.start + reportHeaderBytes) + usedW =
                UInt32.ofNat (desc.start + reportHeaderBytes + used)
              rw [hUsedW]
              exact (UInt32.ofNat_add _ _).symm
            have hRecExpr : UInt32.ofNat (desc.start + reportHeaderBytes) + usedW = recAddr := by
              simpa [recordW] using hRecEq
            have hPrefixRecord :
                UInt32.ofNat desc.start + UInt32.ofNat reportHeaderBytes + usedW = recAddr := by
              rw [← UInt32.ofNat_add]
              exact hRecExpr
            have hRecNat : recAddr.toNat = desc.start + reportHeaderBytes + used := by
              apply UInt32.toNat_ofNat_of_lt'
              exact hRecSumLt
            have hRecNatW : recordW.toNat = desc.start + reportHeaderBytes + used := by
              rw [hRecEq, hRecNat]
            have hNewUsedLt : used + recordHeaderBytes + bs.length < UInt32.size := by
              exact lt_of_le_of_lt hRoomBytes hCapLt
            have hNewUsedEq : usedW + UInt32.ofNat recordHeaderBytes + UInt32.ofNat bs.length =
                UInt32.ofNat (used + recordHeaderBytes + bs.length) := by
              rw [hUsedW, UInt32.ofNat_add, UInt32.ofNat_add]
            have hDestInReport : recAddr.toNat + recordHeaderBytes + msg.utf8ByteSize ≤ desc.finish := by
              rw [hRecNat]
              have := hv.headerRoom
              unfold Descriptor.finish Descriptor.capacity at *
              omega
            have hDestInReportW : recordW.toNat + recordHeaderBytes +
                msg.utf8ByteSize ≤ desc.finish := by
              rw [hRecEq]
              exact hDestInReport
            have hAppendResult :=
              readPanicReports_append_record hRead hU32 (message_fromUTF8 msg) hRoomBytes
            obtain ⟨hFinalPages, hFrameNat, hFinalRead⟩ := hAppendResult
            let mCopy := st.mem.writeBytes
              (desc.start + reportHeaderBytes + used + recordHeaderBytes) bs
            let mLen := mCopy.write32
              (UInt32.ofNat (desc.start + reportHeaderBytes + used)) (UInt32.ofNat bs.length)
            let mFinal := mLen.write32 (UInt32.ofNat desc.start)
              (UInt32.ofNat (used + recordHeaderBytes + bs.length))
            have hFinalRead' :
                readPanicReports mFinal desc = .ok (msgs.push (.report msg), false) := by
              exact hFinalRead
            have hPost :
                (fun final values =>
                  values = tail ∧
                  ∃ mem',
                    final = { st with mem := mem' } ∧
                    mem'.pages = st.mem.pages ∧
                    (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                      mem'.bytes addr = st.mem.bytes addr) ∧
                    (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                      mem'.read8 a = st.mem.read8 a) ∧
                    PanicAppendNext desc msgs false used msg mem')
                  { st with mem := mFinal } tail := by
              refine ⟨rfl, mFinal, rfl, ?_, ?_, ?_, ?_⟩
              · exact hFinalPages
              · exact hFrameNat
              · intro a hOut
                change mFinal.bytes a.toNat = st.mem.bytes a.toNat
                exact hFrameNat a.toNat hOut
              · have hFit : used + recordHeaderBytes + msg.utf8ByteSize ≤ desc.capacity := hRoom
                simpa only [PanicAppendNext, Bool.false_eq_true, ite_false, if_pos hFit] using hFinalRead'
            let remW := UInt32.ofNat desc.capacity - usedW
            let usedRemLocals : Wasm.Locals :=
              { params := [.i32 (UInt32.ofNat w.value)]
                locals := [.i32 usedW, .i32 remW, .i32 0,
                  .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 0]
                values := [] }
            let recordLocals : Wasm.Locals :=
              { params := [.i32 (UInt32.ofNat w.value)]
                locals := [.i32 usedW, .i32 remW, .i32 recordW,
                  .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 0]
                values := [] }
            let loopExitLocals : Wasm.Locals :=
              { params := [.i32 (UInt32.ofNat w.value)]
                locals := [.i32 usedW, .i32 remW, .i32 recordW,
                  .i32 (UInt32.ofNat msg.utf8ByteSize), .i32 (UInt32.ofNat msg.utf8ByteSize)]
                values := [] }
            have hCopy : Wasm.wp module
                FirTalos.Binary.PanicReportCopy.appendCopyLoopProgram
                (fun c => c = .Fallthrough { st with mem := mCopy } loopExitLocals)
                st recordLocals env := by
              simpa [mCopy, bs, recordLocals, loopExitLocals,
                hRecNatW, hBytesLength] using
                FirTalos.Binary.PanicReportCopy.appendFunction_copyLoop_wp
                  (st := st) (desc := desc) (w := w) (msg := msg) (hdr := hdr)
                  (used := usedW) (remaining := remW) (record := recordW) (tail := [])
                  hStr hU32 hv.fits hDestInReportW hSourceAfter
            have hSuffix : Wasm.wp module
                (appendFunctionSuffixProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc))
                (FirTalos.Correctness.FunctionBodyPost tf
                  (.i32 (UInt32.ofNat w.value) :: tail)
                  (fun final values =>
                    values = tail ∧
                    ∃ mem',
                      final = { st with mem := mem' } ∧
                      mem'.pages = st.mem.pages ∧
                      (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                        mem'.bytes addr = st.mem.bytes addr) ∧
                      (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                        mem'.read8 a = st.mem.read8 a) ∧
                      PanicAppendNext desc msgs false used msg mem'))
                { st with mem := mCopy } loopExitLocals env := by
              have hRecordBound : recordW.toNat + 4 ≤ st.mem.pages * wasmPageBytes := by
                change recordW.toNat + 4 + msg.utf8ByteSize ≤ desc.finish at hDestInReportW
                have hFitPages := hv.fits
                unfold wasmPageBytes at hFitPages ⊢
                omega
              have hStartBound : (UInt32.ofNat desc.start).toNat + 4 ≤
                  st.mem.pages * wasmPageBytes := by
                have hB := Nat.le_of_not_gt hBound0
                simpa [hStartNat, usedOffset, wasmPageBytes] using hB
              have hStoreValueEq : UInt32.ofNat msg.utf8ByteSize +
                  (UInt32.ofNat recordHeaderBytes + usedW) =
                    UInt32.ofNat (used + recordHeaderBytes + bs.length) := by
                rw [← hBytesLength, hUsedW, UInt32.ofNat_add, UInt32.ofNat_add]
                ac_rfl
              have hFinalStoreEq :
                  ResidentMemoryRel.write32Store { st with mem := mLen }
                    (UInt32.ofNat desc.start + 0)
                    (UInt32.ofNat msg.utf8ByteSize +
                      (UInt32.ofNat recordHeaderBytes + usedW)) =
                    { st with mem := mFinal } := by
                cases st
                simp [ResidentMemoryRel.write32Store, mFinal, mLen, usedOffset,
                  hStoreValueEq]
              have hSecond : Wasm.wp module
                  ([.const (u32 desc.start), .localGet 1,
                    .const (u32 recordHeaderBytes), .add, .localGet 4, .add,
                    .store32 (u32 usedOffset), .ret])
                  (FirTalos.Correctness.FunctionBodyPost tf
                    (.i32 (UInt32.ofNat w.value) :: tail)
                    (fun final values =>
                      values = tail ∧
                      ∃ mem',
                        final = { st with mem := mem' } ∧
                        mem'.pages = st.mem.pages ∧
                        (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                          mem'.bytes addr = st.mem.bytes addr) ∧
                        (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                          mem'.read8 a = st.mem.read8 a) ∧
                        PanicAppendNext desc msgs false used msg mem'))
                  { st with mem := mLen } loopExitLocals env := by
                change Wasm.wp module
                  ([.const (u32 desc.start), .localGet 1,
                    .const (u32 recordHeaderBytes), .add, .localGet 4, .add,
                    .store32 (u32 usedOffset), .ret])
                  (FirTalos.Correctness.FunctionBodyPost tf
                    (.i32 (UInt32.ofNat w.value) :: tail)
                    (fun final values =>
                      values = tail ∧
                      ∃ mem',
                        final = { st with mem := mem' } ∧
                        mem'.pages = st.mem.pages ∧
                        (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                          mem'.bytes addr = st.mem.bytes addr) ∧
                        (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                          mem'.read8 a = st.mem.read8 a) ∧
                        PanicAppendNext desc msgs false used msg mem'))
                  { st with mem := mLen }
                  { params := [.i32 (UInt32.ofNat w.value)]
                    locals := [.i32 usedW, .i32 remW, .i32 recordW,
                      .i32 (UInt32.ofNat msg.utf8ByteSize),
                      .i32 (UInt32.ofNat msg.utf8ByteSize)]
                    values := [] } env
                simp only [u32, usedOffset, Wasm.wp_const_cons,
                  Wasm.wp_localGet_cons, Wasm.Locals.get,
                  Wasm.wp_add_cons]
                apply ResidentMemoryRel.wp_store32_of_inBounds
                  (store := { st with mem := mLen }) (locals := loopExitLocals)
                  (offset := 0) (address := UInt32.ofNat desc.start)
                  (value := UInt32.ofNat msg.utf8ByteSize +
                    (UInt32.ofNat recordHeaderBytes + usedW))
                  (by simpa [mLen, mCopy] using hStartBound)
                rw [hFinalStoreEq, Wasm.wp_ret_cons]
                simp only [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams,
                  hParams, Wasm.Function.results, hResults, List.take_zero,
                  List.nil_append, List.drop_succ_cons, List.drop_zero]
                exact ⟨trivial, hPost.2⟩
              have hFirstStoreEq :
                  ResidentMemoryRel.write32Store { st with mem := mCopy }
                    (recordW + 0) (UInt32.ofNat msg.utf8ByteSize) =
                    { st with mem := mLen } := by
                cases st
                simp [ResidentMemoryRel.write32Store, mLen, recAddr, recordW, hRecEq, UInt32.add_zero,
                  congrArg UInt32.ofNat hBytesLength.symm]
              have hSecondAt : Wasm.wp module
                  ([.const (u32 desc.start), .localGet 1,
                    .const (u32 recordHeaderBytes), .add, .localGet 4, .add,
                    .store32 (u32 usedOffset), .ret])
                  (FirTalos.Correctness.FunctionBodyPost tf
                    (.i32 (UInt32.ofNat w.value) :: tail)
                    (fun final values =>
                      values = tail ∧
                      ∃ mem',
                        final = { st with mem := mem' } ∧
                        mem'.pages = st.mem.pages ∧
                        (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                          mem'.bytes addr = st.mem.bytes addr) ∧
                        (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                          mem'.read8 a = st.mem.read8 a) ∧
                        PanicAppendNext desc msgs false used msg mem'))
                  (ResidentMemoryRel.write32Store { st with mem := mCopy }
                    (recordW + 0) (UInt32.ofNat msg.utf8ByteSize)) loopExitLocals env := by
                rw [hFirstStoreEq]
                exact hSecond
              unfold appendFunctionSuffixProgram
              simpa [u32, hFirstStoreEq] using
                (ResidentMemoryRel.wp_store32_localGet_of_inBounds
                  (store := { st with mem := mCopy }) (locals := loopExitLocals)
                  (address := recordW) (value := UInt32.ofNat msg.utf8ByteSize) (offset := 0)
                  (addressIndex := 3) (valueIndex := 4) (tail := [])
                  (addressFound := by simp [Wasm.Locals.get, loopExitLocals])
                  (valueFound := by simp [Wasm.Locals.get, loopExitLocals])
                  (by simpa [mCopy] using hRecordBound)
                  hSecondAt)
            have hLoopSuffix := wp_append_after_fallthrough hCopy hSuffix
            have hIndex : Wasm.wp module [.const 0, .localSet 5]
                (fun c => c = .Fallthrough st recordLocals) st recordLocals env := by
              simp [Wasm.wp_const_cons, Wasm.wp_localSet_cons,
                Wasm.Locals.set?, List.set, recordLocals]
            have hCopySuffix : Wasm.wp module
                (appendFunctionCopyProgram ++ appendFunctionSuffixProgram desc ++
                  FirTalos.functionTerminal sm (appendFunction desc))
                (FirTalos.Correctness.FunctionBodyPost tf
                  (.i32 (UInt32.ofNat w.value) :: tail)
                  (fun final values =>
                    values = tail ∧
                    ∃ mem',
                      final = { st with mem := mem' } ∧
                      mem'.pages = st.mem.pages ∧
                      (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                        mem'.bytes addr = st.mem.bytes addr) ∧
                      (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                        mem'.read8 a = st.mem.read8 a) ∧
                      PanicAppendNext desc msgs false used msg mem'))
                st recordLocals env := by
              simpa [appendFunctionCopyProgram, List.append_assoc, recordW, u32] using
                wp_append_after_fallthrough hIndex hLoopSuffix
            have hAfterRecord : Wasm.wp module
                ([.localGet 1, .const (u32 (desc.start + reportHeaderBytes)), .add,
                  .localSet 3] ++ appendFunctionCopyProgram ++
                  appendFunctionSuffixProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc))
                (FirTalos.Correctness.FunctionBodyPost tf
                  (.i32 (UInt32.ofNat w.value) :: tail)
                  (fun final values =>
                    values = tail ∧
                    ∃ mem',
                      final = { st with mem := mem' } ∧
                      mem'.pages = st.mem.pages ∧
                      (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
                        mem'.bytes addr = st.mem.bytes addr) ∧
                      (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
                        mem'.read8 a = st.mem.read8 a) ∧
                      PanicAppendNext desc msgs false used msg mem'))
                st usedRemLocals env := by
              simpa [usedRemLocals, recordLocals, recordW, u32,
                Wasm.Locals.get, Wasm.Locals.set?, List.set] using hCopySuffix
            simpa [usedRemLocals, appendFunctionCopyProgram, List.append_assoc, recordW, u32] using hAfterRecord
    change Wasm.wp module
      (appendFunctionHeaderProgram ++
        (appendRecordPrefixProgram desc ++ appendFunctionCopyProgram ++
          appendFunctionSuffixProgram desc ++ FirTalos.functionTerminal sm (appendFunction desc)))
      (FirTalos.Correctness.FunctionBodyPost tf
        (.i32 (UInt32.ofNat w.value) :: tail)
        (fun final values =>
          values = tail ∧
          ∃ mem',
            final = { st with mem := mem' } ∧
            mem'.pages = st.mem.pages ∧
            (∀ addr : Nat, addr < desc.start ∨ desc.finish ≤ addr →
              mem'.bytes addr = st.mem.bytes addr) ∧
            (∀ a : UInt32, a.toNat < desc.start ∨ desc.finish ≤ a.toNat →
              mem'.read8 a = st.mem.read8 a) ∧
            PanicAppendNext desc msgs overflow
              (st.mem.read32 (UInt32.ofNat desc.start)).toNat msg mem'))
      st (appendFunctionInitialLocals w) env
    exact wp_appendFunctionHeader hStr hAfterHeader
  exact hBody

end FirTalos.Binary.PanicReportDynamic
