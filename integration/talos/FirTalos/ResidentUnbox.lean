import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentScalarBox
import Fir.Wasm.Emit.ResidentFloat
import FirTalos.ResidentArrayReads
import FirTalos.Binary.HeapMask

set_option autoImplicit false

/-!
# The emitted scalar unbox helpers match the memory model

FIR emits seven resident unboxing helpers covering every `BoxedScalarKind`:
- `ResidentScalarBox.unboxUInt8Function` (`.uint8`, immediate tagged word, reads 0 memory bytes)
- `ResidentScalarBox.unboxUInt16Function` (`.uint16`, immediate tagged word, uses & restores scratch `[0, 4)`)
- `ResidentScalarBox.unboxUInt32Function` (`.uint32`, heap box, reads 40 bytes `[a, a + 40)`)
- `ResidentScalarBox.unboxUInt64Function` (`.uint64`, heap box, reads 40 bytes `[a, a + 40)`)
- `ResidentScalarBox.unboxUSizeFunction` (`.usize`, heap box, reads 40 bytes `[a, a + 40)`)
- `ResidentFloat.float32UnboxFunction` (`.float32`, heap box, reads 40 bytes `[a, a + 40)`)
- `ResidentFloat.unboxFunction` (`.float`, heap box, reads 40 bytes `[a, a + 40)`)

All proofs depend ONLY on `ResidentMemoryRel s st.mem` (NO `hdr.ExactWords` assumption!).

### Host-vs-resident boundary findings (documented with formal witnesses below)
1. **Immediate range & representation for `.uint8` / `.uint16`:**
   `readBoxedScalar` accepts any odd immediate (truncating payloads `≥ 256` / `≥ 65536` modulo
   2^8 / 2^16), any live `.boxed` heap object, and any live persistent promoted-tag `.natural`.
   By contrast, `unboxUInt8Function` and `unboxUInt16Function` require an odd immediate with
   payload `< 256` (resp. `< 65536`) and trap otherwise. On every compiler-produced boxed
   `UInt8`/`UInt16` (tagged immediate in range), both agree identically.
   In addition, `unboxUInt16Function` uses `retypeRaw` at scratch address `0..3` (restoring the
   exact original 4 bytes so `st.mem` is unchanged), which requires `0 < st.mem.pages`.
2. **Heap-box kind check (`readBoxedScalar` ignores `expected` on `.boxed` objects):**
   `readBoxedScalar state expected object` dispatches live `.boxed` objects to
   `readHeapBoxedScalar state object header`, which does NOT check `scalar.kind == expected`
   (e.g., `readBoxedScalar s .uint32 a` succeeds with `.ok (.uint64 v)` on a `UInt64` box,
   making `unboxStep .uint32` return an `.i64` lane even though `unboxFn .uint32` declares
   `results := [.i32]`). The emitted helpers check `header.aux0 == expected.code` and trap on
   mismatched boxes. Whenever `readBoxedScalar s kind a = .ok scalar` with `scalar.kind = kind`,
   all five heap-only emitted helpers agree identically with `unboxStep`.
-/

namespace FirTalos.ResidentUnbox

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads
open Fir.Wasm.Emit

open private read32_bits read64_bits from FirTalos.ConcreteResidentMemory

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
  {rest : Wasm.Program} {vs : List Wasm.Value}

/-- The resident emitted function for each `BoxedScalarKind`. -/
def emittedFunction : BoxedScalarKind → Function
  | .uint8 => ResidentScalarBox.unboxUInt8Function
  | .uint16 => ResidentScalarBox.unboxUInt16Function
  | .uint32 => ResidentScalarBox.unboxUInt32Function
  | .uint64 => ResidentScalarBox.unboxUInt64Function
  | .usize => ResidentScalarBox.unboxUSizeFunction
  | .float32 => ResidentFloat.float32UnboxFunction
  | .float => ResidentFloat.unboxFunction

/-! ## Physical header words directly from `readLiveHeader` + `ResidentMemoryRel` (no `ExactWords`) -/

/-- Physical header words guaranteed directly by `s.readLiveHeader a = .ok hdr`
and `ResidentMemoryRel s mem`, without any `hdr.ExactWords` assumption. -/
structure LiveHeaderWords (mem : Wasm.Mem) (a : UInt32) (hdr : Header) : Prop where
  bound : a.toNat + headerBytes ≤ mem.pages * wasmPageBytes
  kind : mem.read32 (a + UInt32.ofNat (4 * 0)) = hdr.kind.code
  liveFlag : mem.read32 (a + UInt32.ofNat (4 * 1)) &&& liveFlag = liveFlag
  alloc : mem.read32 (a + UInt32.ofNat (4 * 3)) = hdr.allocationBytes
  aux0 : mem.read32 (a + UInt32.ofNat (4 * 4)) = hdr.aux0
  aux1 : mem.read32 (a + UInt32.ofNat (4 * 5)) = hdr.aux1
  aux2 : mem.read32 (a + UInt32.ofNat (4 * 6)) = hdr.aux2
  aux3 : mem.read32 (a + UInt32.ofNat (4 * 7)) = hdr.aux3

private theorem objectKind_ofCode?_eq_some {code : UInt32} {k : ObjectKind}
    (h : ObjectKind.ofCode? code = some k) : code = k.code := by
  unfold ObjectKind.ofCode? at h
  repeat (split at h; · cases h; exact beq_iff_eq.mp ‹_›)
  cases h

theorem liveHeaderWords_of_readLiveHeader
    {s : MemoryState} {mem : Wasm.Mem} {a : Word32} {hdr : Header}
    (rel : ResidentMemoryRel s mem)
    (read : s.readLiveHeader a = .ok hdr) :
    LiveHeaderWords mem (UInt32.ofNat a.value) hdr := by
  obtain ⟨_, hRead, hLive, _, _, hInside⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have hBound : a.value + headerBytes ≤ s.memory.size := by
    unfold headerBytes at *; omega
  have hWordEq (off : Nat) (hOff : off + 3 < headerBytes) :
      s.memory.readUInt32 (a.value + off) = .ok (mem.read32 (UInt32.ofNat a.value + UInt32.ofNat off)) := by
    have hIn : a.value + off + 3 < s.memory.size := by omega
    rw [rel.readUInt32_eq_read32 hIn, UInt32.ofNat_add]
  unfold Header.read at hRead
  dsimp only at hRead
  rw [hWordEq headerKindOffset (by decide), hWordEq headerFlagsOffset (by decide),
    hWordEq headerRefCountOffset (by decide), hWordEq headerAllocationBytesOffset (by decide),
    hWordEq headerAux0Offset (by decide), hWordEq headerAux1Offset (by decide),
    hWordEq headerAux2Offset (by decide), hWordEq headerAux3Offset (by decide)] at hRead
  simp only [Bind.bind, Except.bind] at hRead
  cases hKind : ObjectKind.ofCode? (mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerKindOffset)) with
  | none => simp [hKind] at hRead
  | some k =>
      simp only [hKind, pure, Except.pure, Except.ok.injEq] at hRead
      subst hdr
      have hLiveBit : ((mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerFlagsOffset)).toNat / 2) % 2 = 1 :=
        decide_eq_true_eq.mp hLive
      have hFlagAnd : mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerFlagsOffset) &&& liveFlag = liveFlag := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_and]
        change (mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerFlagsOffset)).toNat &&& 2 = 2
        have hTest := Nat.testBit_and
          (mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerFlagsOffset)).toNat 2
        apply Nat.eq_of_testBit_eq
        intro i
        rw [hTest]
        cases i with
        | zero => simp
        | succ i =>
            cases i with
            | zero =>
                simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hLiveBit]
            | succ i =>
                have : Nat.testBit 2 (i + 2) = false := by
                  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  have : 4 ≤ 2 ^ (i + 2) := by
                    calc 4 = 2 ^ 2 := by decide
                      _ ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
                  have : 2 / 2 ^ (i + 2) = 0 := Nat.div_eq_of_lt (by omega)
                  omega
                simp [this]
      refine ⟨?_, objectKind_ofCode?_eq_some hKind, hFlagAnd, rfl, rfl, rfl, rfl, rfl⟩
      rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt), ← rel.size_eq]
      exact hBound

private theorem wp_headerWord {a val : UInt32} {x i : Nat}
    (hBound : a.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hSmall : i < 8)
    (hWord : st.mem.read32 (a + UInt32.ofNat (4 * i)) = val)
    (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := .i32 val :: vs } env) :
    Wasm.wp module (.localGet x :: .load32 (UInt32.ofNat (4 * i)) :: rest) Q st
      { locals with values := vs } env := by
  have small : (UInt32.ofNat (4 * i)).toNat = 4 * i :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_load32_cons]
  rw [ite_eq_right (by rw [small]; unfold headerBytes wasmPageBytes at hBound; omega), hWord]
  exact next

private theorem wp_requireHeaderWord {a val : UInt32} {x i : Nat}
    (hBound : a.toNat + headerBytes ≤ st.mem.pages * wasmPageBytes)
    (hSmall : i < 8)
    (hWord : st.mem.read32 (a + UInt32.ofNat (4 * i)) = val)
    (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module
      (.localGet x :: .load32 (UInt32.ofNat (4 * i)) :: .const val :: .eq ::
        .iff 0 0 [] [.unreachable] :: rest)
      Q st { locals with values := vs } env := by
  refine wp_headerWord hBound hSmall hWord local_ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  exact wp_unless (by decide) next

private theorem wp_requireLiveFlag {hdr : Header} {a : UInt32} {x : Nat}
    (hw : LiveHeaderWords st.mem a hdr)
    (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module
      (.localGet x :: .load32 (UInt32.ofNat (4 * 1)) :: .const liveFlag :: .and ::
        .const liveFlag :: .eq :: .iff 0 0 [] [.unreachable] :: rest)
      Q st { locals with values := vs } env := by
  refine wp_headerWord hw.bound (i := 1) (by omega) rfl local_ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hw.liveFlag]
  simp only [Wasm.wp_eq_cons, ite_true]
  exact wp_unless (by decide) next

/-! ## Common heap-box extraction from `readBoxedScalar` -/

/-- Exact canonical facts guaranteed when `readBoxedScalar` reads a heap-only
`BoxedScalarKind` whose stored kind matches `expected`. -/
structure HeapBoxFacts (s : MemoryState) (a : Word32) (kind : BoxedScalarKind)
    (payload : UInt64) (hdr : Header) : Prop where
  isHeap : a.classify = .heap
  aligned : a.value % 8 = 0
  readHdr : s.readLiveHeader a = .ok hdr
  live : hdr.live = true
  kindEq : hdr.kind = .boxed
  allocEq : hdr.allocationBytes = UInt32.ofNat (headerBytes + boxedPayloadBytes)
  aux0Eq : hdr.aux0 = kind.code
  aux1Eq : hdr.aux1 = UInt32.ofNat kind.payloadBytes
  aux2Eq : hdr.aux2 = 0
  aux3Eq : hdr.aux3 = 0
  bound : a.value + (headerBytes + boxedPayloadBytes) ≤ s.memory.size
  readPayload : s.memory.readUInt64 (a.value + headerBytes) = .ok payload
  canonical : (BoxedScalar.ofPayload kind payload).payload = payload

private theorem boxKind_ofCode?_eq_some {code : UInt32} {k : BoxedScalarKind}
    (h : BoxedScalarKind.ofCode? code = some k) : code = k.code := by
  unfold BoxedScalarKind.ofCode? at h
  repeat (split at h; · cases h; exact beq_iff_eq.mp ‹_›)
  cases h

private theorem heapBoxFacts_of_readBoxedScalar
    {s : MemoryState} {a : Word32} {kind : BoxedScalarKind} {scalar : BoxedScalar}
    (heapOnly : kind.allowsTaggedRepresentation = false)
    (read : readBoxedScalar s kind a = .ok scalar)
    (sameKind : scalar.kind = kind) :
    ∃ hdr, HeapBoxFacts s a kind scalar.payload hdr := by
  unfold readBoxedScalar at read
  cases hCls : a.classify with
  | immediate =>
      simp [hCls, heapOnly, Bind.bind, Except.bind] at read
  | sentinel =>
      simp [hCls] at read
  | invalid =>
      simp [hCls] at read
  | heap =>
      simp only [hCls, liftMemory, Bind.bind, Except.bind] at read
      cases hHdr : s.readLiveHeader a with
      | error e => simp [hHdr] at read
      | ok hdr =>
          simp only [hHdr] at read
          cases hKind : (hdr.kind == .boxed) with
          | false =>
              simp [hKind, heapOnly] at read
          | true =>
              simp only [hKind, ↓reduceIte] at read
              have hObjKind : hdr.kind = .boxed := by
                cases hk : hdr.kind <;> first | rfl | (rw [hk] at hKind; exact absurd hKind (by decide))
              obtain ⟨_, _, hLive, _, _, hInside⟩ :=
                MemoryState.PrefixExtension.readLiveHeader_facts s a hdr hHdr
              have hAligned : a.value % 8 = 0 := by
                unfold Word32.classify at hCls
                split at hCls
                · cases hCls
                · split at hCls
                  · cases hCls
                  · split at hCls
                    · assumption
                    · cases hCls
              unfold readHeapBoxedScalar at read
              cases hCode : BoxedScalarKind.ofCode? hdr.aux0 with
              | none => simp [hCode] at read
              | some storedKind =>
                  simp only [hCode, Bind.bind, Except.bind, pure, Except.pure] at read
                  split at read
                  · rename_i hAux1
                    split at read
                    · rename_i hAux23
                      split at read
                      · rename_i hAlloc
                        cases hPay : s.memory.readUInt64 (a.value + headerBytes) with
                        | error e => simp [hPay, liftMemory] at read
                        | ok payload =>
                            simp only [hPay, liftMemory] at read
                            split at read
                            · rename_i hCan
                              simp only [Except.ok.injEq] at read
                              have hScEq : scalar = BoxedScalar.ofPayload storedKind payload := read.symm
                              have hStoredEq : storedKind = kind := by
                                rw [← sameKind, hScEq, BoxedScalar.kind_ofPayload]
                              subst storedKind
                              have hCanEq : (BoxedScalar.ofPayload kind payload).payload = payload :=
                                beq_iff_eq.mp hCan
                              have hPayEq : scalar.payload = payload := by
                                rw [hScEq, hCanEq]
                              rw [hPayEq]
                              have hAllocU32 : hdr.allocationBytes =
                                  UInt32.ofNat (headerBytes + boxedPayloadBytes) := by
                                apply UInt32.toNat_inj.mp
                                rw [hAlloc]
                                rfl
                              have hBound : a.value + (headerBytes + boxedPayloadBytes) ≤ s.memory.size := by
                                have : align8 (headerBytes + boxedPayloadBytes) =
                                    headerBytes + boxedPayloadBytes := rfl
                                omega
                              refine ⟨hdr, hCls, hAligned, hHdr, hLive,
                                hObjKind, hAllocU32, boxKind_ofCode?_eq_some hCode,
                                beq_iff_eq.mp hAux1, ?_, ?_, hBound, hPay, hCanEq⟩
                              · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hAux23).1
                              · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hAux23).2
                            · simp at read
                      · simp at read
                    · simp at read
                  · simp at read

private theorem u32_and_7_eq_zero {a : Word32} (hMod : a.value % 8 = 0) :
    UInt32.ofNat a.value &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)]
  exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans hMod

private theorem read64_low_high_words {mem : Wasm.Mem} {a : UInt32} {v : UInt64}
    (hNoWrap : a.toNat + 4 < UInt32.size)
    (h64 : mem.read64 a = v) :
    mem.read32 a = v.toUInt32 ∧ mem.read32 (a + 4) = (v >>> 32).toUInt32 := by
  have hBits := read64_bits mem a
  rw [h64] at hBits
  have hLo := read32_bits mem a
  have hHi := read32_bits mem (a + 4)
  have hAddNat : (a + 4).toNat = a.toNat + 4 := by
    rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl, Nat.mod_eq_of_lt hNoWrap]
  rw [hAddNat] at hHi
  have hLoEq : mem.read32 a = v.toUInt32 := by
    apply UInt32.toBitVec_inj.mp
    rw [hLo, UInt64.toBitVec_toUInt32, hBits]
    generalize ((mem.bytes (a.toNat + 3)).toBitVec ++ (mem.bytes (a.toNat + 2)).toBitVec ++
      (mem.bytes (a.toNat + 1)).toBitVec ++ (mem.bytes a.toNat).toBitVec) = lo32
    generalize ((mem.bytes (a.toNat + 7)).toBitVec ++ (mem.bytes (a.toNat + 6)).toBitVec ++
      (mem.bytes (a.toNat + 5)).toBitVec ++ (mem.bytes (a.toNat + 4)).toBitVec) = hi32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      ↓reduceIte]
  have hHiEq : mem.read32 (a + 4) = (v >>> 32).toUInt32 := by
    apply UInt32.toBitVec_inj.mp
    rw [hHi, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, hBits]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    generalize ((mem.bytes (a.toNat + 3)).toBitVec ++ (mem.bytes (a.toNat + 2)).toBitVec ++
      (mem.bytes (a.toNat + 1)).toBitVec ++ (mem.bytes a.toNat).toBitVec) = lo32
    generalize ((mem.bytes (a.toNat + 7)).toBitVec ++ (mem.bytes (a.toNat + 6)).toBitVec ++
      (mem.bytes (a.toNat + 5)).toBitVec ++ (mem.bytes (a.toNat + 4)).toBitVec) = hi32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hShift : ((32 : UInt64).toBitVec % 64).toNat = 32 := rfl
    have hGe : ¬ (32 + i < 8 + 8 + 8 + 8) := by omega
    have hSub : 32 + i - (8 + 8 + 8 + 8) = i := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
      hShift, hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]
    simp only [hGe, ↓reduceIte, hSub]
  exact ⟨hLoEq, hHiEq⟩

private theorem u32_highMask_and_eq_zero {k p : Nat} (hk : k ≤ 32) (hp : p < 2 ^ k) :
    UInt32.ofNat (2 ^ 32 - 2 ^ k) &&& UInt32.ofNat p = 0 := by
  have hMaskLt : 2 ^ 32 - 2 ^ k < UInt32.size := by
    have hPos : 0 < 2 ^ k := Nat.two_pow_pos k
    unfold UInt32.size; omega
  have hPLt : p < UInt32.size := by
    have hPow : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    unfold UInt32.size; omega
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hMaskLt, UInt32.toNat_ofNat_of_lt' hPLt,
    UInt32.toNat_zero]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i < k
  · have hDiv : (2 ^ 32 - 2 ^ k) / 2 ^ i = 2 * (2 ^ (32 - i - 1) - 2 ^ (k - i - 1)) := by
      have h1 : 2 ^ 32 = 2 ^ i * (2 * 2 ^ (32 - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have h2 : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [h1, h2, ← Nat.mul_sub, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i), Nat.mul_sub]
    have hBit : Nat.testBit (2 ^ 32 - 2 ^ k) i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv]
      simp
    rw [hBit]; rfl
  · have hPow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hBit : Nat.testBit p i = false := Nat.testBit_lt_two_pow (by omega)
    rw [hBit]; exact Bool.and_false _

private theorem decodeImmediate_value {a : Word32} {p : Nat}
    (decoded : a.decodeImmediate? = some p) :
    a.value = 2 * p + 1 := by
  unfold Word32.decodeImmediate? at decoded
  split at decoded
  · rename_i hCls
    have hEq : a.value / 2 = p := Option.some.inj decoded
    have hMod : a.value % 2 = 1 := by
      unfold Word32.classify at hCls
      split at hCls
      · cases hCls
      · split at hCls
        · assumption
        · split at hCls <;> cases hCls
    omega
  · cases decoded

private theorem wp_requireHeapAddr_scalarBox {a : UInt32} {x : Nat}
    (hBase : heapBase ≤ a.toNat)
    (hAligned : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0)
    (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module
      (.localGet x :: .const (UInt32.ofNat heapBase) :: .ltU :: .const 0 :: .eq ::
        .iff 0 0 [] [.unreachable] ::
        .localGet x :: .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)) ::
        .and :: .const 0 :: .eq :: .iff 0 0 [] [.unreachable] :: rest)
      Q st { locals with values := vs } env := by
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  have notLt : ¬ a < UInt32.ofNat heapBase := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)]
    exact Nat.not_lt.mpr hBase
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, notLt, ite_false,
    Wasm.wp_eq_cons, ite_true]
  refine wp_unless (by decide) ?_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hAligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  exact wp_unless (by decide) next

private theorem wp_requireHeapAddr_float {a : UInt32} {x : Nat}
    (hBase : heapBase ≤ a.toNat)
    (hAligned : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0)
    (local_ : locals.get x = some (.i32 a))
    (next : Wasm.wp module rest Q st { locals with values := vs } env) :
    Wasm.wp module
      (.localGet x :: .const (UInt32.ofNat heapBase) :: .ltU :: .iff 0 0 [.unreachable] [] ::
        .localGet x :: .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)) ::
        .and :: .const 0 :: .eq :: .iff 0 0 [] [.unreachable] :: rest)
      Q st { locals with values := vs } env := by
  have get (l : List Wasm.Value) : ({ locals with values := l } : Wasm.Locals).get x = some (.i32 a) := by
    simpa using local_
  have notLt : ¬ a < UInt32.ofNat heapBase := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by decide)]
    exact Nat.not_lt.mpr hBase
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_ltU_cons, notLt, ite_false]
  refine wp_when ?_
  simp only [Wasm.wp_localGet_cons, get, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hAligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  exact wp_unless (by decide) next

section ScalarBoxUnbox

open private u32 objectParam rawLocal raw64Local savedScratchLocal uint16ResultLocal
  equalsConst trapUnless retypeRaw returnRetypedUInt8Raw requireHeapAddress requireHeaderWord
  heapUInt32Body heapUInt64Body heapUSizeBody from Fir.Wasm.Emit.ResidentScalarBox

/-! ## 1. `unboxUInt8Function` (immediate, reads 0 memory bytes) -/

def unboxUInt8Program : Wasm.Program := [
  .localGet 0, .const 1, .and, .const 1, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .const 1, .shrU, .localSet 1,
  .localGet 1, .const 0xffffff00, .and, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 1, .extendUI32, .wrapI64, .ret]

theorem unboxUInt8_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt8Function = .ok tf) :
    tf.body = unboxUInt8Program ++ FirTalos.functionTerminal sm ResidentScalarBox.unboxUInt8Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32)]
      objectParam = some 0 := by decide
  have hRaw : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32)]
      rawLocal = some 1 := by decide
  simp [ResidentScalarBox.unboxUInt8Function, unboxUInt8Program, trapUnless, equalsConst,
    returnRetypedUInt8Raw, FirTalos.instructions, FirTalos.instruction, hObj, hRaw,
    Bind.bind, Except.bind, pure, Except.pure]

/-- `fir_unbox_uint8` reads zero memory bytes and returns the exact unboxed
`UInt8` lane for every in-range tagged immediate (`payload < 256`). -/
theorem unboxUInt8_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx p : Nat}
    {a : Word32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt8Function = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (decoded : a.decodeImmediate? = some p)
    (inRange : p < 256) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 (UInt32.ofNat p) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxUInt8_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hVal : a.value = 2 * p + 1 := decodeImmediate_value decoded
  have hU32 : (UInt32.ofNat a.value).toNat = 2 * p + 1 := by
    rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt), hVal]
  have hBit : (1 : UInt32) &&& UInt32.ofNat a.value = 1 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_one, hU32, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1]
    omega
  have hShr : UInt32.ofNat a.value >>> ((1 : UInt32) % 32) = UInt32.ofNat p := by
    apply UInt32.toNat_inj.mp
    rw [show (1 : UInt32) % 32 = 1 from rfl, UInt32.toNat_shiftRight, hU32,
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    change (2 * p + 1) >>> (1 % 32) = p
    rw [show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  have hMask : (0xffffff00 : UInt32) &&& UInt32.ofNat p = 0 :=
    u32_highMask_and_eq_zero (k := 8) (by decide) inRange
  simp only [unboxUInt8Program, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, hBit, Wasm.wp_eq_cons]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 0], []⟩) (vs := []) (by decide) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Nat.lt_irrefl, ite_false, Nat.sub_self,
    List.set_cons_zero, show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    Wasm.wp_and_cons, Wasm.wp_eq_cons]
  rw [hMask]; simp only [ite_true]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 (UInt32.ofNat p)], []⟩) (vs := []) (by decide) ?_
  simp [Wasm.Locals.get, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, params, results, Nat.mod_eq_of_lt (by omega : p < 4294967296)]

/-! ## 2. `unboxUInt16Function` (immediate, uses & restores scratch `[0, 4)`) -/

def unboxUInt16Program : Wasm.Program := [
  .localGet 0, .const 1, .and, .const 1, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .const 1, .shrU, .localSet 1,
  .localGet 1, .const 0xffff0000, .and, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .const 0, .load32 0, .localSet 2,
  .const 0, .localGet 1, .store32 0,
  .const 0, .load32 0, .localSet 3,
  .const 0, .localGet 2, .store32 0,
  .localGet 3, .ret]

theorem unboxUInt16_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt16Function = .ok tf) :
    tf.body = unboxUInt16Program ++ FirTalos.functionTerminal sm ResidentScalarBox.unboxUInt16Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar?
      [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32),
        (savedScratchLocal, AbiKind.uint32), (uint16ResultLocal, AbiKind.uint16)]
      objectParam = some 0 := by decide
  have hRaw : FirTalos.findFVar?
      [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32),
        (savedScratchLocal, AbiKind.uint32), (uint16ResultLocal, AbiKind.uint16)]
      rawLocal = some 1 := by decide
  have hSav : FirTalos.findFVar?
      [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32),
        (savedScratchLocal, AbiKind.uint32), (uint16ResultLocal, AbiKind.uint16)]
      savedScratchLocal = some 2 := by decide
  have hRes : FirTalos.findFVar?
      [(objectParam, AbiKind.tobject), (rawLocal, AbiKind.uint32),
        (savedScratchLocal, AbiKind.uint32), (uint16ResultLocal, AbiKind.uint16)]
      uint16ResultLocal = some 3 := by decide
  simp [ResidentScalarBox.unboxUInt16Function, unboxUInt16Program, trapUnless, equalsConst,
    retypeRaw, FirTalos.instructions, FirTalos.instruction, hObj, hRaw, hSav, hRes,
    Bind.bind, Except.bind, pure, Except.pure]

/-- `fir_unbox_uint16` temporarily uses and exactly restores scratch bytes `[0, 4)`
(requiring `0 < st.mem.pages`), leaving `st` completely unchanged and returning
the exact unboxed `UInt16` lane for every in-range tagged immediate (`payload < 65536`). -/
theorem unboxUInt16_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx p : Nat}
    {a : Word32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt16Function = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (pagesPositive : 0 < st.mem.pages)
    (decoded : a.decodeImmediate? = some p)
    (inRange : p < 65536) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 (UInt32.ofNat p) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxUInt16_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hVal : a.value = 2 * p + 1 := decodeImmediate_value decoded
  have hU32 : (UInt32.ofNat a.value).toNat = 2 * p + 1 := by
    rw [UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt), hVal]
  have hBit : (1 : UInt32) &&& UInt32.ofNat a.value = 1 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_one, hU32, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod _ 1]
    omega
  have hShr : UInt32.ofNat a.value >>> ((1 : UInt32) % 32) = UInt32.ofNat p := by
    apply UInt32.toNat_inj.mp
    rw [show (1 : UInt32) % 32 = 1 from rfl, UInt32.toNat_shiftRight, hU32,
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    change (2 * p + 1) >>> (1 % 32) = p
    rw [show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow]
    omega
  have hMask : (0xffff0000 : UInt32) &&& UInt32.ofNat p = 0 :=
    u32_highMask_and_eq_zero (k := 16) (by decide) inRange
  have hInBounds : ¬ (4 > st.mem.pages * 65536) := by omega
  simp only [unboxUInt16Program, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons, hBit, Wasm.wp_eq_cons]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 0, .i32 0, .i32 0], []⟩) (vs := []) (by decide) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons, hShr]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    ite_false, Nat.sub_self, List.set_cons_zero,
    show (1 < 0 + 1 + (0 + 1 + 1 + 1)) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    show ¬ (1 < 0 + 1) from by decide, ite_true,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons, Wasm.wp_eq_cons]
  rw [hMask]; simp only [ite_true]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i32 (UInt32.ofNat p), .i32 0, .i32 0], []⟩) (vs := []) (by decide) ?_
  simp [Wasm.Locals.set?, Wasm.Locals.get, hInBounds,
    ResidentMemoryRel.read32_write32_self, ResidentMemoryRel.write32_restore,
    FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ## 3. `unboxUInt32Function` (heap box, reads `[a, a + 40)`) -/

def unboxUInt32Program : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.boxed.code, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 3)), .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const BoxedScalarKind.uint32.code, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const 4, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 7)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat headerBytes), .ret]

set_option maxRecDepth 4000 in
theorem unboxUInt32_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt32Function = .ok tf) :
    tf.body = unboxUInt32Program ++ FirTalos.functionTerminal sm ResidentScalarBox.unboxUInt32Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject)] objectParam = some 0 := by decide
  simp [ResidentScalarBox.unboxUInt32Function, unboxUInt32Program, requireHeapAddress,
    requireHeaderWord, heapUInt32Body, trapUnless, equalsConst, u32,
    FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind, Except.bind, pure, Except.pure,
    headerKindOffset, headerFlagsOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset]

/-- `fir_unbox_uint32` reads `[a, a + 40)`, leaves `st` unchanged, and returns
the exact `.i32 v` lane whenever `readBoxedScalar s .uint32 a = .ok (.uint32 v)`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem unboxUInt32_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {a : Word32} {v : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt32Function = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readBoxedScalar s .uint32 a = .ok (.uint32 v)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 v :: tail) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .uint32) rfl read rfl
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxUInt32_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hFactsBound := facts.bound
  have hIn : a.value + headerBytes + 7 < s.memory.size := by
    simp only [headerBytes, boxedPayloadBytes] at hFactsBound ⊢; omega
  have hRead64 : st.mem.read64 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = v.toUInt64 := by
    have hEq := memory.readUInt64_eq_read64 hIn
    rw [facts.readPayload] at hEq
    rw [UInt32.ofNat_add] at hEq
    exact (Except.ok.inj hEq).symm
  have hAddrNoWrap : (UInt32.ofNat a.value + UInt32.ofNat headerBytes).toNat + 4 < UInt32.size := by
    have hLt := memory.address_lt_uint32 (bytes := 7) hIn
    rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' hLt]
    have hLt2 := memory.address_lt_uint32 (bytes := 3) (by omega : a.value + headerBytes + 4 + 3 < s.memory.size)
    omega
  obtain ⟨hLo, hHi⟩ := read64_low_high_words hAddrNoWrap hRead64
  have hHiZero : st.mem.read32 (UInt32.ofNat a.value + UInt32.ofNat (headerBytes + 4)) = 0 := by
    have hAddr : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + 4) =
        (UInt32.ofNat a.value + UInt32.ofNat headerBytes) + 4 := by
      rw [UInt32.ofNat_add, UInt32.add_assoc]; rfl
    rw [hAddr, hHi]
    apply UInt32.toNat_inj.mp
    have hv := v.toNat_lt
    simp [Nat.shiftRight_eq_div_pow]; omega
  have hLoVal : st.mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = v := by
    rw [hLo]
    apply UInt32.toNat_inj.mp
    simp
  have hMemSz := memory.size_eq
  have hBoundHi : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat (headerBytes + 4)).toNat = 36 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hBoundLo : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat headerBytes).toNat + 4 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat headerBytes).toNat = 32 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [], []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
  simp only [unboxUInt32Program, List.cons_append, List.nil_append]
  refine wp_requireHeapAddr_scalarBox (by rw [hToNat]; exact base)
    (u32_and_7_eq_zero facts.aligned) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.kindEq]) hLoc0 ?_
  refine wp_requireLiveFlag hw hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 3) (by omega) (by rw [hw.alloc, facts.allocEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 4) (by omega) (by rw [hw.aux0, facts.aux0Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 5) (by omega) (by rw [hw.aux1, facts.aux1Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 6) (by omega) (by rw [hw.aux2, facts.aux2Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 7) (by omega) (by rw [hw.aux3, facts.aux3Eq]) hLoc0 ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundHi, ite_false, hHiZero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) (by decide) ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundLo, ite_false, hLoVal,
    Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params,
    results, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.nil_append, List.cons_append, true_and]

/-! ## 4. `unboxUInt64Function` (heap box, reads `[a, a + 40)`) -/

def unboxUInt64Program : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.boxed.code, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 3)), .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const BoxedScalarKind.uint64.code, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const 8, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 7)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load64 (UInt32.ofNat headerBytes), .ret]

set_option maxRecDepth 4000 in
theorem unboxUInt64_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt64Function = .ok tf) :
    tf.body = unboxUInt64Program ++ FirTalos.functionTerminal sm ResidentScalarBox.unboxUInt64Function := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject)] objectParam = some 0 := by decide
  simp [ResidentScalarBox.unboxUInt64Function, unboxUInt64Program, requireHeapAddress,
    requireHeaderWord, heapUInt64Body, trapUnless, equalsConst, u32,
    FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind, Except.bind, pure, Except.pure,
    headerKindOffset, headerFlagsOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset]

/-- `fir_unbox_uint64` reads `[a, a + 40)`, leaves `st` unchanged, and returns
the exact `.i64 v` lane whenever `readBoxedScalar s .uint64 a = .ok (.uint64 v)`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem unboxUInt64_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {a : Word32} {v : UInt64} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUInt64Function = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readBoxedScalar s .uint64 a = .ok (.uint64 v)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i64 v :: tail) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .uint64) rfl read rfl
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxUInt64_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hFactsBound := facts.bound
  have hRead64 : st.mem.read64 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = v := by
    have hIn : a.value + headerBytes + 7 < s.memory.size := by
      simp only [headerBytes, boxedPayloadBytes] at hFactsBound ⊢; omega
    have hEq := memory.readUInt64_eq_read64 hIn
    rw [facts.readPayload] at hEq
    rw [UInt32.ofNat_add] at hEq
    exact (Except.ok.inj hEq).symm
  have hMemSz := memory.size_eq
  have hBound64 : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat headerBytes).toNat = 32 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [], []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
  simp only [unboxUInt64Program, List.cons_append, List.nil_append]
  refine wp_requireHeapAddr_scalarBox (by rw [hToNat]; exact base)
    (u32_and_7_eq_zero facts.aligned) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.kindEq]) hLoc0 ?_
  refine wp_requireLiveFlag hw hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 3) (by omega) (by rw [hw.alloc, facts.allocEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 4) (by omega) (by rw [hw.aux0, facts.aux0Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 5) (by omega) (by rw [hw.aux1, facts.aux1Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 6) (by omega) (by rw [hw.aux2, facts.aux2Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 7) (by omega) (by rw [hw.aux3, facts.aux3Eq]) hLoc0 ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hBound64, ite_false, hRead64,
    Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params,
    results, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.nil_append, List.cons_append, true_and]

/-! ## 5. `unboxUSizeFunction` (heap box, reads `[a, a + 40)`) -/

def unboxUSizeProgram : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.boxed.code, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 3)), .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const BoxedScalarKind.usize.code, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const 4, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 7)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load64 (UInt32.ofNat headerBytes), .localSet 1,
  .localGet 1, .constI64 32, .shrUI64, .wrapI64, .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 1, .wrapI64, .ret]

set_option maxRecDepth 4000 in
theorem unboxUSize_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUSizeFunction = .ok tf) :
    tf.body = unboxUSizeProgram ++ FirTalos.functionTerminal sm ResidentScalarBox.unboxUSizeFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (raw64Local, AbiKind.uint64)]
      objectParam = some 0 := by decide
  have hRaw : FirTalos.findFVar? [(objectParam, AbiKind.tobject), (raw64Local, AbiKind.uint64)]
      raw64Local = some 1 := by decide
  simp [ResidentScalarBox.unboxUSizeFunction, unboxUSizeProgram, requireHeapAddress,
    requireHeaderWord, heapUSizeBody, trapUnless, equalsConst, u32,
    FirTalos.instructions, FirTalos.instruction, hObj, hRaw, Bind.bind, Except.bind, pure, Except.pure,
    headerKindOffset, headerFlagsOffset, headerAllocationBytesOffset,
    headerAux0Offset, headerAux1Offset, headerAux2Offset, headerAux3Offset]

/-- `fir_unbox_usize` reads `[a, a + 40)`, leaves `st` unchanged, and returns
the exact `.i32 v` lane whenever `readBoxedScalar s .usize a = .ok (.usize v)`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem unboxUSize_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {a : Word32} {v : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentScalarBox.unboxUSizeFunction = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readBoxedScalar s .usize a = .ok (.usize v)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 v :: tail) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .usize) rfl read rfl
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxUSize_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [.i64 0] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hFactsBound := facts.bound
  have hRead64 : st.mem.read64 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = v.toUInt64 := by
    have hIn : a.value + headerBytes + 7 < s.memory.size := by
      simp only [headerBytes, boxedPayloadBytes] at hFactsBound ⊢; omega
    have hEq := memory.readUInt64_eq_read64 hIn
    rw [facts.readPayload] at hEq
    rw [UInt32.ofNat_add] at hEq
    exact (Except.ok.inj hEq).symm
  have hMemSz := memory.size_eq
  have hBound64 : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat headerBytes).toNat = 32 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [.i64 0], []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
  have hHiZero : UInt32.ofNat ((v.toUInt64 >>> ((32 : UInt64) % 64)).toNat % 2 ^ 32) = 0 := by
    apply UInt32.toNat_inj.mp
    have hV : v.toNat < 2 ^ 32 := v.toNat_lt
    simp [Nat.shiftRight_eq_div_pow]
    omega
  simp only [unboxUSizeProgram, List.cons_append, List.nil_append]
  refine wp_requireHeapAddr_scalarBox (by rw [hToNat]; exact base)
    (u32_and_7_eq_zero facts.aligned) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.kindEq]) hLoc0 ?_
  refine wp_requireLiveFlag hw hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 3) (by omega) (by rw [hw.alloc, facts.allocEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 4) (by omega) (by rw [hw.aux0, facts.aux0Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 5) (by omega) (by rw [hw.aux1, facts.aux1Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 6) (by omega) (by rw [hw.aux2, facts.aux2Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 7) (by omega) (by rw [hw.aux3, facts.aux3Eq]) hLoc0 ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hBound64, ite_false, hRead64,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl,
    Nat.sub_self, List.set_cons_zero,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩,
    ite_true]
  simp only [Wasm.Locals.get, List.length_singleton, Nat.lt_irrefl, ite_false,
    show (1 < 1 + 1) = True from propext ⟨fun _ => trivial, fun _ => by decide⟩, ite_true,
    Nat.sub_self, List.getElem?_cons_zero, Wasm.wp_constI64_cons, Wasm.wp_shrUI64_cons,
    Wasm.wp_wrapI64_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  rw [hHiZero]; simp only [ite_true]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [.i64 v.toUInt64], []⟩) (vs := []) (by decide) ?_
  simp [Wasm.Locals.get, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, params, results]

end ScalarBoxUnbox

section FloatUnbox

open private u32 objectParam equalsConst requireHeapAddress requireHeader requireHeaderWord
  requireFloatingBoxHeader from Fir.Wasm.Emit.ResidentFloat

/-! ## 6. `ResidentFloat.float32UnboxFunction` (heap box, reads `[a, a + 40)`) -/

def unboxFloat32Program : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.boxed.code, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const ResidentFloat.float32BoxMarker, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 3)), .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const 4, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 7)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (headerBytes + 4)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat headerBytes), .f32ReinterpretI32, .ret]

set_option maxRecDepth 4000 in
theorem unboxFloat32_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentFloat.float32UnboxFunction = .ok tf) :
    tf.body = unboxFloat32Program ++ FirTalos.functionTerminal sm ResidentFloat.float32UnboxFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject)] objectParam = some 0 := by decide
  simp [ResidentFloat.float32UnboxFunction, unboxFloat32Program,
    requireFloatingBoxHeader, requireHeader, requireHeapAddress, requireHeaderWord,
    equalsConst, u32, ResidentFloat.float32BoxMarker,
    FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind, Except.bind, pure, Except.pure,
    align8, headerBytes, boxedPayloadBytes, headerKindOffset, headerFlagsOffset,
    headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
    headerAux3Offset]

/-- `fir_float32_unbox` reads `[a, a + 40)`, leaves `st` unchanged, and returns
the exact bit-identical `.f32 bits` lane whenever `readBoxedScalar s .float32 a = .ok (.float32 bits)`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem unboxFloat32_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {a : Word32} {bits : UInt32} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFloat.float32UnboxFunction = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readBoxedScalar s .float32 a = .ok (.float32 bits)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .f32 bits :: tail) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .float32) rfl read rfl
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxFloat32_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hFactsBound := facts.bound
  have hIn : a.value + headerBytes + 7 < s.memory.size := by
    simp only [headerBytes, boxedPayloadBytes] at hFactsBound ⊢; omega
  have hRead64 : st.mem.read64 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = bits.toUInt64 := by
    have hEq := memory.readUInt64_eq_read64 hIn
    rw [facts.readPayload] at hEq
    rw [UInt32.ofNat_add] at hEq
    exact (Except.ok.inj hEq).symm
  have hAddrNoWrap : (UInt32.ofNat a.value + UInt32.ofNat headerBytes).toNat + 4 < UInt32.size := by
    have hLt := memory.address_lt_uint32 (bytes := 7) hIn
    rw [← UInt32.ofNat_add, UInt32.toNat_ofNat_of_lt' hLt]
    have hLt2 := memory.address_lt_uint32 (bytes := 3) (by omega : a.value + headerBytes + 4 + 3 < s.memory.size)
    omega
  obtain ⟨hLo, hHi⟩ := read64_low_high_words hAddrNoWrap hRead64
  have hHiZero : st.mem.read32 (UInt32.ofNat a.value + UInt32.ofNat (headerBytes + 4)) = 0 := by
    have hAddr : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + 4) =
        (UInt32.ofNat a.value + UInt32.ofNat headerBytes) + 4 := by
      rw [UInt32.ofNat_add, UInt32.add_assoc]; rfl
    rw [hAddr, hHi]
    apply UInt32.toNat_inj.mp
    have hb := bits.toNat_lt
    simp [Nat.shiftRight_eq_div_pow]; omega
  have hLoVal : st.mem.read32 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = bits := by
    rw [hLo]
    apply UInt32.toNat_inj.mp
    simp
  have hMemSz := memory.size_eq
  have hBoundHi : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat (headerBytes + 4)).toNat + 4 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat (headerBytes + 4)).toNat = 36 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hBoundLo : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat headerBytes).toNat + 4 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat headerBytes).toNat = 32 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [], []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
  simp only [unboxFloat32Program, List.cons_append, List.nil_append]
  refine wp_requireHeapAddr_float (by rw [hToNat]; exact base)
    (u32_and_7_eq_zero facts.aligned) hLoc0 ?_
  refine wp_requireLiveFlag hw hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.kindEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 4) (by omega) (by rw [hw.aux0, facts.aux0Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 3) (by omega) (by rw [hw.alloc, facts.allocEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 5) (by omega) (by rw [hw.aux1, facts.aux1Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 6) (by omega) (by rw [hw.aux2, facts.aux2Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 7) (by omega) (by rw [hw.aux3, facts.aux3Eq]) hLoc0 ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundHi, ite_false, hHiZero,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) (by decide) ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load32_cons, hBoundLo, ite_false, hLoVal,
    Wasm.wp_f32ReinterpretI32_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, params, results, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, true_and]

/-! ## 7. `ResidentFloat.unboxFunction` (heap box, reads `[a, a + 40)`) -/

def unboxFloatProgram : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.boxed.code, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 4)), .const ResidentFloat.floatBoxMarker, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 3)), .const (UInt32.ofNat (headerBytes + boxedPayloadBytes)), .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 5)), .const 8, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 6)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 7)), .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load64 (UInt32.ofNat headerBytes), .f64ReinterpretI64, .ret]

set_option maxRecDepth 4000 in
theorem unboxFloat_adapted {sm : Fir.Wasm.Module} {tf : Wasm.Function}
    (adapted : FirTalos.function sm ResidentFloat.unboxFunction = .ok tf) :
    tf.body = unboxFloatProgram ++ FirTalos.functionTerminal sm ResidentFloat.unboxFunction := by
  refine ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_
  have hObj : FirTalos.findFVar? [(objectParam, AbiKind.tobject)] objectParam = some 0 := by decide
  simp [ResidentFloat.unboxFunction, unboxFloatProgram,
    requireFloatingBoxHeader, requireHeader, requireHeapAddress, requireHeaderWord,
    equalsConst, u32, ResidentFloat.floatBoxMarker,
    FirTalos.instructions, FirTalos.instruction, hObj, Bind.bind, Except.bind, pure, Except.pure,
    align8, headerBytes, boxedPayloadBytes, headerKindOffset, headerFlagsOffset,
    headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
    headerAux3Offset]

/-- `fir_float_unbox` reads `[a, a + 40)`, leaves `st` unchanged, and returns
the exact bit-identical `.f64 bits` lane whenever `readBoxedScalar s .float a = .ok (.float bits)`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem unboxFloat_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {a : Word32} {bits : UInt64} {tail : List Wasm.Value}
    (adapted : FirTalos.function sm ResidentFloat.unboxFunction = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readBoxedScalar s .float a = .ok (.float bits)) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .f64 bits :: tail) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .float) rfl read rfl
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [unboxFloat_adapted adapted]
  have params : tf.params.length = 1 := by rw [paramsEq]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hFactsBound := facts.bound
  have hRead64 : st.mem.read64 (UInt32.ofNat a.value + UInt32.ofNat headerBytes) = bits := by
    have hIn : a.value + headerBytes + 7 < s.memory.size := by
      simp only [headerBytes, boxedPayloadBytes] at hFactsBound ⊢; omega
    have hEq := memory.readUInt64_eq_read64 hIn
    rw [facts.readPayload] at hEq
    rw [UInt32.ofNat_add] at hEq
    exact (Except.ok.inj hEq).symm
  have hMemSz := memory.size_eq
  have hBound64 : ¬ ((UInt32.ofNat a.value).toNat + (UInt32.ofNat headerBytes).toNat + 8 >
      st.mem.pages * 65536) := by
    rw [hToNat]; have h1 : (UInt32.ofNat headerBytes).toNat = 32 := rfl
    rw [h1]; simp only [headerBytes, boxedPayloadBytes, wasmPageBytes] at hFactsBound hMemSz; omega
  have hLoc0 : (⟨[.i32 (UInt32.ofNat a.value)], [], []⟩ : Wasm.Locals).get 0 =
      some (.i32 (UInt32.ofNat a.value)) := rfl
  simp only [unboxFloatProgram, List.cons_append, List.nil_append]
  refine wp_requireHeapAddr_float (by rw [hToNat]; exact base)
    (u32_and_7_eq_zero facts.aligned) hLoc0 ?_
  refine wp_requireLiveFlag hw hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.kindEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 4) (by omega) (by rw [hw.aux0, facts.aux0Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 3) (by omega) (by rw [hw.alloc, facts.allocEq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 5) (by omega) (by rw [hw.aux1, facts.aux1Eq]; rfl) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 6) (by omega) (by rw [hw.aux2, facts.aux2Eq]) hLoc0 ?_
  refine wp_requireHeaderWord hw.bound (i := 7) (by omega) (by rw [hw.aux3, facts.aux3Eq]) hLoc0 ?_
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hBound64, ite_false, hRead64,
    Wasm.wp_f64ReinterpretI64_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, params, results, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, true_and]

end FloatUnbox

/-! ## 8. Unified `unbox_runs` Dispatcher Across All 7 `BoxedScalarKind`s -/

/-- The exact representation precondition required by the emitted resident
unbox helper for `kind` on operand `a` (necessary and sufficient to bridge
the host's permissive `readBoxedScalar` to the strict emitted helpers). -/
def UnboxValid (kind : BoxedScalarKind) (a : Word32) (scalar : BoxedScalar) : Prop :=
  scalar.kind = kind ∧
  match kind with
  | .uint8 => ∃ p, a.decodeImmediate? = some p ∧ p < 256
  | .uint16 => ∃ p, a.decodeImmediate? = some p ∧ p < 65536
  | _ => heapBase ≤ a.value

/-- Unified `Wasm.run` / `TerminatesWith` theorem covering all 7 `BoxedScalarKind`s
using `ResidentMemoryRel` alone (NO `hdr.ExactWords` assumption!):
whenever `readBoxedScalar s kind a = .ok scalar` and `UnboxValid kind a scalar`
hold (plus `0 < st.mem.pages` for `.uint16`'s scratch retyping), the emitted
resident helper returns `[physicalOfLane scalar.lane] ++ tail` and leaves `st`
unchanged. -/
theorem unbox_runs {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {s : MemoryState} {kind : BoxedScalarKind} {a : Word32} {scalar : BoxedScalar}
    {tail : List Wasm.Value}
    (adapted : FirTalos.function sm (emittedFunction kind) = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (pagesPositive : kind = .uint16 → 0 < st.mem.pages)
    (read : readBoxedScalar s kind a = .ok scalar)
    (valid : UnboxValid kind a scalar) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = physicalOfLane scalar.lane :: tail) := by
  cases kind with
  | uint8 =>
      obtain ⟨hKind, p, hDec, hLt⟩ := valid
      have hVal := decodeImmediate_value hDec
      have hCls : a.classify = .immediate := by
        unfold Word32.classify
        have hNe : a.value ≠ 0 := by omega
        have hOdd : a.value % 2 = 1 := by omega
        simp [hNe, hOdd]
      have hSc : scalar = .uint8 (UInt8.ofNat p) := by
        unfold readBoxedScalar at read
        simp only [hCls, BoxedScalarKind.allowsTaggedRepresentation, hDec,
          BoxedScalar.ofPayload, pure, Except.pure, ↓reduceIte,
          Except.ok.injEq] at read
        rw [← read]
        congr 1
        apply UInt8.toNat_inj.mp
        simp [Nat.mod_eq_of_lt hLt]
      subst hSc
      have hPhys : physicalOfLane (BoxedScalar.uint8 (UInt8.ofNat p)).lane = .i32 (UInt32.ofNat p) := by
        simp [BoxedScalar.lane, physicalOfLane, Word32.ofUInt8,
          UInt8.toNat_ofNat_of_lt' hLt]
      rw [hPhys]
      exact unboxUInt8_runs adapted notImport found hDec hLt
  | uint16 =>
      obtain ⟨hKind, p, hDec, hLt⟩ := valid
      have hVal := decodeImmediate_value hDec
      have hCls : a.classify = .immediate := by
        unfold Word32.classify
        have hNe : a.value ≠ 0 := by omega
        have hOdd : a.value % 2 = 1 := by omega
        simp [hNe, hOdd]
      have hSc : scalar = .uint16 (UInt16.ofNat p) := by
        unfold readBoxedScalar at read
        simp only [hCls, BoxedScalarKind.allowsTaggedRepresentation, hDec,
          BoxedScalar.ofPayload, pure, Except.pure, ↓reduceIte,
          Except.ok.injEq] at read
        rw [← read]
        congr 1
        apply UInt16.toNat_inj.mp
        simp [Nat.mod_eq_of_lt hLt]
      subst hSc
      have hPhys : physicalOfLane (BoxedScalar.uint16 (UInt16.ofNat p)).lane = .i32 (UInt32.ofNat p) := by
        simp [BoxedScalar.lane, physicalOfLane, Word32.ofUInt16,
          UInt16.toNat_ofNat_of_lt' hLt]
      rw [hPhys]
      exact unboxUInt16_runs adapted notImport found (pagesPositive rfl) hDec hLt
  | uint32 =>
      cases scalar <;> cases valid.1
      rename_i v
      have hPhys : physicalOfLane (BoxedScalar.uint32 v).lane = .i32 v := by
        simp [BoxedScalar.lane, physicalOfLane, Word32.ofUInt32]
      rw [hPhys]
      exact unboxUInt32_runs adapted notImport found memory valid.2 read
  | uint64 =>
      cases scalar <;> cases valid.1
      rename_i v
      exact unboxUInt64_runs adapted notImport found memory valid.2 read
  | usize =>
      cases scalar <;> cases valid.1
      rename_i v
      have hPhys : physicalOfLane (BoxedScalar.usize v).lane = .i32 v := by
        simp [BoxedScalar.lane, physicalOfLane, Word32.ofUInt32]
      rw [hPhys]
      exact unboxUSize_runs adapted notImport found memory valid.2 read
  | float32 =>
      cases scalar <;> cases valid.1
      rename_i bits
      exact unboxFloat32_runs adapted notImport found memory valid.2 read
  | float =>
      cases scalar <;> cases valid.1
      rename_i bits
      exact unboxFloat_runs adapted notImport found memory valid.2 read

/-! ## 9. `SharesHeap` / `MemoryView` Footprint Lemma for Heap Unbox -/

private theorem sees_uint64 {P : Nat → Prop} {a : Nat} (inside : ∀ i, i < 8 → P (a + i)) :
    Sees P (·.readUInt64 a) := by
  intro m m' v shares read
  simp only [LinearMemory.readUInt64, bind, Except.bind] at read ⊢
  have hLo : Sees P (·.readUInt32 a) := sees_word fun i lt => inside i (by omega)
  have hHi : Sees P (·.readUInt32 (a + 4)) := sees_word fun i lt => by
    rw [Nat.add_assoc]; exact inside (4 + i) (by omega)
  cases r0 : m.readUInt32 a with
  | error e => simp [r0] at read
  | ok lo =>
      rw [r0] at read
      have r0' : m'.readUInt32 a = .ok lo := hLo shares r0
      rw [r0']
      simp only at read ⊢
      cases r1 : m.readUInt32 (a + 4) with
      | error e => simp [r1] at read
      | ok hi =>
          rw [r1] at read
          have r1' : m'.readUInt32 (a + 4) = .ok hi := hHi shares r1
          rw [r1']
          exact read

/-- Heap-box unboxing depends ONLY on the 40 bytes `[a.value, a.value + 40)`
(32-byte header + 8-byte payload), matching `SharesHeap` for `LinkerMemoryView`. -/
theorem sharesHeap_readBoxedScalar_heap
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32}
    {kind : BoxedScalarKind} {scalar : BoxedScalar}
    (shares : SharesHeap P s s')
    (heapOnly : kind.allowsTaggedRepresentation = false)
    (inside : ∀ i, i < headerBytes + boxedPayloadBytes → P (a.value + i))
    (read : readBoxedScalar s kind a = .ok scalar)
    (sameKind : scalar.kind = kind) :
    readBoxedScalar s' kind a = .ok scalar := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar heapOnly read sameKind
  have hHdr' := shares.header (fun i hi => inside i (by unfold headerBytes boxedPayloadBytes at *; omega))
    facts.readHdr
  have hPay' : s'.memory.readUInt64 (a.value + headerBytes) = .ok scalar.payload :=
    sees_uint64 (a := a.value + headerBytes)
      (fun i hi => by rw [Nat.add_assoc]; exact inside (headerBytes + i) (by unfold headerBytes boxedPayloadBytes at *; omega))
      shares.bytes facts.readPayload
  unfold readBoxedScalar
  simp only [facts.isHeap, liftMemory, hHdr', Bind.bind, Except.bind, facts.kindEq,
    show (ObjectKind.boxed == ObjectKind.boxed) = true from rfl, ↓reduceIte]
  unfold readHeapBoxedScalar
  have hCode : BoxedScalarKind.ofCode? hdr.aux0 = some kind := by
    rw [facts.aux0Eq]; cases kind <;> rfl
  have hAllocNat : hdr.allocationBytes.toNat = align8 (headerBytes + boxedPayloadBytes) := by
    rw [facts.allocEq]; rfl
  simp only [hCode, facts.aux1Eq, facts.aux2Eq, facts.aux3Eq, beq_self_eq_true, Bool.and_self,
    ↓reduceIte, hAllocNat, liftMemory, hPay', facts.canonical, pure, Except.pure,
    Bind.bind, Except.bind, Except.ok.injEq]
  rw [← sameKind, BoxedScalar.ofPayload_kind_payload]

/-! ## 10. Formal Counterexample Witnesses for Host-vs-Resident Mismatches -/

/-- **Mismatch Witness 1a (`uint8` out-of-range immediate):**
The concrete host `readBoxedScalar` succeeds on immediate payload `256` (`word = 513`),
truncating to `0`, whereas `ResidentScalarBox.unboxUInt8Function` traps on `256 &&& 0xffffff00 ≠ 0`. -/
theorem mismatch_witness_uint8_outOfRange (s : MemoryState) :
    readBoxedScalar s .uint8 (Word32.ofUInt32 513) = .ok (.uint8 0) := by
  have hCls : (Word32.ofUInt32 513).classify = .immediate := by decide
  have hDec : (Word32.ofUInt32 513).decodeImmediate? = some 256 := by decide
  unfold readBoxedScalar
  simp only [hCls, BoxedScalarKind.allowsTaggedRepresentation, hDec, BoxedScalar.ofPayload,
    pure, Except.pure, ↓reduceIte]
  rfl

/-- **Mismatch Witness 1b (`uint16` out-of-range immediate):**
The concrete host `readBoxedScalar` succeeds on immediate payload `65536` (`word = 131073`),
truncating to `0`, whereas `ResidentScalarBox.unboxUInt16Function` traps on `65536 &&& 0xffff0000 ≠ 0`. -/
theorem mismatch_witness_uint16_outOfRange (s : MemoryState) :
    readBoxedScalar s .uint16 (Word32.ofUInt32 131073) = .ok (.uint16 0) := by
  have hCls : (Word32.ofUInt32 131073).classify = .immediate := by decide
  have hDec : (Word32.ofUInt32 131073).decodeImmediate? = some 65536 := by decide
  unfold readBoxedScalar
  simp only [hCls, BoxedScalarKind.allowsTaggedRepresentation, hDec, BoxedScalar.ofPayload,
    pure, Except.pure, ↓reduceIte]
  rfl

/-- **Mismatch Witness 2 (stored-kind mismatch ignored by `readBoxedScalar`):**
On any live `.uint64` heap box at `a`, `readBoxedScalar s .uint32 a` succeeds and returns
`.uint64 v` (a 64-bit lane on a `.uint32` unbox call!), whereas `unboxUInt32Function` traps
on `header.aux0 == BoxedScalarKind.uint32.code`. -/
theorem mismatch_witness_heapKind_ignored
    {s : MemoryState} {a : Word32} {v : UInt64}
    (read64 : readBoxedScalar s .uint64 a = .ok (.uint64 v)) :
    readBoxedScalar s .uint32 a = .ok (.uint64 v) := by
  obtain ⟨hdr, facts⟩ := heapBoxFacts_of_readBoxedScalar (kind := .uint64) rfl read64 rfl
  unfold readBoxedScalar at read64 ⊢
  simpa [facts.isHeap, liftMemory, facts.readHdr, facts.kindEq] using read64

end FirTalos.ResidentUnbox
