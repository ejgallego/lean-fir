module

public import FirTalos.Binary.LinkerCall
public import FirTalos.ConcreteResidentMemory
public import FirTalos.ConcreteRuntime

/-!
# Shared same-memory relation and read-transport helpers for resident operations

Defines Claude's `SameMemory R` relation between the hosted store `a` and the
linked store `b`, plus `ReadFault` and shared read-transport helpers
(`LiveHeaderMem`, `liveHeaderMem_of_readLiveHeader`, `promotedTag_read64`,
`objectField_read32`, `heapWord_checks`, `immediateWord_checks`, `More.setExtra`,
`Walk.trans_same`).

Notice that `liveHeaderMem_of_readLiveHeader` does **not** require
`Header.ExactWords` (`SameMemory.canonical`), so read operations that do not
write headers (`isShared`, `objectProj`, `getTag`) depend only on
`memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps

/-- Exact same-memory relation between the hosted store `a` and the linked
store `b`. (Global `Header.ExactWords` is omitted because arbitrary old bytes
need not have canonical flag bits; any operation needing canonical words on its
own operand takes that hypothesis locally.) -/
structure SameMemory (R : Store Host → Store Unit → Prop) : Prop where
  memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem

/-- A non-allocating read operation never traps for memory exhaustion (`ends`). -/
def ReadFault (R : Store Host → Store Unit → Prop) (ends : Store Host → Prop)
    (hf : HostFn Host) : Prop :=
  ∀ {a b args a' msg}, R a b → hf.invoke a args = .Trap a' msg → ¬ ends a'

/-! ## Decoded live header facts in Wasm linear memory (no `ExactWords` needed) -/

/-- Exact header words observable in Wasm linear memory `mem` at address `a` for
a live header `hdr`. Derived directly from `readLiveHeader` + `ResidentMemoryRel`
without requiring `Header.ExactWords`. -/
structure LiveHeaderMem (mem : Wasm.Mem) (a : UInt32) (hdr : Header) : Prop where
  bound : a.toNat + headerBytes ≤ mem.pages * wasmPageBytes
  kind : mem.read32 (a + UInt32.ofNat headerKindOffset) = hdr.kind.code
  flags : ∃ fl : UInt32,
    mem.read32 (a + UInt32.ofNat headerFlagsOffset) = fl ∧
    (fl &&& liveFlag = liveFlag) ∧
    (fl &&& persistentFlag = persistentFlag ↔ hdr.persistent = true)
  refCount : mem.read32 (a + UInt32.ofNat headerRefCountOffset) = hdr.refCount
  aux0 : mem.read32 (a + UInt32.ofNat headerAux0Offset) = hdr.aux0

private theorem bit_and_one_eq_one_iff (fl : UInt32) :
    fl &&& persistentFlag = persistentFlag ↔ fl.toNat % 2 = 1 := by
  have hMod : (fl &&& persistentFlag).toNat = fl.toNat % 2 := by
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod fl.toNat 1
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    rw [hMod] at this
    exact this
  · intro h
    apply UInt32.toNat_inj.mp
    rw [hMod, h]
    rfl

private theorem bit_and_two_eq_two_iff (fl : UInt32) :
    fl &&& liveFlag = liveFlag ↔ (fl.toNat / 2) % 2 = 1 := by
  have hAnd : (fl &&& liveFlag).toNat = (fl.toNat &&& 2) := by
    rw [UInt32.toNat_and]; rfl
  have hDiv : (fl.toNat &&& 2) = 2 * ((fl.toNat / 2) % 2) := by
    have hShift : fl.toNat &&& (1 <<< 1) = ((fl.toNat >>> 1) &&& 1) <<< 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp
      | succ k' =>
          cases k' with
          | zero => simp; intro _; decide
          | succ k'' =>
              have hL : Nat.testBit 2 (k'' + 2) = false := Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
                  (Nat.pow_le_pow_right (by decide) (by omega)))
              have hR : Nat.testBit (fl.toNat >>> 1 % 2) (k'' + 1) = false := Nat.testBit_lt_two_pow
                (Nat.lt_of_lt_of_le (Nat.mod_lt (fl.toNat >>> 1) (by decide : 0 < 2))
                  (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k'' + 1)))
              simp [Nat.testBit_and, Nat.testBit_shiftLeft, hL, hR]
    have h1 : (fl.toNat &&& 2) = ((fl.toNat / 2) &&& 1) * 2 := by
      simpa [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] using hShift
    rw [h1, Nat.and_two_pow_sub_one_eq_mod _ 1]; omega
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    rw [hAnd, hDiv] at this
    change 2 * ((fl.toNat / 2) % 2) = 2 at this
    omega
  · intro h
    apply UInt32.toNat_inj.mp
    rw [hAnd, hDiv, h]; rfl

private theorem objectKind_ofCode_code {code : UInt32} {k : ObjectKind}
    (h : ObjectKind.ofCode? code = some k) : k.code = code := by
  unfold ObjectKind.ofCode? at h
  repeat (split at h; · (rename_i hEq; cases h; exact (beq_iff_eq.mp hEq).symm))
  cases h

private theorem bind_ok_mem {α β : Type} {v : Except MemoryError α}
    {k : α → Except MemoryError β} {b : β}
    (h : (v >>= k) = .ok b) : ∃ a, v = .ok a ∧ k a = .ok b := by
  cases v with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Derive `LiveHeaderMem` directly from `s.readLiveHeader o = .ok hdr` and
`ResidentMemoryRel s mem` (without requiring `Header.ExactWords`). -/
theorem liveHeaderMem_of_readLiveHeader
    {s : MemoryState} {mem : Wasm.Mem} {o : Word32} {hdr : Header}
    (rel : ResidentMemoryRel s mem)
    (read : s.readLiveHeader o = .ok hdr) :
    LiveHeaderMem mem (UInt32.ofNat o.value) hdr := by
  obtain ⟨_, hHdrRead, hLive, hMin, _, hBound⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s o hdr read
  unfold Header.read at hHdrRead
  obtain ⟨kindCode, hKindRd, hHdrRead⟩ := bind_ok_mem hHdrRead
  cases hOfCode : ObjectKind.ofCode? kindCode with
  | none => rw [hOfCode] at hHdrRead; cases hHdrRead
  | some k =>
      rw [hOfCode] at hHdrRead
      obtain ⟨fl, hFlRd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨rc, hRcRd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨allocB, _, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨a0, hA0Rd, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨_, _, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨_, _, hHdrRead⟩ := bind_ok_mem hHdrRead
      obtain ⟨_, _, hHdrRead⟩ := bind_ok_mem hHdrRead
      simp only [pure, Except.pure, Except.ok.injEq] at hHdrRead
      subst hdr
      have hWord : (UInt32.ofNat o.value).toNat = o.value :=
        UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using o.isLt)
      have hRd (off : Nat) (w : UInt32) (hOff : off + 4 ≤ headerBytes)
          (hMem : s.memory.readUInt32 (o.value + off) = .ok w) :
          mem.read32 (UInt32.ofNat o.value + UInt32.ofNat off) = w := by
        have hIn : o.value + off + 3 < s.memory.size := by
          unfold headerBytes at hMin hOff; omega
        rw [rel.readUInt32_eq_read32 hIn] at hMem
        rw [← UInt32.ofNat_add]
        exact Except.ok.inj hMem
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hWord, ← rel.size_eq]; unfold headerBytes at hMin ⊢; omega
      · rw [hRd headerKindOffset kindCode (by decide) hKindRd]
        exact (objectKind_ofCode_code hOfCode).symm
      · refine ⟨fl, hRd headerFlagsOffset fl (by decide) hFlRd, ?_, ?_⟩
        · exact (bit_and_two_eq_two_iff fl).mpr (by simpa using hLive)
        · exact (bit_and_one_eq_one_iff fl).trans (by simp)
      · exact hRd headerRefCountOffset rc (by decide) hRcRd
      · exact hRd headerAux0Offset a0 (by decide) hA0Rd

/-- Transport a promoted-tag 64-bit payload read across `ResidentMemoryRel`. -/
theorem promotedTag_read64
    {s : MemoryState} {mem : Wasm.Mem} {o : Word32} {tag : UInt64}
    (memRel : ResidentMemoryRel s mem)
    (hTag : s.memory.readUInt64 (o.value + headerBytes) = .ok tag) :
    (UInt32.ofNat o.value).toNat + headerBytes + 8 ≤ mem.pages * wasmPageBytes ∧
    mem.read64 (UInt32.ofNat o.value + UInt32.ofNat headerBytes) = tag := by
  have hBound : o.value + headerBytes + 7 < s.memory.size := by
    unfold LinearMemory.readUInt64 at hTag
    obtain ⟨_, _, hTag⟩ := bind_ok_mem hTag
    obtain ⟨_, hHigh, _⟩ := bind_ok_mem hTag
    unfold LinearMemory.readUInt32 at hHigh
    obtain ⟨_, _, hHigh⟩ := bind_ok_mem hHigh
    obtain ⟨_, _, hHigh⟩ := bind_ok_mem hHigh
    obtain ⟨_, _, hHigh⟩ := bind_ok_mem hHigh
    obtain ⟨_, hB3, _⟩ := bind_ok_mem hHigh
    unfold LinearMemory.readByte at hB3
    split at hB3
    · rename_i _ hAt; have := (Array.getElem?_eq_some_iff.mp hAt).1; omega
    · cases hB3
  have hWord : (UInt32.ofNat o.value).toNat = o.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using o.isLt)
  rw [memRel.readUInt64_eq_read64 hBound] at hTag
  refine ⟨?_, ?_⟩
  · rw [hWord, ← memRel.size_eq]; omega
  · rw [← UInt32.ofNat_add]
    exact Except.ok.inj hTag

/-- Transport a constructor object-field read across `ResidentMemoryRel`. -/
theorem objectField_read32
    {s : MemoryState} {mem : Wasm.Mem} {o : Word32} {index : Nat} {field : Word32}
    (memRel : ResidentMemoryRel s mem)
    (hField : s.memory.readWord32 (o.value + headerBytes + objectSlotBytes * index) = .ok field) :
    (UInt32.ofNat o.value).toNat + (headerBytes + objectSlotBytes * index) + 4 ≤
      mem.pages * wasmPageBytes ∧
    mem.read32 (UInt32.ofNat o.value + UInt32.ofNat (headerBytes + objectSlotBytes * index)) =
      UInt32.ofNat field.value := by
  have hBound : o.value + headerBytes + objectSlotBytes * index + 3 < s.memory.size := by
    unfold LinearMemory.readWord32 at hField
    obtain ⟨_, hU32, _⟩ := bind_ok_mem hField
    unfold LinearMemory.readUInt32 at hU32
    obtain ⟨_, _, hU32⟩ := bind_ok_mem hU32
    obtain ⟨_, _, hU32⟩ := bind_ok_mem hU32
    obtain ⟨_, _, hU32⟩ := bind_ok_mem hU32
    obtain ⟨_, hB3, _⟩ := bind_ok_mem hU32
    unfold LinearMemory.readByte at hB3
    split at hB3
    · rename_i _ hAt; have := (Array.getElem?_eq_some_iff.mp hAt).1; omega
    · cases hB3
  have hWord : (UInt32.ofNat o.value).toNat = o.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using o.isLt)
  have hEq := memRel.readWord32_eq_read32 hBound hField
  refine ⟨?_, ?_⟩
  · rw [hWord, ← memRel.size_eq]; omega
  · rw [← UInt32.ofNat_add, ← Nat.add_assoc]
    exact hEq

/-! ## Word classification bit-arithmetic lemmas -/

theorem heapWord_checks {bits : UInt32}
    (hHeap : (Word32.ofUInt32 bits).classify = .heap) :
    (bits &&& 1 = 0) ∧ (bits ≠ 0) ∧
      (bits &&& UInt32.ofNat (target.heapAlignment - 1) = 0) := by
  have hShape : bits.toNat ≠ 0 ∧ bits.toNat % 2 ≠ 1 ∧ bits.toNat % 8 = 0 := by
    unfold Word32.classify at hHeap
    change (if bits.toNat = 0 then ObjectWordClass.sentinel
      else if bits.toNat % 2 = 1 then .immediate
      else if bits.toNat % target.heapAlignment = 0 then .heap
      else .invalid) = .heap at hHeap
    split at hHeap
    · cases hHeap
    · split at hHeap
      · cases hHeap
      · split at hHeap
        · exact ⟨by assumption, by assumption,
            by simpa [target] using (by assumption : bits.toNat % target.heapAlignment = 0)⟩
        · cases hHeap
  refine ⟨?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and]
    have h1 : bits.toNat &&& (1 : UInt32).toNat = bits.toNat % 2 :=
      Nat.and_two_pow_sub_one_eq_mod bits.toNat 1
    rw [h1]; change bits.toNat % 2 = 0; omega
  · intro hZero; exact hShape.1 (by rw [hZero]; rfl)
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and]
    have h7 : (UInt32.ofNat (target.heapAlignment - 1)).toNat = 7 := by decide
    rw [h7]
    exact (Nat.and_two_pow_sub_one_eq_mod bits.toNat 3).trans hShape.2.2

theorem immediateWord_checks {bits : UInt32} {payload : Nat}
    (hImm : (Word32.ofUInt32 bits).classify = .immediate)
    (hDec : (Word32.ofUInt32 bits).decodeImmediate? = some payload) :
    (bits &&& 1 = 1) ∧ (bits >>> 1).toUInt64 = UInt64.ofNat payload := by
  have hOdd : bits.toNat % 2 = 1 := by
    unfold Word32.classify at hImm
    change (if bits.toNat = 0 then ObjectWordClass.sentinel
      else if bits.toNat % 2 = 1 then .immediate
      else if bits.toNat % target.heapAlignment = 0 then .heap
      else .invalid) = .immediate at hImm
    split at hImm
    · cases hImm
    · split at hImm
      · assumption
      · split at hImm <;> cases hImm
  have hPay : payload = bits.toNat / 2 := by
    unfold Word32.decodeImmediate? at hDec
    rw [hImm] at hDec
    simp only [↓reduceIte, Option.some.injEq] at hDec
    exact hDec.symm
  refine ⟨?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and]
    have h1 : bits.toNat &&& (1 : UInt32).toNat = bits.toNat % 2 :=
      Nat.and_two_pow_sub_one_eq_mod bits.toNat 1
    rw [h1, hOdd]; rfl
  · apply UInt64.toNat_inj.mp
    rw [UInt32.toNat_toUInt64, UInt32.toNat_shiftRight, hPay]
    have hMod : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [hMod, Nat.shiftRight_eq_div_pow]
    have hLt : bits.toNat / 2 < UInt64.size := by
      have := bits.toNat_lt
      unfold UInt32.size UInt64.size at *
      omega
    simp [Nat.mod_eq_of_lt hLt]

/-! ## Scratch-local helpers for call-site rewrites (`More.setExtra`, `Walk.trans_same`) -/

theorem More.setExtra {z : Shape} {s t : Locals} {idx : Nat} {v : Value}
    (h : More z s t) (hGe : z.own ≤ idx) (hLt : idx < z.own + z.extra) :
    ∃ t', t.set? idx v = some t' ∧ t'.get idx = some v ∧
      (∀ j, j ≠ idx → t'.get j = t.get j) ∧ More z s t' := by
  obtain ⟨ps, ls, vs⟩ := s
  obtain ⟨ps', ls', vs'⟩ := t
  obtain ⟨p, ⟨extra, hLen, hLoc⟩, hOwn, hVals⟩ := h
  dsimp only at p hLoc hOwn hVals
  subst ps' ls' vs'
  have hNotParam : ¬ idx < ps.length := by omega
  have hInLocal : idx < ps.length + (ls.length + extra.length) := by omega
  have hInLocalSub : idx - ps.length < (ls ++ extra).length := by
    rw [List.length_append]; omega
  have hSetEq :
      (Locals.mk ps (ls ++ extra) vs).set? idx v =
        some (Locals.mk ps ((ls ++ extra).set (idx - ps.length) v) vs) := by
    simp [Locals.set?, hNotParam, hInLocal]
  refine ⟨⟨ps, (ls ++ extra).set (idx - ps.length) v, vs⟩, hSetEq, ?_, ?_, ?_⟩
  · simp [Locals.get, hNotParam, hInLocal, List.getElem?_set_self hInLocalSub]
  · intro j hj
    simp only [Locals.get]
    by_cases hJ : j < ps.length
    · simp [hJ]
    · simp only [hJ, ↓reduceIte, List.length_set, List.length_append]
      by_cases hJL : j < ps.length + (ls.length + extra.length)
      · have hNe : idx - ps.length ≠ j - ps.length := by omega
        simp [hJL, List.getElem?_set_ne hNe]
      · simp [hJL]
  · have hSetApp : (ls ++ extra).set (idx - ps.length) v =
        ls ++ extra.set (idx - ps.length - ls.length) v := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        by_cases hk : k < ls.length
        · have hNe : idx - ps.length ≠ k := by omega
          simp [List.getElem_append_left hk, hNe]
        · have hGeL : ls.length ≤ k := Nat.le_of_not_lt hk
          rw [List.getElem_set, List.getElem_append_right hGeL, List.getElem_append_right hGeL,
            List.getElem_set]
          by_cases hEq : idx - ps.length = k
          · simp [hEq]
          · have hNe2 : idx - ps.length - ls.length ≠ k - ls.length := by omega
            simp [hEq, hNe2]
    refine ⟨rfl, ⟨extra.set (idx - ps.length - ls.length) v, by simp [hLen], hSetApp⟩, hOwn, rfl⟩

private theorem Walk.trans_aux {n : Module} {P Q : StructuredWasmState Unit → Prop}
    {a b c : StructuredWasmState Unit}
    (w1 : Walk n P Q a b) (hb : P b) (w2 : Walk n P P b c) :
    Walk n P Q a c := by
  induction w1 with
  | one step => exact .after step hb w2
  | before step mid _ ih => exact .before step mid (ih hb w2)
  | after step mid _ ih => exact .after step mid (ih hb w2)

/-- Compose two `Walk`s with identical intermediate predicate `P`. -/
theorem Walk.trans_same {n : Module} {P : StructuredWasmState Unit → Prop}
    {a b c : StructuredWasmState Unit}
    (w1 : Walk n P P a b) (hb : P b) (w2 : Walk n P P b c) :
    Walk n P P a c :=
  Walk.trans_aux w1 hb w2

end FirTalos.Linking
