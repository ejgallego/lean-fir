import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentRuntime
import Fir.Wasm.Emit.ResidentFloat
import FirTalos.ResidentUnbox

set_option autoImplicit false

/-!
# The emitted scalar projection helpers match the memory model

FIR emits resident scalar-projection helpers in two places:
1. `Fir.Wasm.Emit.ResidentRuntime.scalarProjectionFunction width byteOffset kind`
   covering all 6 valid `scalarProjStep` kinds (`.uint8`, `.uint16`, `.uint32`,
   `.uint64`, `.float32`, `.float`) — plus `.usize` (emitted with `.i32Load .usize`,
   though `ConcreteRuntime.scalarProjStep` rejects `.usize` with `.unsupportedScalarKind .usize`).
2. `Fir.Wasm.Emit.ResidentFloat.scalarProjectionFunction width byteOffset`
   covering `.scalarProj width byteOffset .float`.

All proofs depend ONLY on `ResidentMemoryRel s st.mem` (NO `hdr.ExactWords` assumption!).

### Exact memory footprint (for `LinkerMemoryView`)
Every scalar projection reads ONLY:
- the 32-byte constructor header `[a.value, a.value + 32)`, and
- the `bytes`-wide packed scalar field
  `[a.value + 32 + 4 * width + byteOffset, a.value + 32 + 4 * width + byteOffset + bytes)`
  (where `bytes = 1` for `.uint8`, `2` for `.uint16`, `4` for `.uint32`/`.float32`/`.usize`,
  and `8` for `.uint64`/`.float`).
Memory is NEVER modified (`final = st`).

### W7 emitter gap flagged for `.usizeProj`
`RuntimeOp.usizeProj index` (`ConcreteRuntime.usizeProjFn` / `readUSizeSlot`) currently
has **NO resident emitter anywhere in `Fir/Wasm/Emit/`**:
- `ResidentRuntime.readProjectionName?` only internalizes `.objectProj` and `.scalarProj`.
- `ResidentUSize` only internalizes external `USize.*` declarations (not `.runtime (.usizeProj index)`).
- `ResidentLinker.Step` has no `usizeProj` step.
We still provide `sharesHeap_readUSizeSlot` below so `LinkerMemoryView` already has its
exact memory footprint (`[a.value, a.value + 32)` + `[a.value + 32 + 4 * slot, a.value + 36 + 4 * slot)`)
ready as soon as W7 adds the `.usizeProj` resident helper.
-/

namespace FirTalos.ResidentScalarProj

open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.ResidentArrayReads FirTalos.ResidentUnbox
open Fir.Wasm.Emit

variable {host : Type} {module : Wasm.Module} {env : Wasm.HostEnv host}
  {Q : Wasm.Assertion host} {st : Wasm.Store host} {locals : Wasm.Locals}
  {rest : Wasm.Program} {vs : List Wasm.Value}

/-! ## 1. 16-bit Bridge, Bounds Helpers, and Constructor Header Extraction -/

private theorem readByte_inBounds {m : LinearMemory} {addr : Nat} {b : UInt8}
    (h : m.readByte addr = .ok b) : addr < m.size := by
  unfold LinearMemory.readByte at h
  cases hGet : m[addr]? with
  | none => simp [hGet] at h
  | some v => exact (Array.getElem?_eq_some_iff.mp hGet).1

private theorem readUInt16_inBounds {m : LinearMemory} {addr : Nat} {v : UInt16}
    (h : m.readUInt16 addr = .ok v) : addr + 1 < m.size := by
  unfold LinearMemory.readUInt16 at h
  cases h0 : m.readByte addr with
  | error e => simp [h0, Bind.bind, Except.bind] at h
  | ok b0 =>
      simp only [h0, Bind.bind, Except.bind] at h
      cases h1 : m.readByte (addr + 1) with
      | error e => simp [h1] at h
      | ok b1 => exact readByte_inBounds h1

private theorem readUInt32_inBounds {m : LinearMemory} {addr : Nat} {v : UInt32}
    (h : m.readUInt32 addr = .ok v) : addr + 3 < m.size := by
  unfold LinearMemory.readUInt32 at h
  cases h0 : m.readByte addr with
  | error e => simp [h0, Bind.bind, Except.bind] at h
  | ok b0 =>
      simp only [h0, Bind.bind, Except.bind] at h
      cases h1 : m.readByte (addr + 1) with
      | error e => simp [h1] at h
      | ok b1 =>
          simp only [h1] at h
          cases h2 : m.readByte (addr + 2) with
          | error e => simp [h2] at h
          | ok b2 =>
              simp only [h2] at h
              cases h3 : m.readByte (addr + 3) with
              | error e => simp [h3] at h
              | ok b3 => exact readByte_inBounds h3

private theorem readUInt64_inBounds {m : LinearMemory} {addr : Nat} {v : UInt64}
    (h : m.readUInt64 addr = .ok v) : addr + 7 < m.size := by
  unfold LinearMemory.readUInt64 at h
  cases hLo : m.readUInt32 addr with
  | error e => simp [hLo, Bind.bind, Except.bind] at h
  | ok lo =>
      simp only [hLo, Bind.bind, Except.bind] at h
      cases hHi : m.readUInt32 (addr + 4) with
      | error e => simp [hHi] at h
      | ok hi =>
          have h := readUInt32_inBounds hHi
          omega

theorem readUInt16_eq_read16
    {heap : MemoryState} {memory : Wasm.Mem}
    (related : ResidentMemoryRel heap memory)
    {address : Nat} (inBounds : address + 1 < heap.memory.size) :
    ∃ v : UInt16,
      heap.memory.readUInt16 address = .ok v ∧
      memory.read16 (UInt32.ofNat address) = UInt32.ofNat v.toNat := by
  have h0 : address < heap.memory.size := by omega
  have h1 : address + 1 < heap.memory.size := inBounds
  have hAddr : (UInt32.ofNat address).toNat = address :=
    UInt32.toNat_ofNat_of_lt' (related.address_lt_uint32 (bytes := 1) inBounds)
  unfold LinearMemory.readUInt16
  rw [related.readByte_eq h0, related.readByte_eq h1]
  simp only [bind, Except.bind, pure, Except.pure]
  refine ⟨(memory.bytes address).toUInt16 + (memory.bytes (address + 1)).toUInt16 * 256, rfl, ?_⟩
  simp only [Wasm.Mem.read16, hAddr]
  have hMod : ((memory.bytes address).toUInt16 + (memory.bytes (address + 1)).toUInt16 * 256).toNat =
      (memory.bytes address).toNat + (memory.bytes (address + 1)).toNat * 256 := by
    have hb0 := (memory.bytes address).toNat_lt
    have hb1 := (memory.bytes (address + 1)).toNat_lt
    simp [UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16]
    omega
  rw [hMod]
  have hEq : UInt32.ofNat ((memory.bytes address).toNat + (memory.bytes (address + 1)).toNat * 256) =
      (memory.bytes address).toUInt32 + (memory.bytes (address + 1)).toUInt32 * 256 := by
    apply UInt32.toNat_inj.mp
    have hb0 := (memory.bytes address).toNat_lt
    have hb1 := (memory.bytes (address + 1)).toNat_lt
    simp [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32]
  rw [hEq]
  generalize memory.bytes address = b0
  generalize memory.bytes (address + 1) = b1
  apply UInt32.toNat_inj.mp
  have hb0 := b0.toNat_lt
  have hb1 := b1.toNat_lt
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_add, UInt32.toNat_mul,
    UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
  simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (256 : UInt32).toNat = 256 from rfl,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : b1.toNat * 2 ^ 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat * 256 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b0.toNat + b1.toNat * 256 < 2 ^ 32)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 8
  · have h256 : 256 = 2 ^ i * (2 * 2 ^ (8 - i - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; show 2 ^ 8 = 2 ^ _; congr 1; omega
    have hRhs : Nat.testBit (b1.toNat * 2 ^ 8) i = false := by
      have hMul : b1.toNat * 2 ^ 8 = 2 ^ i * (2 * (b1.toNat * 2 ^ (8 - i - 1))) := by
        calc b1.toNat * 2 ^ 8 = b1.toNat * (2 ^ i * (2 * 2 ^ (8 - i - 1))) := by
              simpa using congrArg (b1.toNat * ·) h256
          _ = 2 ^ i * (2 * (b1.toNat * 2 ^ (8 - i - 1))) := by ring
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hMul,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      simp
    have hLhs : Nat.testBit (b0.toNat + b1.toNat * 256) i = Nat.testBit b0.toNat i := by
      have hDiv : (b0.toNat + b1.toNat * 256) / 2 ^ i =
          b0.toNat / 2 ^ i + 2 * (b1.toNat * 2 ^ (8 - i - 1)) := by
        have hMul : b1.toNat * 256 = (2 * (b1.toNat * 2 ^ (8 - i - 1))) * 2 ^ i := by
          calc b1.toNat * 256 = b1.toNat * (2 ^ i * (2 * 2 ^ (8 - i - 1))) :=
                congrArg (b1.toNat * ·) h256
            _ = (2 * (b1.toNat * 2 ^ (8 - i - 1))) * 2 ^ i := by ring
        rw [hMul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hDiv]
      simp
    rw [hLhs, hRhs, Bool.or_false]
  · have hPow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hB0 : Nat.testBit b0.toNat i = false := Nat.testBit_lt_two_pow (by omega)
    have hSplit : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDiv : (b0.toNat + b1.toNat * 256) / 2 ^ i = (b1.toNat * 2 ^ 8) / 2 ^ i := by
      rw [hSplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h1 : (b0.toNat + b1.toNat * 256) / 2 ^ 8 = b1.toNat := by omega
      have h2 : (b1.toNat * 2 ^ 8) / 2 ^ 8 = b1.toNat := by omega
      rw [h1, h2]
    rw [hB0, Bool.false_or, Nat.testBit, Nat.testBit,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hDiv]

/-- Common facts extracted from any successful `readConstructorHeader`. -/
structure CtorHeaderFacts (s : MemoryState) (a : Word32) (hdr : Header) : Prop where
  isHeap : a.classify = .heap
  nonzero : a.value ≠ 0
  aligned : a.value % 8 = 0
  readHdr : s.readLiveHeader a = .ok hdr
  live : hdr.live = true
  isCtor : hdr.kind = .constructor
  hdrBound : a.value + headerBytes ≤ s.memory.size

private theorem ctorHeaderFacts_of_readConstructorHeader
    {s : MemoryState} {a : Word32} {hdr : Header}
    (read : readConstructorHeader s a = .ok hdr) :
    CtorHeaderFacts s a hdr := by
  unfold readConstructorHeader at read
  by_cases hCls : a.classify = .heap
  · simp only [hCls, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at read
    cases hLive : s.readLiveHeader a with
    | error e => simp [hLive, liftMemory] at read
    | ok h =>
        simp only [hLive, liftMemory] at read
        cases hCtor : (h.kind == .constructor) with
        | false => simp [hCtor] at read
        | true =>
            simp only [hCtor, ↓reduceIte, Except.ok.injEq] at read
            subst read
            have hKind : h.kind = .constructor := by
              cases hk : h.kind <;> first | rfl | (rw [hk] at hCtor; exact absurd hCtor (by decide))
            obtain ⟨_, _, hIsLive, hMin, _, hInside⟩ :=
              MemoryState.PrefixExtension.readLiveHeader_facts s a h hLive
            have hShape : a.value ≠ 0 ∧ a.value % 8 = 0 := by
              unfold Word32.classify at hCls
              split at hCls
              · cases hCls
              · split at hCls
                · cases hCls
                · split at hCls
                  · exact ⟨by assumption, by assumption⟩
                  · cases hCls
            exact ⟨hCls, hShape.1, hShape.2, hLive, hIsLive, hKind,
              by unfold headerBytes at *; omega⟩
  · simp [hCls, Bind.bind, Except.bind] at read

private theorem u32_and_7_eq_zero {a : Word32} (hMod : a.value % 8 = 0) :
    UInt32.ofNat a.value &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)]
  exact (Nat.and_two_pow_sub_one_eq_mod a.value 3).trans hMod

private theorem scalarFieldAddress_eq {a : Word32} {hdr : Header}
    {width byteOffset bytes addr : Nat}
    (h : scalarFieldAddress a hdr width byteOffset bytes = .ok addr) :
    width = hdr.aux1.toNat + hdr.aux2.toNat ∧
    byteOffset + bytes ≤ hdr.aux3.toNat ∧
    addr = a.value + headerBytes + objectSlotBytes * width + byteOffset := by
  unfold scalarFieldAddress at h
  by_cases hW : width = hdr.aux1.toNat + hdr.aux2.toNat
  · simp only [hW, ↓reduceIte, Bind.bind, Except.bind] at h
    by_cases hB : byteOffset + bytes ≤ hdr.aux3.toNat
    · simp only [hB, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨hW, hB, by simpa [objectSlotBytes, target, hW] using h.symm⟩
    · simp [hB] at h
  · simp [hW, Bind.bind, Except.bind] at h

private theorem wp_headerWord_sp {a val : UInt32} {x i : Nat}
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

/-! ## 2. `ResidentRuntime.scalarProjectionFunction` Adaptation & Execution -/

section RuntimeScalarProj

open private offset equalsConst loadFlags requireFlag liveConstructorProjectionBody
  projectionHeapBody checkedProjectionOffset scalarProjectionFunction scalarProjectionSuffix?
  from Fir.Wasm.Emit.ResidentRuntime

/-- Exact Wasm program emitted by `ResidentRuntime.projectionHeapBody load ++ [.localGet 1, .ret]`. -/
def runtimeProjProgram (load : Wasm.Program) : Wasm.Program :=
  [.localGet 0, .const 0, .eq,
    .iff 0 0 [.unreachable]
      [.localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
        .const 0, .eq,
        .iff 0 0
          [.localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and,
            .const liveFlag, .eq,
            .iff 0 0
              [.localGet 0, .load32 (UInt32.ofNat (4 * 0)),
                .const ObjectKind.constructor.code, .eq,
                .iff 0 0 (load ++ [.localSet 1]) [.unreachable]]
              [.unreachable]]
          [.unreachable]],
    .localGet 1, .ret]

/-- Physical Wasm load sequence emitted by `ResidentRuntime.scalarProjectionFunction`. -/
def scalarLoadProgram (fieldOffset : UInt32) : AbiKind → Wasm.Program
  | .uint8 => [.localGet 0, .load8U fieldOffset]
  | .uint16 => [.localGet 0, .load16U fieldOffset]
  | .uint32 => [.localGet 0, .load32 fieldOffset]
  | .uint64 => [.localGet 0, .load64 fieldOffset]
  | .usize => [.localGet 0, .load32 fieldOffset]
  | .float32 => [.localGet 0, .load32 fieldOffset, .f32ReinterpretI32]
  | .float => [.localGet 0, .load64 fieldOffset, .f64ReinterpretI64]
  | _ => [.localGet 0]

set_option maxRecDepth 4000 in
theorem runtimeScalarProj_adapted
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function}
    {width byteOffset : Nat} {kind : AbiKind}
    (emitted : scalarProjectionFunction width byteOffset kind = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    headerBytes + objectSlotBytes * width + byteOffset < UInt32.size ∧
    tf.body = runtimeProjProgram
        (scalarLoadProgram (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)) kind) ++
      FirTalos.functionTerminal sm f := by
  unfold scalarProjectionFunction at emitted
  cases hName : ResidentRuntime.readProjectionName? (.scalarProj width byteOffset kind) with
  | none => simp [hName] at emitted
  | some name =>
      simp only [hName] at emitted
      unfold checkedProjectionOffset at emitted
      by_cases hLt : headerBytes + objectSlotBytes * width + byteOffset < UInt32.size
      · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
        subst f
        refine ⟨hLt, ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_⟩
        have hObj : FirTalos.findFVar?
            ([(ResidentRuntime.objectParam, AbiKind.tobject), (ResidentRuntime.resultLocal, kind)])
            ResidentRuntime.objectParam = some 0 := by
          simp [FirTalos.findFVar?, ResidentRuntime.objectParam]
        have hRes : FirTalos.findFVar?
            ([(ResidentRuntime.objectParam, AbiKind.tobject), (ResidentRuntime.resultLocal, kind)])
            ResidentRuntime.resultLocal = some 1 := by
          simp [FirTalos.findFVar?, ResidentRuntime.objectParam, ResidentRuntime.resultLocal]
        cases kind <;>
          simp [ResidentRuntime.readProjectionName?, scalarProjectionSuffix?] at hName
        all_goals
          simp [runtimeProjProgram, scalarLoadProgram, projectionHeapBody,
            liveConstructorProjectionBody, requireFlag, loadFlags, equalsConst, offset,
            FirTalos.instructions, FirTalos.instruction, hObj, hRes,
            Bind.bind, Except.bind, pure, Except.pure,
            headerKindOffset, headerFlagsOffset]
      · have hLt' : ¬ headerBytes + 4 * width + byteOffset < UInt32.size := by
          simpa [objectSlotBytes, target] using hLt
        simp [hLt'] at emitted

/-- Generic WP step through `runtimeProjProgram load` on any live constructor
header, handing off to the specific `load` instruction sequence. -/
private theorem wp_runtimeProjProgram
    {hdr : Header} {a : UInt32} {initLocal resVal : Wasm.Value} {load : Wasm.Program}
    (hw : LiveHeaderWords st.mem a hdr)
    (hNonzero : a ≠ 0)
    (hAligned : a &&& UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1) = 0)
    (hCtor : hdr.kind = .constructor)
    (loadStep : ∀ (R : Wasm.Assertion host) (rest' : Wasm.Program),
      Wasm.wp module rest' R st ⟨[.i32 a], [initLocal], [resVal]⟩ env →
      Wasm.wp module (load ++ rest') R st ⟨[.i32 a], [initLocal], []⟩ env)
    (done : Q (.Return st [resVal])) :
    Wasm.wp module (runtimeProjProgram load ++ rest) Q st ⟨[.i32 a], [initLocal], []⟩ env := by
  have hLoc0 (l : List Wasm.Value) :
      (⟨[.i32 a], [initLocal], l⟩ : Wasm.Locals).get 0 = some (.i32 a) := rfl
  simp only [runtimeProjProgram, List.cons_append, List.nil_append]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_eq_cons, hNonzero, ite_false]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide)]
  simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hAligned]
  simp only [Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  refine wp_headerWord_sp (locals := ⟨[.i32 a], [initLocal], []⟩) (vs := [])
    hw.bound (i := 1) (by omega) rfl rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
  rw [UInt32.and_comm, hw.liveFlag]
  simp only [Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  refine wp_headerWord_sp (locals := ⟨[.i32 a], [initLocal], []⟩) (vs := [])
    hw.bound (i := 0) (by omega) (by rw [hw.kind, hCtor]) rfl ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide)]
  refine loadStep _ _ ?_
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton, Nat.lt_irrefl,
    ite_false, Nat.sub_self, List.set_cons_zero, Wasm.wp_nil,
    Wasm.Locals.get, Wasm.wp_ret_cons]
  exact done

private theorem wp_runtimeProj_init
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx : Nat}
    {width byteOffset : Nat} {kind : AbiKind} {s : MemoryState} {a : Word32}
    {hdr : Header} {resVal : Wasm.Value} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset kind = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (ctorHdr : readConstructorHeader s a = .ok hdr)
    (loadStep : ∀ (R : Wasm.Assertion host) (rest' : Wasm.Program),
      headerBytes + objectSlotBytes * width + byteOffset < UInt32.size →
      Wasm.wp module rest' R st ⟨[.i32 (UInt32.ofNat a.value)], [Wasm.ValueType.zero (FirTalos.abiKind kind)], [resVal]⟩ env →
      Wasm.wp module
        (scalarLoadProgram (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)) kind ++ rest')
        R st ⟨[.i32 (UInt32.ofNat a.value)], [Wasm.ValueType.zero (FirTalos.abiKind kind)], []⟩ env) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = resVal :: tail) := by
  obtain ⟨hLt, hBody⟩ := runtimeScalarProj_adapted emitted adapted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hFShape : f.params = #[(ResidentRuntime.objectParam, .tobject)] ∧
      f.locals = #[(ResidentRuntime.resultLocal, kind)] ∧ f.results = #[kind] := by
    unfold scalarProjectionFunction at emitted
    cases hName : ResidentRuntime.readProjectionName? (.scalarProj width byteOffset kind) with
    | none => simp [hName] at emitted
    | some name =>
        simp only [hName] at emitted
        unfold checkedProjectionOffset at emitted
        simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at emitted
        subst f
        exact ⟨rfl, rfl, rfl⟩
  have params : tf.params.length = 1 := by rw [paramsEq, hFShape.1]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [Wasm.ValueType.zero (FirTalos.abiKind kind)] := by
    rw [localsEq, hFShape.2.1]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq, hFShape.2.2]; rfl
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append]
  have facts := ctorHeaderFacts_of_readConstructorHeader ctorHdr
  have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
  have hToNat : (UInt32.ofNat a.value).toNat = a.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
  have hNonzero : UInt32.ofNat a.value ≠ 0 := by
    intro hz; exact facts.nonzero (by rw [← hToNat, hz]; rfl)
  refine wp_runtimeProjProgram hw hNonzero (u32_and_7_eq_zero facts.aligned)
    facts.isCtor (fun R rest' next => loadStep R rest' hLt next) ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results]

/-! ## 3. All 6 Valid `scalarProjStep` Kinds via `ResidentRuntime.scalarProjectionFunction` -/

theorem scalarProj_uint8_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {v : UInt8} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .uint8 = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt8Field s a width byteOffset = .ok v) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 (UInt32.ofNat (Word32.ofUInt8 v).value) :: tail) := by
  unfold readScalarUInt8Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 1 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hRB : s.memory.readByte addr with
          | error e => simp [hRB] at read
          | ok bv =>
              rw [hRB] at read
              have hEqV : bv = v := Except.ok.inj read
              subst bv
              have hIn : addr < s.memory.size := readByte_inBounds hRB
              have hRead8 := memory.readByte_eq_read8 hIn
              rw [hRead8] at hRB
              have hValEq : st.mem.read8 (UInt32.ofNat addr) = v := Except.ok.inj hRB
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 1 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              have hU32Eq : v.toUInt32 = UInt32.ofNat (Word32.ofUInt8 v).value := by
                apply UInt32.toNat_inj.mp
                have hv := v.toNat_lt
                simp [Word32.ofUInt8, UInt8.toNat_toUInt32]
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load8U_cons, hBound, ite_false,
                hSum, hValEq, hU32Eq]
              exact next

theorem scalarProj_uint16_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {v : UInt16} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .uint16 = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt16Field s a width byteOffset = .ok v) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 (UInt32.ofNat (Word32.ofUInt16 v).value) :: tail) := by
  unfold readScalarUInt16Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 2 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt16 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = v := Except.ok.inj read
              subst v0
              have hIn : addr + 1 < s.memory.size := readUInt16_inBounds hR
              obtain ⟨v', hR16, hM16⟩ := readUInt16_eq_read16 memory hIn
              rw [hR16] at hR
              have hvEq : v' = v := Except.ok.inj hR
              subst v'
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 2 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load16U_cons, hBound, ite_false,
                hSum, hM16]
              exact next

theorem scalarProj_uint32_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {v : UInt32} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .uint32 = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt32Field s a width byteOffset = .ok v) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 (UInt32.ofNat (Word32.ofUInt32 v).value) :: tail) := by
  unfold readScalarUInt32Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 4 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt32 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = v := Except.ok.inj read
              subst v0
              have hIn : addr + 3 < s.memory.size := readUInt32_inBounds hR
              have hR32 := memory.readUInt32_eq_read32 hIn
              rw [hR32] at hR
              have hvEq : st.mem.read32 (UInt32.ofNat addr) = v := Except.ok.inj hR
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 4 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons, hBound, ite_false,
                hSum, hvEq]
              simpa [Word32.ofUInt32] using next

theorem scalarProj_uint64_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {v : UInt64} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .uint64 = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt64Field s a width byteOffset = .ok v) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i64 v :: tail) := by
  unfold readScalarUInt64Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 8 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt64 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = v := Except.ok.inj read
              subst v0
              have hIn : addr + 7 < s.memory.size := readUInt64_inBounds hR
              have hR64 := memory.readUInt64_eq_read64 hIn
              rw [hR64] at hR
              have hvEq : st.mem.read64 (UInt32.ofNat addr) = v := Except.ok.inj hR
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 8 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load64_cons, hBound, ite_false,
                hSum, hvEq]
              exact next

theorem scalarProj_float32_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {bits : UInt32} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .float32 = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt32Field s a width byteOffset = .ok bits) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .f32 bits :: tail) := by
  unfold readScalarUInt32Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 4 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt32 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = bits := Except.ok.inj read
              subst v0
              have hIn : addr + 3 < s.memory.size := readUInt32_inBounds hR
              have hR32 := memory.readUInt32_eq_read32 hIn
              rw [hR32] at hR
              have hvEq : st.mem.read32 (UInt32.ofNat addr) = bits := Except.ok.inj hR
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 4 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons, hBound, ite_false,
                hSum, hvEq, Wasm.wp_f32ReinterpretI32_cons]
              exact next

theorem scalarProj_float_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {bits : UInt64} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .float = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt64Field s a width byteOffset = .ok bits) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .f64 bits :: tail) := by
  unfold readScalarUInt64Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 8 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt64 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = bits := Except.ok.inj read
              subst v0
              have hIn : addr + 7 < s.memory.size := readUInt64_inBounds hR
              have hR64 := memory.readUInt64_eq_read64 hIn
              rw [hR64] at hR
              have hvEq : st.mem.read64 (UInt32.ofNat addr) = bits := Except.ok.inj hR
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 8 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load64_cons, hBound, ite_false,
                hSum, hvEq, Wasm.wp_f64ReinterpretI64_cons]
              exact next

/-- Unified `Wasm.run` / `TerminatesWith` theorem directly matching `scalarProjStep`
across ALL `AbiKind`s where `scalarProjStep` succeeds (`.uint8`, `.uint16`, `.uint32`,
`.uint64`, `.float32`, `.float`), using `ResidentMemoryRel` alone (NO `ExactWords`!). -/
theorem scalarProj_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {kind : AbiKind} {hostSt hostSt' : Wasm.Store Host} {bits : UInt32}
    {res : List Wasm.Value} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset kind = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel hostSt.host.runtime.heap st.mem)
    (step : scalarProjStep width byteOffset kind hostSt [.i32 bits] = .Return res hostSt') :
    Wasm.TerminatesWith env module idx st (.i32 bits :: tail)
      (fun final values => final = st ∧ values = res ++ tail) := by
  have hBitsEq : UInt32.ofNat (Word32.ofUInt32 bits).value = bits := by simp [Word32.ofUInt32]
  unfold scalarProjStep at step
  dsimp only at step
  cases kind with
  | uint8 =>
      cases hR : readScalarUInt8Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_uint8_runs emitted adapted notImport found memory hR
  | uint16 =>
      cases hR : readScalarUInt16Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_uint16_runs emitted adapted notImport found memory hR
  | uint32 =>
      cases hR : readScalarUInt32Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_uint32_runs emitted adapted notImport found memory hR
  | uint64 =>
      cases hR : readScalarUInt64Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_uint64_runs emitted adapted notImport found memory hR
  | float32 =>
      cases hR : readScalarUInt32Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_float32_runs emitted adapted notImport found memory hR
  | float =>
      cases hR : readScalarUInt64Field hostSt.host.runtime.heap (Word32.ofUInt32 bits) width byteOffset with
      | error e => simp [hR, clearFailure, trap] at step
      | ok v =>
          simp only [hR, clearFailure, Wasm.HostResult.Return.injEq] at step
          rw [← step.1, ← hBitsEq]
          exact scalarProj_float_runs emitted adapted notImport found memory hR
  | usize | object | tagged | tobject | erased | reuseToken =>
      simp [trap] at step

/-- The `.usize` arm of `ResidentRuntime.scalarProjectionFunction` reads the
4-byte word at `a + headerBytes + 4 * width + byteOffset` and leaves `st` unchanged.
(Note: `ConcreteRuntime.scalarProjStep` rejects `.usize` with `.unsupportedScalarKind`,
so this covers only the emitted helper itself.) -/
theorem scalarProj_usize_emitted_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {v : UInt32} {tail : List Wasm.Value}
    (emitted : scalarProjectionFunction width byteOffset .usize = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (read : readScalarUInt32Field s a width byteOffset = .ok v) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .i32 v :: tail) := by
  unfold readScalarUInt32Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 4 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt32 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = v := Except.ok.inj read
              subst v0
              have hIn : addr + 3 < s.memory.size := readUInt32_inBounds hR
              have hR32 := memory.readUInt32_eq_read32 hIn
              rw [hR32] at hR
              have hvEq : st.mem.read32 (UInt32.ofNat addr) = v := Except.ok.inj hR
              refine wp_runtimeProj_init emitted adapted notImport found memory hHdr ?_
              intro R rest' hLt next
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 4 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              simp only [scalarLoadProgram, List.cons_append, List.nil_append,
                Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
                ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons, hBound, ite_false,
                hSum, hvEq]
              exact next

end RuntimeScalarProj

/-! ## 4. `ResidentFloat.scalarProjectionFunction` (`.scalarProj width byteOffset .float`) -/

section FloatScalarProj

open private u32 objectParam equalsConst requireHeapAddress requireHeader
  from Fir.Wasm.Emit.ResidentFloat

def floatScalarProjProgram (fieldOffset : UInt32) : Wasm.Program := [
  .localGet 0, .const (UInt32.ofNat heapBase), .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .const (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .and,
    .const 0, .eq, .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 1)), .const liveFlag, .and, .const liveFlag, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load32 (UInt32.ofNat (4 * 0)), .const ObjectKind.constructor.code, .eq,
    .iff 0 0 [] [.unreachable],
  .localGet 0, .load64 fieldOffset, .f64ReinterpretI64, .ret]

set_option maxRecDepth 4000 in
theorem floatScalarProj_adapted
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function}
    {width byteOffset : Nat}
    (emitted : ResidentFloat.scalarProjectionFunction width byteOffset = .ok f)
    (adapted : FirTalos.function sm f = .ok tf) :
    headerBytes + objectSlotBytes * width + byteOffset < UInt32.size ∧
    tf.body = floatScalarProjProgram
        (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)) ++
      FirTalos.functionTerminal sm f := by
  unfold ResidentFloat.scalarProjectionFunction at emitted
  by_cases hLt : headerBytes + objectSlotBytes * width + byteOffset < UInt32.size
  · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at emitted
    subst f
    refine ⟨hLt, ResidentPrimitives.adaptedFunction_body_of_exact adapted ?_⟩
    have hObj : FirTalos.findFVar?
        ([(objectParam, AbiKind.tobject)]) objectParam = some 0 := by decide
    simp [floatScalarProjProgram, requireHeader, requireHeapAddress, equalsConst, u32,
      FirTalos.instructions, FirTalos.instruction, hObj,
      Bind.bind, Except.bind, pure, Except.pure,
      headerKindOffset, headerFlagsOffset]
  · have hLt' : ¬ headerBytes + 4 * width + byteOffset < UInt32.size := by
      simpa [objectSlotBytes, target] using hLt
    simp [hLt'] at emitted

/-- `ResidentFloat.scalarProjectionFunction width byteOffset` reads `[a, a + 32)` and
`[a + 32 + 4 * width + byteOffset, ... + 8)`, leaves `st` unchanged, and returns the
exact bit-identical `.f64 bits` lane matching `scalarProjStep width byteOffset .float`
(uses `ResidentMemoryRel` alone — no `ExactWords` assumption!). -/
theorem floatScalarProj_runs
    {sm : Fir.Wasm.Module} {f : Function} {tf : Wasm.Function} {idx width byteOffset : Nat}
    {s : MemoryState} {a : Word32} {bits : UInt64} {tail : List Wasm.Value}
    (emitted : ResidentFloat.scalarProjectionFunction width byteOffset = .ok f)
    (adapted : FirTalos.function sm f = .ok tf)
    (notImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? = some tf)
    (memory : ResidentMemoryRel s st.mem)
    (base : heapBase ≤ a.value)
    (read : readScalarUInt64Field s a width byteOffset = .ok bits) :
    Wasm.TerminatesWith env module idx st (.i32 (UInt32.ofNat a.value) :: tail)
      (fun final values => final = st ∧ values = .f64 bits :: tail) := by
  obtain ⟨hLt, hBody⟩ := floatScalarProj_adapted emitted adapted
  obtain ⟨paramsEq, localsEq, resultsEq⟩ := FirTalos.Correctness.function_preserves_signature adapted
  have hFShape : f.params = #[(objectParam, .tobject)] ∧ f.locals = #[] ∧
      f.results = #[.float] := by
    unfold ResidentFloat.scalarProjectionFunction at emitted
    simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at emitted
    subst f
    exact ⟨rfl, rfl, rfl⟩
  have params : tf.params.length = 1 := by rw [paramsEq, hFShape.1]; rfl
  have locals_ : tf.locals.map Wasm.ValueType.zero = [] := by rw [localsEq, hFShape.2.1]; rfl
  have results : tf.results.length = 1 := by rw [resultsEq, hFShape.2.2]; rfl
  unfold readScalarUInt64Field at read
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      simp only [hHdr, Bind.bind, Except.bind] at read
      cases hAddr : scalarFieldAddress a hdr width byteOffset 8 with
      | error e => simp [hAddr] at read
      | ok addr =>
          simp only [hAddr, liftMemory] at read
          obtain ⟨_, _, hAddrEq⟩ := scalarFieldAddress_eq hAddr
          cases hR : s.memory.readUInt64 addr with
          | error e => rw [hR] at read; cases read
          | ok v0 =>
              rw [hR] at read
              have hEqV : v0 = bits := Except.ok.inj read
              subst v0
              have hIn : addr + 7 < s.memory.size := readUInt64_inBounds hR
              have hR64 := memory.readUInt64_eq_read64 hIn
              rw [hR64] at hR
              have hvEq : st.mem.read64 (UInt32.ofNat addr) = bits := Except.ok.inj hR
              have facts := ctorHeaderFacts_of_readConstructorHeader hHdr
              have hw := liveHeaderWords_of_readLiveHeader memory facts.readHdr
              have hToNatA : (UInt32.ofNat a.value).toNat = a.value :=
                UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using a.isLt)
              have hToNatOff : (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat =
                  headerBytes + objectSlotBytes * width + byteOffset :=
                UInt32.toNat_ofNat_of_lt' hLt
              have hSum : UInt32.ofNat a.value + UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset) =
                  UInt32.ofNat addr := by
                rw [← UInt32.ofNat_add, hAddrEq]; congr 1; omega
              have hMemSz := memory.size_eq
              have hBound : ¬ ((UInt32.ofNat a.value).toNat +
                  (UInt32.ofNat (headerBytes + objectSlotBytes * width + byteOffset)).toNat + 8 >
                  st.mem.pages * 65536) := by
                rw [hToNatA, hToNatOff]; unfold wasmPageBytes at hMemSz; omega
              have hNotLt : ¬ UInt32.ofNat a.value < UInt32.ofNat heapBase := by
                rw [UInt32.lt_iff_toNat_lt, hToNatA, UInt32.toNat_ofNat_of_lt' (by decide)]
                exact Nat.not_lt.mpr base
              have hLoc0 (l : List Wasm.Value) :
                  (⟨[.i32 (UInt32.ofNat a.value)], [], l⟩ : Wasm.Locals).get 0 =
                    some (.i32 (UInt32.ofNat a.value)) := rfl
              apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
              rw [hBody]
              simp only [Wasm.Function.numParams, params, Wasm.Function.toLocals, locals_,
                List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
                List.nil_append, List.cons_append, floatScalarProjProgram]
              simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
                hNotLt, ite_false]
              refine wp_when (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) ?_
              simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_const_cons, Wasm.wp_and_cons]
              rw [UInt32.and_comm, u32_and_7_eq_zero facts.aligned]
              simp only [Wasm.wp_eq_cons, ite_true]
              refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) (by decide) ?_
              refine wp_headerWord_sp (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := [])
                hw.bound (i := 1) (by omega) rfl rfl ?_
              simp only [Wasm.wp_const_cons, Wasm.wp_and_cons]
              rw [UInt32.and_comm, hw.liveFlag]
              simp only [Wasm.wp_eq_cons, ite_true]
              refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) (by decide) ?_
              refine wp_headerWord_sp (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := [])
                hw.bound (i := 0) (by omega) (by rw [hw.kind, facts.isCtor]) rfl ?_
              simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true]
              refine wp_unless (locals := ⟨[.i32 (UInt32.ofNat a.value)], [], []⟩) (vs := []) (by decide) ?_
              simp only [Wasm.wp_localGet_cons, hLoc0, Wasm.wp_load64_cons, hBound, ite_false,
                hSum, hvEq, Wasm.wp_f64ReinterpretI64_cons, Wasm.wp_ret_cons,
                FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, params, results,
                List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
                List.nil_append, List.cons_append, true_and]

end FloatScalarProj

/-! ## 5. `SharesHeap` / `MemoryView` Footprint Lemmas for `scalarProj` & `usizeProj` -/

private theorem sharesHeap_readConstructorHeader
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {hdr : Header}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (read : readConstructorHeader s a = .ok hdr) :
    readConstructorHeader s' a = .ok hdr := by
  unfold readConstructorHeader at read ⊢
  by_cases hCls : a.classify = .heap
  · simp only [hCls, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at read ⊢
    cases hLive : s.readLiveHeader a with
    | error e => simp [hLive, liftMemory] at read
    | ok h =>
        rw [hLive] at read
        rw [shares.header insideHdr hLive]
        exact read
  · simp [hCls, Bind.bind, Except.bind] at read

private theorem sees_uint16 {P : Nat → Prop} {a : Nat} (inside : ∀ i, i < 2 → P (a + i)) :
    Sees P (·.readUInt16 a) := by
  intro m m' v shares read
  simp only [LinearMemory.readUInt16, bind, Except.bind] at read ⊢
  cases r0 : m.readByte a with
  | error e => simp [r0] at read
  | ok b0 =>
      rw [r0] at read
      have r0' : m'.readByte a = .ok b0 := sees_byte (inside 0 (by omega)) shares r0
      rw [r0']
      simp only at read ⊢
      cases r1 : m.readByte (a + 1) with
      | error e => simp [r1] at read
      | ok b1 =>
          rw [r1] at read
          have r1' : m'.readByte (a + 1) = .ok b1 := sees_byte (inside 1 (by omega)) shares r1
          rw [r1']
          exact read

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

theorem sharesHeap_readScalarUInt8Field
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {width byteOffset : Nat} {v : UInt8}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (insideField : P (a.value + headerBytes + objectSlotBytes * width + byteOffset))
    (read : readScalarUInt8Field s a width byteOffset = .ok v) :
    readScalarUInt8Field s' a width byteOffset = .ok v := by
  unfold readScalarUInt8Field at read ⊢
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      rw [hHdr] at read
      rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
      simp only [Bind.bind, Except.bind] at read ⊢
      cases hAddr : scalarFieldAddress a hdr width byteOffset 1 with
      | error e => simp [hAddr] at read
      | ok addr =>
          rw [hAddr] at read
          obtain ⟨_, _, hEq⟩ := scalarFieldAddress_eq hAddr
          simp only [liftMemory] at read ⊢
          subst hEq
          cases hR : s.memory.readByte (a.value + headerBytes + objectSlotBytes * width + byteOffset) with
          | error e => rw [hR] at read; cases read
          | ok b =>
              rw [hR] at read
              have hR' : s'.memory.readByte (a.value + headerBytes + objectSlotBytes * width + byteOffset) = .ok b :=
                sees_byte insideField shares.bytes hR
              rw [hR']
              exact read

theorem sharesHeap_readScalarUInt16Field
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {width byteOffset : Nat} {v : UInt16}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (insideField : ∀ i, i < 2 → P (a.value + headerBytes + objectSlotBytes * width + byteOffset + i))
    (read : readScalarUInt16Field s a width byteOffset = .ok v) :
    readScalarUInt16Field s' a width byteOffset = .ok v := by
  unfold readScalarUInt16Field at read ⊢
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      rw [hHdr] at read
      rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
      simp only [Bind.bind, Except.bind] at read ⊢
      cases hAddr : scalarFieldAddress a hdr width byteOffset 2 with
      | error e => simp [hAddr] at read
      | ok addr =>
          rw [hAddr] at read
          obtain ⟨_, _, hEq⟩ := scalarFieldAddress_eq hAddr
          simp only [liftMemory] at read ⊢
          subst hEq
          cases hR : s.memory.readUInt16 (a.value + headerBytes + objectSlotBytes * width + byteOffset) with
          | error e => rw [hR] at read; cases read
          | ok u =>
              rw [hR] at read
              have hR' : s'.memory.readUInt16 (a.value + headerBytes + objectSlotBytes * width + byteOffset) = .ok u :=
                sees_uint16 insideField shares.bytes hR
              rw [hR']
              exact read

theorem sharesHeap_readScalarUInt32Field
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {width byteOffset : Nat} {v : UInt32}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (insideField : ∀ i, i < 4 → P (a.value + headerBytes + objectSlotBytes * width + byteOffset + i))
    (read : readScalarUInt32Field s a width byteOffset = .ok v) :
    readScalarUInt32Field s' a width byteOffset = .ok v := by
  unfold readScalarUInt32Field at read ⊢
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      rw [hHdr] at read
      rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
      simp only [Bind.bind, Except.bind] at read ⊢
      cases hAddr : scalarFieldAddress a hdr width byteOffset 4 with
      | error e => simp [hAddr] at read
      | ok addr =>
          rw [hAddr] at read
          obtain ⟨_, _, hEq⟩ := scalarFieldAddress_eq hAddr
          simp only [liftMemory] at read ⊢
          subst hEq
          cases hR : s.memory.readUInt32 (a.value + headerBytes + objectSlotBytes * width + byteOffset) with
          | error e => rw [hR] at read; cases read
          | ok u =>
              rw [hR] at read
              have hR' : s'.memory.readUInt32 (a.value + headerBytes + objectSlotBytes * width + byteOffset) = .ok u :=
                sees_word insideField shares.bytes hR
              rw [hR']
              exact read

theorem sharesHeap_readScalarUInt64Field
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {width byteOffset : Nat} {v : UInt64}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (insideField : ∀ i, i < 8 → P (a.value + headerBytes + objectSlotBytes * width + byteOffset + i))
    (read : readScalarUInt64Field s a width byteOffset = .ok v) :
    readScalarUInt64Field s' a width byteOffset = .ok v := by
  unfold readScalarUInt64Field at read ⊢
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      rw [hHdr] at read
      rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
      simp only [Bind.bind, Except.bind] at read ⊢
      cases hAddr : scalarFieldAddress a hdr width byteOffset 8 with
      | error e => simp [hAddr] at read
      | ok addr =>
          rw [hAddr] at read
          obtain ⟨_, _, hEq⟩ := scalarFieldAddress_eq hAddr
          simp only [liftMemory] at read ⊢
          subst hEq
          cases hR : s.memory.readUInt64 (a.value + headerBytes + objectSlotBytes * width + byteOffset) with
          | error e => rw [hR] at read; cases read
          | ok u =>
              rw [hR] at read
              have hR' : s'.memory.readUInt64 (a.value + headerBytes + objectSlotBytes * width + byteOffset) = .ok u :=
                sees_uint64 insideField shares.bytes hR
              rw [hR']
              exact read

/-- Memory footprint lemma for `readUSizeSlot` (for `LinkerMemoryView` readiness
once W7 adds a resident emitter for `RuntimeOp.usizeProj`). -/
theorem sharesHeap_readUSizeSlot
    {P : Nat → Prop} {s s' : MemoryState} {a : Word32} {slot : Nat} {v : UInt32}
    (shares : SharesHeap P s s')
    (insideHdr : ∀ i, i < headerBytes → P (a.value + i))
    (insideSlot : ∀ i, i < 4 → P (a.value + headerBytes + objectSlotBytes * slot + i))
    (read : readUSizeSlot s a slot = .ok v) :
    readUSizeSlot s' a slot = .ok v := by
  unfold readUSizeSlot at read ⊢
  cases hHdr : readConstructorHeader s a with
  | error e => simp [hHdr, Bind.bind, Except.bind] at read
  | ok hdr =>
      rw [hHdr] at read
      rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
      simp only [Bind.bind, Except.bind] at read ⊢
      by_cases hBounds : (hdr.aux1.toNat ≤ slot && slot < hdr.aux1.toNat + hdr.aux2.toNat) = true
      · simp only [hBounds, ↓reduceIte] at read ⊢
        unfold readUSizeField at read ⊢
        rw [hHdr] at read
        rw [sharesHeap_readConstructorHeader shares insideHdr hHdr]
        simp only [Bind.bind, Except.bind] at read ⊢
        by_cases hSub : slot - hdr.aux1.toNat < hdr.aux2.toNat
        · simp only [hSub, ↓reduceIte, liftMemory] at read ⊢
          have hSlotEq : hdr.aux1.toNat + (slot - hdr.aux1.toNat) = slot := by
            have hLe := (Bool.and_eq_true_iff.mp hBounds).1
            have : hdr.aux1.toNat ≤ slot := decide_eq_true_eq.mp hLe
            omega
          rw [hSlotEq] at read ⊢
          have hSlotBytes : target.semanticSlotBytes = objectSlotBytes := rfl
          rw [hSlotBytes] at read ⊢
          cases hR : s.memory.readUInt32 (a.value + headerBytes + objectSlotBytes * slot) with
          | error e => rw [hR] at read; cases read
          | ok u =>
              rw [hR] at read
              have hR' : s'.memory.readUInt32 (a.value + headerBytes + objectSlotBytes * slot) = .ok u :=
                sees_word insideSlot shares.bytes hR
              rw [hR']
              exact read
        · simp [hSub] at read
      · simp [hBounds] at read

end FirTalos.ResidentScalarProj
