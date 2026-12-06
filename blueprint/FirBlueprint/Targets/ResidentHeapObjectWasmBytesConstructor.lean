import FirTalos.ConcreteResidentScalarBox
import Fir.Wasm.Emit.ResidentConstructor

/-! The installed single-object constructor helper, including its exact memory image. -/

namespace FirBlueprint.Targets.ResidentHeapObjectWasmBytes

open Fir.Wasm.Concrete
open FirTalos.Concrete
open FirTalos.Correctness
open Lean.Compiler

private abbrev u32 := UInt32.ofNat

/-- The decoder can attach a type index and a terminal marker to the allocator.
The allocator body proof applies directly to the decoded module, including its
memory-growth limits and the store it actually updates. -/
theorem terminatesWith_decodedAllocator
    {host : Type} {source : Fir.Wasm.Module} {module : Wasm.Module}
    {env : Wasm.HostEnv host} {store : Wasm.Store host}
    {before after : MemoryState} {address : Word32}
    {idx frontier bytes : Nat} {typeIdx : Option Nat} {suffix : Wasm.Program}
    (noImport : module.imports[idx]? = none)
    (found : module.funcs[idx - module.imports.length]? =
      some { ResidentAllocator.allocateTargetFunction source frontier suffix with typeIdx })
    (memory32 : module.memIs64 = false)
    (valid : before.FrontierInvariant) (related : ResidentAllocatorRel before store frontier)
    (aligned : bytes % target.heapAlignment = 0)
    (allocated : before.allocate bytes = .ok (after, address))
    (strictEnd : after.heapCursor < wordModulus)
    (cap : (after.heapCursor - 1) / wasmPageBytes + 1 ≤ store.memoryCap module 0) :
    ∃ finalStore, ResidentAllocatorRel after finalStore frontier ∧
      Wasm.TerminatesWith env module idx store [.i32 (u32 bytes)]
        (fun final values => final = finalStore ∧ values = [.i32 (u32 address.value)]) := by
  obtain ⟨final, related', run⟩ :=
    ResidentAllocator.wp_allocateProgram_of_allocate (sourceModule := source) (env := env)
      memory32 valid related aligned allocated strictEnd cap
  refine ⟨final, related', terminatesWith_of_wp_body_at noImport found ?_⟩
  apply Wasm.wp.conseq _ (FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
    (by intros; simp) run : Wasm.wp module
      (ResidentAllocator.allocateProgram source frontier ++ suffix) _ _ _ _)
  rintro completion rfl
  exact ⟨rfl, rfl⟩

/-- Sequential constant stores used by the production constructor header. -/
private def headerProgram (offset : Nat) : List UInt32 → Wasm.Program
  | [] => []
  | value :: words =>
    [.localGet 1, .const value, .store32 (u32 offset)] ++ headerProgram (offset + 4) words

def singleObjectHeader (info : LCNF.CtorInfo) : List UInt32 :=
  [ObjectKind.constructor.code, liveFlag, 1, u32 (constructorAllocationBytes info),
    u32 info.cidx, u32 info.size, u32 info.usize, u32 info.ssize]

def singleObjectConstructorBody (info : LCNF.CtorInfo) (allocator : Nat) : Wasm.Program :=
  [.const (u32 (constructorAllocationBytes info)), .call allocator, .localSet 1,
    .localGet 1, .const 0, .store32 36] ++
    headerProgram 0 (singleObjectHeader info) ++
    [.localGet 1, .localGet 0, .store32 32, .localGet 1, .extendUI32, .wrapI64, .ret]

/-- Links the production generator and physical adapter to the installed body.
The function slot includes the decoder's metadata and terminal suffix. -/
structure ConstructorAllocationInstallation
    (source : Fir.Wasm.Module) (module : Wasm.Module) (info : LCNF.CtorInfo) where
  ordinal : Nat
  symbolic : Fir.Wasm.Function
  idx : Nat
  allocator : Nat
  typeIdx : Option Nat
  suffix : Wasm.Program
  singleObject : info.size = 1 ∧ info.usize = 0 ∧ info.ssize = 0
  generated : Fir.Wasm.Emit.ResidentConstructor.constructorFunction ordinal
    (.allocCtor info #[.tobject] .tobject) = .ok symbolic
  adapted : FirTalos.instructions source symbolic [] symbolic.body =
    .ok (singleObjectConstructorBody info allocator)
  noImport : module.imports[idx]? = none
  found : module.funcs[idx - module.imports.length]? = some {
    params := [.i32], results := [.i32], locals := [.i32], typeIdx
    body := singleObjectConstructorBody info allocator ++ suffix }

private theorem wp_headerProgram
    {host : Type} {m : Wasm.Module} {env : Wasm.HostEnv host}
    {Q : Wasm.Assertion host} {store : Wasm.Store host} {field address : UInt32}
    (offset : Nat) (words : List UInt32) (rest : Wasm.Program)
    (fits : offset + 4 * words.length < UInt32.size)
    (bound : address.toNat + offset + 4 * words.length ≤ store.mem.pages * wasmPageBytes)
    (next : Wasm.wp m rest Q
      (ResidentMemoryRel.writeUInt32sStore store (address + u32 offset) words)
      ⟨[.i32 field], [.i32 address], []⟩ env) :
    Wasm.wp m (headerProgram offset words ++ rest) Q store
      ⟨[.i32 field], [.i32 address], []⟩ env := by
  induction words generalizing offset store with
  | nil => exact next
  | cons value words ih =>
    simp only [headerProgram, List.cons_append, List.nil_append, List.length_cons] at *
    apply ResidentMemoryRel.wp_store32_const_of_inBounds
      (locals := ⟨[.i32 field], [.i32 address], []⟩)
    · rfl
    · rw [UInt32.toNat_ofNat_of_lt' (by omega)]
      omega
    · apply ih
      · omega
      · simpa only [ResidentMemoryRel.write32Store_pages] using
          (show address.toNat + (offset + 4) + 4 * words.length ≤
            store.mem.pages * wasmPageBytes by omega)
      · have step : address + u32 (offset + 4) = address + u32 offset + 4 := by
          simp only [u32, UInt32.ofNat_add, UInt32.add_assoc]
          rfl
        rw [step]
        exact next

/-- The one-object constructor's header, field, padding, and frame below the
new allocation. This exposes the reads needed by tag dispatch and projection. -/
structure SingleObjectImage (info : LCNF.CtorInfo) (field : UInt32)
    (address : Word32) (before after : MemoryState) : Prop where
  extent : address.value + 40 ≤ after.memory.size
  header : ∀ i word, (singleObjectHeader info)[i]? = some word →
    after.memory.readUInt32 (address.value + 4 * i) = .ok word
  fieldRead : after.memory.readUInt32 (address.value + 32) = .ok field
  padding : after.memory.readUInt32 (address.value + 36) = .ok 0
  frame : ∀ offset, offset + 4 ≤ address.value →
    after.memory.readUInt32 offset = before.memory.readUInt32 offset
  byteFrame : ∀ offset, offset < address.value →
    after.memory.readByte offset = before.memory.readByte offset

/-- Execute the installed constructor on an arbitrary related heap and host
environment. The raw allocation premise is the shared allocator's checked W6
operation. The result writes exactly the live header and one padded object
slot, preserving the bytes below the fresh object. -/
theorem terminatesWith_allocCtor_singleObject
    {host : Type} {source : Fir.Wasm.Module} {module : Wasm.Module}
    {info : LCNF.CtorInfo} (installed : ConstructorAllocationInstallation source module info)
    {env : Wasm.HostEnv host} {store : Wasm.Store host} {frontier : Nat}
    {before raw : MemoryState} {address : Word32} (field : UInt32)
    (valid : before.FrontierInvariant)
    (related : ResidentAllocatorRel before store frontier)
    (allocated : before.allocate (constructorAllocationBytes info) = .ok (raw, address))
    {allocatorTypeIdx : Option Nat} {allocatorSuffix : Wasm.Program}
    (allocatorNoImport : module.imports[installed.allocator]? = none)
    (allocatorFound : module.funcs[installed.allocator - module.imports.length]? =
      some { ResidentAllocator.allocateTargetFunction source frontier allocatorSuffix with
        typeIdx := allocatorTypeIdx })
    (memory32 : module.memIs64 = false)
    (strictEnd : raw.heapCursor < wordModulus)
    (cap : (raw.heapCursor - 1) / wasmPageBytes + 1 ≤ store.memoryCap module 0) :
    ∃ after finalStore,
      ResidentAllocatorRel after finalStore frontier ∧
      after.heapCursor = before.heapCursor + constructorAllocationBytes info ∧
      after.FrontierInvariant ∧ before.PrefixExtension after ∧
      SingleObjectImage info field address raw after ∧
      Wasm.TerminatesWith env module installed.idx store [.i32 field]
        (fun final values => final = finalStore ∧ values = [.i32 (u32 address.value)]) := by
  obtain ⟨size, usize, ssize⟩ := installed.singleObject
  have bytes : constructorAllocationBytes info = 40 := by
    simp [constructorAllocationBytes, ConstructorLayout.ofInfo, size, usize, ssize,
      headerBytes, target, align8]
  obtain ⟨rawStore, rawRel, allocRun⟩ :=
    terminatesWith_decodedAllocator (env := env) allocatorNoImport allocatorFound memory32
      valid related (by rw [bytes]; decide) allocated strictEnd cap
  have align : align8 before.heapCursor = before.heapCursor :=
    align8_eq_of_mod_eq_zero _ valid.cursorAligned
  have extent := (MemoryState.allocate_spec before raw _ address allocated).endInBounds
  rw [bytes] at extent
  change address.value + 40 ≤ raw.memory.size at extent
  have base : heapBase ≤ address.value := by
    have post := MemoryState.allocate_spec before raw _ address allocated
    rw [post.addressValue, align]
    exact related.frontierBase
  let a := u32 address.value
  have aNat : a.toNat = address.value := UInt32.toNat_ofNat_of_lt' address.isLt
  have physBound : a.toNat + 40 ≤ rawStore.mem.pages * wasmPageBytes := by
    rw [aNat, ← rawRel.toResidentMemoryRel.size_eq]
    exact extent
  obtain ⟨padMem, padWrite, padPost⟩ := raw.memory.writeUInt32s_spec
    (address.value + 36) [0] (by simpa using extent)
  obtain ⟨finalMem, finalWrite, finalPost⟩ := padMem.writeUInt32s_spec
    address.value (singleObjectHeader info ++ [field]) (by
      rw [padPost.size]
      simp only [singleObjectHeader, List.length_cons, List.length_nil, List.length_append]
      omega)
  let padStore := ResidentMemoryRel.write32Store rawStore (a + 36) 0
  let headerStore := ResidentMemoryRel.writeUInt32sStore padStore a (singleObjectHeader info)
  let finalStore := ResidentMemoryRel.write32Store headerStore (a + 32) field
  have padRel : ResidentAllocatorRel { raw with memory := padMem } padStore frontier := by
    have rel := rawRel.writeUInt32s (values := [0]) (by omega) (by simpa using extent) padWrite
    simpa [padStore, a, UInt32.ofNat_add, ResidentMemoryRel.write32Store,
      ResidentMemoryRel.writeUInt32sMemory] using rel
  have finalRel : ResidentAllocatorRel { raw with memory := finalMem } finalStore frontier := by
    have rel := padRel.writeUInt32s base (by
      change address.value + 4 * (singleObjectHeader info ++ [field]).length ≤ padMem.size
      rw [padPost.size]
      simp only [singleObjectHeader, List.length_cons, List.length_nil, List.length_append]
      omega) finalWrite
    rw [← ResidentMemoryRel.writeUInt32sStore_eq] at rel
    have eq : ResidentMemoryRel.writeUInt32sStore padStore a
        (singleObjectHeader info ++ [field]) = finalStore := by
      simp only [singleObjectHeader, List.cons_append, List.nil_append,
        ResidentMemoryRel.writeUInt32sStore, finalStore, headerStore]
      rw [show a + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = a + 32 by
        simp only [UInt32.add_assoc]; rfl]
    rw [eq] at rel
    exact rel
  have rawPost := MemoryState.allocate_spec before raw _ address allocated
  have addr : address.value = before.heapCursor := rawPost.addressValue.trans align
  have cursor : raw.heapCursor = address.value + 40 := by
    rw [rawPost.cursor, rawPost.addressValue, bytes]
    rfl
  have finalSize := finalPost.size.trans padPost.size
  have finalValid : ({raw with memory := finalMem} : MemoryState).FrontierInvariant := by
    have rawValid := valid.allocate allocated
    refine ⟨rawValid.cursorAligned, ?_, ?_⟩
    · change raw.heapCursor ≤ finalMem.size
      rw [finalSize]
      exact rawValid.cursorInBounds
    · intro offset start bound
      change raw.heapCursor ≤ offset at start
      change offset < finalMem.size at bound
      change finalMem[offset]? = some 0
      have preserved := finalPost.byteFrame offset (Or.inr (by
        simp only [singleObjectHeader, List.length_cons, List.length_append, List.length_nil]
        omega))
      rw [padPost.byteFrame offset (Or.inr (by simp only [List.length_cons, List.length_nil]; omega))]
        at preserved
      have zero := rawValid.unusedZero offset start (finalSize ▸ bound)
      rw [LinearMemory.readByte, LinearMemory.readByte, zero] at preserved
      cases h : finalMem[offset]? <;> simp_all
  have extension : before.PrefixExtension {raw with memory := finalMem} := by
    have rawExtension := valid.allocate_prefixExtension allocated
    refine ⟨rawExtension.cursor, rawExtension.memorySize.trans finalSize.ge, ?_⟩
    intro offset owned
    change finalMem.readByte offset = before.memory.readByte offset
    have lower : offset < address.value := by omega
    rw [finalPost.byteFrame offset (Or.inl lower), padPost.byteFrame offset (Or.inl (by omega))]
    exact rawExtension.readByte offset owned
  refine ⟨{raw with memory := finalMem}, finalStore, finalRel, ?_, finalValid, extension, ?_, ?_⟩
  · have post := MemoryState.allocate_spec before raw _ address allocated
    change raw.heapCursor = _
    rw [post.cursor, align, bytes]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change address.value + 40 ≤ finalMem.size
      rw [finalPost.size, padPost.size]
      exact extent
    · intro i word hi
      apply finalPost.wordAt
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose).trans hi
    · exact finalPost.wordAt 8 field rfl
    · rw [finalPost.frame _ (by right; simp [singleObjectHeader])]
      simpa using padPost.wordAt 0 0 rfl
    · intro offset h
      rw [finalPost.frame _ (Or.inl h), padPost.frame _ (Or.inl (by omega))]
    · intro offset h
      rw [finalPost.byteFrame _ (Or.inl h), padPost.byteFrame _ (Or.inl (by omega))]
  · apply terminatesWith_of_wp_body_at installed.noImport installed.found
    refine Wasm.wp.conseq (Q := fun c => c = .Return finalStore [.i32 a])
      (by rintro _ rfl; exact ⟨rfl, rfl⟩) ?_
    apply FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough
      (code := singleObjectConstructorBody info installed.allocator) (suffix := installed.suffix)
      (by intros; simp)
    simp only [singleObjectConstructorBody, List.append_assoc, List.cons_append,
      List.nil_append, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw allocRun
    intro s values h
    obtain ⟨hs, hv⟩ := h
    subst s
    subst values
    apply FirTalos.Correctness.wp_localSet_of_set (locals := ⟨[.i32 field], [.i32 0], []⟩)
      (updated := ⟨[.i32 field], [.i32 a], []⟩) (tail := [])
    · rfl
    · apply ResidentMemoryRel.wp_store32_const_of_inBounds
        (locals := ⟨[.i32 field], [.i32 a], []⟩)
      · rfl
      · exact physBound
      · apply wp_headerProgram
        · show 32 < UInt32.size
          decide
        · simpa only [singleObjectHeader, List.length_cons, List.length_nil, Nat.add_zero,
            Nat.reduceMul, ResidentMemoryRel.write32Store_pages] using
            (show a.toNat + 32 ≤ rawStore.mem.pages * wasmPageBytes by omega)
        · rw [show a + u32 0 = a from UInt32.add_zero a]
          apply ResidentMemoryRel.wp_store32_localGet_of_inBounds
            (locals := ⟨[.i32 field], [.i32 a], []⟩)
          · rfl
          · rfl
          · simpa only [headerStore, padStore, singleObjectHeader,
              ResidentMemoryRel.writeUInt32sStore, ResidentMemoryRel.write32Store_pages, UInt32.reduceToNat] using
              (show a.toNat + 36 ≤ rawStore.mem.pages * wasmPageBytes by omega)
          · simp [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_extendUI32_cons,
              Wasm.wp_wrapI64_cons, finalStore, headerStore, padStore]

end FirBlueprint.Targets.ResidentHeapObjectWasmBytes
