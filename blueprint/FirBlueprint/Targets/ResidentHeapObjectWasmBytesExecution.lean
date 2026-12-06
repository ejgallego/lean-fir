import FirBlueprint.Targets.ResidentHeapObjectWasmBytesConstructor
import FirBlueprint.Targets.ScalarFragmentLowering

/-! Composition of the stateful helpers on the decoded function slots. -/

namespace FirBlueprint.Targets.ResidentHeapObjectWasmBytes

open Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirTalos.Concrete.ResidentScalarBox
open ScalarFragment.Examples

set_option maxRecDepth 2048

def entryBody : Wasm.Program :=
  [.localGet 0, .call 9, .localSet 1, .localGet 1, .call 8, .localSet 2,
    .localGet 2, .call 1, .localSet 3, .localGet 3, .ret]

def projectionBody : Wasm.Program := [
  .localGet 0, .const 0, .eq,
  .iff 0 0 [.unreachable]
    [.localGet 0, .const 7, .and, .const 0, .eq,
     .iff 0 0
       [.localGet 0, .load32 4, .const 2, .and, .const 2, .eq,
        .iff 0 0
          [.localGet 0, .load32 0, .const 1, .eq,
           .iff 0 0 [.localGet 0, .load32 32, .localSet 1] [.unreachable] [] []]
          [.unreachable] [] []]
       [.unreachable] [] []] [] [],
  .localGet 1, .ret]

/-- Inlined tag dispatch retains the checked call at slot 2 as its cold path. -/
def helperBody : Wasm.Program := [
  .localGet 0, .localSet 4, .localGet 4, .const 1, .and,
  .iff 0 0 [.localGet 4, .const 1, .shrU, .extendUI32, .localSet 5]
    [.localGet 4, .load32 0, .const 1, .eq,
     .iff 0 0 [.localGet 4, .load32 16, .extendUI32, .localSet 5]
       [.localGet 4, .call 2, .localSet 5] [] []] [] [],
  .localGet 5, .constI64 1, .eqI64,
  .iff 0 0
    [.localGet 0, .call 3, .localSet 1, .localGet 1, .call 10, .localSet 2, .localGet 2, .ret]
    [.constI64 0, .localSet 3, .localGet 3, .ret] [] []]

structure RoundTripInstallation (source : Fir.Wasm.Module) (module : Wasm.Module) where
  closed : module.imports = []
  memory32 : module.memIs64 = false
  entry : module.funcs[0]? = some {
    params := [.i64], locals := [.i32, .i32, .i64], results := [.i64],
    body := entryBody ++ [.unreachable], typeIdx := some 0 }
  helper : module.funcs[1]? = some {
    params := [.i32], locals := [.i32, .i64, .i64, .i32, .i64], results := [.i64],
    body := helperBody ++ [.unreachable], typeIdx := some 1 }
  projection : module.funcs[3]? = some {
    params := [.i32], locals := [.i32], results := [.i32],
    body := projectionBody ++ [.unreachable], typeIdx := some 3 }
  allocator : module.funcs[7]? = some {
    ResidentAllocator.allocateTargetFunction source 0 [.unreachable] with typeIdx := some 7 }
  ctor : ConstructorAllocationInstallation source module someInfo
  ctorIndex : ctor.idx = 8
  ctorAllocator : ctor.allocator = 7
  box : module.funcs[9]? = some {
    boxUInt64TargetFunction 7 [.unreachable] with typeIdx := some 9 }
  unbox : module.funcs[10]? = some {
    unboxUInt64TargetFunction [.unreachable] with typeIdx := some 10 }

private theorem noImport {m : Wasm.Module} (closed : m.imports = []) (i : Nat) :
    m.imports[i]? = none := by simp [closed]

private abbrev boxAddress : Word32 := ⟨1024, by decide⟩
private abbrev ctorAddress : Word32 := ⟨1064, by decide⟩

private def boxRaw : MemoryState := { MemoryState.initial with heapCursor := 1064 }

private theorem boxRawSize : boxRaw.memory.size = wasmPageBytes := by
  simp [boxRaw, MemoryState.initial, LinearMemory.withPages]

private theorem boxRawAllocated :
    MemoryState.initial.allocate 40 = .ok (boxRaw, boxAddress) := by
  have fits : 1064 ≤ MemoryState.initial.memory.size := by
    change 1064 ≤ boxRaw.memory.size
    rw [boxRawSize]
    decide
  have grow : MemoryState.initial.memory.growToFit 1064 = MemoryState.initial.memory :=
    ite_eq_left fits
  unfold MemoryState.allocate
  rw [ite_eq_right (by decide : ¬40 < headerBytes)]
  dsimp only
  rw [ite_eq_right (by decide : ¬wordModulus < align8 MemoryState.initial.heapCursor + align8 40)]
  rw [show Word32.ofNat? (align8 MemoryState.initial.heapCursor) = some boxAddress from rfl]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  exact congrArg (fun mem : LinearMemory =>
    (Except.ok (MemoryState.mk mem 1064, boxAddress) : Except MemoryError (MemoryState × Word32))) grow

private theorem boxRun
    {source : Fir.Wasm.Module} {m : Wasm.Module} (installed : RoundTripInstallation source m)
    {host : Type} {env : Wasm.HostEnv host} {store : Wasm.Store host}
    (init : ResidentAllocatorRel MemoryState.initial store 0) (x : UInt64) :
    ∃ boxed,
      UInt64BoxAdmission boxed boxAddress x ∧ boxed.heapCursor = 1064 ∧
      let boxedStore := writePayloadStore (ResidentAllocator.setFrontierStore store 0 1064) 1024 x
      ResidentAllocatorRel boxed boxedStore 0 ∧
      Wasm.TerminatesWith env m 9 store [.i64 x]
        (fun final values => final = boxedStore ∧ values = [.i32 1024]) := by
  let allocStore := ResidentAllocator.setFrontierStore store 0 1064
  let boxedStore := writePayloadStore allocStore 1024 x
  have onePage : store.mem.pages = 1 := by
    have sz := init.toResidentMemoryRel.size_eq
    change boxRaw.memory.size = _ at sz
    rw [boxRawSize] at sz
    unfold wasmPageBytes at sz
    omega
  have rawRel : ResidentAllocatorRel boxRaw allocStore 0 := by
    apply ResidentAllocator.setFrontierStore_related (memory := store.mem) init
    · exact ⟨init.toResidentMemoryRel.size_eq, init.toResidentMemoryRel.size_le,
        init.toResidentMemoryRel.byte_eq⟩
    · decide
    · decide
    · exact init.reservedPrefixZero
    · exact init.zeroAfterExtent
  have allocRun : Wasm.TerminatesWith env m 7 store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 1024]) := by
    apply terminatesWith_of_wp_body_at (noImport installed.closed 7)
      (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.allocator)
    refine Wasm.wp.conseq (Q := fun c => c = .Return allocStore [.i32 1024])
      (by rintro _ rfl; exact ⟨rfl, rfl⟩) ?_
    apply FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (by intros; simp)
    apply ResidentAllocator.wp_allocateProgram_noGrow (current := 1024) (requested := 40)
      installed.memory32 init.frontier (by decide) (by decide) (by decide) (by decide)
    · rw [onePage]
      decide
    · exact ResidentAllocator.bucketHeadZero init 40
    · decide
    · rw [onePage]
      decide
    · rfl
  obtain ⟨headerMem, wroteHeader, headerPost⟩ := boxRaw.memory.writeUInt32s_spec
    1024 uint64Header.words (by rw [boxRawSize]; decide)
  have wroteHeader' : uint64Header.write boxRaw.memory boxAddress = .ok headerMem := wroteHeader
  have headerRel := writeHeaderStore_refines rawRel (by decide)
    (by rw [boxRawSize]; decide : boxAddress.value + headerBytes ≤ boxRaw.memory.size) wroteHeader'
  have bound : 1056 + 7 < headerMem.size := by rw [headerPost.size, boxRawSize]; decide
  obtain ⟨lo, wroteLo, loSize, _, _, _, _, _⟩ :=
    headerMem.writeUInt32_spec 1056 x.toUInt32 (by omega)
  obtain ⟨mem, wroteHi, _, _, _, _, _, _⟩ :=
    lo.writeUInt32_spec 1060 (x >>> 32).toUInt32 (by omega)
  have wrotePayload : headerMem.writeUInt64 1056 x = .ok mem := by
    unfold LinearMemory.writeUInt64
    rw [wroteLo]
    exact wroteHi
  let boxed : MemoryState := { boxRaw with memory := mem }
  have allocated : allocateBoxedScalar MemoryState.initial (.uint64 x) =
      .ok (boxed, boxAddress) := by
    have header : MemoryState.initial.allocateObject .boxed target.semanticSlotBytes false
        BoxedScalarKind.uint64.code 8 = .ok ({ boxRaw with memory := headerMem }, boxAddress) := by
      unfold MemoryState.allocateObject
      change (do
        let (s, a) ← MemoryState.initial.allocate 40
        let mem ← uint64Header.write s.memory a
        return ({ s with memory := mem }, a)) = _
      simp only [boxRawAllocated, Bind.bind, Except.bind, wroteHeader', pure, Except.pure]
    unfold allocateBoxedScalar
    change (do
      let (s, a) ← liftMemory (MemoryState.initial.allocateObject .boxed
        target.semanticSlotBytes false BoxedScalarKind.uint64.code 8)
      let mem ← liftMemory (s.memory.writeUInt64 (a.value + headerBytes) x)
      return ({s with memory := mem}, a)) = _
    rw [header]
    show (liftMemory (headerMem.writeUInt64 1056 x)).bind _ = _
    rw [wrotePayload]
    rfl
  have boxRel : ResidentAllocatorRel boxed boxedStore 0 := by
    exact headerRel.writeUInt64 (by decide) bound wrotePayload
  refine ⟨boxed, allocateBoxedScalar_uint64_admission _ _ x _ MemoryState.initial_frontierInvariant
    (by decide) allocated, rfl, boxRel, ?_⟩
  apply terminatesWith_of_wp_body_at (noImport installed.closed 9)
    (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.box)
  refine Wasm.wp.conseq (Q := fun c => c = .Return boxedStore [.i32 1024])
    (by rintro _ rfl; exact ⟨rfl, rfl⟩) ?_
  apply FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (by intros; simp)
  apply wp_boxUInt64Program allocRun
  · change 1024 + 40 ≤ store.mem.pages * wasmPageBytes
    rw [onePage]
    decide
  · rfl

private theorem unboxRun
    {source : Fir.Wasm.Module} {m : Wasm.Module} (installed : RoundTripInstallation source m)
    {host : Type} {env : Wasm.HostEnv host} {state : MemoryState} {store : Wasm.Store host}
    {x : UInt64} (admitted : UInt64BoxAdmission state boxAddress x)
    (related : ResidentMemoryRel state store.mem) :
    Wasm.TerminatesWith env m 10 store [.i32 1024]
      (fun final values => final = store ∧ values = [.i64 x]) := by
  apply terminatesWith_of_wp_body_at (noImport installed.closed 10)
    (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.unbox)
  refine Wasm.wp.conseq (Q := fun c => c = .Return store [.i64 x])
    (by rintro _ rfl; exact ⟨rfl, rfl⟩) ?_
  apply FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (by intros; simp)
  exact wp_unboxUInt64Program admitted related rfl

private theorem projectionRun
    {source : Fir.Wasm.Module} {m : Wasm.Module} (installed : RoundTripInstallation source m)
    {host : Type} {env : Wasm.HostEnv host} {store : Wasm.Store host}
    (extent : 1104 ≤ store.mem.pages * wasmPageBytes)
    (kind : store.mem.read32 1064 = 1) (flags : store.mem.read32 1068 = 2)
    (field : store.mem.read32 1096 = 1024) :
    Wasm.TerminatesWith env m 3 store [.i32 1064]
      (fun final values => final = store ∧ values = [.i32 1024]) := by
  apply terminatesWith_of_wp_body_at (noImport installed.closed 3)
    (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.projection)
  have bound0 : ¬1068 > store.mem.pages * 65536 := by simpa [wasmPageBytes] using
    (show ¬1068 > store.mem.pages * wasmPageBytes by omega)
  have bound4 : ¬1072 > store.mem.pages * 65536 := by simpa [wasmPageBytes] using
    (show ¬1072 > store.mem.pages * wasmPageBytes by omega)
  have bound32 : ¬1100 > store.mem.pages * 65536 := by simpa [wasmPageBytes] using
    (show ¬1100 > store.mem.pages * wasmPageBytes by omega)
  simp [projectionBody, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero,
    Wasm.Locals.get]
  repeat' (apply Wasm.wp_iff_cons rfl
           simp [Wasm.Locals.get, Wasm.Locals.set?, bound0, bound4, bound32, kind, flags, field,
             FunctionBodyPost, Wasm.Function.numParams])

private theorem helperRun
    {source : Fir.Wasm.Module} {m : Wasm.Module} (installed : RoundTripInstallation source m)
    {host : Type} {env : Wasm.HostEnv host} {store : Wasm.Store host} {x : UInt64}
    (extent : 1104 ≤ store.mem.pages * wasmPageBytes)
    (kind : store.mem.read32 1064 = 1) (tag : store.mem.read32 1080 = 1)
    (project : Wasm.TerminatesWith env m 3 store [.i32 1064]
      (fun final values => final = store ∧ values = [.i32 1024]))
    (unbox : Wasm.TerminatesWith env m 10 store [.i32 1024]
      (fun final values => final = store ∧ values = [.i64 x])) :
    Wasm.TerminatesWith env m 1 store [.i32 1064]
      (fun final values => final = store ∧ values = [.i64 x]) := by
  apply terminatesWith_of_wp_body_at (noImport installed.closed 1)
    (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.helper)
  have bound0 : ¬1068 > store.mem.pages * 65536 := by simpa [wasmPageBytes] using
    (show ¬1068 > store.mem.pages * wasmPageBytes by omega)
  have bound16 : ¬1084 > store.mem.pages * 65536 := by simpa [wasmPageBytes] using
    (show ¬1084 > store.mem.pages * wasmPageBytes by omega)
  simp [helperBody, Wasm.Function.toLocals, Wasm.Function.numParams, Wasm.ValueType.zero,
    Wasm.Locals.get, Wasm.Locals.set?]
  repeat' (apply Wasm.wp_iff_cons rfl
           simp [Wasm.Locals.get, Wasm.Locals.set?, bound0, bound16, kind, tag, FunctionBodyPost])
  apply Wasm.wp_call_tw project
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw unbox
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?, Wasm.Function.numParams]

/-- Observable live box and constructor words in the final concrete memory.
The allocator relation connects every in-bounds byte to the Wasm store. -/
structure RoundTripHeapImage (x : UInt64) (final : MemoryState) : Prop where
  boxHeader : Header.ExactWords final.memory boxAddress uint64Header
  boxPayload : final.memory.readUInt64 (heapBase + headerBytes) = .ok x
  ctorHeader : Header.ExactWords final.memory ctorAddress
    (Header.forAllocation .constructor (constructorAllocationBytes someInfo) false 1 1)
  ctorField : final.memory.readUInt32 (heapBase + boxScalarAllocationBytes + headerBytes) =
    .ok (UInt32.ofNat heapBase)
  ctorPadding : final.memory.readUInt32 (heapBase + boxScalarAllocationBytes + headerBytes + 4) =
    .ok 0

/-- Compose two checked allocations, the inlined tag read, projection, and
unboxing on the decoded module. All calls use the same host environment. -/
theorem roundTripExecution
    {source : Fir.Wasm.Module} {m : Wasm.Module} (installed : RoundTripInstallation source m)
    {host : Type} {env : Wasm.HostEnv host} {initial : Wasm.Store host}
    (init : ResidentAllocatorRel MemoryState.initial initial 0)
    (capacity : 1 ≤ initial.memoryCap m 0) (x : UInt64) :
    ∃ finalMem finalStore,
      ResidentAllocatorRel finalMem finalStore 0 ∧
      finalMem.heapCursor = heapBase + boxScalarAllocationBytes + constructorAllocationBytes someInfo ∧
      RoundTripHeapImage x finalMem ∧
      Wasm.TerminatesWith env m 0 initial [.i64 x]
        (fun final values => final = finalStore ∧ values = [.i64 x]) := by
  obtain ⟨boxed, admitted, boxedCursor, boxResult⟩ := boxRun installed (env := env) init x
  let boxedStore := writePayloadStore (ResidentAllocator.setFrontierStore initial 0 1064) 1024 x
  obtain ⟨boxedRel, boxedRun⟩ := boxResult
  obtain ⟨raw, a, rawAllocated⟩ := boxed.allocate_eq_ok_of_capacity 40
    (by decide) admitted.valid.cursorAligned ⟨by rw [boxedCursor]; decide, by rw [boxedCursor]; decide⟩
  have aEq : a = ctorAddress := by
    suffices h : a.value = 1064 by
      cases a with
      | mk value fits =>
        change value = 1064 at h
        subst value
        rfl
    have post := MemoryState.allocate_spec boxed raw 40 a rawAllocated
    change a.value = 1064
    rw [post.addressValue, boxedCursor]
    rfl
  subst a
  have rawCursor : raw.heapCursor = 1104 := by
    rw [(MemoryState.allocate_spec boxed raw 40 ctorAddress rawAllocated).cursor, boxedCursor]
    rfl
  have rawAllocated' : boxed.allocate (constructorAllocationBytes someInfo) = .ok (raw, ctorAddress) :=
    rawAllocated
  obtain ⟨after, finalStore, rel, cursor, valid, extension, image, ctorRun⟩ :=
    terminatesWith_allocCtor_singleObject installed.ctor (env := env) (store := boxedStore)
      1024 admitted.valid boxedRel rawAllocated'
      (noImport installed.closed _)
      (by simpa only [installed.ctorAllocator, installed.closed, List.length_nil, Nat.sub_zero]
        using installed.allocator)
      installed.memory32 (by rw [rawCursor]; decide)
      (by rw [rawCursor]; exact capacity)
  have finalBox : UInt64BoxAdmission after boxAddress x := {
    valid
    object := admitted.object.prefixExtension extension
    rawHeader := admitted.rawHeader.prefixExtension extension (by rw [boxedCursor]; decide)
    addressBase := admitted.addressBase
    addressAligned := admitted.addressAligned
    payloadRead := (extension.readUInt64 _ (by rw [boxedCursor]; decide)).trans admitted.payloadRead }
  have extent : 1104 ≤ finalStore.mem.pages * wasmPageBytes := by
    rw [← rel.toResidentMemoryRel.size_eq]
    exact image.extent
  have readWord (offset : Nat) (bounded : offset + 3 < 1104) (word : UInt32)
      (read : after.memory.readUInt32 offset = .ok word) :
      finalStore.mem.read32 (UInt32.ofNat offset) = word := by
    have bound := Nat.lt_of_lt_of_le bounded image.extent
    have bridge := rel.toResidentMemoryRel.readUInt32_eq_read32 (address := offset) bound
    rw [read] at bridge
    exact (Except.ok.inj bridge).symm
  have kind : finalStore.mem.read32 1064 = 1 :=
    readWord 1064 (by decide) 1 (image.header 0 1 rfl)
  have flags : finalStore.mem.read32 1068 = 2 :=
    readWord 1068 (by decide) 2 (image.header 1 2 rfl)
  have tag : finalStore.mem.read32 1080 = 1 :=
    readWord 1080 (by decide) 1 (image.header 4 1 rfl)
  have field : finalStore.mem.read32 1096 = 1024 :=
    readWord 1096 (by decide) 1024 image.fieldRead
  have helper := helperRun installed extent kind tag (projectionRun installed extent kind flags field)
    (unboxRun installed finalBox rel.toResidentMemoryRel) (env := env)
  have ctorRun' : Wasm.TerminatesWith env m 8 boxedStore [.i32 1024]
      (fun final values => final = finalStore ∧ values = [.i32 1064]) := by
    rw [installed.ctorIndex] at ctorRun
    exact ctorRun
  refine ⟨after, finalStore, rel, by rw [cursor, boxedCursor]; rfl,
    ⟨finalBox.rawHeader, finalBox.payloadRead, ⟨image.header⟩, image.fieldRead, image.padding⟩, ?_⟩
  apply terminatesWith_of_wp_body_at (noImport installed.closed 0)
    (by simpa only [installed.closed, List.length_nil, Nat.sub_zero] using installed.entry)
  simp [entryBody, Wasm.Function.toLocals, Wasm.Function.numParams,
    Wasm.ValueType.zero, Wasm.Locals.get]
  apply Wasm.wp_call_tw boxedRun
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw ctorRun'
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?]
  apply Wasm.wp_call_tw helper
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.Locals.get, Wasm.Locals.set?, FunctionBodyPost, Wasm.Function.numParams]

end FirBlueprint.Targets.ResidentHeapObjectWasmBytes
