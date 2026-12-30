import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayCall
import FirTalos.Binary.ByteArrayCopySliceFrame
import FirTalos.Binary.ByteArrayCopySliceService
import FirTalos.Binary.ByteArrayCopySliceSite
import FirTalos.Binary.JointArrayAllocCore
import FirTalos.Binary.JointRows
import FirTalos.Binary.ClosureRecycler

/-!
# Executing `ByteArray.copySlice` against `byteArrayCopySliceReply`

Connects the linked Wasm helper `ResidentByteArray.copySliceFunctionFor .trusted`
(`copySliceTrusted`) to `byteArrayCopySliceReply` across all five execution outcomes:
1. Out-of-bounds `src.size < srcOff`: decodes and decrements all three owned `Nat`
   arguments (`srcOff`, `destOff`, `len`) and returns `dest` unchanged
   (`copySlice_outOfBounds_runs`).
2. Oversized required size `maxContainerBytes < newSize`: decodes and decrements
   all three owned `Nat`s and traps via `oomTrap` (`copySlice_oom_required_runs`).
3. Exclusive in-place reuse (`newSize ≤ cap`, `!persistent`, `!isFrozen`, `rc = 1`,
   including `src = dest` overlap): decodes & decrements the three `Nat`s, updates
   `aux1 := newSize`, executes `copyBytes` (`memmove`), and returns `dest`
   (`copySlice_reuse_runs` + `copySliceInPlace_keeps_rel`).
4. Grow/copy + release + retype (`newSize ≤ maxContainerBytes`, non-reusable,
   allocator succeeds, both `exact = 0` and `exact ≠ 0`): allocates `(newSize, newCap)`,
   copies `dest` bytes, copies `src` slice, releases `dest`, retypes `newAddr`, and
   returns `newAddr` (`copySlice_copy_runs` + `copySlice_grow_mem_eq` +
   `releaseByteArray_runs_and_keeps_rel` + `byteArrayRetypeObject_runs`).
5. Allocator marked OOM trap (`newSize ≤ maxContainerBytes`, non-reusable,
   allocator traps on address-space or page-cap exhaustion): `copySlice_oom_alloc_runs`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayCopySliceRun

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.ExecSteps FirTalos.HostedSteps FirTalos.Binary.ExternalOracleBridge
open FirTalos.Linking.Joint.ArrayAlloc (site_allocator_and_oom_decoded)
open FirTalos.Linking.Joint.ByteArrayCopySlice
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentRelease (residentHeaderWord)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction recycleName
  oomTrapName oomTrapFunction oomFrontierMark)
open Fir.Wasm.Emit.ResidentRelease (decrementOnceName)
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains kept_func_at)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray
open FirTalos.Binary.ByteArrayPushFrame
open FirTalos.Binary.ByteArrayCopySliceFrame
open FirTalos.Linking (ClosureRecycler compiled_closure_recycler)
open FirTalos.Binary.CompiledTransport (checkInstructions_same indexed_same)
open FirTalos.DecrementPass (check_cons ifElse_flow)

open private copySliceTrusted_body wp_copySlice_prefix wp_selectReusable_false
  adaptedSelectDoubledCapacity adaptedSelectDoubledCapacity_copySlice
  from FirTalos.Binary.LinkerByteArray
open private copySliceFunctionFor releaseConsumedFunctionFor decodeSaturatingNatural32
  requireLiveNatural requireHeapAddress selectReusableDestination selectDoubledCapacity
  equalsConst trapWhenTrue trapUnlessTrue oomWhenTrue load32 validateByteArrayInput u32
  sourceParam sourceOffsetParam destinationParam destinationOffsetParam lengthParam exactParam
  addressLocal sourceSizeLocal destinationSizeLocal capacityLocal
  sourceOffsetLocal destinationOffsetLocal requestedLengthLocal copyLengthLocal
  availableLocal endLocal newSizeLocal newCapacityLocal reuseLocal
  rawLocal savedScratchLocal objectResultLocal
  from Fir.Wasm.Emit.ResidentByteArray
open private checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  from Fir.Wasm.Validate

/-! ## 0. Adapting `HelperStays.Same` for `copyBytesFunction` and `copySliceTrusted` -/

private structure SameCheckOn (targets : List Fir.Wasm.CallTarget) (a b : Fir.Wasm.CheckContext) : Prop where
  hasMemory : a.module.memory.isSome = b.module.memory.isSome
  name : a.function.name = b.function.name
  results : a.function.results = b.function.results
  labels : a.labels = b.labels
  locals : ∀ x, a.localKind? x = b.localKind? x
  calls : ∀ t, t ∈ targets → a.callSignature? t = b.callSignature? t

private theorem SameCheckOn.enter {S : List Fir.Wasm.CallTarget} {a b : Fir.Wasm.CheckContext}
    (h : SameCheckOn S a b) (t : Fir.Wasm.LabelTarget) :
    SameCheckOn S { a with labels := t :: a.labels } { b with labels := t :: b.labels } :=
  ⟨h.hasMemory, h.name, h.results, congrArg (t :: ·) h.labels, h.locals, h.calls⟩

mutual
private def instrUsesOnly (S : List Fir.Wasm.CallTarget) : Fir.Wasm.Instruction → Bool
  | .block _ body => listUsesOnly S body
  | .loop _ body => listUsesOnly S body
  | .ifElse t f => listUsesOnly S t && listUsesOnly S f
  | .call t => S.any (· == t)
  | .globalGet _ _ | .globalSet _ _ => false
  | _ => true
termination_by i => sizeOf i

private def listUsesOnly (S : List Fir.Wasm.CallTarget) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => instrUsesOnly S i && listUsesOnly S is
termination_by is => sizeOf is
end

private theorem checkUnary_eq {S : List Fir.Wasm.CallTarget} {a b : Fir.Wasm.CheckContext}
    (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (k1 : Fir.Wasm.ValueType) (k2 : Fir.Wasm.AbiKind) :
    checkUnaryPhysical a s k1 k2 = checkUnaryPhysical b s k1 k2 := by
  unfold checkUnaryPhysical; rw [h.name]

private theorem checkBinary_eq {S : List Fir.Wasm.CallTarget} {a b : Fir.Wasm.CheckContext}
    (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (k1 : Fir.Wasm.ValueType) (k2 : Fir.Wasm.AbiKind) :
    checkBinaryPhysical a s k1 k2 = checkBinaryPhysical b s k1 k2 := by
  unfold checkBinaryPhysical; rw [h.name]

private theorem checkLoad_eq {S : List Fir.Wasm.CallTarget} {a b : Fir.Wasm.CheckContext}
    (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (k : Fir.Wasm.AbiKind) :
    checkLoadPhysical a s k = checkLoadPhysical b s k := by
  unfold checkLoadPhysical; rw [h.hasMemory, h.name]

private theorem checkStore_eq {S : List Fir.Wasm.CallTarget} {a b : Fir.Wasm.CheckContext}
    (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (k : Fir.Wasm.AbiKind) :
    checkStorePhysical a s k = checkStorePhysical b s k := by
  unfold checkStorePhysical; rw [h.hasMemory, h.name]

mutual
private theorem checkInstruction_sameCheckOn {S : List Fir.Wasm.CallTarget}
    {a b : Fir.Wasm.CheckContext} (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (i : Fir.Wasm.Instruction)
    (hUse : instrUsesOnly S i = true) :
    Fir.Wasm.checkInstruction a s i = Fir.Wasm.checkInstruction b s i := by
  cases i with
  | block label body =>
    simp only [instrUsesOnly] at hUse
    have inner := checkInstructions_sameCheckOn (h.enter ⟨label, s⟩) s body hUse
    simp only [Fir.Wasm.checkInstruction, inner, h.name]
  | loop label body =>
    simp only [instrUsesOnly] at hUse
    have inner := checkInstructions_sameCheckOn (h.enter ⟨label, s⟩) s body hUse
    simp only [Fir.Wasm.checkInstruction, inner, h.name]
  | ifElse yes no =>
    simp only [instrUsesOnly, Bool.and_eq_true] at hUse
    simp only [Fir.Wasm.checkInstruction, h.name,
      checkInstructions_sameCheckOn h _ yes hUse.1,
      checkInstructions_sameCheckOn h _ no hUse.2]
  | localGet x | localGetObject x | localSet x =>
    simp only [Fir.Wasm.checkInstruction, h.locals, h.name]
  | globalGet _ _ | globalSet _ _ =>
    simp [instrUsesOnly] at hUse
  | call t =>
    simp only [instrUsesOnly, List.any_eq_true, beq_iff_eq] at hUse
    obtain ⟨t', htMem, htEq⟩ := hUse
    subst htEq
    simp only [Fir.Wasm.checkInstruction, h.calls t' htMem, h.name]
  | br x =>
    simp only [Fir.Wasm.checkInstruction, Fir.Wasm.CheckContext.findLabel?, h.labels, h.name]
  | ret =>
    simp only [Fir.Wasm.checkInstruction, h.name, h.results]
  | _ =>
    simp only [Fir.Wasm.checkInstruction, checkUnary_eq h, checkBinary_eq h,
      checkLoad_eq h, checkStore_eq h, h.hasMemory, h.name]
termination_by sizeOf i

private theorem checkInstructions_sameCheckOn {S : List Fir.Wasm.CallTarget}
    {a b : Fir.Wasm.CheckContext} (h : SameCheckOn S a b)
    (s : Option Fir.Wasm.OperandStack) (is : List Fir.Wasm.Instruction)
    (hUse : listUsesOnly S is = true) :
    Fir.Wasm.checkInstructions a s is = Fir.Wasm.checkInstructions b s is := by
  cases is with
  | nil => rw [Fir.Wasm.checkInstructions_nil, Fir.Wasm.checkInstructions_nil]
  | cons i rest =>
    simp only [listUsesOnly, Bool.and_eq_true] at hUse
    simp only [Fir.Wasm.checkInstructions_cons,
      checkInstruction_sameCheckOn h s i hUse.1,
      fun s' => checkInstructions_sameCheckOn h s' rest hUse.2]
termination_by sizeOf is
end

private theorem function_same_of_terminal {m : Fir.Wasm.Module} {d e : Fir.Wasm.Function}
    (same : Same d e) (hTerm : FirTalos.functionTerminal m e = FirTalos.functionTerminal m d) :
    FirTalos.function m e = FirTalos.function m d := by
  have kinds : e.locals.toList.map (fun x => FirTalos.abiKind x.2) =
      d.locals.toList.map (fun x => FirTalos.abiKind x.2) := by
    have := congrArg (List.map fun x : FVarId × Fir.Wasm.ValueType => FirTalos.valueType x.2) same.locals
    simpa [Linker.slots, Function.comp_def, FirTalos.abiKind] using this
  unfold FirTalos.function
  rw [adapted_same same, same.body, hTerm, same.params, same.results]
  simp only [kinds]

private theorem function_same_copyBytes {m : Fir.Wasm.Module} {e : Fir.Wasm.Function}
    (same : Same ResidentByteArray.copyBytesFunction e) :
    FirTalos.function m e = FirTalos.function m ResidentByteArray.copyBytesFunction := by
  have hLocEmpty : e.locals = #[] := by
    have hL := same.locals
    have hNil : e.locals.toList = [] := by
      cases h : e.locals.toList with
      | nil => rfl
      | cons _ _ => simp [Linker.slots, ResidentByteArray.copyBytesFunction, h] at hL
    exact Array.toList_inj.mp hNil
  have hSC : SameCheckOn []
      { module := m, function := e, locals := (e.params ++ e.locals).toList }
      { module := m, function := ResidentByteArray.copyBytesFunction,
        locals := (ResidentByteArray.copyBytesFunction.params ++ ResidentByteArray.copyBytesFunction.locals).toList } :=
    ⟨rfl, same.name, same.results, rfl, fun x => by
      simp only [Fir.Wasm.CheckContext.localKind?, same.params, hLocEmpty]; rfl,
      fun _ h => by cases h⟩
  have hUse : listUsesOnly [] ResidentByteArray.copyBytesFunction.body = true := by
    simp only [ResidentByteArray.copyBytesFunction, listUsesOnly, instrUsesOnly]
    rfl
  have hChk := checkInstructions_sameCheckOn hSC (some []) ResidentByteArray.copyBytesFunction.body hUse
  apply function_same_of_terminal same
  unfold FirTalos.functionTerminal
  simp only [same.body, hChk]

private theorem checkInstructions_append {ctx : Fir.Wasm.CheckContext}
    {s : Option Fir.Wasm.OperandStack} {xs ys : List Fir.Wasm.Instruction}
    {fx fy : Fir.Wasm.Flow}
    (hx : Fir.Wasm.checkInstructions ctx s xs = .ok fx)
    (hy : Fir.Wasm.checkInstructions ctx fx.fallthrough ys = .ok fy) :
    Fir.Wasm.checkInstructions ctx s (xs ++ ys) =
      .ok { fallthrough := fy.fallthrough, branches := fx.branches ++ fy.branches } := by
  induction xs generalizing s fx with
  | nil =>
    rw [Fir.Wasm.checkInstructions_nil] at hx; cases hx
    simpa using hy
  | cons i rest ih =>
    rw [List.cons_append, Fir.Wasm.checkInstructions_cons]
    rw [Fir.Wasm.checkInstructions_cons] at hx
    cases h1 : Fir.Wasm.checkInstruction ctx s i with
    | error _ => rw [h1] at hx; cases hx
    | ok f1 =>
      rw [h1] at hx
      simp only [Bind.bind, Except.bind] at hx ⊢
      cases h2 : Fir.Wasm.checkInstructions ctx f1.fallthrough rest with
      | error _ => rw [h2] at hx; cases hx
      | ok f2 =>
        rw [h2] at hx
        simp only [pure, Except.pure, Except.ok.injEq] at hx
        cases hx
        have hRec := ih h2 hy
        rw [hRec]
        simp [pure, Except.pure, List.append_assoc]

private theorem check_decodeSatNat {ctx : Fir.Wasm.CheckContext} {v dst : FVarId}
    (hMem : ctx.module.memory.isSome = true)
    (hV : ctx.localKind? v = some .tobject)
    (hDst : ctx.localKind? dst = some .uint32) :
    Fir.Wasm.checkInstructions ctx (some []) (decodeSaturatingNatural32 v dst) =
      .ok { fallthrough := some [], branches := [] } := by
  have hFlat : decodeSaturatingNatural32 v dst = [
      .localGet v, .i32Const .uint32 1, .i32And,
      .ifElse
        [.localGet v, .i32Const .uint32 1, .i32ShrU, .localSet dst]
        [.localGet v, .i32Const .uint32 (u32 heapBase), .i32LtU, .ifElse [.unreachable] [],
         .localGet v, .i32Const .uint32 (u32 (target.heapAlignment - 1)), .i32And, .ifElse [.unreachable] [],
         .localGet v, .i32Load .uint32 (u32 headerFlagsOffset), .i32Const .uint32 liveFlag, .i32Eq,
         .ifElse
           [.localGet v, .i32Load .uint32 (u32 headerRefCountOffset), .i32Const .uint32 0, .i32Eq,
            .ifElse [.unreachable] []]
           [.localGet v, .i32Load .uint32 (u32 headerFlagsOffset),
            .i32Const .uint32 (persistentFlag + liveFlag), .i32Eq,
            .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
            .localGet v, .i32Load .uint32 (u32 headerRefCountOffset), .ifElse [.unreachable] []],
         .localGet v, .i32Load .uint32 (u32 headerKindOffset),
         .i32Const .uint32 ObjectKind.natural.code, .i32Eq, .i32Const .uint32 0, .i32Eq,
         .ifElse [.unreachable] [],
         .localGet v, .i32Load .uint32 (u32 headerAux0Offset),
         .i32Const .uint32 bigNaturalMarker, .i32Eq, .i32Const .uint32 0, .i32Eq,
         .ifElse [.unreachable] [],
         .localGet v, .i32Load .uint32 (u32 headerAux3Offset), .ifElse [.unreachable] [],
         .localGet v, .i32Load .uint32 (u32 headerAux1Offset), .i32Const .uint32 0, .i32Eq,
         .ifElse [.unreachable] [],
         .localGet v, .i32Load .uint32 (u32 headerAux1Offset), .i32Const .uint32 1, .i32Eq,
         .ifElse
           [.localGet v, .i32Load .uint32 (u32 headerAllocationBytesOffset),
            .i32Const .uint32 (u32 (headerBytes + naturalLimbBytes)), .i32Eq,
            .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
            .localGet v, .i32Load .uint32 (u32 (headerBytes + 4)),
            .i32Const .uint32 0, .i32Eq,
            .ifElse
              [.i32Const .uint32 (u32 maxImmediatePayload),
               .localGet v, .i32Load .uint32 (u32 headerBytes), .i32LtU,
               .i32Const .uint32 0, .i32Eq, .ifElse [.unreachable] [],
               .localGet v, .i32Load .uint32 (u32 headerBytes), .localSet dst]
              [.i32Const .uint32 0xffffffff, .localSet dst]]
           [.i32Const .uint32 0xffffffff, .localSet dst]]] := rfl
  rw [hFlat]
  simp only [Fir.Wasm.checkInstructions_cons, Fir.Wasm.checkInstructions_nil,
    Fir.Wasm.checkInstruction, checkLoadPhysical, checkBinaryPhysical,
    hMem, hV, hDst]
  rfl

private theorem check_checkedDec {ctx : Fir.Wasm.CheckContext} {v : FVarId}
    (hV : ctx.localKind? v = some .tobject)
    (hDec : ctx.callSignature? (.declaration decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] }) :
    Fir.Wasm.checkInstructions ctx (some []) (ResidentRelease.checkedDecrementLocal v) =
      .ok { fallthrough := some [], branches := [] } := by
  have hFlat : ResidentRelease.checkedDecrementLocal v = [
      .localGet v, .i32Const .uint32 1, .i32And,
      .ifElse []
        [.localGet v, .i32Const .tobject 0, .i32Eq,
         .ifElse []
           [.localGet v, .i32Const .uint32 1, .call (.declaration decrementOnceName)]]] := rfl
  rw [hFlat]
  simp only [Fir.Wasm.checkInstructions_cons, Fir.Wasm.checkInstructions_nil,
    Fir.Wasm.checkInstruction, checkBinaryPhysical, hV, hDec]
  rfl

private theorem check_copySliceTrusted_of_sigs {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hDec : m.callSignature? (.declaration decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] })
    (hOom : m.callSignature? (.declaration oomTrapName) = some (ResidentAllocator.oomTrapFunction 0).signature)
    (hAlloc : m.callSignature? (.declaration ResidentByteArray.allocateName) = some ResidentByteArray.allocateFunction.signature)
    (hCopy : m.callSignature? (.declaration ResidentByteArray.copyBytesName) = some ResidentByteArray.copyBytesFunction.signature)
    (hRel : m.callSignature? (.declaration ResidentByteArray.releaseConsumedName) = some releaseConsumedTrusted.signature)
    (hRet : m.callSignature? (.declaration ResidentByteArray.retypeObjectName) = some ResidentByteArray.retypeObjectFunction.signature) :
    Fir.Wasm.checkInstructions
      { module := m, function := copySliceTrusted,
        locals := (copySliceTrusted.params ++ copySliceTrusted.locals).toList }
      (some []) copySliceTrusted.body = .ok { fallthrough := none, branches := [] } := by
  let ctx : Fir.Wasm.CheckContext :=
    { module := m, function := copySliceTrusted,
      locals := (copySliceTrusted.params ++ copySliceTrusted.locals).toList }
  have hMem' : ctx.module.memory.isSome = true := hMem
  have hDec' : ctx.callSignature? (.declaration decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] } := hDec
  have hOom' : ctx.callSignature? (.declaration oomTrapName) =
      some { params := #[], results := #[] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentAllocator.oomTrapFunction] using hOom
  have hAlloc' : ctx.callSignature? (.declaration ResidentByteArray.allocateName) =
      some { params := #[.uint32, .uint32], results := #[.uint32] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentByteArray.allocateFunction] using hAlloc
  have hCopy' : ctx.callSignature? (.declaration ResidentByteArray.copyBytesName) =
      some { params := #[.uint32, .uint32, .uint32], results := #[] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentByteArray.copyBytesFunction] using hCopy
  have hRelSig : releaseConsumedTrusted.signature = { params := #[.object], results := #[] } := by
    simp [releaseConsumedTrusted, releaseConsumedFunctionFor, Fir.Wasm.Function.signature]
  have hRel' : ctx.callSignature? (.declaration ResidentByteArray.releaseConsumedName) =
      some { params := #[.object], results := #[] } := by
    rw [hRelSig] at hRel; exact hRel
  have hRet' : ctx.callSignature? (.declaration ResidentByteArray.retypeObjectName) =
      some { params := #[.uint32], results := #[.object] } := by
    simpa [ctx, Fir.Wasm.CheckContext.callSignature?, Fir.Wasm.Function.signature,
      ResidentByteArray.retypeObjectFunction] using hRet
  let hdrLoad : List Fir.Wasm.Instruction := [
    .localGet sourceParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sourceSizeLocal,
    .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet destinationSizeLocal,
    .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal]
  let tailBody : List Fir.Wasm.Instruction := [
    .localGet sourceSizeLocal, .localGet sourceOffsetLocal, .i32LtU,
    .ifElse [.localGet destinationParam, .ret] [],
    .localGet sourceSizeLocal, .localGet sourceOffsetLocal, .i32Sub, .localSet availableLocal,
    .localGet availableLocal, .localGet requestedLengthLocal, .i32LtU,
    .ifElse [.localGet availableLocal, .localSet copyLengthLocal]
      [.localGet requestedLengthLocal, .localSet copyLengthLocal],
    .localGet destinationSizeLocal, .localGet destinationOffsetLocal, .i32LtU,
    .ifElse [.localGet destinationSizeLocal, .localSet destinationOffsetLocal] [],
    .localGet destinationOffsetLocal, .localGet copyLengthLocal, .i32Add, .localSet endLocal,
    .localGet endLocal, .localGet destinationOffsetLocal, .i32LtU,
    .ifElse [.call (.declaration oomTrapName)] [],
    .localGet destinationSizeLocal, .localSet newSizeLocal,
    .localGet destinationSizeLocal, .localGet endLocal, .i32LtU,
    .ifElse [.localGet endLocal, .localSet newSizeLocal] [],
    .i32Const .uint32 0, .localSet reuseLocal,
    .localGet capacityLocal, .localGet newSizeLocal, .i32LtU,
    .ifElse [] [
      .localGet destinationParam, .i32Load .uint32 (u32 headerFlagsOffset),
      .i32Const .uint32 liveFlag, .i32Eq,
      .ifElse [
        .localGet destinationParam, .i32Load .uint32 (u32 headerRefCountOffset),
        .i32Const .uint32 1, .i32Eq,
        .ifElse [.i32Const .uint32 1, .localSet reuseLocal] []] []],
    .localGet reuseLocal,
    .ifElse [] [
      .i32Const .uint32 (u32 maxContainerBytes), .localGet newSizeLocal, .i32LtU,
      .ifElse [.call (.declaration oomTrapName)] [],
      .localGet exactParam, .i32Const .uint8 0, .i32Eq,
      .ifElse [
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newSizeLocal, .i32LtU,
        .ifElse [.call (.declaration oomTrapName)] [],
        .localGet newSizeLocal, .localGet newSizeLocal, .i32Add, .localSet newCapacityLocal,
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newCapacityLocal, .i32LtU,
        .ifElse [.i32Const .uint32 (u32 maxContainerBytes), .localSet newCapacityLocal] []] [
        .localGet newSizeLocal, .localSet newCapacityLocal]],
    .localGet reuseLocal,
    .ifElse [
      .localGet destinationParam, .i32Const .uint32 0, .i32Add,
      .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
      .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet destinationOffsetLocal, .i32Add,
      .localGet sourceParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet sourceOffsetLocal, .i32Add,
      .localGet copyLengthLocal, .call (.declaration ResidentByteArray.copyBytesName),
      .localGet destinationParam, .ret] [
      .localGet newSizeLocal, .localGet newCapacityLocal,
      .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
      .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet destinationSizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
      .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet destinationOffsetLocal, .i32Add,
      .localGet sourceParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
      .localGet sourceOffsetLocal, .i32Add,
      .localGet copyLengthLocal, .call (.declaration ResidentByteArray.copyBytesName),
      .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
      .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName),
      .ret]]
  have hBodySplit : copySliceTrusted.body =
      hdrLoad ++
      (decodeSaturatingNatural32 sourceOffsetParam sourceOffsetLocal ++
       (decodeSaturatingNatural32 destinationOffsetParam destinationOffsetLocal ++
        (decodeSaturatingNatural32 lengthParam requestedLengthLocal ++
         (ResidentRelease.checkedDecrementLocal sourceOffsetParam ++
          (ResidentRelease.checkedDecrementLocal destinationOffsetParam ++
           (ResidentRelease.checkedDecrementLocal lengthParam ++ tailBody)))))) := rfl
  have h1 : Fir.Wasm.checkInstructions ctx (some []) hdrLoad =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [hdrLoad, Fir.Wasm.checkInstructions_cons, Fir.Wasm.checkInstructions_nil,
      Fir.Wasm.checkInstruction, checkLoadPhysical, hMem']; rfl
  have h2 := check_decodeSatNat (ctx := ctx) (v := sourceOffsetParam) (dst := sourceOffsetLocal)
    hMem' rfl rfl
  have h3 := check_decodeSatNat (ctx := ctx) (v := destinationOffsetParam) (dst := destinationOffsetLocal)
    hMem' rfl rfl
  have h4 := check_decodeSatNat (ctx := ctx) (v := lengthParam) (dst := requestedLengthLocal)
    hMem' rfl rfl
  have h5 := check_checkedDec (ctx := ctx) (v := sourceOffsetParam) rfl hDec'
  have h6 := check_checkedDec (ctx := ctx) (v := destinationOffsetParam) rfl hDec'
  have h7 := check_checkedDec (ctx := ctx) (v := lengthParam) rfl hDec'
  have h8 : Fir.Wasm.checkInstructions ctx (some []) tailBody =
      .ok { fallthrough := none, branches := [] } := by
    set_option maxRecDepth 2048 in
    simp only [tailBody, Fir.Wasm.checkInstructions_cons, Fir.Wasm.checkInstructions_nil,
      Fir.Wasm.checkInstruction, checkLoadPhysical, checkStorePhysical,
      hMem', hOom', hAlloc', hCopy', hRel', hRet']
    rfl
  change Fir.Wasm.checkInstructions ctx (some []) copySliceTrusted.body = _
  rw [hBodySplit]
  exact checkInstructions_append h1 (checkInstructions_append h2 (checkInstructions_append h3
    (checkInstructions_append h4 (checkInstructions_append h5 (checkInstructions_append h6
      (checkInstructions_append h7 h8))))))

private theorem flow_fallthrough_none_of_copySliceTrusted {c : Fir.Wasm.CheckContext}
    {flow : Fir.Wasm.Flow}
    (hChk : Fir.Wasm.checkInstructions c (some []) copySliceTrusted.body = .ok flow) :
    flow.fallthrough = none := by
  have hTail : ∀ (p : List Fir.Wasm.Instruction) (t f : List Fir.Wasm.Instruction)
      (s : Option Fir.Wasm.OperandStack) (fl : Fir.Wasm.Flow),
      (∀ (c' : Fir.Wasm.CheckContext) (s' : Option Fir.Wasm.OperandStack) (fl' : Fir.Wasm.Flow),
        Fir.Wasm.checkInstructions c' s' t = .ok fl' → fl'.fallthrough = none) →
      (∀ (c' : Fir.Wasm.CheckContext) (s' : Option Fir.Wasm.OperandStack) (fl' : Fir.Wasm.Flow),
        Fir.Wasm.checkInstructions c' s' f = .ok fl' → fl'.fallthrough = none) →
      Fir.Wasm.checkInstructions c s (p ++ [.ifElse t f]) = .ok fl →
      fl.fallthrough = none := by
    intro p t f
    induction p with
    | nil =>
      intro s fl ht hf h
      obtain ⟨x1, y1, h1, h2, hEq, _⟩ := check_cons h
      rw [Fir.Wasm.checkInstructions_nil] at h2; cases h2
      obtain ⟨_, y, z, _, hy, hz, hOr, _⟩ := ifElse_flow h1
      have hY := ht c _ y hy
      have hZ := hf c _ z hz
      rw [hY, hZ] at hOr
      simp only [Option.isSome_none, Bool.or_self] at hOr
      have hNone1 : x1.fallthrough = none := by
        cases hF : x1.fallthrough with
        | none => rfl
        | some _ => rw [hF] at hOr; simp at hOr
      exact hEq.trans hNone1
    | cons i ps ih =>
      intro s fl ht hf h
      rw [List.cons_append] at h
      obtain ⟨x1, y1, _, h2, hEq, _⟩ := check_cons h
      exact hEq.trans (ih x1.fallthrough y1 ht hf h2)
  have hEndsRet : ∀ (p : List Fir.Wasm.Instruction) (c' : Fir.Wasm.CheckContext)
      (s' : Option Fir.Wasm.OperandStack) (fl' : Fir.Wasm.Flow),
      Fir.Wasm.checkInstructions c' s' (p ++ [.ret]) = .ok fl' → fl'.fallthrough = none := by
    intro p
    induction p with
    | nil =>
      intro c' s' fl' h
      obtain ⟨x1, y1, h1, h2, hEq, _⟩ := check_cons h
      rw [Fir.Wasm.checkInstructions_nil] at h2; cases h2
      have hRet : x1.fallthrough = none := by
        simp only [Fir.Wasm.checkInstruction, bind, Except.bind, pure, Except.pure] at h1
        cases s' with
        | none => cases h1; rfl
        | some st =>
          dsimp only at h1
          split at h1
          · cases h1; rfl
          · cases h1
      exact hEq.trans hRet
    | cons i ps ih =>
      intro c' s' fl' h
      rw [List.cons_append] at h
      obtain ⟨x1, y1, _, h2, hEq, _⟩ := check_cons h
      exact hEq.trans (ih c' x1.fallthrough y1 h2)
  have hSplit : ∃ p t0 f0, copySliceTrusted.body = p ++ [.ifElse (t0 ++ [.ret]) (f0 ++ [.ret])] := by
    refine ⟨[
      .localGet sourceParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sourceSizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet destinationSizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal] ++
      decodeSaturatingNatural32 sourceOffsetParam sourceOffsetLocal ++
      decodeSaturatingNatural32 destinationOffsetParam destinationOffsetLocal ++
      decodeSaturatingNatural32 lengthParam requestedLengthLocal ++
      ResidentRelease.checkedDecrementLocal sourceOffsetParam ++
      ResidentRelease.checkedDecrementLocal destinationOffsetParam ++
      ResidentRelease.checkedDecrementLocal lengthParam ++ [
      .localGet sourceSizeLocal, .localGet sourceOffsetLocal, .i32LtU,
      .ifElse [.localGet destinationParam, .ret] [],
      .localGet sourceSizeLocal, .localGet sourceOffsetLocal, .i32Sub, .localSet availableLocal,
      .localGet availableLocal, .localGet requestedLengthLocal, .i32LtU,
      .ifElse [.localGet availableLocal, .localSet copyLengthLocal]
        [.localGet requestedLengthLocal, .localSet copyLengthLocal],
      .localGet destinationSizeLocal, .localGet destinationOffsetLocal, .i32LtU,
      .ifElse [.localGet destinationSizeLocal, .localSet destinationOffsetLocal] [],
      .localGet destinationOffsetLocal, .localGet copyLengthLocal, .i32Add, .localSet endLocal] ++
      oomWhenTrue [.localGet endLocal, .localGet destinationOffsetLocal, .i32LtU] ++ [
      .localGet destinationSizeLocal, .localSet newSizeLocal,
      .localGet destinationSizeLocal, .localGet endLocal, .i32LtU,
      .ifElse [.localGet endLocal, .localSet newSizeLocal] [],
      .i32Const .uint32 0, .localSet reuseLocal] ++
      selectReusableDestination ++ [
      .localGet reuseLocal,
      .ifElse [] (
        oomWhenTrue [.i32Const .uint32 (u32 maxContainerBytes), .localGet newSizeLocal, .i32LtU] ++ [
        .localGet exactParam, .i32Const .uint8 0, .i32Eq,
        .ifElse (selectDoubledCapacity newSizeLocal newCapacityLocal)
          [.localGet newSizeLocal, .localSet newCapacityLocal]]),
      .localGet reuseLocal],
      [.localGet destinationParam, .i32Const .uint32 0, .i32Add,
       .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
       .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet destinationOffsetLocal, .i32Add,
       .localGet sourceParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet sourceOffsetLocal, .i32Add,
       .localGet copyLengthLocal, .call (.declaration ResidentByteArray.copyBytesName),
       .localGet destinationParam],
      [.localGet newSizeLocal, .localGet newCapacityLocal,
       .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
       .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet destinationSizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
       .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet destinationOffsetLocal, .i32Add,
       .localGet sourceParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet sourceOffsetLocal, .i32Add,
       .localGet copyLengthLocal, .call (.declaration ResidentByteArray.copyBytesName),
       .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
       .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName)],
      ?_⟩
    rfl
  obtain ⟨p, t0, f0, hEq⟩ := hSplit
  rw [hEq] at hChk
  exact hTail p (t0 ++ [.ret]) (f0 ++ [.ret]) (some []) flow (hEndsRet t0) (hEndsRet f0) hChk

private theorem callSignature?_of_closed_mem {m : Fir.Wasm.Module} {f : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hClosed : m.imports = #[])
    (hMem : f ∈ m.functions) :
    m.callSignature? (.declaration f.name) = some f.signature := by
  have hNoDup : (m.functions.toList.map Fir.Wasm.Function.name).Nodup := by
    simpa using (List.nodup_append.mp
      (FirTalos.Concrete.declarationNames_nodup_of_validateModule hValid)).2.1
  unfold Fir.Wasm.Module.callSignature?
  simp only [hClosed, Array.find?_empty]
  cases hFind : m.functions.find? (fun fn => fn.name == f.name) with
  | none =>
    exfalso
    have hAll := Array.find?_eq_none.mp hFind f hMem
    simp at hAll
  | some g =>
    obtain ⟨hPred, i, hi, hEqI, _⟩ := Array.find?_eq_some_iff_getElem.mp hFind
    have hGNm : g.name = f.name := eq_of_beq hPred
    have hGEq : g = f := by
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hMem
      have hIJ : i = j := by
        have hGetEq : (m.functions.toList.map Fir.Wasm.Function.name)[i]'(by simpa using hi) =
            (m.functions.toList.map Fir.Wasm.Function.name)[j]'(by simpa using hj) := by
          simpa [hEqI] using hGNm
        have hFin := (List.nodup_iff_injective_getElem.mp hNoDup)
          (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) hGetEq
        exact Fin.mk.inj hFin
      subst hIJ; exact hEqI.symm
    rw [hGEq]; rfl

private theorem function_same_copySliceTrusted {m : Fir.Wasm.Module} {e : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hClosed : m.imports = #[])
    (hHasMem : m.memory.isSome = true)
    (hMem : e ∈ m.functions)
    (same : Same copySliceTrusted e)
    (hDec : ∃ f ∈ m.functions, f.name = decrementOnceName ∧
      f.signature = { params := #[.tobject, .uint32], results := #[] })
    (hOom : ∃ f ∈ m.functions, f.name = oomTrapName ∧ f.signature = (ResidentAllocator.oomTrapFunction 0).signature)
    (hAlloc : ∃ f ∈ m.functions, f.name = ResidentByteArray.allocateName ∧ f.signature = ResidentByteArray.allocateFunction.signature)
    (hCopy : ∃ f ∈ m.functions, f.name = ResidentByteArray.copyBytesName ∧ f.signature = ResidentByteArray.copyBytesFunction.signature)
    (hRel : ∃ f ∈ m.functions, f.name = ResidentByteArray.releaseConsumedName ∧ f.signature = releaseConsumedTrusted.signature)
    (hRet : ∃ f ∈ m.functions, f.name = ResidentByteArray.retypeObjectName ∧ f.signature = ResidentByteArray.retypeObjectFunction.signature) :
    FirTalos.function m e = FirTalos.function m copySliceTrusted := by
  have hValE := Fir.Wasm.validateFunction_ok_of_validateModule m e hValid (by simpa using hMem)
  obtain ⟨flowE, hChkIdxE⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m e hValE
  have hChkE : Fir.Wasm.checkInstructions
      { module := m, function := e, locals := (e.params ++ e.locals).toList }
      (some []) e.body = .ok flowE :=
    (checkInstructions_same (indexed_same hClosed hValE) (some []) e.body).trans hChkIdxE
  rw [same.body] at hChkE
  have hNoneE : flowE.fallthrough = none := flow_fallthrough_none_of_copySliceTrusted hChkE
  have hLastIf : ∃ t f, copySliceTrusted.body.getLast? = some (.ifElse t f) := ⟨_, _, rfl⟩
  obtain ⟨tL, fL, hLastEq⟩ := hLastIf
  have hTermE : FirTalos.functionTerminal m e = [.unreachable] := by
    unfold FirTalos.functionTerminal
    simp only [same.body, hChkE, hNoneE, Option.isNone_none, ↓reduceIte, hLastEq]
  have hCallOf : ∀ {nm : Name} {sig : Fir.Wasm.Signature},
      (∃ f ∈ m.functions, f.name = nm ∧ f.signature = sig) →
      m.callSignature? (.declaration nm) = some sig := by
    rintro nm sig ⟨f, hf, rfl, rfl⟩
    exact callSignature?_of_closed_mem hValid hClosed hf
  have hChkP := check_copySliceTrusted_of_sigs hHasMem (hCallOf hDec) (hCallOf hOom)
    (hCallOf hAlloc) (hCallOf hCopy) (hCallOf hRel) (hCallOf hRet)
  have hTermP : FirTalos.functionTerminal m copySliceTrusted = [.unreachable] := by
    unfold FirTalos.functionTerminal
    simp only [hChkP, Option.isNone_none, ↓reduceIte, hLastEq]
  exact function_same_of_terminal same (hTermE.trans hTermP.symm)

/-! ## 1. Decoded callee bundle -/

/-- Decoded call indices, Wasm functions, and closure recycler for `ByteArray.copySlice`. -/
structure Decoded (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (g idx decIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx : Nat)
    (gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom : Wasm.Function) : Prop where
  closed : n.imports = []
  mem32 : n.memIs64 = false
  recycler : ClosureRecycler sm n g
  dec : FirTalos.callIndex? sm (.declaration decrementOnceName) = some decIdx
  oom : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  exp : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx
  baAlloc : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx
  alloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  copy : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx
  rel : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx
  recycle : FirTalos.callIndex? sm (.declaration recycleName) = some recIdx
  retype : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx
  adapted : FirTalos.function sm copySliceTrusted = .ok gf
  found : n.funcs[idx]? = some gf
  baAllocAdapted : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc
  baAllocFound : n.funcs[baAllocIdx]? = some gBaAlloc
  expAdapted : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp
  expFound : n.funcs[expIdx]? = some gExp
  copyAdapted : FirTalos.function sm ResidentByteArray.copyBytesFunction = .ok gCopy
  copyFound : n.funcs[copyIdx]? = some gCopy
  relAdapted : FirTalos.function sm releaseConsumedTrusted = .ok gRel
  relFound : n.funcs[relIdx]? = some gRel
  retypeAdapted : FirTalos.function sm ResidentByteArray.retypeObjectFunction = .ok gRetype
  retypeFound : n.funcs[retypeIdx]? = some gRetype
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc
  allocFound : n.funcs[allocIdx]? = some gAlloc
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok gOom
  oomFound : n.funcs[oomIdx]? = some gOom

/-! ## 2. Allocator-OOM trap propagation for `copySliceTrusted` -/

/-- When `newSize ≤ maxContainerBytes`, in-place reuse is disallowed, and the underlying
bump allocator traps with marked OOM (`bOom`) starting from `bDec3`, `copySliceTrusted`
propagates the exact same marked OOM trap (for both `exactW = 0` and `exactW ≠ 0`). -/
theorem copySlice_oom_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx decIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx retIdx : Nat}
    {gf gBaAlloc gExp : Wasm.Function}
    {b bDec1 bDec2 bDec3 bOom : Wasm.Store Unit}
    {src srcOffW dest destOffW lenW exactW flags rc : UInt32}
    {srcSize destSize cap srcOff destOff reqLen : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hDecCall : FirTalos.callIndex? sm (.declaration decrementOnceName) = some decIdx)
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hBaAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm copySliceTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hBaAllocA : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc)
    (hBaAllocF : n.funcs[baAllocIdx]? = some gBaAlloc)
    (hExpA : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hSrcLtMax : srcSize < 0xffffffff) (hDestLtMax : destSize < 0xffffffff)
    (hCapU32 : cap < UInt32.size)
    (hRequiredLeMax : max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ≤
      maxContainerBytes)
    (hInBounds : srcOff ≤ srcSize)
    (hInSrcHdr : src.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hInDestHdrDec : dest.toNat + headerBytes ≤ bDec3.mem.pages * wasmPageBytes)
    (hSrcSz : b.mem.read32 (src + UInt32.ofNat headerAux1Offset) = UInt32.ofNat srcSize)
    (hDestSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat destSize)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNat1 : CanonicalSatNat b.mem srcOffW srcOff)
    (hNat2 : CanonicalSatNat b.mem destOffW destOff)
    (hNat3 : CanonicalSatNat b.mem lenW reqLen)
    (hDec1 : ((1 : UInt32) &&& srcOffW = 1 ∨ srcOffW = 0) ∧ bDec1 = b ∨
      ((1 : UInt32) &&& srcOffW ≠ 1 ∧ srcOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 srcOffW] (fun st' vs => st' = bDec1 ∧ vs = [])))
    (hDec2 : ((1 : UInt32) &&& destOffW = 1 ∨ destOffW = 0) ∧ bDec2 = bDec1 ∨
      ((1 : UInt32) &&& destOffW ≠ 1 ∧ destOffW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec1 [.i32 1, .i32 destOffW] (fun st' vs => st' = bDec2 ∧ vs = [])))
    (hDec3 : ((1 : UInt32) &&& lenW = 1 ∨ lenW = 0) ∧ bDec3 = bDec2 ∨
      ((1 : UInt32) &&& lenW ≠ 1 ∧ lenW ≠ 0 ∧
        Wasm.TerminatesWith {} n decIdx bDec2 [.i32 1, .i32 lenW] (fun st' vs => st' = bDec3 ∧ vs = [])))
    (hFlags : bDec3.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : bDec3.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hNoReuse : cap < max destSize (min destSize destOff + min (srcSize - srcOff) reqLen) ∨
      flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx bDec3
        [.i32 (UInt32.ofNat (align8 (headerBytes +
          (if exactW = 0
           then ResidentByteArray.sharedGrowthCapacity
             (max destSize (min destSize destOff + min (srcSize - srcOff) reqLen))
           else max destSize (min destSize destOff + min (srcSize - srcOff) reqLen)))))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n fIdx b
        ([.i32 exactW, .i32 lenW, .i32 destOffW, .i32 dest, .i32 srcOffW, .i32 src] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 6 := by simp [Wasm.Function.numParams, hSig.1, copySliceTrusted, copySliceFunctionFor]
  have hLoc : gf.locals = List.replicate 16 .i32 := by
    simp [hSig.2.1, copySliceTrusted, copySliceFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hSatSrc : saturateNat32 srcOff = srcOff := by unfold saturateNat32; omega
  set copyLen := min (srcSize - srcOff) reqLen
  set dOff := min destSize destOff
  set endPos := dOff + copyLen
  set newSize := max destSize endPos
  set newCap := if exactW = 0 then ResidentByteArray.sharedGrowthCapacity newSize else newSize
  have hNewSizeLeMax : newSize ≤ maxContainerBytes := hRequiredLeMax
  have hMaxEq : maxContainerBytes = maxImmediatePayload := rfl
  have hNewCapLeMax : newCap ≤ maxImmediatePayload := by
    by_cases hEx : exactW = 0
    · simp only [newCap, hEx, ↓reduceIte]; exact Nat.min_le_right _ _
    · simp only [newCap, hEx, ↓reduceIte]; rw [← hMaxEq]; exact hNewSizeLeMax
  have hSizeLeCap : newSize ≤ newCap := by
    by_cases hEx : exactW = 0
    · simp only [newCap, hEx, ↓reduceIte]; exact Nat.le_min.mpr ⟨by omega, hNewSizeLeMax⟩
    · simp only [newCap, hEx, ↓reduceIte]; exact Nat.le_refl _
  have hBaOom := byteArrayAllocate_oom_alloc_runs (tail := [])
    (size := newSize) (cap := newCap)
    hClosed hOomCall hExpCall hAllocCall hBaAllocA hBaAllocF hExpA hExpF
    hSizeLeCap hNewCapLeMax hAllocOom
  have hNewSizeU32 : newSize < UInt32.size := by
    have hMaxU : maxContainerBytes < UInt32.size := by unfold maxContainerBytes; decide
    omega
  have hNewCapU32 : (if exactW = 0 then 2 * newSize else newSize) < UInt32.size := by
    have hDouble := FirTalos.Binary.ByteArrayTail.doubledRequired_lt_u32 newSize hNewSizeLeMax
    by_cases hEx : exactW = 0
    · simpa [hEx] using hDouble
    · simpa [hEx] using hNewSizeU32
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [copySliceTrusted_body hDecCall hOomCall hBaAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 exactW, Wasm.Value.i32 lenW, Wasm.Value.i32 destOffW,
      Wasm.Value.i32 dest, Wasm.Value.i32 srcOffW, Wasm.Value.i32 src] ++ tail).take gf.numParams).reverse =
      { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.append_assoc]
  refine wp_copySlice_prefix hInSrcHdr hInDestHdr hSrcSz hDestSz hCap hNat1 hNat2 hNat3 hDec1 hDec2 hDec3 ?_
  have hNotOob : ¬ (UInt32.ofNat srcSize < UInt32.ofNat srcOff) := by
    change ¬ ((UInt32.ofNat srcSize).toNat < (UInt32.ofNat srcOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hAvail : UInt32.ofNat srcSize - UInt32.ofNat srcOff = UInt32.ofNat (srcSize - srcOff) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  rw [hSatSrc]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
    show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNotOob, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  have hCopyLenSet : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 7, .localGet 10, .sub, .localSet 14,
          .localGet 14, .localGet 12, .ltU,
          .iff 0 0 [.localGet 14, .localSet 13] [.localGet 12, .localSet 13]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, hAvail,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (7 < 6) by decide, show 7 < 6 + 16 by decide,
      show ¬ (10 < 6) by decide, show 10 < 6 + 16 by decide,
      show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
      show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
      show 7 - 6 = 1 by decide, show 10 - 6 = 4 by decide,
      show 12 - 6 = 6 by decide, show 14 - 6 = 8 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hAvLt : srcSize - srcOff < saturateNat32 reqLen
    · have hLt : UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen) := by
        change (UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : srcSize - srcOff = copyLen := by unfold saturateNat32 at hAvLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
        show ¬ (14 < 6) by decide, show 14 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 13 - 6 = 7 by decide, show 14 - 6 = 8 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat (srcSize - srcOff) < UInt32.ofNat (saturateNat32 reqLen)) := by
        change ¬ ((UInt32.ofNat (srcSize - srcOff)).toNat < (UInt32.ofNat (saturateNat32 reqLen)).toNat)
        unfold saturateNat32 at hAvLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 reqLen = copyLen := by unfold saturateNat32 at hAvLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (12 < 6) by decide, show 12 < 6 + 16 by decide,
        show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 12 - 6 = 6 by decide, show 13 - 6 = 7 by decide]
      rw [← hEq] at hN; exact hN
  refine hCopyLenSet _ _ ?_
  have hDOffStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.localGet 8, .localGet 11, .ltU, .iff 0 0 [.localGet 8, .localSet 11] []] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat (saturateNat32 destOff)),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
      show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
    apply Wasm.wp_iff_cons rfl
    by_cases hDLt : destSize < saturateNat32 destOff
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff) := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = dOff := by unfold saturateNat32 at hDLt; omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
        show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 8 - 6 = 2 by decide, show 11 - 6 = 5 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat (saturateNat32 destOff)) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat (saturateNat32 destOff)).toNat)
        unfold saturateNat32 at hDLt ⊢
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : saturateNat32 destOff = dOff := by unfold saturateNat32 at hDLt ⊢; omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hDOffStep _ _ ?_
  have hAddEnd : UInt32.ofNat copyLen + UInt32.ofNat dOff = UInt32.ofNat endPos := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOvEnd : ¬ (UInt32.ofNat endPos < UInt32.ofNat dOff) := by
    change ¬ ((UInt32.ofNat endPos).toNat < (UInt32.ofNat dOff).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, hAddEnd,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil,
    show ¬ (11 < 6) by decide, show 11 < 6 + 16 by decide,
    show ¬ (13 < 6) by decide, show 13 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 11 - 6 = 5 by decide, show 13 - 6 = 7 by decide, show 15 - 6 = 9 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOvEnd, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show ¬ (8 < 6) by decide, show 8 < 6 + 16 by decide,
    show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 8 - 6 = 2 by decide, show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
  have hNewSzStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n (.iff 0 0 [.localGet 15, .localSet 16] [] :: r') Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat destSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [.i32 (if UInt32.ofNat destSize < UInt32.ofNat endPos then 1 else 0)] } {} := by
    intro Q' r' hN
    apply Wasm.wp_iff_cons rfl
    by_cases hGrow : destSize < endPos
    · have hLt : UInt32.ofNat destSize < UInt32.ofNat endPos := by
        change (UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : endPos = newSize := by omega
      rw [ite_eq_left (by simp only [hLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (15 < 6) by decide, show 15 < 6 + 16 by decide,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 15 - 6 = 9 by decide, show 16 - 6 = 10 by decide]
      rw [← hEq] at hN; exact hN
    · have hNotLt : ¬ (UInt32.ofNat destSize < UInt32.ofNat endPos) := by
        change ¬ ((UInt32.ofNat destSize).toNat < (UInt32.ofNat endPos).toNat)
        rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
      have hEq : destSize = newSize := by omega
      rw [ite_eq_right (by simp only [hNotLt, ↓reduceIte]; decide)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
      rw [← hEq] at hN; exact hN
  refine hNewSzStep _ _ ?_
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil, show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, show 18 - 6 = 12 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInDestHdrDec hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' hNewSizeU32]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  have hNewCapStep : ∀ (Q' : Wasm.Assertion Unit) (r' : Wasm.Program),
      Wasm.wp n r' Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 (UInt32.ofNat newCap), .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n
        ([.const (UInt32.ofNat maxContainerBytes),
          .localGet 16, .ltU, .iff 0 0 [.call oomIdx] [],
          .localGet 5, .const 0, .eq,
          .iff 0 0 (adaptedSelectDoubledCapacity copySliceTrusted oomIdx)
            [.localGet 16, .localSet 17]] ++ r')
        Q' bDec3
        { params := [.i32 src, .i32 srcOffW, .i32 dest, .i32 destOffW, .i32 lenW, .i32 exactW],
          locals := [.i32 0, .i32 (UInt32.ofNat srcSize), .i32 (UInt32.ofNat destSize), .i32 (UInt32.ofNat cap),
            .i32 (UInt32.ofNat srcOff), .i32 (UInt32.ofNat dOff),
            .i32 (UInt32.ofNat (saturateNat32 reqLen)),
            .i32 (UInt32.ofNat copyLen), .i32 (UInt32.ofNat (srcSize - srcOff)),
            .i32 (UInt32.ofNat endPos), .i32 (UInt32.ofNat newSize),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
          values := [] } {} := by
    intro Q' r' hN
    have hNoReqOom : ¬ (UInt32.ofNat maxContainerBytes < UInt32.ofNat newSize) := by
      change ¬ (UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat newSize).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
        UInt32.toNat_ofNat_of_lt' hNewSizeU32]
      omega
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_ltU_cons, List.length_cons, List.length_nil, List.cons_append,
      show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 16 - 6 = 10 by decide]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
    rw [Wasm.wp_nil]; dsimp only
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
      Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show 5 < 6 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    by_cases hEx : exactW = 0
    · have hNC : newCap = ResidentByteArray.sharedGrowthCapacity newSize := by simp [newCap, hEx]
      have hDblU32 : 2 * newSize < UInt32.size := by simpa [hEx] using hNewCapU32
      have hDbl : UInt32.ofNat newSize + UInt32.ofNat newSize = UInt32.ofNat (2 * newSize) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' hNewSizeU32,
          UInt32.toNat_ofNat_of_lt' hDblU32, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hEx, ite_eq_left (by decide)]
      rw [adaptedSelectDoubledCapacity_copySlice]
      simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        show 16 - 6 = 10 by decide]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
      rw [Wasm.wp_nil]; dsimp only
      simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
        Wasm.Locals.get, Wasm.wp_add_cons, hDbl, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_const_cons, Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
        show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
      apply Wasm.wp_iff_cons rfl
      by_cases hClamp : maxContainerBytes < 2 * newSize
      · have hClamp32 : UInt32.ofNat maxContainerBytes < UInt32.ofNat (2 * newSize) := by
          change (UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat (2 * newSize)).toNat
          rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
            UInt32.toNat_ofNat_of_lt' hDblU32]
          exact hClamp
        have hEqNC : maxContainerBytes = newCap := by
          rw [hNC]; exact (FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_max newSize hClamp).symm
        rw [ite_eq_left (by simp only [hClamp32, ↓reduceIte]; decide)]
        simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_nil,
          List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
          show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
          List.set_cons_zero, List.set_cons_succ, show 17 - 6 = 11 by decide]
        rw [← hEqNC] at hN; simpa only [hEx] using hN
      · have hNoClamp32 : ¬ (UInt32.ofNat maxContainerBytes < UInt32.ofNat (2 * newSize)) := by
          change ¬ ((UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat (2 * newSize)).toNat)
          rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
            UInt32.toNat_ofNat_of_lt' hDblU32]
          omega
        have hEqNC : 2 * newSize = newCap := by
          rw [hNC]; exact (Nat.min_eq_left (Nat.le_of_not_lt hClamp)).symm
        rw [ite_eq_right (by simp only [hNoClamp32, ↓reduceIte]; decide)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
        rw [← hEqNC] at hN; simpa only [hEx] using hN
    · have hNC : newCap = newSize := by simp [newCap, hEx]
      rw [ite_eq_right (by simp only [hEx, ↓reduceIte]; decide)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
        Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, List.length_cons, List.length_nil,
        show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
        show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
        show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
      rw [hNC] at hN; exact hN
  refine hNewCapStep _ _ ?_
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil,
    show ¬ (18 < 6) by decide, show 18 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 18 - 6 = 12 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil,
    show ¬ (16 < 6) by decide, show 16 < 6 + 16 by decide,
    show ¬ (17 < 6) by decide, show 17 < 6 + 16 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    show 16 - 6 = 10 by decide, show 17 - 6 = 11 by decide]
  exact wp_call_trap hBaOom rfl

/-! ## 3. Observing a typed `ByteArray.copySlice` call -/

/-- Live source/resident witness recovered from a typed `ByteArray.copySlice` call. -/
structure ObservedCopySlice (tables : ClosureTables) (s : MemoryState)
    (srcAddr srcOffW dstAddr dstOffW lenW exactW : Word32)
    (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat) (exact : UInt8) : Prop where
  exactWord : exactW = Word32.ofUInt8 exact
  witness : ∃ (h : Spec.Heap .bits32) (am : AddrMap)
      (lSrc lDst : Spec.Location) (cSrc cDst : Spec.HeapCell .bits32)
      (v1 v3 v4 : Spec.Value .bits32) (ct1 ct3 ct4 : Content),
    MemRel true tables h s am ∧
    h[lSrc]? = some cSrc ∧ cSrc.live = true ∧ cSrc.object = .byteArray src ∧ am lSrc = some srcAddr ∧
    h[lDst]? = some cDst ∧ cDst.live = true ∧ cDst.object = .byteArray dst ∧ am lDst = some dstAddr ∧
    content h v1 = some ct1 ∧ (Leaf.read ct1 : Option Nat) = some srcOff ∧ SpecValueRel am (.word32 srcOffW) v1 ∧
    content h v3 = some ct3 ∧ (Leaf.read ct3 : Option Nat) = some dstOff ∧ SpecValueRel am (.word32 dstOffW) v3 ∧
    content h v4 = some ct4 ∧ (Leaf.read ct4 : Option Nat) = some len ∧ SpecValueRel am (.word32 lenW) v4

/-- Recover the live source/dest `ByteArray` cells, the three `Nat` witnesses, and the
`exact` flag from a non-refusing typed `ByteArray.copySlice` host call. -/
theorem observe_copySlice_of_typed {m : Spec.Module} {tables : ClosureTables}
    {srcAddr srcOffW dstAddr dstOffW lenW exactW : Word32} {s : MemoryState} {w : Nat}
    {reply : TargetReply}
    (typed : TypedCall m tables ``ByteArray.copySlice
      #[.word32 srcAddr, .word32 srcOffW, .word32 dstAddr, .word32 dstOffW, .word32 lenW, .word32 exactW] s)
    (host : byteArrayCopySliceHostIn m ``ByteArray.copySlice
      #[.word32 srcAddr, .word32 srcOffW, .word32 dstAddr, .word32 dstOffW, .word32 lenW, .word32 exactW] s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    ∃ src srcOff dst dstOff len exact,
      ObservedCopySlice tables s srcAddr srcOffW dstAddr dstOffW lenW exactW src srcOff dst dstOff len exact ∧
      byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact s w = reply := by
  obtain ⟨_, dHost, p0, p1, p2, p3, p4, p5, a0, a1, a2, a3, a4, a5,
    c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact,
    foundHost, _, _, hArgsHost, _, _, _, _, _, _, _,
    hContAt, hR0, hR1, hR2, hR3, hR4, hR5, _, hReply⟩ :=
    byteArrayCopySliceHostIn_inv host nonrefuse
  have hL0 := List.cons.inj hArgsHost
  have hL1 := List.cons.inj hL0.2
  have hL2 := List.cons.inj hL1.2
  have hL3 := List.cons.inj hL2.2
  have hL4 := List.cons.inj hL3.2
  have hL5 := List.cons.inj hL4.2
  rcases ConcreteValue.word32.inj hL0.1 with rfl
  rcases ConcreteValue.word32.inj hL1.1 with rfl
  rcases ConcreteValue.word32.inj hL2.1 with rfl
  rcases ConcreteValue.word32.inj hL3.1 with rfl
  rcases ConcreteValue.word32.inj hL4.1 with rfl
  rcases hL5.1 with rfl
  obtain ⟨q, h, am, hQName, wf, _, live, mem, vals⟩ := typed
  obtain ⟨_, d, found, _, params, _, _, _, _, bound⟩ := wf
  rw [← hQName] at found
  cases Option.some.inj (foundHost.symm.trans found)
  obtain ⟨same, _⟩ := arguments_eq mem.1 (fun _ hm => LiveArgs.value live hm) bound vals
  have hQSize : q.args.size = 6 := by simpa using vals.1.symm
  obtain ⟨v0, v1, v2, v3, v4, v5, hArgs⟩ :
      ∃ v0 v1 v2 v3 v4 v5, q.args = #[v0, v1, v2, v3, v4, v5] := by
    rcases eq : q.args with ⟨ls⟩
    rw [eq] at hQSize
    match ls, hQSize with
    | [v0, v1, v2, v3, v4, v5], _ => exact ⟨v0, v1, v2, v3, v4, v5, rfl⟩
  have hContents : contents h q.args = some [c0, c1, c2, c3, c4, c5] := by
    rw [← same, params]; exact hContAt
  have hContAll : content h v0 = some c0 ∧ content h v1 = some c1 ∧ content h v2 = some c2 ∧
      content h v3 = some c3 ∧ content h v4 = some c4 ∧ content h v5 = some c5 := by
    rw [hArgs] at hContents
    change ([v0, v1, v2, v3, v4, v5]).mapM (content h) = some [c0, c1, c2, c3, c4, c5] at hContents
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at hContents
    obtain ⟨y0, hy0, _, ⟨y1, hy1, _, ⟨y2, hy2, _, ⟨y3, hy3, _, ⟨y4, hy4, _, ⟨y5, hy5, _, _, rfl, _⟩,
      rfl, _⟩, rfl, _⟩, rfl, _⟩, rfl, _⟩, rfl, hEq⟩ := hContents
    rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩
  have hVal0 : SpecValueRel am (.word32 srcAddr) v0 := by
    simpa [hArgs] using vals.2 0 (by simp) (by rw [hArgs]; simp)
  have hVal1 : SpecValueRel am (.word32 srcOffW) v1 := by
    simpa [hArgs] using vals.2 1 (by simp) (by rw [hArgs]; simp)
  have hVal2 : SpecValueRel am (.word32 dstAddr) v2 := by
    simpa [hArgs] using vals.2 2 (by simp) (by rw [hArgs]; simp)
  have hVal3 : SpecValueRel am (.word32 dstOffW) v3 := by
    simpa [hArgs] using vals.2 3 (by simp) (by rw [hArgs]; simp)
  have hVal4 : SpecValueRel am (.word32 lenW) v4 := by
    simpa [hArgs] using vals.2 4 (by simp) (by rw [hArgs]; simp)
  have hVal5 : SpecValueRel am (.word32 exactW) v5 := by
    simpa [hArgs] using vals.2 5 (by simp) (by rw [hArgs]; simp)
  have hLive0 : LiveValue h v0 := LiveArgs.value live (by rw [hArgs]; simp)
  have hLive2 : LiveValue h v2 := LiveArgs.value live (by rw [hArgs]; simp)
  have hExactWord : exactW = Word32.ofUInt8 exact := by
    cases hVal5 with
    | uint8 u =>
      have hC5 := hContAll.2.2.2.2.2
      simp [content] at hC5; subst hC5
      simp [Leaf.read] at hR5; subst hR5; rfl
    | tagged _ _ | erased | uint16 _ | uint32 _ | usize _ =>
      have hC5 := hContAll.2.2.2.2.2
      simp [content] at hC5; subst hC5; simp [Leaf.read] at hR5
    | heap l5 _ _ _ =>
      have hC5 := hContAll.2.2.2.2.2
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hC5
      obtain ⟨cell5, _, hObj5⟩ := hC5
      cases hL : cell5.live <;> simp [hL] at hObj5
      cases hLf : isLeaf cell5.object <;> simp [hLf] at hObj5
      subst hObj5
      cases cell5.object <;> simp [Leaf.read] at hR5
  have getBA : ∀ {addr : Word32} {v : Spec.Value .bits32} {c : Content} {ba : ByteArray},
      SpecValueRel am (.word32 addr) v → LiveValue h v →
      content h v = some c → (Leaf.read c : Option ByteArray) = some ba →
      ∃ l cell, h[l]? = some cell ∧ cell.live = true ∧ cell.object = .byteArray ba ∧ am l = some addr := by
    intro addr v c ba hV hL hC hR
    cases hV with
    | heap l _ hMap _ =>
      obtain ⟨cell, cellAt, alive⟩ := hL l rfl
      simp only [content, cellAt, Option.bind_eq_bind, Option.bind_some, alive, Bool.true_and] at hC
      cases hObj : cell.object with
      | byteArray ba' =>
        simp [hObj, isLeaf] at hC; subst hC
        simp [Leaf.read] at hR; subst hR
        exact ⟨l, cell, cellAt, alive, hObj, hMap⟩
      | boxed _ | string _ | natural _ | integer _ =>
        simp [hObj, isLeaf] at hC; subst hC; simp [Leaf.read] at hR
      | _ => simp [hObj, isLeaf] at hC
    | tagged _ _ | erased | uint8 _ | uint16 _ | uint32 _ | usize _ =>
      simp [content] at hC; subst hC; simp [Leaf.read] at hR
  obtain ⟨lSrc, cSrc, hSrcAt, hSrcLive, hSrcObj, hSrcMap⟩ := getBA hVal0 hLive0 hContAll.1 hR0
  obtain ⟨lDst, cDst, hDstAt, hDstLive, hDstObj, hDstMap⟩ := getBA hVal2 hLive2 hContAll.2.2.1 hR2
  exact ⟨src, srcOff, dst, dstOff, len, exact,
    ⟨hExactWord, h, am, lSrc, lDst, cSrc, cDst, v1, v3, v4, c1, c3, c4, mem,
      hSrcAt, hSrcLive, hSrcObj, hSrcMap, hDstAt, hDstLive, hDstObj, hDstMap,
      hContAll.2.1, hR1, hVal1, hContAll.2.2.2.1, hR3, hVal3, hContAll.2.2.2.2.1, hR4, hVal4⟩,
    hReply⟩

/-! ## 4. Main `CallStepAt` theorem -/

/-- Generalization of `JointOwned.CallStep` allowing a helper that releases owned
arguments before an OOM check to trap at `setFrontierStore bDec g oomFrontierMark`
for a store `bDec` related to `replaceHeap a sDec`. -/
def CallStepAt {V : Type} (n : Wasm.Module) (i g : Nat) (R : Store Host → Store Unit → Prop)
    (view : Store Unit → V) (cut : Store Unit → Prop) (a : Store Host) (b : Store Unit)
    (vs tail : List Value) (reply : TargetReply) : Prop :=
  (∃ x t b', reply = .ok x t a.host.runtime.world none ∧ R (replaceHeap a t) b' ∧
    TerminatesWith {} n i b vs fun final out => final = b' ∧ out = physicalOfLane x.toLaneValue :: tail) ∨
  (∃ sDec bDec, R (replaceHeap a sDec) bDec ∧
    (∃ N, ∀ fuel ≥ N, Wasm.run fuel n i b vs {} = .Trap (setFrontierStore bDec g oomFrontierMark) "unreachable") ∧
    view (setFrontierStore bDec g oomFrontierMark) = view b ∧
    ∀ x t w r, reply = .ok x t w r →
      ((t.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨ cut (setFrontierStore b g oomFrontierMark)) →
      cut (setFrontierStore b g oomFrontierMark))

private theorem setHeap_clearFailure_eq_replaceHeap (a : Store Host) (t : MemoryState) :
    setHeap (clearFailure a) t t.released = replaceHeap a t := by
  cases a with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
    cases host with
    | mk rt _ _ =>
      cases rt with
      | mk _ _ _ => rfl

private theorem replaceHeap_replaceHeap (a : Store Host) (s1 s2 : MemoryState) :
    replaceHeap (replaceHeap a s1) s2 = replaceHeap a s2 := by
  cases a with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
    cases host with
    | mk rt _ _ =>
      cases rt with
      | mk _ _ _ => rfl

private theorem replaceHeap_clean (a : Store Host) (s : MemoryState) :
    (replaceHeap a s).host.failure? = none := rfl

private theorem ba_cell_untouched_by_nat_release {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {c : Content} {n : Nat}
    {lBA : Spec.Location} {cBA : Spec.HeapCell .bits32} {ba : ByteArray}
    (hCont : content h v = some c) (hNat : (Leaf.read c : Option Nat) = some n)
    (hBA : h[lBA]? = some cBA) (hObjBA : cBA.object = .byteArray ba)
    (hStep : releaseAll h v.loc?.toList = .ok h') :
    h'[lBA]? = some cBA := by
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | object r =>
    cases r with
    | tagged _ _ =>
      simp only [Spec.Value.loc?, Option.toList_none, releaseAll, List.foldlM_nil] at hStep
      cases hStep; exact hBA
    | heap l =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont
      obtain ⟨cell, hCell, hOk⟩ := hCont
      split at hOk
      · next liveLeaf =>
        have hcEq := Option.some.inj hOk; subst hcEq
        cases hObj : cell.object with
        | natural m =>
          have hNe : lBA ≠ l := by
            intro hEq; subst hEq; cases Option.some.inj (hBA.symm.trans hCell)
            rw [hObjBA] at hObj; cases hObj
          have hNoF : cell.object.fields = #[] := by rw [hObj]; rfl
          simp only [Spec.Value.loc?, Option.toList_some] at hStep
          rw [releaseAll_cons hCell hNoF] at hStep
          cases hD : drop cell with
          | none => rw [hD] at hStep; cases hStep
          | some d =>
            rw [hD] at hStep; simp only [releaseAll, List.foldlM_nil] at hStep; cases hStep
            rw [Array.getElem?_setIfInBounds_ne (Ne.symm hNe)]; exact hBA
        | _ => rw [hObj] at hNat; simp [Leaf.read] at hNat
      · cases hOk

private theorem nat_content_preserved_by_nat_release {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {c : Content} {n : Nat}
    (hCont : content h v = some c) (hNat : (Leaf.read c : Option Nat) = some n)
    (hNext : ∃ h'', releaseAll h' v.loc?.toList = .ok h'')
    (hStep : ∀ (l : Spec.Location) (cell : Spec.HeapCell .bits32), h[l]? = some cell →
      h'[l]? = some cell ∨ ∃ (cell' : Spec.HeapCell .bits32), h'[l]? = some cell' ∧ cell'.object = cell.object) :
    content h' v = some c := by
  cases v with
  | erased | scalar _ => simp [content] at hCont ⊢; exact hCont
  | object r =>
    cases r with
    | tagged _ _ => exact hCont
    | heap l =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont ⊢
      obtain ⟨cell, hCell, hOk⟩ := hCont
      split at hOk
      · next liveLeaf =>
        have hLeaf : isLeaf cell.object = true := (Bool.and_eq_true_iff.mp liveLeaf).2
        have hcEq := Option.some.inj hOk; subst hcEq
        obtain ⟨h'', hRA⟩ := hNext
        simp only [Spec.Value.loc?, Option.toList_some] at hRA
        rcases hStep l cell hCell with hSame | ⟨cell', hAt', hObj'⟩
        · exact ⟨cell, hSame, by simp [liveLeaf]⟩
        · have hLive' : cell'.live = true := by
            unfold releaseAll at hRA
            rw [List.foldlM_cons] at hRA
            cases hR : Spec.release h' (.object (.heap l)) with
            | error _ => rw [hR] at hRA; cases hRA
            | ok h2 =>
              have hNoF : cell'.object.fields = #[] := by
                rw [hObj']; exact isLeaf_fields hLeaf
              rw [release_leaf hAt' hNoF] at hR
              unfold drop at hR
              cases hL' : cell'.live with
              | true => rfl
              | false => simp [hL'] at hR
          exact ⟨cell', hAt', by simp [hLive', hObj', hLeaf]⟩
      · cases hOk

private theorem releaseAll_step_obj {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {c : Content} {n : Nat}
    (hCont : content h v = some c) (hNat : (Leaf.read c : Option Nat) = some n)
    (hStep : releaseAll h v.loc?.toList = .ok h') :
    ∀ (l : Spec.Location) (cell : Spec.HeapCell .bits32), h[l]? = some cell →
      h'[l]? = some cell ∨ ∃ (cell' : Spec.HeapCell .bits32), h'[l]? = some cell' ∧ cell'.object = cell.object := by
  intro l cell hAt
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | object r =>
    cases r with
    | tagged _ _ =>
      simp only [Spec.Value.loc?, Option.toList_none, releaseAll, List.foldlM_nil] at hStep
      cases hStep; exact .inl hAt
    | heap l0 =>
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont
      obtain ⟨cell0, hCell0, hOk⟩ := hCont
      split at hOk
      · next liveLeaf =>
        have hLive0 : cell0.live = true := (Bool.and_eq_true_iff.mp liveLeaf).1
        have hLeaf0 : isLeaf cell0.object = true := (Bool.and_eq_true_iff.mp liveLeaf).2
        have hNoF : cell0.object.fields = #[] := isLeaf_fields hLeaf0
        simp only [Spec.Value.loc?, Option.toList_some] at hStep
        rw [releaseAll_cons hCell0 hNoF] at hStep
        cases hD : drop cell0 with
        | none => rw [hD] at hStep; cases hStep
        | some d =>
          rw [hD] at hStep; simp only [releaseAll, List.foldlM_nil] at hStep; cases hStep
          by_cases hEq : l = l0
          · subst hEq
            cases Option.some.inj (hAt.symm.trans hCell0)
            have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hCell0).1
            have hObjD : d.object = cell.object := by
              unfold drop at hD
              simp only [hLive0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hD
              split at hD
              · cases hD; rfl
              · split at hD
                · cases hD
                · split at hD
                  · cases hD; rfl
                  · cases hD; rfl
            exact .inr ⟨d, by rw [Array.getElem?_setIfInBounds_self, ite_eq_left hLt], hObjD⟩
          · exact .inl (by rw [Array.getElem?_setIfInBounds_ne (Ne.symm hEq)]; exact hAt)
      · cases hOk

/-- Complete `CallStepAt` for `ByteArray.copySlice`: matches `byteArrayCopySliceReply`
across out-of-bounds, oversized required-size OOM, exclusive in-place reuse (including
`src = dest` overlap), grow/copy + release + retype (`exact = 0` and `exact ≠ 0`),
and allocator OOM. -/
theorem step {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx decIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx : Nat}
    {gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit}
    {srcAddr srcOffW dstAddr dstOffW lenW exactW : Word32} {tail : List Wasm.Value}
    {tables : ClosureTables}
    {src : ByteArray} {srcOff : Nat} {dst : ByteArray} {dstOff len : Nat} {exact : UInt8}
    (code : Decoded sm n g idx decIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx
      gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom)
    (releases : Releases n decIdx g tables.descriptors)
    (alloc : Allocating n R view full ends start g)
    (writing : Writing R ends start g)
    (clean : a.host.failure? = none)
    (hViewReplace : ∀ {a0 b0 t b1}, R a0 b0 → R (replaceHeap a0 t) b1 → view b1 = view b0)
    (rel : R a b)
    (obs : ObservedCopySlice tables a.host.runtime.heap srcAddr srcOffW dstAddr dstOffW lenW exactW
      src srcOff dst dstOff len exact)
    (accepted : ∀ reason,
      byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
        a.host.runtime.heap a.host.runtime.world ≠ .refuse reason) :
    CallStepAt n idx g R view cut a b
      ([.i32 (UInt32.ofNat exactW.value), .i32 (UInt32.ofNat lenW.value),
        .i32 (UInt32.ofNat dstOffW.value), .i32 (UInt32.ofNat dstAddr.value),
        .i32 (UInt32.ofNat srcOffW.value), .i32 (UInt32.ofNat srcAddr.value)] ++ tail) tail
      (byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
        a.host.runtime.heap a.host.runtime.world) := by
  set s := a.host.runtime.heap
  set srcW : UInt32 := UInt32.ofNat srcAddr.value
  set srcOffU : UInt32 := UInt32.ofNat srcOffW.value
  set dstW : UInt32 := UInt32.ofNat dstAddr.value
  set dstOffU : UInt32 := UInt32.ofNat dstOffW.value
  set lenU : UInt32 := UInt32.ofNat lenW.value
  set exactU : UInt32 := UInt32.ofNat exactW.value
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hMaxEq : maxContainerBytes = maxImmediatePayload := rfl
  have hMaxVal : maxContainerBytes = 2147483647 := rfl
  have hExactU : exactU = exact.toUInt32 := by
    change UInt32.ofNat exactW.value = exact.toUInt32
    rw [obs.exactWord]
    apply UInt32.toNat_inj.mp
    have hVal : (Word32.ofUInt8 exact).value = exact.toNat := rfl
    have hLt : exact.toNat < UInt32.size := by have := UInt8.toNat_lt exact; omega
    rw [hVal, UInt32.toNat_ofNat_of_lt' hLt]
    rfl
  have hExactZeroIff : (exactU = 0) ↔ ((exact != 0) = false) := by
    rw [hExactU]
    constructor
    · intro h
      have h0 : exact.toNat = 0 := by
        have hN := congrArg UInt32.toNat h
        have hL : exact.toUInt32.toNat = exact.toNat := rfl
        have hR : (0 : UInt32).toNat = 0 := rfl
        exact hL.symm.trans (hN.trans hR)
      have hE0 : exact = 0 := UInt8.toNat_inj.mp h0
      rw [hE0]; rfl
    · intro h
      have hE0 : exact = 0 := by
        cases hEq : (exact == 0) with
        | true => exact eq_of_beq hEq
        | false => simp [bne, hEq] at h
      rw [hE0]; rfl
  obtain ⟨h, am, lSrc, lDst, cSrc, cDst, v1, v3, v4, ct1, ct3, ct4, mem,
    hSrcAt, hSrcLive, hSrcObj, hSrcMap, hDstAt, hDstLive, hDstObj, hDstMap,
    hC1, hN1, hV1, hC3, hN3, hV3, hC4, hN4, hV4⟩ := obs.witness
  -- Step 0: Recover initial header reads & `CanonicalSatNat` witnesses in `b`
  have sv0 := alloc.store rel
  obtain ⟨u0, hRelU0, hMirU0⟩ := sv0.memory
  have hNat1 := canonicalSatNat_of_memRel rfl sv0 alloc.startBase mem hC1 hN1 hV1
  have hNat2 := canonicalSatNat_of_memRel rfl sv0 alloc.startBase mem hC3 hN3 hV3
  have hNat3 := canonicalSatNat_of_memRel rfl sv0 alloc.startBase mem hC4 hN4 hV4
  obtain ⟨hdrSrc0, hReadSrc0, hLimSrc0, _, hObjRelSrc0⟩ := mem.1.at_live hSrcAt hSrcLive hSrcMap
  obtain ⟨hdrDst0, hReadDst0, hLimDst0, _, hObjRelDst0⟩ := mem.1.at_live hDstAt hDstLive hDstMap
  simp only [ObjectRel, hSrcObj] at hObjRelSrc0
  simp only [ObjectRel, hDstObj] at hObjRelDst0
  obtain ⟨_, _, hSrcSz0, hSrcSzLeCap0, hSrcCapMax0, _, hSrcAllocFits0, _⟩ := hObjRelSrc0
  obtain ⟨_, _, hDstSz0, hDstSzLeCap0, hDstCapMax0, _, hDstAllocFits0, _⟩ := hObjRelDst0
  have hExactSrc0 := (mem.2.headers.header lSrc cSrc srcAddr hdrSrc0 hSrcAt hSrcLive hSrcMap hReadSrc0).2.1
  have hExactDst0 := (mem.2.headers.header lDst cDst dstAddr hdrDst0 hDstAt hDstLive hDstMap hReadDst0).2.1
  have hApartSrc0 : ∀ blk ∈ s.released, Apart blk ⟨srcAddr, hdrSrc0.allocationBytes.toNat⟩ :=
    fun blk hBlk => mem.2.blocks.live blk hBlk lSrc cSrc srcAddr hdrSrc0 hSrcAt hSrcLive hSrcMap hReadSrc0
  have hApartDst0 : ∀ blk ∈ s.released, Apart blk ⟨dstAddr, hdrDst0.allocationBytes.toNat⟩ :=
    fun blk hBlk => mem.2.blocks.live blk hBlk lDst cDst dstAddr hdrDst0 hDstAt hDstLive hDstMap hReadDst0
  have hFactsSrc0 := MemoryState.PrefixExtension.readLiveHeader_facts s srcAddr hdrSrc0 hReadSrc0
  have hFactsDst0 := MemoryState.PrefixExtension.readLiveHeader_facts s dstAddr hdrDst0 hReadDst0
  have hSrcNat : srcW.toNat = srcAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using srcAddr.isLt)
  have hDstNat : dstW.toNat = dstAddr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using dstAddr.isLt)
  have hRegSrc0 : ClosureRegion s srcAddr hdrSrc0 :=
    ⟨hReadSrc0, hExactSrc0, hLimSrc0, fun blk hBlk => (hApartSrc0 blk hBlk).symm⟩
  have hRegDst0 : ClosureRegion s dstAddr hdrDst0 :=
    ⟨hReadDst0, hExactDst0, hLimDst0, fun blk hBlk => (hApartDst0 blk hBlk).symm⟩
  obtain ⟨_, hExactSrcU0⟩ := hRegSrc0.mirrored hMirU0
  obtain ⟨_, hExactDstU0⟩ := hRegDst0.mirrored hMirU0
  have hCurU0 : u0.heapCursor = s.heapCursor := hMirU0.cursor
  have hHdrBoundSrc0 : srcAddr.value + headerBytes ≤ u0.memory.size := by
    have := hMirU0.frontier.cursorInBounds; have := hFactsSrc0.2.2.2.1; omega
  have hHdrBoundDst0 : dstAddr.value + headerBytes ≤ u0.memory.size := by
    have := hMirU0.frontier.cursorInBounds; have := hFactsDst0.2.2.2.1; omega
  have hInSrcHdr0 : srcW.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
    rw [hSrcNat, ← hRelU0.size_eq]; exact hHdrBoundSrc0
  have hInDstHdr0 : dstW.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
    rw [hDstNat, ← hRelU0.size_eq]; exact hHdrBoundDst0
  have hSrcSzWord0 : b.mem.read32 (srcW + UInt32.ofNat headerAux1Offset) = UInt32.ofNat src.size := by
    have hW := (residentHeaderWord hRelU0 hExactSrcU0 hHdrBoundSrc0 (index := 5) (word := hdrSrc0.aux1)
      (by simp [Header.words])).2
    have hEq : hdrSrc0.aux1 = UInt32.ofNat src.size := by
      apply UInt32.toNat_inj.mp; rw [hSrcSz0, UInt32.toNat_ofNat_of_lt' (by omega)]
    rw [← hEq]; exact hW
  have hDstSzWord0 : b.mem.read32 (dstW + UInt32.ofNat headerAux1Offset) = UInt32.ofNat dst.size := by
    have hW := (residentHeaderWord hRelU0 hExactDstU0 hHdrBoundDst0 (index := 5) (word := hdrDst0.aux1)
      (by simp [Header.words])).2
    have hEq : hdrDst0.aux1 = UInt32.ofNat dst.size := by
      apply UInt32.toNat_inj.mp; rw [hDstSz0, UInt32.toNat_ofNat_of_lt' (by omega)]
    rw [← hEq]; exact hW
  have hCapWord0 : b.mem.read32 (dstW + UInt32.ofNat headerAux2Offset) = UInt32.ofNat hdrDst0.aux2.toNat := by
    have hW := (residentHeaderWord hRelU0 hExactDstU0 hHdrBoundDst0 (index := 6) (word := hdrDst0.aux2)
      (by simp [Header.words])).2
    have hEq : hdrDst0.aux2 = UInt32.ofNat hdrDst0.aux2.toNat := by
      apply UInt32.toNat_inj.mp
      have hLt : hdrDst0.aux2.toNat < UInt32.size := hdrDst0.aux2.toBitVec.isLt
      rw [UInt32.toNat_ofNat_of_lt' hLt]
    rw [← hEq]; exact hW
  -- Step 1: Extract `releaseNatWords s (copySliceNatWords [srcOffW, dstOffW, lenW]) = .ok sDec3` from `accepted`
  cases hRelNat : releaseNatWords s (copySliceNatWords [srcOffW, dstOffW, lenW]) with
  | error _ =>
    exfalso
    have hRef : byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
        s a.host.runtime.world = .refuse "unsupported ownership" := by
      unfold byteArrayCopySliceReply; rw [hRelNat]
    exact accepted _ hRef
  | ok sDec3 =>
    -- Obtain all 3 sequential `releaseAll` & `releaseNatWords` steps
    obtain ⟨h1, h2, h3, s1, s2, hRA1, hRW1, hM1, hRA2, hRW2, hM2, hRA3, hRW3, hM3⟩ :=
      releaseNatWords_ok_implies_releaseAll_ok mem hC1 hN1 hV1 hC3 hN3 hV3 hC4 hN4 hV4 hRelNat
    -- Execute the 3 `Nat` decrements in both host and Wasm via `step_nat_dec`
    obtain ⟨relInst, recInst, hInst⟩ := releases.2
    obtain ⟨t1, bDec1, hRW1', _, hCur1, hCaps1, hRDec1, hDec1⟩ :=
      step_nat_dec writing clean hInst releases.1 rel mem hC1 hN1 hV1 hRA1
    rcases Except.ok.inj (hRW1.symm.trans hRW1') with rfl
    have hC3_1 : content h1 v3 = some ct3 :=
      nat_content_preserved_by_nat_release hC3 hN3 ⟨h2, hRA2⟩ (releaseAll_step_obj hC1 hN1 hRA1)
    have hC4_1 : content h1 v4 = some ct4 := by
      refine nat_content_preserved_by_nat_release hC4 hN4 ?_ (releaseAll_step_obj hC1 hN1 hRA1)
      -- `v4` is live in `h1` since `v4` survives into `h2` where `hRA3` succeeds
      cases v4 with
      | erased | scalar _ => exact ⟨h1, rfl⟩
      | object r =>
        cases r with
        | tagged _ _ => exact ⟨h1, rfl⟩
        | heap l4 =>
          simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hC4
          obtain ⟨cell4, hCell4, hOk4⟩ := hC4
          split at hOk4
          · next ll4 =>
            have hL4 : cell4.live = true := (Bool.and_eq_true_iff.mp ll4).1
            have hLf4 : isLeaf cell4.object = true := (Bool.and_eq_true_iff.mp ll4).2
            -- `l4` must still be live in `h1`, because `hRA3` succeeds on `h2` and `h2` only drops cells
            rcases releaseAll_step_obj hC1 hN1 hRA1 l4 cell4 hCell4 with hSame | ⟨cell4', hAt4', hObj4'⟩
            · obtain ⟨hdr4, _, _, hRc4, _⟩ := hM1.1.at_live hSame hL4 (by
                cases hV4 with | heap _ _ hm _ => exact hm)
              have hDrop4 : ∃ d, drop cell4 = some d := by
                unfold drop; simp only [hL4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split
                · exact ⟨_, rfl⟩
                · next pl =>
                  have hNe0 : cell4.rc ≠ 0 := by
                    rcases hRc4.2.2 with ⟨hp, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, pos, _, _⟩
                    · simp [hp] at pl
                    · simp [hf] at pl
                    · omega
                  rw [ite_eq_right hNe0]; split <;> exact ⟨_, rfl⟩
              obtain ⟨d4, hD4⟩ := hDrop4
              exact ⟨_, by simp only [Spec.Value.loc?, Option.toList_some]; rw [releaseAll_cons hSame (isLeaf_fields hLf4), hD4]; rfl⟩
            · have hLive4' : cell4'.live = true := by
                rcases releaseAll_step_obj hC3_1 hN3 hRA2 l4 cell4' hAt4' with hSame2 | ⟨cell4'', hAt4'', _⟩
                · simp only [Spec.Value.loc?, Option.toList_some] at hRA3
                  rw [releaseAll_cons hSame2 (by rw [hObj4']; exact isLeaf_fields hLf4)] at hRA3
                  unfold drop at hRA3
                  cases hL' : cell4'.live with
                  | true => rfl
                  | false => simp [hL'] at hRA3
                · simp only [Spec.Value.loc?, Option.toList_some] at hRA3
                  have hNoF'' : cell4''.object.fields = #[] := by
                    -- wait: `releaseAll_step_obj` preserves `object`
                    have hObj4'' : cell4''.object = cell4'.object := by
                      rcases releaseAll_step_obj hC3_1 hN3 hRA2 l4 cell4' hAt4' with hS | ⟨c'', hA'', hO''⟩
                      · cases Option.some.inj (hAt4''.symm.trans hS); rfl
                      · cases Option.some.inj (hAt4''.symm.trans hA''); exact hO''
                    rw [hObj4'', hObj4']; exact isLeaf_fields hLf4
                  rw [releaseAll_cons hAt4'' hNoF''] at hRA3
                  unfold drop at hRA3
                  -- If `cell4'.live = false`, then `cell4''` cannot have `live = true`!
                  cases hL' : cell4'.live with
                  | true => rfl
                  | false =>
                    -- Step 2 (`hRA2`) either left `l4` unchanged (`cell4'' = cell4'`) or ran `drop` on `cell4'` (which fails when `cell4'.live = false`)!
                    exfalso
                    cases v3 with
                    | erased => simp [content] at hC3_1; subst hC3_1; simp [Leaf.read] at hN3
                    | scalar _ => simp [content] at hC3_1; subst hC3_1; simp [Leaf.read] at hN3
                    | object r3 =>
                      cases r3 with
                      | tagged _ _ =>
                        simp only [Spec.Value.loc?, Option.toList_none, releaseAll, List.foldlM_nil] at hRA2
                        cases hRA2; cases Option.some.inj (hAt4''.symm.trans hAt4'); simp [hL'] at hRA3
                      | heap l3 =>
                        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hC3_1
                        obtain ⟨cell3, hCell3, hOk3⟩ := hC3_1
                        split at hOk3
                        · next ll3 =>
                          have hNoF3 := isLeaf_fields (Bool.and_eq_true_iff.mp ll3).2
                          simp only [Spec.Value.loc?, Option.toList_some] at hRA2
                          rw [releaseAll_cons hCell3 hNoF3] at hRA2
                          cases hD3 : drop cell3 with
                          | none => rw [hD3] at hRA2; cases hRA2
                          | some d3 =>
                            rw [hD3] at hRA2; simp only [releaseAll, List.foldlM_nil] at hRA2; cases hRA2
                            by_cases hEq34 : l4 = l3
                            · subst hEq34
                              cases Option.some.inj (hAt4'.symm.trans hCell3)
                              have hL3 := (Bool.and_eq_true_iff.mp ll3).1
                              rw [hL3] at hL'; cases hL'
                            · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hEq34)] at hAt4''
                              cases Option.some.inj (hAt4''.symm.trans hAt4')
                              simp [hL'] at hRA3
                        · cases hOk3
              obtain ⟨_, _, _, hRc4, _⟩ := hM1.1.at_live hAt4' hLive4' (by
                cases hV4 with | heap _ _ hm _ => exact hm)
              have hDrop4 : ∃ d, drop cell4' = some d := by
                unfold drop; simp only [hLive4', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                split
                · exact ⟨_, rfl⟩
                · next pl =>
                  have hNe0 : cell4'.rc ≠ 0 := by
                    rcases hRc4.2.2 with ⟨hp, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, pos, _, _⟩
                    · simp [hp] at pl
                    · simp [hf] at pl
                    · omega
                  rw [ite_eq_right hNe0]; split <;> exact ⟨_, rfl⟩
              obtain ⟨d4, hD4⟩ := hDrop4
              exact ⟨_, by simp only [Spec.Value.loc?, Option.toList_some]; rw [releaseAll_cons hAt4' (by rw [hObj4']; exact isLeaf_fields hLf4), hD4]; rfl⟩
          · cases hOk4
    obtain ⟨t2, bDec2, hRW2', _, hCur2, hCaps2, hRDec2, hDec2⟩ :=
      step_nat_dec (a := replaceHeap a s1) writing (replaceHeap_clean a s1) hInst releases.1 hRDec1 hM1 hC3_1 hN3 hV3 hRA2
    rcases Except.ok.inj (hRW2.symm.trans hRW2') with rfl
    rw [replaceHeap_replaceHeap] at hRDec2
    have hC4_2 : content h2 v4 = some ct4 :=
      nat_content_preserved_by_nat_release hC4_1 hN4 ⟨h3, hRA3⟩ (releaseAll_step_obj hC3_1 hN3 hRA2)
    obtain ⟨t3, bDec3, hRW3', _, hCur3, hCaps3, hRDec3, hDec3⟩ :=
      step_nat_dec (a := replaceHeap a s2) writing (replaceHeap_clean a s2) hInst releases.1 hRDec2 hM2 hC4_2 hN4 hV4 hRA3
    rcases Except.ok.inj (hRW3.symm.trans hRW3') with rfl
    rw [replaceHeap_replaceHeap] at hRDec3
    have hCurDec3 : sDec3.heapCursor = s.heapCursor := hCur3.trans (hCur2.trans hCur1)
    have hViewDec3 : view (setFrontierStore bDec3 g oomFrontierMark) = view b :=
      (alloc.oom hRDec3).2.trans (hViewReplace rel hRDec3)
    -- `src` and `dst` are untouched `.byteArray` cells in `h3` and `sDec3`!
    have hSrcAt1 := ba_cell_untouched_by_nat_release hC1 hN1 hSrcAt hSrcObj hRA1
    have hSrcAt2 := ba_cell_untouched_by_nat_release hC3_1 hN3 hSrcAt1 hSrcObj hRA2
    have hSrcAt3 := ba_cell_untouched_by_nat_release hC4_2 hN4 hSrcAt2 hSrcObj hRA3
    have hDstAt1 := ba_cell_untouched_by_nat_release hC1 hN1 hDstAt hDstObj hRA1
    have hDstAt2 := ba_cell_untouched_by_nat_release hC3_1 hN3 hDstAt1 hDstObj hRA2
    have hDstAt3 := ba_cell_untouched_by_nat_release hC4_2 hN4 hDstAt2 hDstObj hRA3
    -- Branch 1: Out-of-bounds `src.size < srcOff`
    by_cases hOob : src.size < srcOff
    · have hReplyOob : byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
          s a.host.runtime.world = .ok (.word32 dstAddr) sDec3 a.host.runtime.world none := by
        unfold byteArrayCopySliceReply; rw [hRelNat]; dsimp only; rw [ite_eq_left hOob]
      rw [hReplyOob]
      have hRun := copySlice_outOfBounds_runs (exactW := exactU) (tail := tail)
        code.closed code.dec code.oom code.baAlloc code.copy code.rel code.retype
        code.adapted code.found (by omega) hOob hInSrcHdr0 hInDstHdr0
        hSrcSzWord0 hDstSzWord0 hCapWord0 hNat1 hNat2 hNat3 hDec1 hDec2 hDec3
      exact .inl ⟨.word32 dstAddr, sDec3, bDec3, rfl, hRDec3, hRun⟩
    -- Now `srcOff ≤ src.size` (in-bounds!)
    have hInBounds : srcOff ≤ src.size := Nat.le_of_not_lt hOob
    -- Read live `src` and `dst` headers & bytes in `(h3, sDec3, bDec3)`
    obtain ⟨hdrSrc3, hReadSrc3, hLimSrc3, _, hObjRelSrc3⟩ := hM3.1.at_live hSrcAt3 hSrcLive hSrcMap
    obtain ⟨hdrDst3, hReadDst3, hLimDst3, _, hObjRelDst3⟩ := hM3.1.at_live hDstAt3 hDstLive hDstMap
    simp only [ObjectRel, hSrcObj] at hObjRelSrc3
    simp only [ObjectRel, hDstObj] at hObjRelDst3
    obtain ⟨_, _, hSrcSz3, hSrcSzLeCap3, hSrcCapMax3, _, hSrcAllocFits3, hSrcBytesS3⟩ := hObjRelSrc3
    obtain ⟨hDstKind3, _, hDstSz3, hDstSzLeCap3, hDstCapMax3, _, hDstAllocFits3, hDstBytesS3⟩ := hObjRelDst3
    have hExactSrc3 := (hM3.2.headers.header lSrc cSrc srcAddr hdrSrc3 hSrcAt3 hSrcLive hSrcMap hReadSrc3).2.1
    have hExactDst3 := (hM3.2.headers.header lDst cDst dstAddr hdrDst3 hDstAt3 hDstLive hDstMap hReadDst3).2.1
    have hApartSrc3 : ∀ blk ∈ sDec3.released, Apart blk ⟨srcAddr, hdrSrc3.allocationBytes.toNat⟩ :=
      fun blk hBlk => hM3.2.blocks.live blk hBlk lSrc cSrc srcAddr hdrSrc3 hSrcAt3 hSrcLive hSrcMap hReadSrc3
    have hApartDst3 : ∀ blk ∈ sDec3.released, Apart blk ⟨dstAddr, hdrDst3.allocationBytes.toNat⟩ :=
      fun blk hBlk => hM3.2.blocks.live blk hBlk lDst cDst dstAddr hdrDst3 hDstAt3 hDstLive hDstMap hReadDst3
    have sv3 := alloc.store hRDec3
    obtain ⟨u3, hRelU3, hMirU3⟩ := sv3.memory
    have hCurFits3 : sDec3.heapCursor < UInt32.size := sv3.lists.fits
    have hFactsSrc3 := MemoryState.PrefixExtension.readLiveHeader_facts sDec3 srcAddr hdrSrc3 hReadSrc3
    have hFactsDst3 := MemoryState.PrefixExtension.readLiveHeader_facts sDec3 dstAddr hdrDst3 hReadDst3
    have hRegDst3 : ClosureRegion sDec3 dstAddr hdrDst3 :=
      ⟨hReadDst3, hExactDst3, hLimDst3, fun blk hBlk => (hApartDst3 blk hBlk).symm⟩
    obtain ⟨_, hExactDstU3⟩ := hRegDst3.mirrored hMirU3
    have hCurU3 : u3.heapCursor = sDec3.heapCursor := hMirU3.cursor
    have hHdrBoundDst3 : dstAddr.value + headerBytes ≤ u3.memory.size := by
      have := hMirU3.frontier.cursorInBounds; have := hFactsDst3.2.2.2.1; omega
    have hInDstHdr3 : dstW.toNat + headerBytes ≤ bDec3.mem.pages * wasmPageBytes := by
      rw [hDstNat, ← hRelU3.size_eq]; exact hHdrBoundDst3
    have hFlagsWord3 : bDec3.mem.read32 (dstW + UInt32.ofNat headerFlagsOffset) = hdrDst3.flags :=
      (residentHeaderWord hRelU3 hExactDstU3 hHdrBoundDst3 (index := 1) (word := hdrDst3.flags)
        (by simp [Header.words])).2
    have hRcWord3 : bDec3.mem.read32 (dstW + UInt32.ofNat headerRefCountOffset) = hdrDst3.refCount :=
      (residentHeaderWord hRelU3 hExactDstU3 hHdrBoundDst3 (index := 2) (word := hdrDst3.refCount)
        (by simp [Header.words])).2
    -- Note `hdrDst3.aux2 = hdrDst0.aux2` since `sDec3` only touched `.natural` headers!
    have hCapEq03 : hdrDst0.aux2 = hdrDst3.aux2 := by
      -- Both `s` and `sDec3` have `dstAddr` at `lDst`, and `nat` releases preserve disjoint headers
      have hDisjOfNat : ∀ {hx : Spec.Heap .bits32} {sx sx' : MemoryState}
          {vx : Spec.Value .bits32} {wx : Word32} {cx : Content} {nx : Nat},
          MemRel true tables hx sx am →
          content hx vx = some cx → (Leaf.read cx : Option Nat) = some nx →
          SpecValueRel am (.word32 wx) vx →
          hx[lDst]? = some cDst →
          releaseNatWords sx (copySliceNatWords [wx]) = .ok sx' →
          Header.read sx'.memory dstAddr = Header.read sx.memory dstAddr := by
        intro hx sx sx' vx wx cx nx hMx hCx hNx hVx hDstX hRWx
        cases vx with
        | erased => simp [content] at hCx; subst hCx; simp [Leaf.read] at hNx
        | scalar _ => simp [content] at hCx; subst hCx; simp [Leaf.read] at hNx
        | object r =>
          cases r with
          | tagged p bp =>
            cases hVx with
            | tagged _ _ =>
              have hNotH : ((Word32.encodeImmediate p bp).classify == .heap) = false := by
                rw [Word32.classify_encodeImmediate p bp]; rfl
              unfold copySliceNatWords releaseNatWords at hRWx
              simp only [List.filter_cons, hNotH, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
                List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hRWx
              rw [← hRWx]
          | heap lx =>
            cases hVx with
            | heap _ _ hMapX hHeapX =>
              simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCx
              obtain ⟨cellX, hCellX, hOkX⟩ := hCx
              split at hOkX
              · next llX =>
                have hLiveX : cellX.live = true := (Bool.and_eq_true_iff.mp llX).1
                have hcEq := Option.some.inj hOkX; subst hcEq
                cases hObjX : cellX.object with
                | natural mx =>
                  have hNe : lx ≠ lDst := by
                    intro hEq; subst hEq; cases Option.some.inj (hCellX.symm.trans hDstX)
                    rw [hDstObj] at hObjX; cases hObjX
                  obtain ⟨hdrX, hRX, _, _, _⟩ := hMx.1.at_live hCellX hLiveX hMapX
                  obtain ⟨hdrD, hRD, _, _, _⟩ := hMx.1.at_live hDstX hDstLive hDstMap
                  have hMinX := (MemoryState.PrefixExtension.readLiveHeader_facts sx wx hdrX hRX).2.2.2.1
                  have hMinD := (MemoryState.PrefixExtension.readLiveHeader_facts sx dstAddr hdrD hRD).2.2.2.1
                  have hDisj := hMx.1.disjoint lx lDst cellX cDst wx dstAddr hdrX hdrD
                    hNe hCellX hLiveX hDstX hDstLive hMapX hDstMap hRX hRD
                  have hSingle : copySliceNatWords [wx] = [wx] := by
                    unfold copySliceNatWords
                    simp only [List.filter_cons, hHeapX, List.filter_nil,
                      show (ObjectWordClass.heap == ObjectWordClass.heap) = true from rfl, ↓reduceIte]
                  rw [hSingle] at hRWx
                  -- `releaseByteArray` on a `.natural` only writes at `wx` (disjoint from `dstAddr`)
                  have hRW' : releaseWords sx [wx] = .ok sx' := by
                    simpa [releaseNatWords, releaseByteArray, releaseWords, Except.map] using hRWx
                  exact releaseWords_nat_preserves_disjoint_header hMx hCellX hLiveX hObjX hMapX
                    (by omega) hRW'
                | _ => rw [hObjX] at hNx; simp [Leaf.read] at hNx
              · cases hOkX
      have hHR1 := hDisjOfNat mem hC1 hN1 hV1 hDstAt hRW1
      have hHR2 := hDisjOfNat hM1 hC3_1 hN3 hV3 hDstAt1 hRW2
      have hHR3 := hDisjOfNat hM2 hC4_2 hN4 hV4 hDstAt2 hRW3
      have hSameH : Header.read sDec3.memory dstAddr = Header.read s.memory dstAddr :=
        hHR3.trans (hHR2.trans hHR1)
      have hEqHdr : hdrDst3 = hdrDst0 := Except.ok.inj (hFactsDst3.2.1.symm.trans (hSameH.trans hFactsDst0.2.1))
      rw [hEqHdr]
    -- Compute `b'`, `copyLen`, `dOff`, `newSize`
    set b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
    set copyLen := min (src.size - srcOff) len
    set dOff := min dst.size dstOff
    set newSize := max dst.size (dOff + copyLen)
    have hB'Sz : b'.size = newSize := copySlice_size_eq src srcOff dst dstOff len (exact != 0) hInBounds
    have hNewSizeU32 : newSize < UInt32.size := by omega
    -- Branch 2: Oversized required size `maxContainerBytes < newSize`
    by_cases hOver : maxContainerBytes < newSize
    · have hNotFit : ¬ (b'.size ≤ hdrDst3.aux2.toNat) := by omega
      have hReuseF : (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
          !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = false := by simp [hNotFit]
      have hCapEq : byteArrayCopySliceCap b'.size exact = b'.size := by
        unfold byteArrayCopySliceCap byteArrayGrowthCapacity
        by_cases hExB : (exact != 0) = true
        · rw [ite_eq_left hExB]
        · rw [ite_eq_right hExB, ite_eq_right (by omega)]
      have hExhaust : ∃ e, byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
          s a.host.runtime.world = .exhausted e := by
        have hFail : ∀ r, allocateIn (allocateByteArrayWithCapacity b' b'.size) sDec3.released sDec3 ≠ .ok r := by
          rintro ⟨t, rest, addr⟩ hOk
          have hFailOne : ∀ (st : MemoryState), 0 < st.heapCursor →
              ∀ st' a', allocateByteArrayWithCapacity b' b'.size st ≠ .ok (st', a') := by
            intro st hPos st' a' hA
            unfold allocateByteArrayWithCapacity at hA
            cases hAO : st.allocateObject .byteArray (containerExtent b'.size) false
                ResidentContainerLayout.byteArrayMarker (UInt32.ofNat b'.size)
                (UInt32.ofNat b'.size) 0 with
            | error _ => rw [hAO] at hA; cases hA
            | ok pair =>
              obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ hAO
              have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
              rw [align8_align8] at within
              have hGeSt : st.heapCursor ≤ align8 st.heapCursor := align8_ge _
              have hRoom := align8_ge (headerBytes + containerExtent b'.size)
              have hGe : wordModulus ≤ containerExtent b'.size := by
                by_contra hLt; have := containerExtent_small (Nat.lt_of_not_ge hLt); omega
              omega
          have hPosS : 0 < sDec3.heapCursor := by
            have := Nat.le_trans alloc.startBase (alloc.startLe hRDec3)
            unfold heapBase at this; omega
          unfold allocateIn at hOk
          cases hInit : allocateByteArrayWithCapacity b' b'.size .initial with
          | ok pair => exact hFailOne .initial (by decide) pair.1 pair.2 hInit
          | error _ =>
            rw [hInit] at hOk
            cases hDir : allocateByteArrayWithCapacity b' b'.size sDec3 with
            | error _ => rw [hDir] at hOk; cases hOk
            | ok pair => exact hFailOne sDec3 hPosS pair.1 pair.2 hDir
        have hLack : wordModulus - sDec3.heapCursor < byteArrayReserveBytes b'.size := by
          have hPos : 0 < sDec3.heapCursor := by
            have := Nat.le_trans alloc.startBase (alloc.startLe hRDec3)
            unfold heapBase at this; omega
          have hGe : wordModulus ≤ containerExtent b'.size := by
            by_contra hLt; have := containerExtent_small (Nat.lt_of_not_ge hLt); omega
          have hRoom := align8_ge (headerBytes + containerExtent b'.size)
          have hCurLt : sDec3.heapCursor < wordModulus := by simpa [wordModulus] using hCurFits3
          unfold byteArrayReserveBytes; omega
        refine ⟨{ kind := .heapMemory
                  operation := "ByteArray.copySlice"
                  stepIndex := 0
                  requested := byteArrayReserveBytes b'.size
                  available := wordModulus - sDec3.heapCursor
                  exceeded := hLack }, ?_⟩
        unfold byteArrayCopySliceReply
        rw [hRelNat]; dsimp only
        rw [ite_eq_right hOob, hReadDst3]; dsimp only
        change (if (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
            !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = true then _ else _) = _
        rw [hReuseF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hCapEq' : byteArrayCopySliceCap (src.copySlice srcOff dst dstOff len (exact != 0)).size exact = b'.size := hCapEq
        rw [hCapEq']
        unfold Primitives.place
        cases hAlloc : allocateIn (allocateByteArrayWithCapacity b' b'.size) sDec3.released sDec3 with
        | ok r => exact (hFail r hAlloc).elim
        | error _ => simp only [hLack, ↓reduceDIte]
      obtain ⟨e, hEx⟩ := hExhaust
      rw [hEx]
      have hGlobal3 : ∃ v, bDec3.globals.globals[g]? = some v := ⟨_, sv3.frontier⟩
      have hTrap := copySlice_oom_required_runs (exactW := exactU) (tail := tail)
        code.closed code.dec code.oom code.baAlloc code.copy code.rel code.retype
        code.adapted code.found code.oomAdapted code.oomFound hGlobal3
        (by omega) (by omega) hInBounds hOver hNewSizeU32 (by omega)
        hInSrcHdr0 hInDstHdr0 hInDstHdr3
        hSrcSzWord0 hDstSzWord0 hCapWord0 hNat1 hNat2 hNat3 hDec1 hDec2 hDec3
        hFlagsWord3 hRcWord3
      exact .inr ⟨sDec3, bDec3, hRDec3, hTrap, hViewDec3, by intro _ _ _ _ hOk; cases hOk⟩
    -- Now `newSize ≤ maxContainerBytes`
    have hReqLeMax : newSize ≤ maxContainerBytes := Nat.le_of_not_lt hOver
    -- Recover byte images of `src` and `dst` in `bDec3`
    have hSrcBytesB3 : ∀ i < src.size,
        bDec3.mem.bytes (srcAddr.value + headerBytes + i) = src.data.toList.getD i 0 := by
      intro i hi
      have hPosLtS : srcAddr.value + headerBytes + i < sDec3.memory.size := by
        have := (alloc.frontier hRDec3).cursorInBounds; omega
      have hPosLtU : srcAddr.value + headerBytes + i < u3.memory.size :=
        Nat.lt_of_lt_of_le hPosLtS hMirU3.size
      have hReadS := hSrcBytesS3 i src.data.toList[i] (List.getElem?_eq_getElem hi)
      unfold LinearMemory.readByte at hReadS
      have hSAt : sDec3.memory[srcAddr.value + headerBytes + i]? = some src.data.toList[i] := by
        cases hGet : sDec3.memory[srcAddr.value + headerBytes + i]? with
        | none => rw [hGet] at hReadS; cases hReadS
        | some v => rw [hGet] at hReadS; exact congrArg some (Except.ok.inj hReadS)
      have hAboveSrc3 : start ≤ srcAddr.value := hMirU3.above hReadSrc3
      have hUAt : u3.memory[srcAddr.value + headerBytes + i]? = some src.data.toList[i] :=
        (hMirU3.bytes (srcAddr.value + headerBytes + i) ⟨by omega, fun blk hBlk => by
          have hAp := hApartSrc3 blk hBlk
          have hLeast := sv3.lists.least blk hBlk
          unfold Apart at hAp; dsimp only at hAp; omega⟩ hPosLtS).trans hSAt
      rw [Array.getElem?_eq_getElem hPosLtU] at hUAt
      rw [hRelU3.byte_eq _ hPosLtU, Option.some.inj hUAt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hDstBytesB3 : ∀ i < dst.size,
        bDec3.mem.bytes (dstAddr.value + headerBytes + i) = dst.data.toList.getD i 0 := by
      intro i hi
      have hPosLtS : dstAddr.value + headerBytes + i < sDec3.memory.size := by
        have := (alloc.frontier hRDec3).cursorInBounds; omega
      have hPosLtU : dstAddr.value + headerBytes + i < u3.memory.size :=
        Nat.lt_of_lt_of_le hPosLtS hMirU3.size
      have hReadS := hDstBytesS3 i dst.data.toList[i] (List.getElem?_eq_getElem hi)
      unfold LinearMemory.readByte at hReadS
      have hSAt : sDec3.memory[dstAddr.value + headerBytes + i]? = some dst.data.toList[i] := by
        cases hGet : sDec3.memory[dstAddr.value + headerBytes + i]? with
        | none => rw [hGet] at hReadS; cases hReadS
        | some v => rw [hGet] at hReadS; exact congrArg some (Except.ok.inj hReadS)
      have hAboveDst3 : start ≤ dstAddr.value := hMirU3.above hReadDst3
      have hUAt : u3.memory[dstAddr.value + headerBytes + i]? = some dst.data.toList[i] :=
        (hMirU3.bytes (dstAddr.value + headerBytes + i) ⟨by omega, fun blk hBlk => by
          have hAp := hApartDst3 blk hBlk
          have hLeast := sv3.lists.least blk hBlk
          unfold Apart at hAp; dsimp only at hAp; omega⟩ hPosLtS).trans hSAt
      rw [Array.getElem?_eq_getElem hPosLtU] at hUAt
      rw [hRelU3.byte_eq _ hPosLtU, Option.some.inj hUAt,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    -- Branch 3: Exclusive in-place reuse
    by_cases hReuse : (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
        !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = true
    · have hParts : b'.size ≤ hdrDst3.aux2.toNat ∧ hdrDst3.persistent = false ∧
          hdrDst3.isFrozen = false ∧ hdrDst3.refCount = 1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hReuse
        exact ⟨hReuse.1.1.1, hReuse.1.1.2, hReuse.1.2, hReuse.2⟩
      obtain ⟨hFit, hPersF, _, hRc1⟩ := hParts
      have hReplyPre : byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
          s a.host.runtime.world =
          match copySliceInPlace sDec3 dstAddr b' with
          | .ok t => .ok (.word32 dstAddr) t a.host.runtime.world none
          | .error _ => .refuse "in-place copySlice failed" := by
        unfold byteArrayCopySliceReply; rw [hRelNat]; dsimp only
        rw [ite_eq_right hOob, hReadDst3]; dsimp only; rw [hReuse]; rfl
      cases hInPlace : copySliceInPlace sDec3 dstAddr b' with
      | error _ =>
        rw [hInPlace] at hReplyPre; exact (accepted _ hReplyPre).elim
      | ok t =>
        rw [hInPlace] at hReplyPre; rw [hReplyPre]
        have hFlagsLive : bDec3.mem.read32 (dstW + UInt32.ofNat headerFlagsOffset) = liveFlag := by
          rw [hFlagsWord3]; simp [Header.flags, hPersF, hFactsDst3.2.2.1]; rfl
        have hRcOne : bDec3.mem.read32 (dstW + UInt32.ofNat headerRefCountOffset) = 1 := by
          rw [hRcWord3, hRc1]
        have hDstPtrNat : (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dstW)).toNat =
            dstAddr.value + headerBytes + dOff := by
          have h1 : (UInt32.ofNat headerBytes + dstW).toNat = dstAddr.value + headerBytes := by
            rw [UInt32.toNat_add, hDstNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]; omega
          rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hSrcPtrNat : (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW)).toNat =
            srcAddr.value + headerBytes + srcOff := by
          have h1 : (UInt32.ofNat headerBytes + srcW).toNat = srcAddr.value + headerBytes := by
            rw [UInt32.toNat_add, hSrcNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]; omega
          rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hB3CurPages : sDec3.heapCursor ≤ bDec3.mem.pages * wasmPageBytes := by
          rw [← hRelU3.size_eq, ← hCurU3]; exact hMirU3.frontier.cursorInBounds
        have hCopyRun := LinkerByteArray.copyBytes_runs (tail := [])
          (b := { bDec3 with mem := bDec3.mem.write32 (dstW + UInt32.ofNat headerAux1Offset) (UInt32.ofNat newSize) })
          (dst := UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dstW))
          (src := UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW))
          (cnt := copyLen)
          code.closed code.copyAdapted code.copyFound
          (by simp only [Wasm.Mem.write32, hDstPtrNat]; omega)
          (by simp only [Wasm.Mem.write32, hSrcPtrNat]; omega)
          (by rw [hDstPtrNat]; omega)
          (by rw [hSrcPtrNat]; omega)
          (by omega)
        have hWasmRun := copySlice_reuse_runs (exactW := exactU) (tail := tail)
          code.closed code.dec code.oom code.baAlloc code.copy code.rel code.retype
          code.adapted code.found (by omega) (by omega) hdrDst0.aux2.toBitVec.isLt
          hInBounds (by rw [hCapEq03]; exact (hB'Sz ▸ hFit : newSize ≤ hdrDst3.aux2.toNat))
          hInSrcHdr0 hInDstHdr0 hInDstHdr3
          hSrcSzWord0 hDstSzWord0 hCapWord0 hNat1 hNat2 hNat3 hDec1 hDec2 hDec3
          hFlagsLive hRcOne (by simpa [List.append_nil] using hCopyRun)
        have hSrcDest : srcAddr = dstAddr ∨
            srcAddr.value + headerBytes + src.size ≤ dstAddr.value ∨
            dstAddr.value + headerBytes ≤ srcAddr.value + headerBytes := by
          by_cases hEqL : lSrc = lDst
          · subst hEqL; exact .inl (Option.some.inj (hSrcMap.symm.trans hDstMap))
          · have hD := hM3.1.disjoint lSrc lDst cSrc cDst srcAddr dstAddr hdrSrc3 hdrDst3
              hEqL hSrcAt3 hSrcLive hDstAt3 hDstLive hSrcMap hDstMap hReadSrc3 hReadDst3
            rcases hD with hL | hR
            · exact .inr (.inl (by omega))
            · have hMinD := hFactsDst3.2.2.2.1; exact .inr (.inr (by omega))
        have hR' := copySliceInPlace_keeps_rel (a := replaceHeap a sDec3) (b := bDec3)
          alloc hRDec3 hInBounds hReadDst3 hExactDst3 hFit hDstAllocFits3 hLimDst3
          (by omega) hSrcDest hSrcBytesB3 hDstBytesB3 hApartDst3 hInPlace
        have hRelEq : t.released = sDec3.released := by
          unfold copySliceInPlace writeLiveHeader at hInPlace
          cases hW1 : writeStringBytes sDec3.memory dstAddr.value 0 b'.data.toList with
          | error _ => simp [liftMemory, hReadDst3, hW1, Bind.bind, Except.bind] at hInPlace
          | ok m1 =>
            simp only [liftMemory, hReadDst3, hW1, Bind.bind, Except.bind] at hInPlace
            cases hW2 : Header.write m1 dstAddr { hdrDst3 with aux1 := UInt32.ofNat b'.size } with
            | error _ => rw [hW2] at hInPlace; cases hInPlace
            | ok m2 => rw [hW2] at hInPlace; simp [pure, Except.pure] at hInPlace; subst hInPlace; rfl
        have hSetEq : setHeap (clearFailure (replaceHeap a sDec3)) t sDec3.released = replaceHeap a t := by
          rw [← hRelEq, setHeap_clearFailure_eq_replaceHeap, replaceHeap_replaceHeap]
        dsimp only at hR'
        change R (setHeap (clearFailure (replaceHeap a sDec3)) t sDec3.released) _ at hR'
        rw [hSetEq] at hR'
        exact .inl ⟨.word32 dstAddr, t, _, rfl, hR', hWasmRun⟩
    -- Branch 4 & 5: Non-reusable (`grow/copy` or allocator OOM)
    · have hReuseF : (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
          !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = false := Bool.eq_false_iff.mpr hReuse
      have hNoReuseWasm : hdrDst0.aux2.toNat < newSize ∨ hdrDst3.flags ≠ liveFlag ∨ hdrDst3.refCount ≠ 1 := by
        rw [hCapEq03]
        by_contra hAll
        push Not at hAll
        obtain ⟨hGe, hFl, hRc1⟩ := hAll
        have hPersF : hdrDst3.persistent = false := by
          cases hp : hdrDst3.persistent with
          | false => rfl
          | true => simp [Header.flags, hp, hFactsDst3.2.2.1, liveFlag] at hFl
        have hFrozF : hdrDst3.isFrozen = false := by unfold Header.isFrozen; rw [hRc1]; decide
        have hT : (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
            !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = true := by
          simp [hB'Sz, hGe, hPersF, hFrozF, hRc1]
        exact hReuse hT
      set cap := if exactU = 0 then ResidentByteArray.sharedGrowthCapacity newSize else newSize
      have hCapHostEq : byteArrayCopySliceCap b'.size exact = cap := by
        rw [hB'Sz]
        unfold byteArrayCopySliceCap byteArrayGrowthCapacity
        by_cases hEx : exactU = 0
        · have hExF : (exact != 0) = false := hExactZeroIff.mp hEx
          simp only [hEx, hExF, Bool.false_eq_true, ↓reduceIte, cap]
          rw [ite_eq_left (by rw [← hMaxEq]; exact hReqLeMax)]
        · have hExT : (exact != 0) = true := by
            cases hb : (exact != 0) with
            | true => rfl
            | false => exact (hEx (hExactZeroIff.mpr hb)).elim
          simp only [hEx, hExT, ↓reduceIte, cap]
      have hCapShort : cap ≤ maxImmediatePayload := by
        by_cases hEx : exactU = 0
        · simp only [cap, hEx, ↓reduceIte]; exact Nat.min_le_right _ _
        · simp only [cap, hEx, ↓reduceIte]; rw [← hMaxEq]; exact hReqLeMax
      have hFitB' : b'.size ≤ cap := by
        rw [hB'Sz]
        by_cases hEx : exactU = 0
        · simp only [cap, hEx, ↓reduceIte]; exact Nat.le_min.mpr ⟨by omega, hReqLeMax⟩
        · simp only [cap, hEx, ↓reduceIte]; exact Nat.le_refl _
      have hCapGe : newSize ≤ cap := by rw [← hB'Sz]; exact hFitB'
      have hReplyGrow : byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact
          s a.host.runtime.world =
          match place "ByteArray.copySlice" (byteArrayReserveBytes cap)
              (allocateByteArrayWithCapacity b' cap) sDec3 a.host.runtime.world with
          | .ok x t w' r =>
            match releaseByteArray t dstAddr with
            | .ok t' => .ok x t' w' r
            | .error _ => .refuse "unsupported ownership"
          | other => other := by
        unfold byteArrayCopySliceReply; rw [hRelNat]; dsimp only
        rw [ite_eq_right hOob, hReadDst3]; dsimp only
        change (if (decide (b'.size ≤ hdrDst3.aux2.toNat) && !hdrDst3.persistent &&
            !hdrDst3.isFrozen && (hdrDst3.refCount == 1)) = true then _ else _) = _
        rw [hReuseF]; simp only [Bool.false_eq_true, ↓reduceIte]
        change (match place "ByteArray.copySlice" (byteArrayReserveBytes (byteArrayCopySliceCap b'.size exact))
            (allocateByteArrayWithCapacity b' (byteArrayCopySliceCap b'.size exact)) sDec3 a.host.runtime.world with
          | .ok x t w' r => _
          | other => other) = _
        rw [hCapHostEq]
        rfl
      rcases byteArray_allocBlock_dispatch (a := replaceHeap a sDec3) (b := bDec3)
          alloc hRDec3 code.closed code.allocAdapted code.allocFound code.mem32 hFitB' hCapShort with
        ⟨s4, rest4, newAddr, b1, hAllocIn, hNewEndLt, hNewEndPages, _, hNewAligned,
          hCaseB1, hAllocRun, hR1⟩ |
        ⟨hTakeNone, hOom, hAllocTrap, _, _⟩
      · -- Branch 4: Allocator succeeded -> allocate, copy dest, copy src slice, release dest, retype!
        have hPlaceOk : place "ByteArray.copySlice" (byteArrayReserveBytes cap)
            (allocateByteArrayWithCapacity b' cap) sDec3 a.host.runtime.world =
            .ok (.word32 newAddr) { s4 with released := rest4 } a.host.runtime.world none := by
          unfold Primitives.place
          change allocateIn (allocateByteArrayWithCapacity b' cap) sDec3.released sDec3 =
            .ok (s4, rest4, newAddr) at hAllocIn
          rw [hAllocIn]
        rw [hPlaceOk] at hReplyGrow; dsimp only at hReplyGrow
        cases hRelHost : releaseByteArray { s4 with released := rest4 } dstAddr with
        | error _ => rw [hRelHost] at hReplyGrow; exact (accepted _ hReplyGrow).elim
        | ok tFinal =>
          rw [hRelHost] at hReplyGrow; rw [hReplyGrow]
          set newAddrW : UInt32 := UInt32.ofNat newAddr.value
          have hNewAddrNat : newAddrW.toNat = newAddr.value := UInt32.toNat_ofNat_of_lt' (by omega)
          have hRoomCap : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
          -- 1. Execute `ResidentByteArray.allocateFunction`
          have hBaAllocRun : Wasm.TerminatesWith {} n baAllocIdx bDec3
              [.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat newSize)]
              (fun st' vs => st' = byteArrayAllocatedStore b1 newAddrW newSize cap ∧ vs = [.i32 newAddrW]) := by
            have hRun := byteArrayAllocate_runs (tail := []) (size := newSize) (cap := cap)
              code.closed code.oom code.exp code.alloc
              code.baAllocAdapted code.baAllocFound code.expAdapted code.expFound
              hCapGe hCapShort
              (by
                obtain ⟨N, hAll⟩ := hAllocRun
                exact ⟨N, fun fuel hF => by
                  obtain ⟨st', vs, hEv, hSt', hVs⟩ := hAll fuel hF
                  exact ⟨st', vs, hEv, hSt', hVs,
                    by rw [hNewAddrNat]; exact hNewAligned,
                    by rw [hNewAddrNat]; exact Nat.le_of_lt hNewEndLt,
                    by rw [hNewAddrNat]; exact hNewEndPages⟩⟩)
            have hRun' : Wasm.TerminatesWith {} n baAllocIdx bDec3
                [.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat newSize)]
                (fun b' out =>
                  b' = byteArrayAllocatedStore b1 newAddrW newSize cap ∧
                  out = [.i32 newAddrW] ∧
                  newAddrW.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
                  newAddrW.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
                  newAddrW.toNat % target.heapAlignment = 0) := by
              simpa only [List.append_nil, byteArrayAllocatedStore] using hRun
            exact FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRun'
              (fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
          -- Get `MemRel` after allocating `b'`
          have hCharge : byteArrayReserveBytes cap ≤ objectBytes (.byteArray b') + 0 := by
            rw [Nat.add_zero, ← hCapHostEq]
            exact byteArrayCopySliceCap_reserve_le b' exact
          have hFresh := (byteArrayWithCapacity_fresh tables am h3.size b' cap hFitB').place
            (what := "ByteArray.copySlice") hM3 hCharge a.host.runtime.world
          obtain ⟨am1, hExt1, hMem1, hGrow1⟩ :
              ∃ am1, am.Extends am1 ∧
                MemRel true tables (Spec.alloc h3 (.byteArray b')).1 { s4 with released := rest4 } am1 ∧
                sDec3.heapCursor ≤ s4.heapCursor := by
            rcases hFresh with ⟨_, hBad, _⟩ | ⟨t1, a1, hP1, hExt, hM1', _, hG1, _⟩
            · rw [hPlaceOk] at hBad; cases hBad
            · rw [hPlaceOk] at hP1; cases hP1
              exact ⟨_, hExt, hM1', hG1⟩
          -- 2. Execute `copyBytes` #1 (copy `dst`) and #2 (copy `src` slice)
          have hAllocPages : (byteArrayAllocatedStore b1 newAddrW newSize cap).mem.pages = b1.mem.pages := by
            simp [byteArrayAllocatedStore, containerAllocationStore, FirTalos.Binary.ContainerTail.zeroTailFill,
              Wasm.Mem.fill, writeHeader32Aux2_pages]
          have hB1CurPages : s4.heapCursor ≤ b1.mem.pages * wasmPageBytes := by
            have hR1Sv := alloc.store hR1
            obtain ⟨u1, hRelU1, hMirU1⟩ := hR1Sv.memory
            have hSzU1 := hRelU1.size_eq
            rw [writeByteArrayWasm_pages] at hSzU1
            have hIn1 := hMirU1.frontier.cursorInBounds
            rw [hMirU1.cursor, hSzU1] at hIn1; exact hIn1
          have hDstLeNew : dst.size ≤ newSize := Nat.le_max_left _ _
          have hEndLeNew : dOff + copyLen ≤ newSize := Nat.le_max_right _ _
          have hDOffLeDst : dOff ≤ dst.size := Nat.min_le_left _ _
          have hCopyLeSrc : srcOff + copyLen ≤ src.size := by
            have := Nat.min_le_left (src.size - srcOff) len; omega
          have hNewRoomCap : newAddr.value + headerBytes + cap < UInt32.size := by
            rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hRoomCap _) hNewEndLt
          have hNewRoomPages : newAddr.value + headerBytes + cap ≤ b1.mem.pages * wasmPageBytes := by
            rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hRoomCap _) hNewEndPages
          have hDstEndLt : dstAddr.value + headerBytes + dst.size < UInt32.size := by
            rw [Nat.add_assoc]
            have h1 : headerBytes + dst.size ≤ hdrDst3.allocationBytes.toNat :=
              Nat.le_trans (Nat.add_le_add_left hDstSzLeCap3 _) hDstAllocFits3
            exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left h1 _) hLimDst3) hCurFits3
          have hDstEndPages : dstAddr.value + headerBytes + dst.size ≤ b1.mem.pages * wasmPageBytes := by
            rw [Nat.add_assoc]
            have h1 : headerBytes + dst.size ≤ hdrDst3.allocationBytes.toNat :=
              Nat.le_trans (Nat.add_le_add_left hDstSzLeCap3 _) hDstAllocFits3
            exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans hLimDst3 (Nat.le_trans hGrow1 hB1CurPages))
          have hSrcEndLt : srcAddr.value + headerBytes + src.size < UInt32.size := by
            rw [Nat.add_assoc]
            have h1 : headerBytes + src.size ≤ hdrSrc3.allocationBytes.toNat :=
              Nat.le_trans (Nat.add_le_add_left hSrcSzLeCap3 _) hSrcAllocFits3
            exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left h1 _) hLimSrc3) hCurFits3
          have hSrcEndPages : srcAddr.value + headerBytes + src.size ≤ b1.mem.pages * wasmPageBytes := by
            rw [Nat.add_assoc]
            have h1 : headerBytes + src.size ≤ hdrSrc3.allocationBytes.toNat :=
              Nat.le_trans (Nat.add_le_add_left hSrcSzLeCap3 _) hSrcAllocFits3
            exact Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_trans hLimSrc3 (Nat.le_trans hGrow1 hB1CurPages))
          have hDstBaseNat : (UInt32.ofNat headerBytes + dstW).toNat = dstAddr.value + headerBytes := by
            rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), hDstNat, Nat.add_comm,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hDstEndLt)]
          have hNewBaseNat : (UInt32.ofNat headerBytes + newAddrW).toNat = newAddr.value + headerBytes := by
            rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), hNewAddrNat, Nat.add_comm,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hNewRoomCap)]
          have hNewOffNat : (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddrW)).toNat =
              newAddr.value + headerBytes + dOff := by
            have hDOffLt : dOff < UInt32.size := Nat.lt_of_le_of_lt (Nat.le_trans hDOffLeDst (Nat.le_trans hDstLeNew hCapGe))
              (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hNewRoomCap)
            have hSumLt : dOff + (newAddr.value + headerBytes) < UInt32.size := by
              rw [Nat.add_comm]
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hDOffLeDst (Nat.le_trans hDstLeNew hCapGe)) _) hNewRoomCap
            rw [UInt32.toNat_add, hNewBaseNat, UInt32.toNat_ofNat_of_lt' hDOffLt, Nat.mod_eq_of_lt hSumLt, Nat.add_comm]
          have hSrcOffNat : (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW)).toNat =
              srcAddr.value + headerBytes + srcOff := by
            have hSrcBaseNat : (UInt32.ofNat headerBytes + srcW).toNat = srcAddr.value + headerBytes := by
              rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), hSrcNat, Nat.add_comm,
                Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hSrcEndLt)]
            have hSrcOffLt : srcOff < UInt32.size :=
              Nat.lt_of_le_of_lt hInBounds (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSrcEndLt)
            have hSumLt : srcOff + (srcAddr.value + headerBytes) < UInt32.size := by
              rw [Nat.add_comm]
              exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hInBounds _) hSrcEndLt
            rw [UInt32.toNat_add, hSrcBaseNat, UInt32.toNat_ofNat_of_lt' hSrcOffLt, Nat.mod_eq_of_lt hSumLt, Nat.add_comm]
          have hCopy1Run := LinkerByteArray.copyBytes_runs (tail := [])
            (b := byteArrayAllocatedStore b1 newAddrW newSize cap)
            (dst := UInt32.ofNat headerBytes + newAddrW)
            (src := UInt32.ofNat headerBytes + dstW) (cnt := dst.size)
            code.closed code.copyAdapted code.copyFound
            (by rw [hAllocPages, hNewBaseNat]
                exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hDstLeNew hCapGe) _) hNewRoomPages)
            (by rw [hAllocPages, hDstBaseNat]; exact hDstEndPages)
            (by rw [hNewBaseNat]
                exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hDstLeNew hCapGe) _) hNewRoomCap))
            (by rw [hDstBaseNat]; exact Nat.le_of_lt hDstEndLt)
            (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hDstEndLt)
          set bCopy1 : Store Unit :=
            { byteArrayAllocatedStore b1 newAddrW newSize cap with
              mem := memmoveMem (byteArrayAllocatedStore b1 newAddrW newSize cap).mem
                (UInt32.ofNat headerBytes + newAddrW) (UInt32.ofNat headerBytes + dstW) dst.size }
          have hCopy1Pages : bCopy1.mem.pages = b1.mem.pages := by
            simp [bCopy1, memmoveMem_pages, hAllocPages]
          have hCopy2Run := LinkerByteArray.copyBytes_runs (tail := [])
            (b := bCopy1)
            (dst := UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddrW))
            (src := UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW)) (cnt := copyLen)
            code.closed code.copyAdapted code.copyFound
            (by rw [hCopy1Pages, hNewOffNat, Nat.add_assoc]
                exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hEndLeNew hCapGe) _) hNewRoomPages)
            (by rw [hCopy1Pages, hSrcOffNat, Nat.add_assoc]
                exact Nat.le_trans (Nat.add_le_add_left hCopyLeSrc _) hSrcEndPages)
            (by rw [hNewOffNat, Nat.add_assoc]
                exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hEndLeNew hCapGe) _) hNewRoomCap))
            (by rw [hSrcOffNat, Nat.add_assoc]
                exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hCopyLeSrc _) hSrcEndLt))
            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hCopyLeSrc) (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hSrcEndLt))
          -- 3. `copySlice_grow_mem_eq`: memory after copy #1 + copy #2 equals `writeByteArrayWasm b'.data.toList cap b1.mem newAddrW`
          have hDisjOf : ∀ (addr : Word32) (hdr : Header) (sz : Nat),
              addr.value + hdr.allocationBytes.toNat ≤ sDec3.heapCursor →
              headerBytes + sz ≤ hdr.allocationBytes.toNat →
              (∀ blk ∈ sDec3.released, Apart blk ⟨addr, hdr.allocationBytes.toNat⟩) →
              addr.value + headerBytes + sz ≤ newAddrW.toNat ∨
                newAddrW.toNat + align8 (headerBytes + cap) ≤ addr.value := by
            intro addr hdr sz hLim hFitA hApA
            rw [hNewAddrNat]
            rcases hCaseB1 with ⟨hCur, _, _⟩ | ⟨blk, hBlkMem, hBlkAddr, hBlkBytes, _, _⟩
            · left; change newAddr.value = sDec3.heapCursor at hCur; omega
            · have hAp := hApA blk hBlkMem
              unfold Apart at hAp; dsimp only at hAp
              rw [hBlkAddr, hBlkBytes] at hAp
              rcases hAp with hL | hR
              · right; omega
              · left; omega
          have hSrcDisj := hDisjOf srcAddr hdrSrc3 src.size hLimSrc3 (by omega) hApartSrc3
          have hDstDisj := hDisjOf dstAddr hdrDst3 dst.size hLimDst3 (by omega) hApartDst3
          have hBytesInB1 : ∀ (addr : Word32) (hdr : Header) (ba : ByteArray),
              start ≤ addr.value →
              addr.value + hdr.allocationBytes.toNat ≤ sDec3.heapCursor →
              headerBytes + ba.size ≤ hdr.allocationBytes.toNat →
              (∀ blk ∈ sDec3.released, Apart blk ⟨addr, hdr.allocationBytes.toNat⟩) →
              (∀ i < ba.size, bDec3.mem.bytes (addr.value + headerBytes + i) = ba.data.toList.getD i 0) →
              ∀ i < ba.size, b1.mem.bytes (addr.value + headerBytes + i) = ba.data.toList.getD i 0 := by
            intro addr hdr ba hAbv hLim hFitA hApA hBytes3 i hi
            rcases hCaseB1 with ⟨_, _, hFrameB1⟩ | ⟨_, _, _, _, _, hFrameB1⟩
            · exact (hFrameB1 _ (by change addr.value + headerBytes + i < sDec3.heapCursor; omega)).trans (hBytes3 i hi)
            · refine (hFrameB1 _ (fun blk' hBlk' => ?_) (by omega)).trans (hBytes3 i hi)
              have hAp := hApA blk' hBlk'
              unfold Apart at hAp; dsimp only at hAp
              rcases hAp with hL | hR
              · right; omega
              · left; omega
          have hSrcBytesB1 := hBytesInB1 srcAddr hdrSrc3 src (hMirU3.above hReadSrc3) hLimSrc3 (by omega) hApartSrc3 hSrcBytesB3
          have hDstBytesB1 := hBytesInB1 dstAddr hdrDst3 dst (hMirU3.above hReadDst3) hLimDst3 (by omega) hApartDst3 hDstBytesB3
          have hMemGrowEq := copySlice_grow_mem_eq b1 srcW dstW newAddrW src dst srcOff dstOff len cap (exact != 0)
            hInBounds (by rw [hSrcNat]; omega) (by rw [hDstNat]; omega) hCapGe hCapShort
            (by rw [hNewAddrNat]; exact hNewEndLt)
            (by rw [hSrcNat]; exact hSrcDisj) (by rw [hDstNat]; exact hDstDisj)
            (by intro i hi; rw [hSrcNat]; exact hSrcBytesB1 i hi)
            (by intro i hi; rw [hDstNat]; exact hDstBytesB1 i hi)
          -- 4. Execute `releaseConsumedTrusted` on `dstAddr` in `bCopy2`
          have hDstCell1 : (Spec.alloc h3 (.byteArray b')).1[lDst]? = some cDst := by
            have hLt : lDst < h3.size := (Array.getElem?_eq_some_iff.mp hDstAt3).1
            simp only [Spec.alloc, Array.getElem?_push_lt hLt]
            rw [← Array.getElem?_eq_getElem hLt]; exact hDstAt3
          have hDstMap1 : am1 lDst = some dstAddr := hExt1 lDst dstAddr hDstMap
          obtain ⟨hdrDst4, hReadDst4, hLimDst4, _, hObjRelDst4⟩ := hMem1.1.at_live hDstCell1 hDstLive hDstMap1
          simp only [ObjectRel, hDstObj] at hObjRelDst4
          have hDstKind4 : hdrDst4.kind = .byteArray := hObjRelDst4.1
          have hExactDst4 := (hMem1.2.headers.header lDst cDst dstAddr hdrDst4 hDstCell1 hDstLive hDstMap1 hReadDst4).2.1
          have hApartDst4 : ∀ blk ∈ ({ s4 with released := rest4 } : MemoryState).released,
              Apart blk ⟨dstAddr, hdrDst4.allocationBytes.toNat⟩ :=
            fun blk hBlk => hMem1.2.blocks.live blk hBlk lDst cDst dstAddr hdrDst4 hDstCell1 hDstLive hDstMap1 hReadDst4
          have hSet4Eq : setHeap (clearFailure (replaceHeap a sDec3)) s4 rest4 =
              replaceHeap a { s4 with released := rest4 } := by
            cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
              cases host with | mk rt _ _ => cases rt with | mk _ _ _ => rfl
          rw [hSet4Eq] at hR1
          obtain ⟨b3, hRelRun, hR3⟩ := releaseByteArray_runs_and_keeps_rel
            (a := replaceHeap a { s4 with released := rest4 })
            (b := { b1 with mem := writeByteArrayWasm b'.data.toList cap b1.mem newAddrW })
            (addr := dstAddr) (hdr := hdrDst4) (t2 := tFinal)
            alloc hR1 code.closed code.recycler code.recycle code.relAdapted code.relFound
            hReadDst4 hExactDst4 hDstKind4 hLimDst4 hApartDst4 hRelHost
          have hB2Eq : ({ bCopy1 with mem := memmoveMem bCopy1.mem (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddrW)) (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW)) copyLen } : Store Unit) =
              { b1 with mem := writeByteArrayWasm b'.data.toList cap b1.mem newAddrW } := by
            simp only [bCopy1, byteArrayAllocatedStore, containerAllocationStore]
            exact congrArg (fun m => { b1 with mem := m }) hMemGrowEq
          -- 5. Execute `retypeObject` on `newAddrW` in `b3`
          have hB3PosPages : 0 < b3.mem.pages := pages_pos_of_allocating alloc hR3
          have hRetRun := byteArrayRetypeObject_runs (tail := []) (b := b3) (raw := newAddrW)
            code.closed code.retypeAdapted code.retypeFound hB3PosPages
          -- 6. Combine via `copySlice_copy_runs`
          have hWasmRun := copySlice_copy_runs (tail := tail)
            code.closed code.dec code.oom code.baAlloc code.copy code.rel code.retype
            code.adapted code.found (by omega) (by omega) hdrDst0.aux2.toBitVec.isLt
            hReqLeMax hInBounds hInSrcHdr0 hInDstHdr0 hInDstHdr3
            hSrcSzWord0 hDstSzWord0 hCapWord0 hNat1 hNat2 hNat3 hDec1 hDec2 hDec3
            hFlagsWord3 hRcWord3 hNoReuseWasm
            hBaAllocRun
            (by simpa [List.append_nil, bCopy1] using hCopy1Run)
            (by simpa [List.append_nil] using hCopy2Run)
            (by rw [hB2Eq]; exact hRelRun)
            hRetRun
          have hR3' : R (replaceHeap a tFinal) b3 := by
            rw [setHeap_clearFailure_eq_replaceHeap, replaceHeap_replaceHeap] at hR3
            exact hR3
          exact .inl ⟨.word32 newAddr, tFinal, b3, rfl, hR3', hWasmRun⟩
      · -- Branch 5: Allocator trapped with marked OOM
        have hTrap := copySlice_oom_alloc_runs (tail := tail)
          code.closed code.dec code.oom code.exp code.baAlloc code.alloc code.copy code.rel code.retype
          code.adapted code.found code.baAllocAdapted code.baAllocFound code.expAdapted code.expFound
          (by omega) (by omega) hdrDst0.aux2.toBitVec.isLt hReqLeMax hInBounds
          hInSrcHdr0 hInDstHdr0 hInDstHdr3
          hSrcSzWord0 hDstSzWord0 hCapWord0 hNat1 hNat2 hNat3 hDec1 hDec2 hDec3
          hFlagsWord3 hRcWord3 hNoReuseWasm hAllocTrap
        refine .inr ⟨sDec3, bDec3, hRDec3, hTrap, hViewDec3, ?_⟩
        intro x t w ev hOk hMode
        rw [hReplyGrow] at hOk
        unfold Primitives.place at hOk
        cases hAlloc : allocateIn (allocateByteArrayWithCapacity b' cap) sDec3.released sDec3 with
        | error e =>
          rw [hAlloc] at hOk; dsimp only at hOk
          by_cases hLack : wordModulus - sDec3.heapCursor < byteArrayReserveBytes cap
          · rw [dite_eq_left hLack] at hOk; cases hOk
          · rw [dite_eq_right hLack] at hOk; cases hOk
        | ok pair =>
          obtain ⟨s', rest, addr⟩ := pair
          rw [hAlloc] at hOk; dsimp only at hOk
          have hS := alloc.frontier hRDec3
          have hSpec := byteArrayWithCapacity_objectWriteSpec hFitB' hCapShort
          have hInitOk : ∃ u a0, allocateByteArrayWithCapacity b' cap .initial = .ok (u, a0) := by
            have hInitFit : MemoryState.initial.heapCursor + align8 (headerBytes + cap) ≤ UInt32.size := by
              have hHB0 : MemoryState.initial.heapCursor = heapBase := rfl
              have hMax : maxImmediatePayload = 2147483647 := rfl
              unfold align8 heapBase at *; omega
            obtain ⟨u, hU0, _⟩ := hSpec.alloc_ok .initial MemoryState.initial_frontierInvariant le_rfl hInitFit
            exact ⟨u, _, hU0⟩
          obtain ⟨u0', a0', hU0'⟩ := hInitOk
          have hSpentU : u0'.heapCursor - MemoryState.initial.heapCursor = align8 (headerBytes + cap) := by
            rw [hSpec.cursor .initial MemoryState.initial_frontierInvariant hU0', Nat.add_sub_cancel_left]
          unfold allocateIn at hAlloc; dsimp only at hAlloc
          rw [hU0'] at hAlloc; dsimp only at hAlloc
          change ReleasedBlockIndex.takeExact sDec3.released (align8 (headerBytes + cap)) = none at hTakeNone
          rw [hSpentU, hTakeNone] at hAlloc
          have hDirect : allocateByteArrayWithCapacity b' cap sDec3 = .ok (s', addr) := by
            cases hD : allocateByteArrayWithCapacity b' cap sDec3 with
            | error _ => rw [hD] at hAlloc; cases hAlloc
            | ok p => rw [hD] at hAlloc; cases hAlloc; rfl
          have hCurEq : s'.heapCursor = sDec3.heapCursor + align8 (headerBytes + cap) :=
            hSpec.cursor sDec3 hS hDirect
          have hTCur : t.heapCursor = s'.heapCursor := by
            cases hRel2 : releaseByteArray { s' with released := rest } dstAddr with
            | error _ => rw [hRel2] at hOk; cases hOk
            | ok t2 =>
              rw [hRel2] at hOk; cases hOk
              unfold releaseByteArray at hRel2
              cases hR : releaseOnce ({ s' with released := rest }, rest) dstAddr true with
              | error _ => rw [hR] at hRel2; cases hRel2
              | ok pair2 =>
                rw [hR] at hRel2; simp only [Except.map, Except.ok.injEq] at hRel2; subst hRel2
                have hDec := releaseOnce_state ({ s' with released := rest }, rest) dstAddr true #[]
                rw [hR] at hDec
                have hDec' : decrementReferenceOnce { s' with released := rest } dstAddr true #[] = .ok pair2.1 := by
                  simpa [Except.map] using hDec.symm
                change pair2.1.heapCursor = ({ s' with released := rest } : MemoryState).heapCursor
                exact decrementReferenceOnce_preserves_heapCursor hDec'
          have hCapEqMem : bDec3.memoryCap n 0 = b.memoryCap n 0 := by
            have hCapsEq : bDec3.memoryCaps = b.memoryCaps := hCaps3.trans (hCaps2.trans hCaps1)
            simp [Wasm.Store.memoryCap, hCapsEq]
          apply hMode.resolve_left
          rintro ⟨hStrict, hFullCap⟩
          change t.heapCursor < UInt32.size at hStrict
          rw [hTCur, hCurEq] at hStrict
          have hCurRep : (replaceHeap a sDec3).host.runtime.heap.heapCursor = sDec3.heapCursor := rfl
          rw [hCurRep] at hOom
          rcases hOom with hEnd | ⟨_, hPages⟩
          · omega
          · rw [hCapEqMem, hFullCap] at hPages
            unfold FirTalos.Resident.Reuse.pagesFor wasmPageBytes at hPages
            omega

/-! ## 5. `operation_of_step_at` & `byteArrayCopySliceOperates` (zero `Served` dependency) -/

/-- Generalization of `JointOwned.operation_of_step` for `CallStepAt`: discharges
`nonrefuse` automatically from `call = .ok` / `HostedExhausted`, and upgrades
`cut (setFrontierStore b g oomFrontierMark)` to `cut (setFrontierStore bDec g oomFrontierMark)`
via `hCutReplace`. -/
theorem operation_of_step_at {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    {tables : ClosureTables} {mod : Spec.Module} {host : TargetOracle}
    {l i : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {z : FirTalos.Linking.Shape} {imp : Wasm.ImportDecl} {fn : Wasm.Function} {o : ExternalOperation} {kind : AbiKind}
    (store : HelperStore (typedTarget mod tables host) n start g dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (hCutReplace : ∀ {a0 b0 t b1}, R a0 b0 → R (replaceHeap a0 t) b1 →
      cut (setFrontierStore b0 g oomFrontierMark) → cut (setFrontierStore b1 g oomFrontierMark))
    (closed : n.imports = []) (emitted : Emitted n) (found : n.funcs[i]? = some fn)
    (imported : m.imports[l]? = some imp) (one : imp.results.length = 1)
    (hostAt : env.funcs[l]? = some (externalFn o kind)) (ordinary : o.isPanicCore = false)
    (step : ∀ {a : Store Host} {b : Store Unit} {args : List Wasm.Value} {lanes : List LaneValue} {tail : List Wasm.Value},
      R a b → decodePhysicalLanes 0 o.signature.params.toList args = .ok lanes →
      TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap →
      (∀ reason, host o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world ≠ .refuse reason) →
      CallStepAt n i g R view cut a b (args.reverse ++ tail) tail
        (host o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world)) :
    Operation m n env' R view cut ends z l [.call i] := by
  obtain ⟨hf', hostAt', returns, traps⟩ := mode.row hostAt
  refine operation_helper closed emitted found imported hostAt' ?_ ?_
  · intro a a' b args vs tail rel inv'
    obtain ⟨inv, bound⟩ := returns rel inv'
    unfold externalFn externalStep at inv; dsimp only at inv
    cases dec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error _ => rw [dec] at inv; simp [trap] at inv
    | ok lanes =>
      rw [dec] at inv; dsimp only at inv
      cases called : a.host.externals.invoke (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
      | error _ => rw [called] at inv; simp [trap] at inv
      | ok pair =>
        obtain ⟨rt', lane⟩ := pair
        rw [called] at inv; dsimp only at inv
        split at inv
        case isFalse => simp [trap] at inv
        simp only [Wasm.HostResult.Return.injEq] at inv
        obtain ⟨rfl, rfl⟩ := inv
        unfold ConcreteExternalImpl.invoke at called
        cases call : a.host.externals.call (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
        | error _ => rw [call] at called; simp at called
        | ok resp =>
          rw [call] at called
          simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at called
          obtain ⟨rfl, rfl⟩ := called
          rw [store.pinned rel] at call
          simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at call
          by_cases here : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
          case neg => simp only [typedTarget, here, ↓reduceIte] at call; cases call
          simp only [typedTarget, here, ↓reduceIte] at call
          have hNoRef : ∀ reason, host o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
              a.host.runtime.heap a.host.runtime.world ≠ .refuse reason := by
            intro reason hRef; rw [hRef] at call; cases call
          rcases step (tail := tail) rel dec here hNoRef with
            ⟨x, t, b', tgt, after, run⟩ | ⟨sDec, bDec, hRDec, out, seen, room⟩
          · rw [tgt] at call
            cases call
            have silent := store.silent after (e := {
              name := o.name, paramKinds := o.signature.params, resultKind := kind, args := lanes.toArray,
              result := x.toLaneValue, heapBefore := a.host.runtime.heap, worldBefore := a.host.runtime.world,
              worldAfter := a.host.runtime.world, isPanicCore := false }) (by
                simp only [hostedServices, Bool.false_eq_true, ↓reduceIte, typedTarget, here, tgt])
            left
            obtain ⟨N, runs⟩ := run
            refine ⟨N, fun fuel le => ?_⟩
            obtain ⟨out, final, ran, rfl, rfl⟩ := runs fuel le
            refine ⟨_, _, ran, by simp [one], ?_⟩
            simpa [ordinary, ConcreteRuntimeState.applyExternalResponse, concreteExternalRequest,
              ConcreteExternalRequest.event, replaceRuntime, replaceHeap, clearFailure] using silent
          · right
            obtain ⟨N, runs⟩ := out
            refine ⟨N, _, _, runs N (Nat.le_refl _), ?_, seen⟩
            cases tgt : host o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world with
            | ok x t w r =>
              rw [tgt] at call
              cases call
              have hCut0 := room x t w r tgt (by
                simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using bound)
              exact hCutReplace rel hRDec hCut0
            | _ => rw [tgt] at call; cases call
  · intro a a' b args tail msg rel inv' ended
    obtain ⟨inv, cut_⟩ := traps rel inv' ended
    have exhausted := store.exhausted a' ended
    unfold externalFn externalStep at inv; dsimp only at inv
    cases dec : decodePhysicalLanes 0 o.signature.params.toList args with
    | error err =>
      rw [dec] at inv; simp only [trap, Wasm.HostResult.Trap.injEq] at inv
      obtain ⟨rfl, _⟩ := inv
      rcases exhausted with ⟨_, bad⟩ | ⟨_, bad⟩ <;> exact (lanes_not_runtime dec _ (Option.some.inj bad)).elim
    | ok lanes =>
      rw [dec] at inv; dsimp only at inv
      cases called : a.host.externals.invoke (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
      | ok pair =>
        obtain ⟨rt', lane⟩ := pair
        rw [called] at inv; dsimp only at inv
        split at inv
        · cases inv
        · simp only [trap, Wasm.HostResult.Trap.injEq] at inv
          obtain ⟨rfl, _⟩ := inv
          simp [HostedExhausted] at exhausted
      | error fail =>
        rw [called] at inv
        simp only [trap, Wasm.HostResult.Trap.injEq] at inv
        obtain ⟨rfl, _⟩ := inv
        unfold ConcreteExternalImpl.invoke at called
        cases call : a.host.externals.call (concreteExternalRequest o kind lanes.toArray) a.host.runtime with
        | ok _ => rw [call] at called; simp [Bind.bind, Except.bind, pure, Except.pure] at called
        | error fail' =>
          rw [call] at called
          simp only [Bind.bind, Except.bind, Except.error.injEq] at called
          subst called
          rw [store.pinned rel] at call
          simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true, ↓reduceIte,
            ExternalOracleReply] at call
          by_cases here : TypedCall mod tables o.name (lanes.toArray.map ConcreteValue.ofLaneValue) a.host.runtime.heap
          · simp only [typedTarget, here, ↓reduceIte] at call
            have hNoRef : ∀ reason, host o.name (lanes.toArray.map ConcreteValue.ofLaneValue)
                a.host.runtime.heap a.host.runtime.world ≠ .refuse reason := by
              intro reason hRef
              rw [hRef] at call; cases call
              simp [HostedExhausted, ConcreteError.toTrap] at exhausted
            rcases step (tail := tail) rel dec here hNoRef with
              ⟨x, t, b', tgt, _⟩ | ⟨sDec, bDec, hRDec, ⟨N, runs⟩, seen, _⟩
            · rw [tgt] at call; cases call
            · exact ⟨N, _, _, runs N (Nat.le_refl _), hCutReplace rel hRDec cut_, seen⟩
          · simp only [typedTarget, here, ↓reduceIte] at call
            cases call
            simp [HostedExhausted, ConcreteError.toTrap] at exhausted

/-- Each import of `ByteArray.copySlice` executes `copySliceTrusted` and matches
`byteArrayCopySliceHostIn` across out-of-bounds, reuse, grow/copy, and marked OOM traps,
with zero `Served` dependency. -/
theorem byteArrayCopySliceOperates
    {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl}
    (orig : hosted.symbolic.imports[l]? = some row)
    (at_ : hosted.adapted.wasmModule.imports[l]? = some imp)
    (covered : ∃ nm, targetOf art.source row = .declaration nm ∧ ByteArrayCopySliceTyped mod nm)
    {fs : List FwFunction} (made : byteArrayCopySliceMake (Fir.Wasm.Emit.BinaryNames.prepare art.source) (targetOf art.source row) (c (targetOf art.source row)) fs)
    (moved : ∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) → ∃ h ∈ art.linked.functions, Moved ρ u h)
    {j q} (hit : (Linker.table before art.linked c ρ).code j l q)
    {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host}
    (store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (byteArrayCopySliceHostIn mod))
      (translated art.linked rows) (linkedReportFinish art.linked) g
      (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends)
    (mode : Mode (translated art.linked rows) hosts.env env' g R cut ends)
    (hViewReplace : ∀ {a0 b0 t b1}, R a0 b0 → R (replaceHeap a0 t) b1 → view b1 = view b0)
    (hCutReplace : ∀ {a0 b0 t b1}, R a0 b0 → R (replaceHeap a0 t) b1 →
      cut (setFrontierStore b0 g oomFrontierMark) → cut (setFrontierStore b1 g oomFrontierMark)) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' R view cut ends
      ((Linker.table before art.linked c ρ).shape j) l q := by
  let nMod := translated art.linked rows
  obtain ⟨nm, eq, hEqNm, declared⟩ := covered
  subst hEqNm
  have key : row.key = .external ``ByteArray.copySlice := by
    have eq' : targetOf art.source row = .declaration ``ByteArray.copySlice := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  rw [eq] at made
  obtain ⟨_, call, rfl⟩ := made
  have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨i, rfl, idx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
  obtain ⟨k, adapted, atIndex, memK, namedK, hAdaptK, hFunc⟩ := decoded_func_of_callIndex site.bytes idx
  obtain ⟨_, there, move⟩ := moved copySliceTrusted (by simp) ⟨k, memK, namedK⟩
  have hInvCS := byteArrayCopySliceHelpers_invariants copySliceTrusted (by simp [byteArrayCopySliceHelpers])
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move hInvCS.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := byteArrayCopySliceRow) orig at_ key declared (kind := .object) rfl
  have hClosedN : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmittedN : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32N : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hKept := compiled_byteArrayCopySliceHelpers_ships site.compiled srcAt key
  have hRecycler : ClosureRecycler art.linked nMod g :=
    compiled_closure_recycler site.compiled site.bytes site.frontier
  obtain ⟨decIdx, hDecCall⟩ := callIndex_of_same_contains (callee := decrementOnceName)
    same hAdaptK (by decide)
  obtain ⟨oomIdx, hOomCall⟩ := callIndex_of_same_contains (callee := oomTrapName)
    same hAdaptK (by decide)
  obtain ⟨baAllocIdx, hBaAllocCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.allocateName)
    same hAdaptK (by decide)
  obtain ⟨copyIdx, hCopyCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.copyBytesName)
    same hAdaptK (by decide)
  obtain ⟨relIdx, hRelCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.releaseConsumedName)
    same hAdaptK (by decide)
  obtain ⟨retypeIdx, hRetypeCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.retypeObjectName)
    same hAdaptK (by decide)
  have hReleases := site.releases hDecCall
  obtain ⟨fBaAlloc, gBaAlloc, sameBaAlloc, hAdaptBaAlloc, hFuncBaAlloc⟩ :=
    kept_func_at (f := ResidentByteArray.allocateFunction) site.bytes hKept
      (by simp [byteArrayCopySliceHelpers]) hBaAllocCall
  have hAdaptBaAllocExact : FirTalos.function art.linked ResidentByteArray.allocateFunction = .ok gBaAlloc := by
    rw [← function_same sameBaAlloc rfl]; exact hAdaptBaAlloc
  obtain ⟨expIdx, hExpCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.expectedAllocationName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains (callee := allocateName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨_, gExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentByteArray.expectedAllocationFunction) site.bytes hKept
      (by simp [byteArrayCopySliceHelpers]) hExpCall
  have hAdaptExpExact : FirTalos.function art.linked ResidentByteArray.expectedAllocationFunction = .ok gExp := by
    rw [← function_same sameExp rfl]; exact hAdaptExp
  obtain ⟨fCopy, gCopy, sameCopy, hAdaptCopy, hFuncCopy⟩ :=
    kept_func_at (f := ResidentByteArray.copyBytesFunction) site.bytes hKept
      (by simp [byteArrayCopySliceHelpers]) hCopyCall
  have hAdaptCopyExact : FirTalos.function art.linked ResidentByteArray.copyBytesFunction = .ok gCopy := by
    rw [← function_same_copyBytes sameCopy]; exact hAdaptCopy
  obtain ⟨fRel, gRel, sameRel, hAdaptRel, hFuncRel⟩ :=
    kept_func_at (f := releaseConsumedTrusted) site.bytes hKept
      (by simp [byteArrayCopySliceHelpers]) hRelCall
  have hAdaptRelExact : FirTalos.function art.linked releaseConsumedTrusted = .ok gRel := by
    rw [← function_same sameRel rfl]; exact hAdaptRel
  obtain ⟨recIdx, hRecCall⟩ := callIndex_of_same_contains (callee := recycleName)
    sameRel hAdaptRel (by decide)
  obtain ⟨fRetype, gRetype, sameRetype, hAdaptRetype, hFuncRetype⟩ :=
    kept_func_at (f := ResidentByteArray.retypeObjectFunction) site.bytes hKept
      (by simp [byteArrayCopySliceHelpers]) hRetypeCall
  have hAdaptRetypeExact : FirTalos.function art.linked ResidentByteArray.retypeObjectFunction = .ok gRetype := by
    rw [← function_same sameRetype rfl]; exact hAdaptRetype
  obtain ⟨gAlloc, gOom, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩ :=
    site_allocator_and_oom_decoded site hAllocCall hOomCall
  have hMemOfKept : ∀ {f : FwFunction}, f ∈ byteArrayCopySliceHelpers →
      ∃ g' ∈ art.linked.functions, g'.name = f.name ∧ g'.signature = f.signature := by
    intro f hf
    have hThere : ∃ g' ∈ art.linked.functions, g'.name = f.name := by
      simp only [byteArrayCopySliceHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨k, memK, namedK⟩
      · obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hBaAllocCall (by simp [site.bytes.closed])
        injection hEq with hEq; exact ⟨_, Array.getElem_mem hLt, hEq.symm⟩
      · obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hExpCall (by simp [site.bytes.closed])
        injection hEq with hEq; exact ⟨_, Array.getElem_mem hLt, hEq.symm⟩
      · obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hRetypeCall (by simp [site.bytes.closed])
        injection hEq with hEq; exact ⟨_, Array.getElem_mem hLt, hEq.symm⟩
      · obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hCopyCall (by simp [site.bytes.closed])
        injection hEq with hEq; exact ⟨_, Array.getElem_mem hLt, hEq.symm⟩
      · obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hRelCall (by simp [site.bytes.closed])
        injection hEq with hEq; exact ⟨_, Array.getElem_mem hLt, hEq.symm⟩
    obtain ⟨g', hg', hSame'⟩ := hKept f hf hThere
    exact ⟨g', hg', hSame'.name, by simp [Fir.Wasm.Function.signature, hSame'.params, hSame'.results]⟩
  have hDecSig : ∃ f ∈ art.linked.functions, f.name = decrementOnceName ∧
      f.signature = { params := #[.tobject, .uint32], results := #[] } := by
    obtain ⟨g', df, madeDf, keptDf⟩ := FirTalos.Binary.HelperStays.compiled_ships site.compiled
    have hNameDf := (FirTalos.Binary.HelperStays.release_group (g := g') madeDf).2.1
    obtain ⟨j', hLt, hEq, _⟩ := FirTalos.Linker.defined_target hDecCall (by simp [site.bytes.closed])
    injection hEq with hEq
    obtain ⟨f, hfMem, hSameF⟩ := keptDf df (by simp) ⟨_, Array.getElem_mem hLt, hEq.symm.trans hNameDf.symm⟩
    have hDfSig : df.signature = { params := #[.tobject, .uint32], results := #[] } := by
      unfold ResidentRelease.decrementOnceFunction at madeDf
      split at madeDf
      · cases madeDf
      · cases hB : ResidentRelease.decrementOnceBody art.source.closureDescriptors true with
        | error _ => simp [hB] at madeDf
        | ok body =>
          simp only [hB, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at madeDf
          cases madeDf
          simp [Fir.Wasm.Function.signature]
    exact ⟨f, hfMem, hSameF.name.trans hNameDf,
      by simp [Fir.Wasm.Function.signature, hSameF.params, hSameF.results, ← hDfSig, Fir.Wasm.Function.signature]⟩
  have hOomSig : ∃ f ∈ art.linked.functions, f.name = oomTrapName ∧
      f.signature = (ResidentAllocator.oomTrapFunction 0).signature := by
    obtain ⟨f, gF, _, hfMem, hfNm, hFAdapt, hFFunc⟩ := decoded_func_of_callIndex site.bytes hOomCall
    cases Option.some.inj (hFFunc.symm.trans hFoundOom)
    have hSigF := FirTalos.Correctness.function_preserves_signature hFAdapt
    have hSigO := FirTalos.Correctness.function_preserves_signature hAdaptOom
    have hPE : f.params = #[] := by
      have hLen := congrArg List.length (hSigF.1.symm.trans hSigO.1)
      simpa [ResidentAllocator.oomTrapFunction] using hLen
    have hRE : f.results = #[] := by
      have hLen := congrArg List.length (hSigF.2.2.symm.trans hSigO.2.2)
      simpa [ResidentAllocator.oomTrapFunction] using hLen
    exact ⟨f, hfMem, hfNm, by simp [Fir.Wasm.Function.signature, hPE, hRE, ResidentAllocator.oomTrapFunction]⟩
  have hAdaptExact : FirTalos.function art.linked copySliceTrusted = .ok adapted := by
    rw [← function_same_copySliceTrusted site.bytes.valid site.bytes.closed site.bytes.hasMemory memK same
      hDecSig hOomSig
      (hMemOfKept (f := ResidentByteArray.allocateFunction) (by simp [byteArrayCopySliceHelpers]))
      (hMemOfKept (f := ResidentByteArray.copyBytesFunction) (by simp [byteArrayCopySliceHelpers]))
      (hMemOfKept (f := releaseConsumedTrusted) (by simp [byteArrayCopySliceHelpers]))
      (hMemOfKept (f := ResidentByteArray.retypeObjectFunction) (by simp [byteArrayCopySliceHelpers]))]
    exact hAdaptK
  have code : Decoded art.linked nMod g i decIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx
      adapted gBaAlloc gExp gCopy gRel gRetype gAlloc gOom :=
    ⟨hClosedN, hMem32N, hRecycler, hDecCall, hOomCall, hExpCall, hBaAllocCall, hAllocCall, hCopyCall,
      hRelCall, hRecCall, hRetypeCall, hAdaptExact, hFunc, hAdaptBaAllocExact, hFuncBaAlloc, hAdaptExpExact,
      hFuncExp, hAdaptCopyExact, hFuncCopy, hAdaptRelExact, hFuncRel, hAdaptRetypeExact, hFuncRetype,
      hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩
  refine operation_of_step_at store mode hCutReplace hClosedN hEmittedN hFunc at_ one atHost ordinary ?_
  intro a b args lanes tail rel dec here hNoRef
  have dec : decodePhysicalLanes 0 [.object, .tobject, .object, .tobject, .tobject, .uint8] args = .ok lanes := by
    rw [sig] at dec; exact dec
  obtain ⟨srcAddr, _, _, rfl, rfl, rest1⟩ := decode_word_head rfl dec
  obtain ⟨srcOffW, _, _, rfl, rfl, rest2⟩ := decode_word_head rfl rest1
  obtain ⟨dstAddr, _, _, rfl, rfl, rest3⟩ := decode_word_head rfl rest2
  obtain ⟨dstOffW, _, _, rfl, rfl, rest4⟩ := decode_word_head rfl rest3
  obtain ⟨lenW, _, _, rfl, rfl, rest5⟩ := decode_word_head rfl rest4
  obtain ⟨exactW, _, _, rfl, rfl, done⟩ := decode_word_head rfl rest5
  obtain ⟨rfl, rfl⟩ := decode_words_done done
  have hNameOp : op.name = ``ByteArray.copySlice := name
  have mapped : [LaneValue.word32 srcAddr, LaneValue.word32 srcOffW, LaneValue.word32 dstAddr,
      LaneValue.word32 dstOffW, LaneValue.word32 lenW, LaneValue.word32 exactW].toArray.map
        ConcreteValue.ofLaneValue =
      #[.word32 srcAddr, .word32 srcOffW, .word32 dstAddr, .word32 dstOffW, .word32 lenW, .word32 exactW] := by
    simp [ConcreteValue.ofLaneValue]
  rw [hNameOp, mapped] at here hNoRef ⊢
  obtain ⟨src, srcOff, dst, dstOff, len, exact, obs, ran⟩ := observe_copySlice_of_typed here rfl hNoRef
  rw [← ran] at hNoRef ⊢
  exact step (tail := tail) code hReleases store.allocating store.writing (store.clean rel) hViewReplace rel obs hNoRef

end FirTalos.Binary.ByteArrayCopySliceRun
