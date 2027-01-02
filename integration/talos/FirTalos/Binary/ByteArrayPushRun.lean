import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.ArrayCall
import FirTalos.Binary.ByteArrayPushFrame
import FirTalos.Binary.ByteArrayPushService
import FirTalos.Binary.ByteArrayPushSite
import FirTalos.Binary.JointArrayAllocCore
import FirTalos.Binary.JointRows
import FirTalos.Binary.ClosureRecycler

/-!
# Executing `ByteArray.push` against `byteArrayPushReply`

Connects the linked Wasm helper `ResidentByteArray.pushFunctionFor .trusted`
(`pushTrusted`) to `byteArrayPushReply` across all four execution outcomes:
1. Exclusive in-place reuse (`size + 1 ≤ cap`, `!persistent`, `!isFrozen`, `rc = 1`):
   `push_reuse_runs` + `pushInPlace_keeps_rel`.
2. Grow/copy + release + retype (`size + 1 ≤ maxContainerBytes`, non-reusable,
   allocator succeeds): `push_grow_runs` + `byteArray_allocBlock_dispatch` +
   `byteArrayAllocate_runs` + `copyBytes_runs` + `push_grow_mem_eq` +
   `releaseByteArray_runs_and_keeps_rel` + `byteArrayRetypeObject_runs`.
3. Allocator marked OOM trap (`size + 1 ≤ maxContainerBytes`, non-reusable,
   allocator traps on address-space or page-cap exhaustion): `push_oom_alloc_runs`.
4. Oversized required size marked OOM trap (`maxContainerBytes < size + 1`):
   `push_oom_required_runs_tail`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayPushRun

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Linking.Joint.ArrayAlloc (site_allocator_and_oom_decoded)
open FirTalos.Linking.Joint.ByteArrayPush
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Concrete.ResidentRelease (residentHeaderWord)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction recycleName
  oomTrapName oomTrapFunction oomFrontierMark)
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.LinkerStringRead (callIndex_of_same_contains kept_func_at)
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray
open FirTalos.Binary.ByteArrayPushFrame
open FirTalos.Linking (ClosureRecycler compiled_closure_recycler)
open FirTalos.Binary.CompiledTransport (checkInstructions_same indexed_same)
open FirTalos.DecrementPass (check_cons ifElse_flow keep_flow)

open private pushTrusted_body wp_selectReusable_false adaptedSelectDoubledCapacity
  adaptedSelectDoubledCapacity_push from FirTalos.Binary.LinkerByteArray
open private prepareAppend appendByteAddress selectReusableDestination selectDoubledCapacity
  equalsConst oomWhenTrue load32 validateByteArrayInput u32 destinationParam valueParam
  addressLocal sizeLocal capacityLocal newSizeLocal newCapacityLocal appendCountLocal reuseLocal
  rawLocal savedScratchLocal objectResultLocal
  from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (pushFunctionFor releaseConsumedFunctionFor)
open private representativeKind from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ## 0. Adapting `HelperStays.Same` helpers without requiring `.ret` termination -/

/-- Structural context agreement for `checkInstructions` restricted to calls in `targets`
(when `allowGlobals` is false, global instructions are disallowed). -/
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

/-- `copyBytesFunction` has zero locals and makes no calls or global accesses, so any `Same`
function has identical `CheckContext` (up to `exported`) and hence identical `FirTalos.function`. -/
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

private theorem check_pushTrusted_of_sigs {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hOom : m.callSignature? (.declaration oomTrapName) = some (ResidentAllocator.oomTrapFunction 0).signature)
    (hAlloc : m.callSignature? (.declaration ResidentByteArray.allocateName) = some ResidentByteArray.allocateFunction.signature)
    (hCopy : m.callSignature? (.declaration ResidentByteArray.copyBytesName) = some ResidentByteArray.copyBytesFunction.signature)
    (hRel : m.callSignature? (.declaration ResidentByteArray.releaseConsumedName) = some releaseConsumedTrusted.signature)
    (hRet : m.callSignature? (.declaration ResidentByteArray.retypeObjectName) = some ResidentByteArray.retypeObjectFunction.signature) :
    Fir.Wasm.checkInstructions
      { module := m, function := pushTrusted,
        locals := (pushTrusted.params ++ pushTrusted.locals).toList }
      (some []) pushTrusted.body = .ok { fallthrough := none, branches := [] } := by
  let ctx : Fir.Wasm.CheckContext :=
    { module := m, function := pushTrusted,
      locals := (pushTrusted.params ++ pushTrusted.locals).toList }
  have hMem' : ctx.module.memory.isSome = true := hMem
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
  have hBodyFlat : pushTrusted.body = [
      .i32Const .uint32 1, .localSet appendCountLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal,
      .localGet sizeLocal, .localGet appendCountLocal, .i32Add, .localSet newSizeLocal,
      .localGet newSizeLocal, .localGet sizeLocal, .i32LtU,
      .ifElse [.call (.declaration oomTrapName)] [],
      .localGet appendCountLocal, .i32Const .uint32 0, .i32Eq,
      .ifElse [.localGet destinationParam, .ret] [],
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
        .localGet newSizeLocal, .localGet newSizeLocal, .i32Add, .localSet newCapacityLocal,
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newCapacityLocal, .i32LtU,
        .ifElse [.i32Const .uint32 (u32 maxContainerBytes), .localSet newCapacityLocal] []],
      .localGet reuseLocal,
      .ifElse [
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .i32Const .uint32 0, .i32Add,
        .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
        .localGet destinationParam, .ret] [
        .localGet newSizeLocal, .localGet newCapacityLocal,
        .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
        .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName),
        .ret]] := rfl
  change Fir.Wasm.checkInstructions ctx (some []) pushTrusted.body = _
  rw [hBodyFlat]
  simp only [Fir.Wasm.checkInstructions_cons, Fir.Wasm.checkInstructions_nil,
    Fir.Wasm.checkInstruction, checkLoadPhysical, checkStorePhysical,
    hMem', hOom', hAlloc', hCopy', hRel', hRet']
  rfl

private theorem flow_fallthrough_none_of_pushTrusted {c : Fir.Wasm.CheckContext}
    {flow : Fir.Wasm.Flow}
    (hChk : Fir.Wasm.checkInstructions c (some []) pushTrusted.body = .ok flow) :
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
  have hSplit : ∃ p t0 f0, pushTrusted.body = p ++ [.ifElse (t0 ++ [.ret]) (f0 ++ [.ret])] := by
    have hFlat : pushTrusted.body = [
      .i32Const .uint32 1, .localSet appendCountLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal,
      .localGet sizeLocal, .localGet appendCountLocal, .i32Add, .localSet newSizeLocal,
      .localGet newSizeLocal, .localGet sizeLocal, .i32LtU,
      .ifElse [.call (.declaration oomTrapName)] [],
      .localGet appendCountLocal, .i32Const .uint32 0, .i32Eq,
      .ifElse [.localGet destinationParam, .ret] [],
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
        .localGet newSizeLocal, .localGet newSizeLocal, .i32Add, .localSet newCapacityLocal,
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newCapacityLocal, .i32LtU,
        .ifElse [.i32Const .uint32 (u32 maxContainerBytes), .localSet newCapacityLocal] []],
      .localGet reuseLocal,
      .ifElse [
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .i32Const .uint32 0, .i32Add,
        .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
        .localGet destinationParam, .ret] [
        .localGet newSizeLocal, .localGet newCapacityLocal,
        .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
        .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName),
        .ret]] := rfl
    rw [hFlat]
    refine ⟨[
      .i32Const .uint32 1, .localSet appendCountLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal,
      .localGet sizeLocal, .localGet appendCountLocal, .i32Add, .localSet newSizeLocal,
      .localGet newSizeLocal, .localGet sizeLocal, .i32LtU,
      .ifElse [.call (.declaration oomTrapName)] [],
      .localGet appendCountLocal, .i32Const .uint32 0, .i32Eq,
      .ifElse [.localGet destinationParam, .ret] [],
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
        .localGet newSizeLocal, .localGet newSizeLocal, .i32Add, .localSet newCapacityLocal,
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newCapacityLocal, .i32LtU,
        .ifElse [.i32Const .uint32 (u32 maxContainerBytes), .localSet newCapacityLocal] []],
      .localGet reuseLocal],
      [.localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet sizeLocal, .i32Add,
       .localGet valueParam, .i32Store8 .uint8 0,
       .localGet destinationParam, .i32Const .uint32 0, .i32Add,
       .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
       .localGet destinationParam],
      [.localGet newSizeLocal, .localGet newCapacityLocal,
       .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
       .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet sizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
       .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet sizeLocal, .i32Add,
       .localGet valueParam, .i32Store8 .uint8 0,
       .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
       .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName)],
      rfl⟩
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

private theorem function_same_pushTrusted {m : Fir.Wasm.Module} {e : Fir.Wasm.Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hClosed : m.imports = #[])
    (hHasMem : m.memory.isSome = true)
    (hMem : e ∈ m.functions)
    (same : Same pushTrusted e)
    (hOom : ∃ f ∈ m.functions, f.name = oomTrapName ∧ f.signature = (ResidentAllocator.oomTrapFunction 0).signature)
    (hAlloc : ∃ f ∈ m.functions, f.name = ResidentByteArray.allocateName ∧ f.signature = ResidentByteArray.allocateFunction.signature)
    (hCopy : ∃ f ∈ m.functions, f.name = ResidentByteArray.copyBytesName ∧ f.signature = ResidentByteArray.copyBytesFunction.signature)
    (hRel : ∃ f ∈ m.functions, f.name = ResidentByteArray.releaseConsumedName ∧ f.signature = releaseConsumedTrusted.signature)
    (hRet : ∃ f ∈ m.functions, f.name = ResidentByteArray.retypeObjectName ∧ f.signature = ResidentByteArray.retypeObjectFunction.signature) :
    FirTalos.function m e = FirTalos.function m pushTrusted := by
  have hValE := Fir.Wasm.validateFunction_ok_of_validateModule m e hValid (by simpa using hMem)
  obtain ⟨flowE, hChkIdxE⟩ := Fir.Wasm.checkInstructions_ok_of_validateFunction m e hValE
  have hChkE : Fir.Wasm.checkInstructions
      { module := m, function := e, locals := (e.params ++ e.locals).toList }
      (some []) e.body = .ok flowE :=
    (checkInstructions_same (indexed_same hClosed hValE) (some []) e.body).trans hChkIdxE
  rw [same.body] at hChkE
  have hNoneE : flowE.fallthrough = none := flow_fallthrough_none_of_pushTrusted hChkE
  have hLastIf : ∃ t f, pushTrusted.body.getLast? = some (.ifElse t f) := by
    have hFlat : pushTrusted.body = [
      .i32Const .uint32 1, .localSet appendCountLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux1Offset), .localSet sizeLocal,
      .localGet destinationParam, .i32Load .uint32 (u32 headerAux2Offset), .localSet capacityLocal,
      .localGet sizeLocal, .localGet appendCountLocal, .i32Add, .localSet newSizeLocal,
      .localGet newSizeLocal, .localGet sizeLocal, .i32LtU,
      .ifElse [.call (.declaration oomTrapName)] [],
      .localGet appendCountLocal, .i32Const .uint32 0, .i32Eq,
      .ifElse [.localGet destinationParam, .ret] [],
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
        .localGet newSizeLocal, .localGet newSizeLocal, .i32Add, .localSet newCapacityLocal,
        .i32Const .uint32 (u32 maxContainerBytes), .localGet newCapacityLocal, .i32LtU,
        .ifElse [.i32Const .uint32 (u32 maxContainerBytes), .localSet newCapacityLocal] []],
      .localGet reuseLocal,
      .ifElse [
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .i32Const .uint32 0, .i32Add,
        .localGet newSizeLocal, .i32Store .uint32 (u32 headerAux1Offset),
        .localGet destinationParam, .ret] [
        .localGet newSizeLocal, .localGet newCapacityLocal,
        .call (.declaration ResidentByteArray.allocateName), .localSet addressLocal,
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet destinationParam, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .call (.declaration ResidentByteArray.copyBytesName),
        .localGet addressLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
        .localGet sizeLocal, .i32Add,
        .localGet valueParam, .i32Store8 .uint8 0,
        .localGet destinationParam, .call (.declaration ResidentByteArray.releaseConsumedName),
        .localGet addressLocal, .call (.declaration ResidentByteArray.retypeObjectName),
        .ret]] := rfl
    rw [hFlat]
    exact ⟨_, _, rfl⟩
  obtain ⟨tL, fL, hLastEq⟩ := hLastIf
  have hTermE : FirTalos.functionTerminal m e = [.unreachable] := by
    unfold FirTalos.functionTerminal
    simp only [same.body, hChkE, hNoneE, Option.isNone_none, ↓reduceIte, hLastEq]
  have hCallOf : ∀ {nm : Name} {sig : Fir.Wasm.Signature},
      (∃ f ∈ m.functions, f.name = nm ∧ f.signature = sig) →
      m.callSignature? (.declaration nm) = some sig := by
    rintro nm sig ⟨f, hf, rfl, rfl⟩
    exact callSignature?_of_closed_mem hValid hClosed hf
  have hChkP := check_pushTrusted_of_sigs hHasMem (hCallOf hOom) (hCallOf hAlloc)
    (hCallOf hCopy) (hCallOf hRel) (hCallOf hRet)
  have hTermP : FirTalos.functionTerminal m pushTrusted = [.unreachable] := by
    unfold FirTalos.functionTerminal
    simp only [hChkP, Option.isNone_none, ↓reduceIte, hLastEq]
  exact function_same_of_terminal same (hTermE.trans hTermP.symm)

/-! ## 1. Decoded callee bundle -/

/-- Decoded call indices, Wasm functions, and closure recycler for `ByteArray.push`. -/
structure Decoded (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (g idx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx : Nat)
    (gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom : Wasm.Function) : Prop where
  closed : n.imports = []
  mem32 : n.memIs64 = false
  recycler : ClosureRecycler sm n g
  oom : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  exp : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx
  baAlloc : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx
  alloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  copy : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx
  rel : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx
  recycle : FirTalos.callIndex? sm (.declaration recycleName) = some recIdx
  retype : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retypeIdx
  adapted : FirTalos.function sm pushTrusted = .ok gf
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

/-! ## 2. Trap-propagation helpers with arbitrary stack tail -/

/-- When `size + 1` exceeds `maxContainerBytes` (and fits `UInt32`), `pushTrusted`
traps via `oomTrap` regardless of the remaining operand stack `tail`. -/
theorem push_oom_required_runs_tail {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {g fIdx oomIdx allocIdx copyIdx relIdx retIdx : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {dest flags rc : UInt32} {cap size : Nat} {val : UInt8}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : ∃ v, b.globals.globals[g]? = some v)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hRequiredU32 : size + 1 < UInt32.size)
    (hRequiredOver : maxContainerBytes < size + 1)
    (hCapLeMax : cap ≤ maxContainerBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap) :
    ∃ N, ∀ fuel ≥ N, Wasm.run fuel n fIdx b ([.i32 val.toUInt32, .i32 dest] ++ tail) {} =
      .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
  have hBase := push_oom_required_runs (val := val) hClosed hOomCall hAllocCall hCopyCall hRelCall hRetCall
    hAdapt hFound hOomAdapt hOomFound hGlobal hInHdr hRequiredU32 hRequiredOver hCapLeMax
    hFlags hRc hSz hCap
  obtain ⟨N, hAll⟩ := hBase
  refine ⟨N, fun fuel hF => ?_⟩
  have hStep := hAll fuel hF
  have hTake : (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest] ++ tail).take gf.numParams) =
      ([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest].take gf.numParams) := by
    simp [hNP]
  unfold Wasm.run at hStep ⊢
  rw [hClosed] at hStep ⊢
  simp only [List.length_nil, List.getElem?_nil, Nat.sub_zero, hFound] at hStep ⊢
  rw [hTake]
  cases hEx : Wasm.exec fuel n b (gf.toLocals ([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest].take gf.numParams).reverse) gf.body {} with
  | Fallthrough _ _ | Return _ _ | Invalid _ | OutOfFuel | Throwing _ _ =>
    rw [hEx] at hStep; cases hStep
  | Break d _ _ =>
    cases d <;> (rw [hEx] at hStep; cases hStep)
  | ReturnCall fIdx2 args2 st2 =>
    rw [hEx] at hStep; dsimp only at hStep ⊢
    cases hTail : Wasm.runTail fuel n fIdx2 args2 st2 {} with
    | Success _ _ | Invalid _ | OutOfFuel | Thrown _ _ _ =>
      rw [hTail] at hStep; cases hStep
    | Trap st msg =>
      rw [hTail] at hStep; exact hStep
  | Trap st msg =>
    rw [hEx] at hStep; exact hStep

/-- When `size + 1 ≤ maxContainerBytes`, in-place reuse is disallowed, and the underlying
bump allocator traps with marked OOM (`bOom`), `pushTrusted` propagates the exact same
marked OOM trap. -/
theorem push_oom_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {fIdx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx retIdx : Nat}
    {gf gBaAlloc gExp : Wasm.Function}
    {b bOom : Wasm.Store Unit} {dest flags rc : UInt32} {size cap : Nat} {val : UInt8}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hExpCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.expectedAllocationName) = some expIdx)
    (hBaAllocCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.allocateName) = some baAllocIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hCopyCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.copyBytesName) = some copyIdx)
    (hRelCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.releaseConsumedName) = some relIdx)
    (hRetCall : FirTalos.callIndex? sm (.declaration ResidentByteArray.retypeObjectName) = some retIdx)
    (hAdapt : FirTalos.function sm pushTrusted = .ok gf)
    (hFound : n.funcs[fIdx]? = some gf)
    (hBaAllocA : FirTalos.function sm ResidentByteArray.allocateFunction = .ok gBaAlloc)
    (hBaAllocF : n.funcs[baAllocIdx]? = some gBaAlloc)
    (hExpA : FirTalos.function sm ResidentByteArray.expectedAllocationFunction = .ok gExp)
    (hExpF : n.funcs[expIdx]? = some gExp)
    (hRequiredLeMax : size + 1 ≤ maxContainerBytes)
    (hCapU32 : cap < UInt32.size)
    (hInHdr : dest.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes)
    (hFlags : b.mem.read32 (dest + UInt32.ofNat headerFlagsOffset) = flags)
    (hRc : b.mem.read32 (dest + UInt32.ofNat headerRefCountOffset) = rc)
    (hSz : b.mem.read32 (dest + UInt32.ofNat headerAux1Offset) = UInt32.ofNat size)
    (hCap : b.mem.read32 (dest + UInt32.ofNat headerAux2Offset) = UInt32.ofNat cap)
    (hNoReuse : cap < size + 1 ∨ flags ≠ liveFlag ∨ rc ≠ 1)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b
        [.i32 (UInt32.ofNat (align8 (headerBytes + ResidentByteArray.sharedGrowthCapacity (size + 1))))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n fIdx b ([.i32 val.toUInt32, .i32 dest] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by simp [Wasm.Function.numParams, hSig.1, pushTrusted, pushFunctionFor]
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    simp [hSig.2.1, pushTrusted, pushFunctionFor, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hGrowU32 := FirTalos.Binary.ByteArrayTail.doubledRequired_lt_u32 (size + 1) hRequiredLeMax
  have hGrowLeMax : ResidentByteArray.sharedGrowthCapacity (size + 1) ≤ maxImmediatePayload :=
    Nat.min_le_right _ _
  have hSizeLeGrow : size + 1 ≤ ResidentByteArray.sharedGrowthCapacity (size + 1) :=
    Nat.le_min.mpr ⟨by omega, hRequiredLeMax⟩
  have hBaOom := byteArrayAllocate_oom_alloc_runs (tail := [])
    (size := size + 1) (cap := ResidentByteArray.sharedGrowthCapacity (size + 1))
    hClosed hOomCall hExpCall hAllocCall hBaAllocA hBaAllocF hExpA hExpF
    hSizeLeGrow hGrowLeMax hAllocOom
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [pushTrusted_body hOomCall hBaAllocCall hCopyCall hRelCall hRetCall hAdapt]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 val.toUInt32, Wasm.Value.i32 dest] ++ tail).take gf.numParams).reverse =
      { params := [.i32 dest, .i32 val.toUInt32],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  have hAdd1 : (1 : UInt32) + UInt32.ofNat size = UInt32.ofNat (size + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega),
      show (1 : UInt32).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]; omega
  have hDouble : UInt32.ofNat (size + 1) + UInt32.ofNat (size + 1) = UInt32.ofNat (2 * (size + 1)) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' hGrowU32,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hNoOv1 : ¬ (UInt32.ofNat (size + 1) < UInt32.ofNat size) := by
    change ¬ ((UInt32.ofNat (size + 1)).toNat < (UInt32.ofNat size).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]; omega
  have hNoReqOom : ¬ (UInt32.ofNat maxContainerBytes < UInt32.ofNat (size + 1)) := by
    change ¬ ((UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat (size + 1)).toNat)
    rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hB20 : ¬ (dest.toNat + (UInt32.ofNat headerAux1Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux1Offset at *; simp; omega
  have hB24 : ¬ (dest.toNat + (UInt32.ofNat headerAux2Offset).toNat + 4 > b.mem.pages * 65536) := by
    unfold wasmPageBytes headerBytes headerAux2Offset at *; simp; omega
  simp only [List.append_assoc, List.cons_append, Wasm.wp_const_cons, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_load32_cons,
    ite_eq_right hB20, ite_eq_right hB24, hSz, hCap, Wasm.wp_add_cons, hAdd1, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show 0 < 2 by decide,
    show ¬ (3 < 2) by decide, show 3 < 2 + 10 by decide,
    show ¬ (4 < 2) by decide, show 4 < 2 + 10 by decide,
    show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 3 - 2 = 1 by decide, show 4 - 2 = 2 by decide, show 5 - 2 = 3 by decide,
    show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by simp only [hNoOv1, ↓reduceIte]; decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (7 < 2) by decide, show 7 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 7 - 2 = 5 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]; rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.set_cons_zero, List.set_cons_succ, show 8 - 2 = 6 by decide]
  refine wp_selectReusable_false (by rfl) (by rfl) (by rfl) hInHdr hFlags hRc
    (by rw [UInt32.toNat_ofNat_of_lt' hCapU32, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hNoReuse) ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
  apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
  rw [adaptedSelectDoubledCapacity_push]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 2 = 3 by decide]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by simp only [hNoReqOom, ↓reduceIte]; decide)]
  rw [Wasm.wp_nil]; dsimp only
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons, hDouble, Wasm.wp_localSet_cons,
    Wasm.Locals.set?, Wasm.wp_ltU_cons,
    List.length_cons, List.length_nil, show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
    show ¬ (6 < 2) by decide, show 6 < 2 + 10 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_zero, List.set_cons_succ,
    show 5 - 2 = 3 by decide, show 6 - 2 = 4 by decide]
  have hClamp : maxContainerBytes < 2 * (size + 1) ∨ 2 * (size + 1) ≤ maxContainerBytes := by omega
  apply Wasm.wp_iff_cons rfl
  rcases hClamp with hClamp | hNoClamp
  · have hClamp32 : UInt32.ofNat maxContainerBytes < UInt32.ofNat (2 * (size + 1)) := by
      change (UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat (2 * (size + 1))).toNat
      rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
        UInt32.toNat_ofNat_of_lt' hGrowU32]
      exact hClamp
    rw [ite_eq_left (by simp only [hClamp32, ↓reduceIte]; decide)]
    have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + 1) = maxContainerBytes :=
      FirTalos.Binary.ByteArrayTail.sharedGrowthCapacity_eq_max (size + 1) hClamp
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_const_cons,
      Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_nil,
      List.length_cons, List.length_nil, show ¬ (6 < 2) by decide, show 6 < 2 + 10 by decide,
      show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
      List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
      show 6 - 2 = 4 by decide, show 8 - 2 = 6 by decide]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 2 = 3 by decide,
      show 6 - 2 = 4 by decide]
    rw [← hGrowthEq]
    exact wp_call_trap hBaOom rfl
  · have hNoClamp32 : ¬ (UInt32.ofNat maxContainerBytes < UInt32.ofNat (2 * (size + 1))) := by
      change ¬ ((UInt32.ofNat maxContainerBytes).toNat < (UInt32.ofNat (2 * (size + 1))).toNat)
      rw [UInt32.toNat_ofNat_of_lt' (by unfold maxContainerBytes; decide),
        UInt32.toNat_ofNat_of_lt' hGrowU32]
      omega
    rw [ite_eq_right (by simp only [hNoClamp32, ↓reduceIte]; decide)]
    have hGrowthEq : ResidentByteArray.sharedGrowthCapacity (size + 1) = 2 * (size + 1) :=
      Nat.min_eq_left hNoClamp
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_nil,
      List.length_cons, List.length_nil,
      show ¬ (8 < 2) by decide, show 8 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 8 - 2 = 6 by decide]
    apply Wasm.wp_iff_cons rfl; rw [ite_eq_right (by decide)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, show ¬ (5 < 2) by decide, show 5 < 2 + 10 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 10 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, show 5 - 2 = 3 by decide,
      show 6 - 2 = 4 by decide]
    rw [← hGrowthEq]
    exact wp_call_trap hBaOom rfl

/-! ## 3. Observing a typed `ByteArray.push` call -/

/-- Live source/resident witness recovered from a typed `ByteArray.push` call. -/
structure ObservedPush (tables : ClosureTables) (s : MemoryState)
    (dest : Word32) (valW : Word32) (ba : ByteArray) (val : UInt8) : Prop where
  valWord : valW = Word32.ofUInt8 val
  witness : ∃ (h : Spec.Heap .bits32) (am : AddrMap) (l : Spec.Location) (cell : Spec.HeapCell .bits32),
    MemRel true tables h s am ∧ h[l]? = some cell ∧ cell.live = true ∧
      cell.object = .byteArray ba ∧ am l = some dest

/-- Recover the live `ByteArray` cell and byte value from a typed `ByteArray.push` host call. -/
theorem observe_push_of_typed {m : Spec.Module} {tables : ClosureTables}
    {dest valW : Word32} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (typed : TypedCall m tables ``ByteArray.push #[.word32 dest, .word32 valW] s)
    (host : byteArrayPushHostIn m ``ByteArray.push #[.word32 dest, .word32 valW] s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    ∃ ba val, ObservedPush tables s dest valW ba val ∧ byteArrayPushReply dest ba val s w = reply := by
  obtain ⟨_, dHost, p0, p1, aHost, a1Host, c0, c1, ba, val, foundHost, _, hPsHost, hArgsHost,
    _, _, hContAt, hBaHost, hValHost, _, hReply⟩ := byteArrayPushHostIn_inv host nonrefuse
  rcases ConcreteValue.word32.inj (List.cons.inj hArgsHost).1 with rfl
  rcases (List.cons.inj (List.cons.inj hArgsHost).2).1 with rfl
  obtain ⟨q, h, am, hQName, wf, _, live, _, mem, vals⟩ := typed
  obtain ⟨_, d, found, _, params, _, _, _, _, bound⟩ := wf
  rw [← hQName] at found
  cases Option.some.inj (foundHost.symm.trans found)
  obtain ⟨same, _⟩ := arguments_eq mem.1 (fun _ m => LiveArgs.value live m) bound vals
  have hQSize : q.args.size = 2 := by simpa using vals.1.symm
  obtain ⟨v0, v1, hArgs⟩ : ∃ v0 v1, q.args = #[v0, v1] := by
    cases hL : q.args.toList with
    | nil => simp [Array.size_eq_length_toList, hL] at hQSize
    | cons v0 tl =>
      cases tl with
      | nil => simp [Array.size_eq_length_toList, hL] at hQSize
      | cons v1 tl2 =>
        cases tl2 with
        | nil => exact ⟨v0, v1, Array.toList_inj.mp (by simpa using hL)⟩
        | cons _ _ => simp [Array.size_eq_length_toList, hL] at hQSize
  have hContents : contents h q.args = some [c0, c1] := by
    rw [← same, params]; exact hContAt
  have hContPair : content h v0 = some c0 ∧ content h v1 = some c1 := by
    rw [hArgs] at hContents
    change ([v0, v1]).mapM (content h) = some [c0, c1] at hContents
    simp only [List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at hContents
    obtain ⟨y0, hy0, _, ⟨y1, hy1, _, _, rfl, _⟩, rfl, h1⟩ := hContents
    exact ⟨hy0, by cases h1; exact hy1⟩
  have hVal0 : SpecValueRel am (.word32 dest) v0 := by
    have hAt := vals.2 0 (by simp) (by rw [hArgs]; simp)
    simpa [hArgs] using hAt
  have hVal1 : SpecValueRel am (.word32 valW) v1 := by
    have hAt := vals.2 1 (by simp) (by rw [hArgs]; simp)
    simpa [hArgs] using hAt
  have hLive0 : LiveValue h v0 := LiveArgs.value live (by rw [hArgs]; simp)
  have hValWord : valW = Word32.ofUInt8 val := by
    cases hVal1 with
    | uint8 u =>
      have hC1 := hContPair.2
      simp [content] at hC1; subst hC1
      simp [Leaf.read] at hValHost; subst hValHost; rfl
    | tagged _ _ | erased | uint16 _ | uint32 _ | usize _ =>
      have hC1 := hContPair.2
      simp [content] at hC1; subst hC1; simp [Leaf.read] at hValHost
    | heap l1 addr1 _ _ =>
      have hC1 := hContPair.2
      simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hC1
      obtain ⟨cell1, _, hObj1⟩ := hC1
      cases hLive1 : cell1.live <;> simp [hLive1] at hObj1
      cases hLeaf1 : isLeaf cell1.object <;> simp [hLeaf1] at hObj1
      subst hObj1
      cases cell1.object <;> simp [Leaf.read] at hValHost
  refine ⟨ba, val, ⟨hValWord, ?_⟩, hReply⟩
  cases hVal0 with
  | heap l addr map _ =>
    obtain ⟨cell, cellAt, alive⟩ := hLive0 l rfl
    have hC0 := hContPair.1
    simp only [content, cellAt, Option.bind_eq_bind, Option.bind_some, alive, Bool.true_and] at hC0
    cases hObj : cell.object with
    | byteArray ba' =>
      simp [hObj, isLeaf] at hC0; subst hC0
      simp [Leaf.read] at hBaHost; subst hBaHost
      exact ⟨h, am, l, cell, mem, cellAt, alive, hObj, map⟩
    | boxed _ | string _ | natural _ | integer _ =>
      simp [hObj, isLeaf] at hC0; subst hC0; simp [Leaf.read] at hBaHost
    | _ =>
      simp [hObj, isLeaf] at hC0
  | tagged _ _ | erased | uint8 _ | uint16 _ | uint32 _ | usize _ =>
    have hC0 := hContPair.1
    simp [content] at hC0; subst hC0; simp [Leaf.read] at hBaHost

/-! ## 4. Main `CallStep` theorem -/

private theorem setHeap_clearFailure_eq_replaceHeap (a : Store Host) (t : MemoryState) :
    setHeap (clearFailure a) t t.released = replaceHeap a t := by
  cases a with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
    cases host with
    | mk rt _ _ =>
      cases rt with
      | mk _ _ _ => rfl

/-- Complete `CallStep` for `ByteArray.push`: matches `byteArrayPushReply` across
exclusive in-place reuse, grow/copy + release + retype, allocator OOM, and
oversized required-size OOM. -/
theorem step {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx : Nat}
    {gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit} {dest valW : Word32} {tail : List Wasm.Value}
    {tables : ClosureTables} {ba : ByteArray} {val : UInt8}
    (code : Decoded sm n g idx oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx
      gf gBaAlloc gExp gCopy gRel gRetype gAlloc gOom)
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (obs : ObservedPush tables a.host.runtime.heap dest valW ba val)
    (accepted : ∀ reason,
      byteArrayPushReply dest ba val a.host.runtime.heap a.host.runtime.world ≠ .refuse reason) :
    CallStep n idx g R view cut a b
      ([.i32 (UInt32.ofNat valW.value), .i32 (UInt32.ofNat dest.value)] ++ tail) tail
      (byteArrayPushReply dest ba val a.host.runtime.heap a.host.runtime.world) := by
  set s := a.host.runtime.heap
  set destW : UInt32 := UInt32.ofNat dest.value
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hValW : UInt32.ofNat valW.value = val.toUInt32 := by
    rw [obs.valWord]
    apply UInt32.toNat_inj.mp
    simp [Word32.ofUInt8]
  rw [hValW]
  obtain ⟨h, am, l, cell, mem, hCell, hLive, hObj, hMap⟩ := obs.witness
  obtain ⟨hdr, hRead, hLimit, hRcRel, hObjRel⟩ := mem.1.at_live hCell hLive hMap
  simp only [ObjectRel, hObj] at hObjRel
  obtain ⟨hKind, _, hSz, hSzLeCap, hCapMax, _, hAllocFits, hBytes⟩ := hObjRel
  have hExact := (mem.2.headers.header l cell dest hdr hCell hLive hMap hRead).2.1
  have hApart : ∀ blk ∈ s.released, Apart blk ⟨dest, hdr.allocationBytes.toNat⟩ :=
    fun blk hBlk => mem.2.blocks.live blk hBlk l cell dest hdr hCell hLive hMap hRead
  have sv := alloc.store rel
  have hCurFits : s.heapCursor < UInt32.size := sv.lists.fits
  obtain ⟨u, hRelU, hMirU⟩ := sv.memory
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s dest hdr hRead
  have hAbove : start ≤ dest.value := hMirU.above hRead
  have hDestNat : destW.toNat = dest.value :=
    UInt32.toNat_ofNat_of_lt' (by have := dest.isLt; unfold wordModulus at this; omega)
  have hRegion : ClosureRegion s dest hdr := ⟨hRead, hExact, hLimit, fun blk hBlk => (hApart blk hBlk).symm⟩
  obtain ⟨hReadU, hExactU⟩ := hRegion.mirrored hMirU
  have hCurU : u.heapCursor = s.heapCursor := hMirU.cursor
  have hHdrBoundU : dest.value + headerBytes ≤ u.memory.size := by
    have := hMirU.frontier.cursorInBounds; have := hFacts.2.2.2.1; omega
  have hInHdr : destW.toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
    rw [hDestNat, ← hRelU.size_eq]; exact hHdrBoundU
  have hFlagsWord : b.mem.read32 (destW + UInt32.ofNat headerFlagsOffset) = hdr.flags :=
    (residentHeaderWord hRelU hExactU hHdrBoundU (index := 1) (word := hdr.flags) (by simp [Header.words])).2
  have hRcWord : b.mem.read32 (destW + UInt32.ofNat headerRefCountOffset) = hdr.refCount :=
    (residentHeaderWord hRelU hExactU hHdrBoundU (index := 2) (word := hdr.refCount) (by simp [Header.words])).2
  have hSzWord : b.mem.read32 (destW + UInt32.ofNat headerAux1Offset) = UInt32.ofNat ba.size := by
    have hW := (residentHeaderWord hRelU hExactU hHdrBoundU (index := 5) (word := hdr.aux1) (by simp [Header.words])).2
    have hEq : hdr.aux1 = UInt32.ofNat ba.size := by
      apply UInt32.toNat_inj.mp
      have hMaxLt : maxImmediatePayload < UInt32.size := by decide
      have hBaLt : ba.size < UInt32.size := by omega
      rw [hSz, UInt32.toNat_ofNat_of_lt' hBaLt]
    rw [← hEq]; exact hW
  have hCapWord : b.mem.read32 (destW + UInt32.ofNat headerAux2Offset) = UInt32.ofNat hdr.aux2.toNat := by
    have hW := (residentHeaderWord hRelU hExactU hHdrBoundU (index := 6) (word := hdr.aux2) (by simp [Header.words])).2
    have hEq : hdr.aux2 = UInt32.ofNat hdr.aux2.toNat := by
      apply UInt32.toNat_inj.mp
      have hLt : hdr.aux2.toNat < UInt32.size := hdr.aux2.toBitVec.isLt
      rw [UInt32.toNat_ofNat_of_lt' hLt]
    rw [← hEq]; exact hW
  have hCapU32 : hdr.aux2.toNat < UInt32.size := hdr.aux2.toBitVec.isLt
  have hMaxVal : maxContainerBytes = 2147483647 := rfl
  have hMaxEq : maxContainerBytes = maxImmediatePayload := rfl
  -- Branch 1: Oversized required size `maxContainerBytes < ba.size + 1`
  by_cases hOver : maxContainerBytes < ba.size + 1
  · have hNotFit : ¬ (ba.size + 1 ≤ hdr.aux2.toNat) := by omega
    have hReuseF : (decide (ba.size + 1 ≤ hdr.aux2.toNat) && !hdr.persistent &&
        !hdr.isFrozen && (hdr.refCount == 1)) = false := by
      simp [hNotFit]
    have hGrowEq : byteArrayGrowthCapacity (ba.size + 1) = ba.size + 1 := by
      unfold byteArrayGrowthCapacity; rw [ite_eq_right (by omega)]
    have hOversizedRes : wordModulus ≤ byteArrayReserveBytes (ba.size + 1) := by
      have hGe : wordModulus ≤ containerExtent (ba.size + 1) := by
        by_contra hLt
        have := containerExtent_small (Nat.lt_of_not_ge hLt)
        omega
      have hRoom := align8_ge (headerBytes + containerExtent (ba.size + 1))
      unfold byteArrayReserveBytes; omega
    have hExhaust : ∃ e, byteArrayPushReply dest ba val s a.host.runtime.world = .exhausted e := by
      unfold byteArrayPushReply
      rw [hRead]; dsimp only
      rw [hReuseF]; simp only [Bool.false_eq_true, ↓reduceIte, hGrowEq]
      unfold Primitives.place
      have hFail : ∀ r, allocateIn (allocateByteArrayWithCapacity (ba.push val) (ba.size + 1))
          s.released s ≠ .ok r := by
        rintro ⟨t, rest, addr⟩ hOk
        have hFailOne : ∀ (st : MemoryState), 0 < st.heapCursor →
            ∀ st' a', allocateByteArrayWithCapacity (ba.push val) (ba.size + 1) st ≠ .ok (st', a') := by
          intro st hPos st' a' hA
          unfold allocateByteArrayWithCapacity at hA
          cases hAO : st.allocateObject .byteArray (containerExtent (ba.size + 1)) false
              ResidentContainerLayout.byteArrayMarker (UInt32.ofNat (ba.push val).size)
              (UInt32.ofNat (ba.size + 1)) 0 with
          | error _ => rw [hAO] at hA; cases hA
          | ok pair =>
            obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ hAO
            have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
            rw [align8_align8] at within
            have hGeSt : st.heapCursor ≤ align8 st.heapCursor := align8_ge _
            have hRoom := align8_ge (headerBytes + containerExtent (ba.size + 1))
            have hGe : wordModulus ≤ containerExtent (ba.size + 1) := by
              by_contra hLt; have := containerExtent_small (Nat.lt_of_not_ge hLt); omega
            omega
        have hPosS : 0 < s.heapCursor := by
          have := Nat.le_trans alloc.startBase (alloc.startLe rel)
          unfold heapBase at this; omega
        unfold allocateIn at hOk
        cases hInit : allocateByteArrayWithCapacity (ba.push val) (ba.size + 1) .initial with
        | ok pair => exact hFailOne .initial (by decide) pair.1 pair.2 hInit
        | error _ =>
          rw [hInit] at hOk
          cases hDir : allocateByteArrayWithCapacity (ba.push val) (ba.size + 1) s with
          | error _ => rw [hDir] at hOk; cases hOk
          | ok pair => exact hFailOne s hPosS pair.1 pair.2 hDir
      cases hAlloc : allocateIn (allocateByteArrayWithCapacity (ba.push val) (ba.size + 1))
          s.released s with
      | ok r => exact (hFail r hAlloc).elim
      | error _ =>
        have hLack : wordModulus - s.heapCursor < byteArrayReserveBytes (ba.size + 1) := by
          have hPos : 0 < s.heapCursor := by
            have := Nat.le_trans alloc.startBase (alloc.startLe rel)
            unfold heapBase at this; omega
          have hCurLt : s.heapCursor < wordModulus := by simpa [wordModulus] using hCurFits
          omega
        exact ⟨_, by simp only [hLack, ↓reduceDIte]; rfl⟩
    obtain ⟨e, hEx⟩ := hExhaust
    rw [hEx]
    have hGlobal : ∃ v, b.globals.globals[g]? = some v := ⟨_, sv.frontier⟩
    have hTrap := push_oom_required_runs_tail (val := val) (tail := tail) code.closed code.oom code.baAlloc
      code.copy code.rel code.retype code.adapted code.found code.oomAdapted code.oomFound
      hGlobal hInHdr (by omega) hOver (by omega) hFlagsWord hRcWord hSzWord hCapWord
    exact .inr ⟨hTrap, (alloc.oom rel).2, by intro _ _ _ _ hOk; cases hOk⟩
  -- Now `ba.size + 1 ≤ maxContainerBytes`
  have hReqLeMax : ba.size + 1 ≤ maxContainerBytes := Nat.le_of_not_lt hOver
  by_cases hReuse : (decide (ba.size + 1 ≤ hdr.aux2.toNat) && !hdr.persistent &&
      !hdr.isFrozen && (hdr.refCount == 1)) = true
  · -- Branch 2: Exclusive in-place reuse
    have hParts : ba.size + 1 ≤ hdr.aux2.toNat ∧ hdr.persistent = false ∧
        hdr.isFrozen = false ∧ hdr.refCount = 1 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hReuse
      exact ⟨hReuse.1.1.1, hReuse.1.1.2, hReuse.1.2, hReuse.2⟩
    obtain ⟨hFit, hPersF, _, hRc1⟩ := hParts
    have hReplyPre : byteArrayPushReply dest ba val s a.host.runtime.world =
        match pushInPlace s dest val with
        | .ok t => .ok (.word32 dest) t a.host.runtime.world none
        | .error _ => .refuse "in-place push failed" := by
      unfold byteArrayPushReply; rw [hRead]; dsimp only; rw [hReuse]; rfl
    cases hPush : pushInPlace s dest val with
    | error _ =>
      rw [hPush] at hReplyPre
      exact (accepted _ hReplyPre).elim
    | ok t =>
      rw [hPush] at hReplyPre
      rw [hReplyPre]
      have hFlagsLive : b.mem.read32 (destW + UInt32.ofNat headerFlagsOffset) = liveFlag := by
        rw [hFlagsWord]; simp [Header.flags, hPersF, hFacts.2.2.1]; rfl
      have hRcOne : b.mem.read32 (destW + UInt32.ofNat headerRefCountOffset) = 1 := by
        rw [hRcWord, hRc1]
      have hInWr : destW.toNat + headerBytes + ba.size + 1 ≤ b.mem.pages * wasmPageBytes := by
        rw [hDestNat, ← hRelU.size_eq]; have := hMirU.frontier.cursorInBounds; omega
      have hU32Wr : destW.toNat + headerBytes + ba.size < UInt32.size := by omega
      have hWasmRun := push_reuse_runs (val := val) (tail := tail) code.closed code.oom code.baAlloc
        code.copy code.rel code.retype code.adapted code.found hFit hCapU32 hInHdr
        hFlagsLive hRcOne hSzWord hCapWord hInWr hU32Wr
      have hR' := pushInPlace_keeps_rel alloc rel hRead hExact hSz hFit hAllocFits hLimit hApart hPush
      have hRelEq : t.released = s.released := by
        unfold pushInPlace writeLiveHeader at hPush
        cases hW1 : s.memory.writeByte (dest.value + headerBytes + hdr.aux1.toNat) val with
        | error _ => simp [liftMemory, hRead, hW1, Bind.bind, Except.bind] at hPush
        | ok m1 =>
          simp only [liftMemory, hRead, hW1, Bind.bind, Except.bind] at hPush
          cases hW2 : Header.write m1 dest { hdr with aux1 := UInt32.ofNat (hdr.aux1.toNat + 1) } with
          | error _ => rw [hW2] at hPush; cases hPush
          | ok m2 => rw [hW2] at hPush; simp [pure, Except.pure] at hPush; subst hPush; rfl
      have hSetEq : setHeap (clearFailure a) t s.released = replaceHeap a t := by
        rw [← hRelEq]; exact setHeap_clearFailure_eq_replaceHeap a t
      rw [hSetEq] at hR'
      exact .inl ⟨.word32 dest, t, _, rfl, hR', hWasmRun⟩
  · -- Branch 3 & 4: Non-reusable (`grow/copy` or allocator OOM)
    have hReuseF : (decide (ba.size + 1 ≤ hdr.aux2.toNat) && !hdr.persistent &&
        !hdr.isFrozen && (hdr.refCount == 1)) = false := Bool.eq_false_iff.mpr hReuse
    have hNoReuseWasm : hdr.aux2.toNat < ba.size + 1 ∨ hdr.flags ≠ liveFlag ∨ hdr.refCount ≠ 1 := by
      by_contra hAll
      push Not at hAll
      obtain ⟨hGe, hFl, hRc1⟩ := hAll
      have hPersF : hdr.persistent = false := by
        cases hp : hdr.persistent with
        | false => rfl
        | true =>
          simp [Header.flags, hp, hFacts.2.2.1, liveFlag] at hFl
      have hFrozF : hdr.isFrozen = false := by
        unfold Header.isFrozen; rw [hRc1]; decide
      have hT : (decide (ba.size + 1 ≤ hdr.aux2.toNat) && !hdr.persistent &&
          !hdr.isFrozen && (hdr.refCount == 1)) = true := by
        simp [hGe, hPersF, hFrozF, hRc1]
      exact hReuse hT
    set cap := ResidentByteArray.sharedGrowthCapacity (ba.size + 1)
    have hGrowCapEq : byteArrayGrowthCapacity (ba.size + 1) = cap := by
      unfold byteArrayGrowthCapacity
      rw [ite_eq_left (by rw [← hMaxEq]; exact hReqLeMax)]
    have hCapShort : cap ≤ maxImmediatePayload := Nat.min_le_right _ _
    have hPushSize : (ba.push val).size = ba.size + 1 := by simp [ByteArray.size_push]
    have hFitPush : (ba.push val).size ≤ cap := by
      rw [hPushSize]
      exact Nat.le_min.mpr ⟨by omega, hReqLeMax⟩
    have hReplyGrow : byteArrayPushReply dest ba val s a.host.runtime.world =
        match place "ByteArray.push" (byteArrayReserveBytes cap)
            (allocateByteArrayWithCapacity (ba.push val) cap) s a.host.runtime.world with
        | .ok x t w' r =>
          match releaseByteArray t dest with
          | .ok t' => .ok x t' w' r
          | .error _ => .refuse "unsupported ownership"
        | other => other := by
      unfold byteArrayPushReply; rw [hRead]; dsimp only
      rw [hReuseF]; simp only [Bool.false_eq_true, ↓reduceIte, hGrowCapEq]; rfl
    rcases byteArray_allocBlock_dispatch alloc rel code.closed code.allocAdapted code.allocFound
        code.mem32 hFitPush hCapShort with
      ⟨s1, rest, newAddr, b1, hAllocIn, hNewEndLt, hNewEndPages, hB1PosPages, hNewAligned,
        hCaseB1, hAllocRun, hR1⟩ |
      ⟨hTakeNone, hOom, hAllocTrap, _, hView⟩
    · -- Branch 3: Allocator succeeded -> allocate, copy, write8, release, retype!
      have hPlaceOk : place "ByteArray.push" (byteArrayReserveBytes cap)
          (allocateByteArrayWithCapacity (ba.push val) cap) s a.host.runtime.world =
          .ok (.word32 newAddr) { s1 with released := rest } a.host.runtime.world none := by
        unfold Primitives.place; rw [hAllocIn]
      rw [hPlaceOk] at hReplyGrow; dsimp only at hReplyGrow
      cases hRelHost : releaseByteArray { s1 with released := rest } dest with
      | error _ =>
        rw [hRelHost] at hReplyGrow
        exact (accepted _ hReplyGrow).elim
      | ok t2 =>
        rw [hRelHost] at hReplyGrow
        rw [hReplyGrow]
        set newAddrW : UInt32 := UInt32.ofNat newAddr.value
        have hNewAddrNat : newAddrW.toNat = newAddr.value :=
          UInt32.toNat_ofNat_of_lt' (by omega)
        have hRoomCap : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
        have hCapGe : ba.size + 1 ≤ cap := by rw [← hPushSize]; exact hFitPush
        -- 1. Execute `ResidentByteArray.allocateFunction`
        have hBaAllocRun : Wasm.TerminatesWith {} n baAllocIdx b
            [.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (ba.size + 1))]
            (fun st' vs => st' = byteArrayAllocatedStore b1 newAddrW (ba.size + 1) cap ∧
              vs = [.i32 newAddrW]) := by
          have hRun := byteArrayAllocate_runs (tail := []) (size := ba.size + 1) (cap := cap)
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
          have hRun' : Wasm.TerminatesWith {} n baAllocIdx b
              [.i32 (UInt32.ofNat cap), .i32 (UInt32.ofNat (ba.size + 1))]
              (fun b' out =>
                b' = byteArrayAllocatedStore b1 newAddrW (ba.size + 1) cap ∧
                out = [.i32 newAddrW] ∧
                newAddrW.toNat + align8 (headerBytes + cap) ≤ UInt32.size ∧
                newAddrW.toNat + align8 (headerBytes + cap) ≤ b1.mem.pages * wasmPageBytes ∧
                newAddrW.toNat % target.heapAlignment = 0) := by
            simpa only [List.append_nil, byteArrayAllocatedStore] using hRun
          exact FirTalos.Concrete.ResidentNat.terminatesWith_conseq hRun'
            (fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩)
        -- 2. Execute `ResidentByteArray.copyBytesFunction`
        have hAllocPages : (byteArrayAllocatedStore b1 newAddrW (ba.size + 1) cap).mem.pages = b1.mem.pages := by
          simp [byteArrayAllocatedStore, containerAllocationStore, FirTalos.Binary.ContainerTail.zeroTailFill,
            Wasm.Mem.fill, writeHeader32Aux2_pages]
        have hDestBaseNat : (UInt32.ofNat headerBytes + destW).toNat = dest.value + headerBytes := by
          have := hFacts.2.2.2.1
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), hDestNat,
            Nat.mod_eq_of_lt (by omega)]; omega
        have hNewBaseNat : (UInt32.ofNat headerBytes + newAddrW).toNat = newAddr.value + headerBytes := by
          rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), hNewAddrNat,
            Nat.mod_eq_of_lt (by omega)]; omega
        -- Get `hMem1 : MemRel true tables (Spec.alloc h (.byteArray (ba.push val))).1 { s1 with released := rest } am1`
        -- directly from `byteArrayWithCapacity_fresh.place`!
        have hCharge : byteArrayReserveBytes cap ≤ objectBytes (.byteArray (ba.push val)) + 0 := by
          rw [Nat.add_zero, ← hGrowCapEq, ← hPushSize]
          exact byteArrayGrowthCapacity_reserve_le (ba.push val)
        have hFresh := (byteArrayWithCapacity_fresh tables am h.size (ba.push val) cap hFitPush).place
          (what := "ByteArray.push") mem hCharge a.host.runtime.world
        obtain ⟨am1, hExt1, hMem1, hGrow1⟩ :
            ∃ am1, am.Extends am1 ∧
              MemRel true tables (Spec.alloc h (.byteArray (ba.push val))).1 { s1 with released := rest } am1 ∧
              s.heapCursor ≤ s1.heapCursor := by
          rcases hFresh with ⟨_, hBad, _⟩ | ⟨t1, a1, hP1, hExt, hM1, _, hG1, _⟩
          · rw [hPlaceOk] at hBad; cases hBad
          · rw [hPlaceOk] at hP1; cases hP1
            exact ⟨_, hExt, hM1, hG1⟩
        have hDestFitB1 : (UInt32.ofNat headerBytes + destW).toNat + ba.size ≤ b1.mem.pages * wasmPageBytes := by
          have hR1Sv := alloc.store hR1
          obtain ⟨u1, hRelU1, hMirU1⟩ := hR1Sv.memory
          have hSzU1 := hRelU1.size_eq
          rw [writeByteArrayWasm_pages] at hSzU1
          have hIn1 := hMirU1.frontier.cursorInBounds
          rw [hMirU1.cursor, hSzU1] at hIn1
          change s1.heapCursor ≤ b1.mem.pages * wasmPageBytes at hIn1
          rw [hDestBaseNat]; omega
        have hCopyRun := copyBytes_runs (tail := [])
          (b := byteArrayAllocatedStore b1 newAddrW (ba.size + 1) cap)
          (dst := UInt32.ofNat headerBytes + newAddrW)
          (src := UInt32.ofNat headerBytes + destW) (cnt := ba.size)
          code.closed code.copyAdapted code.copyFound
          (by rw [hAllocPages, hNewBaseNat]; omega)
          (by rw [hAllocPages]; exact hDestFitB1)
          (by rw [hNewBaseNat]; omega)
          (by rw [hDestBaseNat]; omega)
          (by omega)
        -- 3. `push_grow_mem_eq`: after copy + write8 val, memory equals `writeByteArrayWasm (ba.push val) cap b1.mem newAddrW`
        have hSCurEq : a.host.runtime.heap.heapCursor = s.heapCursor := rfl
        have hBaSzCap : ba.size ≤ hdr.aux2.toNat := hSzLeCap
        have hDisj : destW.toNat + headerBytes + ba.size ≤ newAddrW.toNat ∨
            newAddrW.toNat + align8 (headerBytes + cap) ≤ destW.toNat + headerBytes := by
          rw [hDestNat, hNewAddrNat]
          rcases hCaseB1 with ⟨hCur, _, _⟩ | ⟨blk, hBlkMem, hBlkAddr, hBlkBytes, _, _⟩
          · rw [hSCurEq] at hCur; left; omega
          · have hAp := hApart blk hBlkMem
            unfold Apart at hAp
            dsimp only at hAp
            rw [hBlkAddr, hBlkBytes] at hAp
            rcases hAp with hL | hR
            · right; omega
            · left; omega
        have hSrcBytesB1 : ∀ i (hi : i < ba.size),
            b1.mem.bytes (destW.toNat + headerBytes + i) = ba.data.toList[i] := by
          intro i hi
          rw [hDestNat]
          have hInB : b.mem.bytes (dest.value + headerBytes + i) = ba.data.toList[i] := by
            have hPosLtS : dest.value + headerBytes + i < s.memory.size := by
              have := (alloc.frontier rel).cursorInBounds; omega
            have hPosLtU : dest.value + headerBytes + i < u.memory.size :=
              Nat.lt_of_lt_of_le hPosLtS hMirU.size
            have hReadS := hBytes i ba.data.toList[i] (List.getElem?_eq_getElem hi)
            unfold LinearMemory.readByte at hReadS
            have hSAt : s.memory[dest.value + headerBytes + i]? = some ba.data.toList[i] := by
              cases hGet : s.memory[dest.value + headerBytes + i]? with
              | none => rw [hGet] at hReadS; cases hReadS
              | some v => rw [hGet] at hReadS; exact congrArg some (Except.ok.inj hReadS)
            have hUAt : u.memory[dest.value + headerBytes + i]? = some ba.data.toList[i] :=
              (hMirU.bytes (dest.value + headerBytes + i) ⟨by omega, fun blk hBlk => by
                have hAp := hApart blk hBlk
                have hLeast := sv.lists.least blk hBlk
                unfold Apart at hAp; dsimp only at hAp; omega⟩ hPosLtS).trans hSAt
            rw [Array.getElem?_eq_getElem hPosLtU] at hUAt
            have hUVal : u.memory[dest.value + headerBytes + i]'hPosLtU = ba.data.toList[i] :=
              Option.some.inj hUAt
            exact (hRelU.byte_eq _ hPosLtU).trans hUVal
          rcases hCaseB1 with ⟨_, _, hFrameB1⟩ | ⟨_, _, _, _, _, hFrameB1⟩
          · exact (hFrameB1 _ (by rw [hSCurEq]; omega)).trans hInB
          · refine (hFrameB1 _ (fun blk' hBlk' => ?_) (by omega)).trans hInB
            have hAp := hApart blk' hBlk'
            unfold Apart at hAp
            dsimp only at hAp
            rcases hAp with hL | hR
            · right; omega
            · left; omega
        have hMemGrowEq := push_grow_mem_eq (bRaw := b1) (newAddr := newAddrW) (dest := destW)
          (ba := ba) (cap := cap) (val := val) hCapGe hCapShort
          (by rw [hNewAddrNat]; exact Nat.le_of_lt hNewEndLt)
          (by rw [hDestNat]; omega) (by rw [hDestNat]; have := hFacts.2.2.2.1; omega) hDisj hSrcBytesB1
        -- 4. Execute `releaseConsumedTrusted` on `dest` from `b2'` (which is related to `{ s1 with released := rest }` by `hR1`!)
        have hCell1 : (Spec.alloc h (.byteArray (ba.push val))).1[l]? = some cell := by
          have hLtL : l < h.size := (Array.getElem?_eq_some_iff.mp hCell).1
          simp only [Spec.alloc, Array.getElem?_push_lt hLtL]
          rw [← Array.getElem?_eq_getElem hLtL]; exact hCell
        have hMap1 : am1 l = some dest := hExt1 l dest hMap
        obtain ⟨hdr1, hRead1, hLimit1, _, hObjRel1⟩ := hMem1.1.at_live hCell1 hLive hMap1
        simp only [ObjectRel, hObj] at hObjRel1
        have hKind1 : hdr1.kind = .byteArray := hObjRel1.1
        have hExact1 := (hMem1.2.headers.header l cell dest hdr1 hCell1 hLive hMap1 hRead1).2.1
        have hApart1 : ∀ blk ∈ ({ s1 with released := rest } : MemoryState).released,
            Apart blk ⟨dest, hdr1.allocationBytes.toNat⟩ :=
          fun blk hBlk => hMem1.2.blocks.live blk hBlk l cell dest hdr1 hCell1 hLive hMap1 hRead1
        have hSet1Eq : setHeap (clearFailure a) s1 rest = replaceHeap a { s1 with released := rest } := by
          cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
            cases host with | mk rt _ _ => cases rt with | mk _ _ _ => rfl
        rw [hSet1Eq] at hR1
        obtain ⟨b3, hRelRun, hR3⟩ := releaseByteArray_runs_and_keeps_rel
          (a := replaceHeap a { s1 with released := rest })
          (b := { b1 with mem := writeByteArrayWasm (ba.push val).data.toList cap b1.mem newAddrW })
          (addr := dest) (hdr := hdr1) (t2 := t2)
          alloc hR1 code.closed code.recycler code.recycle code.relAdapted code.relFound
          hRead1 hExact1 hKind1 hLimit1 hApart1 hRelHost
        have hB2Eq : ({ byteArrayCopiedStore b1 newAddrW destW (ba.size + 1) cap ba.size with
            mem := (byteArrayCopiedStore b1 newAddrW destW (ba.size + 1) cap ba.size).mem.write8
              (newAddrW + UInt32.ofNat headerBytes + UInt32.ofNat ba.size) val } : Store Unit) =
            { b1 with mem := writeByteArrayWasm (ba.push val).data.toList cap b1.mem newAddrW } := by
          simp only [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore]
          exact congrArg (fun m => { b1 with mem := m }) hMemGrowEq
        -- 5. Execute `retypeObject` on `newAddrW` in `b3`
        have hB3PosPages : 0 < b3.mem.pages := by
          have hSv3 := alloc.store hR3
          obtain ⟨u3, hRelU3, hMirU3⟩ := hSv3.memory
          have hCurIn3 := hMirU3.frontier.cursorInBounds
          rw [hMirU3.cursor, hRelU3.size_eq] at hCurIn3
          have hStart3 := Nat.le_trans alloc.startBase (alloc.startLe hR3)
          have hHBPos : 0 < heapBase := by decide
          by_contra hZ
          have hP0 : b3.mem.pages = 0 := by omega
          rw [hP0, Nat.zero_mul] at hCurIn3; omega
        have hRetRun := byteArrayRetypeObject_runs (tail := []) (b := b3) (raw := newAddrW)
          code.closed code.retypeAdapted code.retypeFound hB3PosPages
        -- 6. Combine via `push_grow_runs`
        have hCopiedPages : (byteArrayCopiedStore b1 newAddrW destW (ba.size + 1) cap ba.size).mem.pages =
            b1.mem.pages := by
          simp [byteArrayCopiedStore, byteArrayAllocatedStore, containerAllocationStore,
            memmoveMem_pages, FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill,
            writeHeader32Aux2_pages]
        have hWasmRun := push_grow_runs (tail := tail)
          (b2 := byteArrayCopiedStore b1 newAddrW destW (ba.size + 1) cap ba.size)
          code.closed code.oom code.baAlloc
          code.copy code.rel code.retype code.adapted code.found hReqLeMax hCapU32 hInHdr
          hFlagsWord hRcWord hSzWord hCapWord hNoReuseWasm
          hBaAllocRun
          (by exact hCopyRun)
          (by rw [hCopiedPages, hNewAddrNat]; omega)
          (by rw [hNewAddrNat]; omega)
          (by rw [hB2Eq]; exact hRelRun)
          hRetRun
        have hR3' : R (replaceHeap a t2) b3 := by
          have hEq : setHeap (clearFailure (replaceHeap a { s1 with released := rest })) t2 t2.released =
              replaceHeap a t2 := by
            cases a with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ host =>
              cases host with | mk rt _ _ => cases rt with | mk _ _ _ => rfl
          rw [← hEq]; exact hR3
        exact .inl ⟨.word32 newAddr, t2, b3, rfl, hR3', hWasmRun⟩
    · -- Branch 4: Allocator trapped with marked OOM
      have hTrap := push_oom_alloc_runs (val := val) (tail := tail) code.closed code.oom code.exp code.baAlloc
        code.alloc code.copy code.rel code.retype code.adapted code.found
        code.baAllocAdapted code.baAllocFound code.expAdapted code.expFound
        hReqLeMax hCapU32 hInHdr hFlagsWord hRcWord hSzWord hCapWord hNoReuseWasm hAllocTrap
      refine .inr ⟨hTrap, hView, ?_⟩
      intro x t w ev hOk hMode
      rw [hReplyGrow] at hOk
      unfold Primitives.place at hOk
      cases hAlloc : allocateIn (allocateByteArrayWithCapacity (ba.push val) cap) s.released s with
      | error e =>
        rw [hAlloc] at hOk; dsimp only at hOk
        by_cases hLack : wordModulus - s.heapCursor < byteArrayReserveBytes cap
        · rw [dite_eq_left hLack] at hOk; cases hOk
        · rw [dite_eq_right hLack] at hOk; cases hOk
      | ok pair =>
        obtain ⟨s', rest, addr⟩ := pair
        rw [hAlloc] at hOk; dsimp only at hOk
        have hS := alloc.frontier rel
        have hSpec := byteArrayWithCapacity_objectWriteSpec hFitPush hCapShort
        have hInitOk : ∃ u a0, allocateByteArrayWithCapacity (ba.push val) cap .initial = .ok (u, a0) := by
          have hInitFit : MemoryState.initial.heapCursor + align8 (headerBytes + cap) ≤ UInt32.size := by
            have hHB0 : MemoryState.initial.heapCursor = heapBase := rfl
            have hMax : maxImmediatePayload = 2147483647 := rfl
            unfold align8 heapBase at *; omega
          obtain ⟨u, hU0, _⟩ := hSpec.alloc_ok .initial MemoryState.initial_frontierInvariant le_rfl hInitFit
          exact ⟨u, _, hU0⟩
        obtain ⟨u0, a0, hU0⟩ := hInitOk
        have hSpentU : u0.heapCursor - MemoryState.initial.heapCursor = align8 (headerBytes + cap) := by
          rw [hSpec.cursor .initial MemoryState.initial_frontierInvariant hU0, Nat.add_sub_cancel_left]
        unfold allocateIn at hAlloc
        dsimp only at hAlloc
        rw [hU0] at hAlloc
        dsimp only at hAlloc
        rw [hSpentU, hTakeNone] at hAlloc
        have hDirect : allocateByteArrayWithCapacity (ba.push val) cap s = .ok (s', addr) := by
          cases hD : allocateByteArrayWithCapacity (ba.push val) cap s with
          | error _ => rw [hD] at hAlloc; cases hAlloc
          | ok p => rw [hD] at hAlloc; cases hAlloc; rfl
        have hCurEq : s'.heapCursor = s.heapCursor + align8 (headerBytes + cap) :=
          hSpec.cursor s hS hDirect
        have hTCur : t.heapCursor = s'.heapCursor := by
          cases hRel2 : releaseByteArray { s' with released := rest } dest with
          | error _ => rw [hRel2] at hOk; cases hOk
          | ok t2 =>
            rw [hRel2] at hOk; cases hOk
            unfold releaseByteArray at hRel2
            cases hR : releaseOnce ({ s' with released := rest }, rest) dest true with
            | error _ => rw [hR] at hRel2; cases hRel2
            | ok pair =>
              rw [hR] at hRel2; simp only [Except.map, Except.ok.injEq] at hRel2; subst hRel2
              have hDec := releaseOnce_state ({ s' with released := rest }, rest) dest true #[]
              rw [hR] at hDec
              have hDec' : decrementReferenceOnce { s' with released := rest } dest true #[] = .ok pair.1 := by
                simpa [Except.map] using hDec.symm
              change pair.1.heapCursor = ({ s' with released := rest } : MemoryState).heapCursor
              exact decrementReferenceOnce_preserves_heapCursor hDec'
        have hSCurEq : a.host.runtime.heap.heapCursor = s.heapCursor := rfl
        rw [hSCurEq] at hOom
        apply hMode.resolve_left
        rintro ⟨hStrict, hFullCap⟩
        change t.heapCursor < UInt32.size at hStrict
        rw [hTCur, hCurEq] at hStrict
        rcases hOom with hEnd | ⟨_, hPages⟩
        · omega
        · rw [hFullCap] at hPages
          unfold FirTalos.Resident.Reuse.pagesFor wasmPageBytes at hPages
          omega

/-! ## 5. `Operates` assembly (parameterized only on `Served`) -/

/-- Each import of `ByteArray.push` executes `pushTrusted` and matches
`byteArrayPushHostIn` across reuse, grow/copy, and marked OOM traps. -/
theorem byteArrayPushOperates
    (served : Served callPrimitives byteArrayPushHostIn ByteArrayPushTyped) :
    Operates byteArrayPushHostIn (fun m t => ∃ n, t = .declaration n ∧ ByteArrayPushTyped m n)
      byteArrayPushMake (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site
    l row imp orig at_ t covered fs made moved _ nMod T start tables j q hit
    V R view full cut ends env' store mode
  obtain ⟨nm, eq, hEqNm, declared⟩ := covered
  subst hEqNm
  have key : row.key = .external ``ByteArray.push := by
    have eq' : targetOf art.source row = .declaration ``ByteArray.push := eq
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
  obtain ⟨_, there, move⟩ := moved pushTrusted (by simp) ⟨k, memK, namedK⟩
  have hInvPush := byteArrayPushHelpers_invariants pushTrusted (by simp [byteArrayPushHelpers])
  obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
    (moved_same_of_still move hInvPush.still) idx
  cases Option.some.inj (atIndex.symm.trans atIndex')
  obtain ⟨op, name, sig, ordinary, atHost, one⟩ :=
    site.called (r := byteArrayPushRow) orig at_ key declared (kind := .object) rfl
  have hClosedN : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmittedN : FirTalos.ExecSteps.Emitted nMod := translated_emitted site.bytes
  have hMem32N : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hNotPan : ResidentPanicReport.isPanicImport row = false := by
    obtain ⟨e, attr, found, ext, emitted⟩ :=
      FirTalos.Binary.ExternalWords.sourceExternal_of_key site.program.accepted site.compiled (Array.mem_of_getElem? srcAt) key
    obtain ⟨e', attr', found', ext', quiet, _⟩ := declared
    cases found.symm.trans found'
    cases ext.symm.trans ext'
    have hName : e.name = ``ByteArray.push := by
      simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
    exact FirTalos.Binary.ExternalWords.isPanicImport_false_of_externalImport ext emitted (hName ▸ quiet)
  have hKept := compiled_byteArrayPushHelpers_ships site.compiled srcAt key hNotPan
  have hRecycler : ClosureRecycler art.linked nMod g :=
    compiled_closure_recycler site.compiled site.bytes site.frontier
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
  obtain ⟨fBaAlloc, gBaAlloc, sameBaAlloc, hAdaptBaAlloc, hFuncBaAlloc⟩ :=
    kept_func_at (f := ResidentByteArray.allocateFunction) site.bytes hKept
      (by simp [byteArrayPushHelpers]) hBaAllocCall
  have hAdaptBaAllocExact : FirTalos.function art.linked ResidentByteArray.allocateFunction = .ok gBaAlloc := by
    rw [← function_same sameBaAlloc rfl]; exact hAdaptBaAlloc
  obtain ⟨expIdx, hExpCall⟩ := callIndex_of_same_contains (callee := ResidentByteArray.expectedAllocationName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨allocIdx, hAllocCall⟩ := callIndex_of_same_contains (callee := allocateName)
    sameBaAlloc hAdaptBaAlloc (by decide)
  obtain ⟨_, gExp, sameExp, hAdaptExp, hFuncExp⟩ :=
    kept_func_at (f := ResidentByteArray.expectedAllocationFunction) site.bytes hKept
      (by simp [byteArrayPushHelpers]) hExpCall
  have hAdaptExpExact : FirTalos.function art.linked ResidentByteArray.expectedAllocationFunction = .ok gExp := by
    rw [← function_same sameExp rfl]; exact hAdaptExp
  obtain ⟨fCopy, gCopy, sameCopy, hAdaptCopy, hFuncCopy⟩ :=
    kept_func_at (f := ResidentByteArray.copyBytesFunction) site.bytes hKept
      (by simp [byteArrayPushHelpers]) hCopyCall
  have hAdaptCopyExact : FirTalos.function art.linked ResidentByteArray.copyBytesFunction = .ok gCopy := by
    rw [← function_same_copyBytes sameCopy]; exact hAdaptCopy
  obtain ⟨fRel, gRel, sameRel, hAdaptRel, hFuncRel⟩ :=
    kept_func_at (f := releaseConsumedTrusted) site.bytes hKept
      (by simp [byteArrayPushHelpers]) hRelCall
  have hAdaptRelExact : FirTalos.function art.linked releaseConsumedTrusted = .ok gRel := by
    rw [← function_same sameRel rfl]; exact hAdaptRel
  obtain ⟨recIdx, hRecCall⟩ := callIndex_of_same_contains (callee := recycleName)
    sameRel hAdaptRel (by decide)
  obtain ⟨fRetype, gRetype, sameRetype, hAdaptRetype, hFuncRetype⟩ :=
    kept_func_at (f := ResidentByteArray.retypeObjectFunction) site.bytes hKept
      (by simp [byteArrayPushHelpers]) hRetypeCall
  have hAdaptRetypeExact : FirTalos.function art.linked ResidentByteArray.retypeObjectFunction = .ok gRetype := by
    rw [← function_same sameRetype rfl]; exact hAdaptRetype
  obtain ⟨gAlloc, gOom, hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩ :=
    site_allocator_and_oom_decoded site hAllocCall hOomCall
  have hMemOfKept : ∀ {f : FwFunction}, f ∈ byteArrayPushHelpers →
      ∃ g' ∈ art.linked.functions, g'.name = f.name ∧ g'.signature = f.signature := by
    intro f hf
    have hThere : ∃ g' ∈ art.linked.functions, g'.name = f.name := by
      simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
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
  have hAdaptExact : FirTalos.function art.linked pushTrusted = .ok adapted := by
    rw [← function_same_pushTrusted site.bytes.valid site.bytes.closed site.bytes.hasMemory memK same
      hOomSig
      (hMemOfKept (f := ResidentByteArray.allocateFunction) (by simp [byteArrayPushHelpers]))
      (hMemOfKept (f := ResidentByteArray.copyBytesFunction) (by simp [byteArrayPushHelpers]))
      (hMemOfKept (f := releaseConsumedTrusted) (by simp [byteArrayPushHelpers]))
      (hMemOfKept (f := ResidentByteArray.retypeObjectFunction) (by simp [byteArrayPushHelpers]))]
    exact hAdaptK
  have code : Decoded art.linked nMod g i oomIdx expIdx baAllocIdx allocIdx copyIdx relIdx recIdx retypeIdx
      adapted gBaAlloc gExp gCopy gRel gRetype gAlloc gOom :=
    ⟨hClosedN, hMem32N, hRecycler, hOomCall, hExpCall, hBaAllocCall, hAllocCall, hCopyCall, hRelCall,
      hRecCall, hRetypeCall, hAdaptExact, hFunc, hAdaptBaAllocExact, hFuncBaAlloc, hAdaptExpExact,
      hFuncExp, hAdaptCopyExact, hFuncCopy, hAdaptRelExact, hFuncRel, hAdaptRetypeExact, hFuncRetype,
      hAdaptAlloc, hFoundAlloc, hAdaptOom, hFoundOom⟩
  refine operation_of_step store mode hClosedN hEmittedN hFunc at_ one atHost ordinary ?_
  intro a b args lanes tail rel dec here
  have dec : decodePhysicalLanes 0 [.object, .uint8] args = .ok lanes := by
    rw [sig] at dec
    exact dec
  obtain ⟨dest, _, _, rfl, rfl, rest1⟩ := decode_word_head rfl dec
  obtain ⟨valW, _, _, rfl, rfl, done⟩ := decode_word_head rfl rest1
  obtain ⟨rfl, rfl⟩ := decode_words_done done
  have hNameOp : op.name = ``ByteArray.push := name
  have mapped : [LaneValue.word32 dest, LaneValue.word32 valW].toArray.map ConcreteValue.ofLaneValue =
      #[.word32 dest, .word32 valW] := by
    simp [ConcreteValue.ofLaneValue]
  rw [hNameOp, mapped] at here ⊢
  have accepted := served.no_refusal site.program ⟨rfl, declared⟩ here a.host.runtime.world
  obtain ⟨ba, val, obs, ran⟩ := observe_push_of_typed here rfl accepted
  dsimp only at accepted ⊢
  rw [← ran] at accepted ⊢
  exact step (tail := tail) code store.allocating rel obs accepted

end FirTalos.Binary.ByteArrayPushRun
