module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.HeapClosureSteps
public import Fir.Compiler.HeapPartialApply
public import FirTalos.HostedContinuation
import all Fir.Compiler.HeapPartialApply
import all FirTalos.HostedContinuation

/-!
# Allocation by a hosted partial-application import

The import uses the closure tables installed in the actual host store. Keep
their agreement with the symbolic module explicit while composing a successful
allocation with the following local write.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedOperands
open FirTalos.Concrete (representedKind)
open private compiled_pap source_pap from Fir.Compiler.HeapPartialApply
open private split_program from FirTalos.HostedContinuation

variable {E R : Type} {isAtomic : Wasm.Instruction → Bool}
  {observe : ConcreteRuntimeState → Array E}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {fn : Fir.Wasm.Function} {labels : LabelContext} {x : FVarId}
  {function : Name} {arity fixed : Nat} {fieldKinds : Array AbiKind} {resultKind : AbiKind}
  {initial : Wasm.Store Host} {args : List Wasm.Value} {rest : Wasm.Program}
  {frames : List StructuredWasmFrame} {program : Wasm.Program} {ls : Wasm.Locals}
  {lanes : Array LaneValue} {mem : MemoryState} {address : Word32}

/-- One actual `partialApply` import followed by its result store. The host
call is unfolded to the production `partialApplyFn`, and its returned pointer
is exactly the address produced by `allocateClosure`. -/
theorem partialApply_call_set_segment
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels
      [.call (.runtime (.partialApply function arity fixed fieldKinds resultKind)),
        .localSet x] = .ok program)
    (dispatch : initial.host.closureDispatch = source.closureDispatch)
    (descriptors : initial.host.closureDescriptors = source.closureDescriptors)
    (fixedEq : fixed = fieldKinds.size)
    (count : args.length = fieldKinds.size)
    (decoded : decodePhysicalLanes 0 fieldKinds.toList args = .ok lanes.toList)
    (allocated : allocateClosure initial.host.runtime.heap source.closureDispatch
      source.closureDescriptors function arity fieldKinds lanes = .ok (mem, address))
    (shape : fn.params.size + fn.locals.size = ls.params.length + ls.locals.length)
    (atomic : ∀ i, isAtomic (.localSet i) = true) :
    ∃ index out,
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      LocalUpdate ls out index (.i32 (UInt32.ofNat address.value)) ∧
      out.params.length = ls.params.length ∧
      out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host :=
        ⟨initial, .running {ls with values := args.reverse ++ ls.values}
          (program ++ rest), frames⟩
      let after : StructuredWasmState Host :=
        ⟨replaceHeap initial mem, .running out rest, frames⟩
      let machine := targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 before after ∧
        ∀ start time, atTime machine start time = .inr before →
          atTime machine start (time + 2) = .inr after := by
  have selected : FirTalos.Concrete.hostFn?
      (.partialApply function arity fixed fieldKinds resultKind) =
        some (FirTalos.Concrete.partialApplyFn function arity fixed fieldKinds resultKind) := by
    simp [FirTalos.Concrete.hostFn?, representedKind]
  have invoke : (partialApplyFn function arity fixed fieldKinds resultKind).invoke
      initial args = .Return [.i32 (UInt32.ofNat address.value)] (replaceHeap initial mem) := by
    unfold partialApplyFn
    dsimp only
    unfold partialApplyStep
    simp [clearFailure, replaceHeap, dispatch, descriptors, fixedEq, count, decoded, allocated]
  have params : (RuntimeOp.partialApply function arity fixed fieldKinds resultKind).signature.params.size
      = args.length := by
    simpa [RuntimeOp.signature] using count.symm
  have output : (RuntimeOp.partialApply function arity fixed fieldKinds resultKind).signature.results.size
      = 1 := by
    simp [RuntimeOp.signature]
  simpa only [List.append_assoc, List.singleton_append] using
    call_set (isAtomic := isAtomic) (trace := fun store => observe store.host.runtime)
      (terminal := terminal) (classify := classifyHeapTrap observe fallback)
      adapted resolved emitted selected params output invoke ls
      shape atomic rest frames

end FirTalos.HostedSteps
namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedOperands
open private source_pap compiled_pap from Fir.Compiler.HeapPartialApply
open private split_program from FirTalos.HostedContinuation

variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {tables : ClosureTables} {seed : AddrMap}
  {mod : Spec.Module}
  {oracle : Spec.ExternalOracle .bits32} {sc : Spec.Scope .bits32}
  {decl : LCNF.LetDecl .impure} {tail : Spec.Code}
  {st next : Spec.State .bits32} {ctx : Fir.Wasm.Context}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before : StructuredWasmState Host} {m : AddrMap} {ls : Wasm.Locals}
  {raw : Array Spec.Arg} {f : Name}
  {isAtomic : Wasm.Instruction → Bool}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}

private theorem decode_word32_fields (index : Nat) (kinds : List AbiKind) (fields : List Word32)
    (length : kinds.length = fields.length)
    (object : ∀ kind ∈ kinds, kind.isObjectField = true) :
    decodePhysicalLanes index kinds (fieldValues fields) =
      .ok (fields.map LaneValue.word32) := by
  induction kinds generalizing index fields with
  | nil => cases fields <;> simp [fieldValues, decodePhysicalLanes] at length ⊢
  | cons kind kinds ih =>
      cases fields with
      | nil => simp at length
      | cons word fields =>
          have head := object kind (by simp)
          have headDecode : decodePhysicalLane kind (.i32 (UInt32.ofNat word.value)) =
              .ok (.word32 word) := by
            cases kind <;> simp [AbiKind.isObjectField, AbiKind.valueType,
              decodePhysicalLane, Word32.ofUInt32_ofNat_value] at head ⊢
          have restObject : ∀ item ∈ kinds, item.isObjectField = true := by
            intro item member
            exact object item (by simp [member])
          have restLength : kinds.length = fields.length := by simpa using length
          change decodePhysicalLanes index (kind :: kinds)
            (.i32 (UInt32.ofNat word.value) :: fieldValues fields) = _
          simp only [decodePhysicalLanes]
          rw [headDecode]
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [ih (index + 1) fields restLength restObject]
          rfl

private theorem related_object_word32 {m : AddrMap} {c : ConcreteValue}
    {v : Spec.Value .bits32} (related : SpecValueRel m c v)
    (object : v.matchesType .tobject = true) : ∃ word, c = .word32 word := by
  cases related with
  | tagged _ _ => exact ⟨_, rfl⟩
  | heap _ _ _ _ => exact ⟨_, rfl⟩
  | erased => exact ⟨Word32.zero, rfl⟩
  | uint8 value => exact ⟨Word32.ofUInt8 value, rfl⟩
  | uint16 value => exact ⟨Word32.ofUInt16 value, rfl⟩
  | uint32 value => exact ⟨Word32.ofUInt32 value, rfl⟩
  | usize value => exact ⟨Word32.ofUInt32 (UInt32.ofBitVec value), rfl⟩
  | uint64 value =>
      exact False.elim (not_scalar object
        (.uint64 value : Spec.ScalarValue .bits32) rfl)
  | float32 value =>
      exact False.elim (not_scalar object
        (.float32 value : Spec.ScalarValue .bits32) rfl)
  | float value =>
      exact False.elim (not_scalar object
        (.float value : Spec.ScalarValue .bits32) rfl)

private theorem related_object_array_words {m : AddrMap} {args : Array ConcreteValue}
    {values : Array (Spec.Value .bits32)}
    (related : TraceRel (SpecValueRel m) args values)
    (objects : ∀ value ∈ values, value.matchesType .tobject = true) :
    ∃ fields : Array Word32,
      args = fields.map ConcreteValue.word32 ∧
      args.map ConcreteValue.toLaneValue = fields.map LaneValue.word32 := by
  let fields : Array Word32 := args.map fun
    | .word32 word => word
    | _ => Word32.zero
  have wordAt : ∀ index (below : index < args.size), ∃ word,
      args[index] = .word32 word := by
    intro index below
    simp only [TraceRel] at related
    have valueBelow : index < values.size := by omega
    have item := related.2 index below valueBelow
    exact related_object_word32 item (objects values[index] (Array.getElem_mem valueBelow))
  refine ⟨fields, ?_, ?_⟩
  · apply Array.ext
    · simp [fields]
    · intro index below _
      have belowArgs : index < args.size := by simpa using below
      obtain ⟨word, atEq⟩ := wordAt index belowArgs
      simp [fields, atEq]
  · apply Array.ext
    · simp [fields]
    · intro index below _
      have belowArgs : index < args.size := by simpa using below
      obtain ⟨word, atEq⟩ := wordAt index belowArgs
      simp [fields, atEq, ConcreteValue.toLaneValue]

/-- The production source transition and `compilePartialArguments` agree on
the exact executable PAP operand prefix and its typed capture descriptor. -/
private theorem partialApply_code_shape
    {code : List Fir.Wasm.Instruction}
    (pap : decl.value = .pap f raw)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (program : ctx.program = mod.program) :
    ∃ d xs kinds result,
      mod.program.findDecl? f = some d ∧ Spec.boxedABI d = true ∧
      raw.size < d.params.size ∧ raw.mapM sc.arg = .ok xs ∧ xs.size = raw.size ∧
      (∀ value ∈ xs, value.matchesType .tobject = true) ∧
      compilePartialArguments ctx d raw = .ok ((raw.map operand).toList, kinds) ∧
      kinds.size = raw.size ∧ (∀ kind ∈ kinds, kind.isObjectField = true) ∧
      let allocation := Spec.alloc st.rt.heap (.closure f d.params.size xs)
      next = { st with
        rt.heap := allocation.1
        control := .code {sc with env := (decl.fvarId, allocation.2) :: sc.env} tail } ∧
      code = (raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result))] := by
  obtain ⟨d, xs, found, boxed, lt, mapped, len, objects, sourceShape⟩ :=
    source_pap (mod := mod) (policy := Spec.stickyRcPolicy .bits32)
      (oracle := oracle) (st := st) (next := next) (decl := decl) (sc := sc)
      (tail := tail) (f := f) (raw := raw) pap ctrl step
  have target : ctx.program.findDecl? f = some d := by rw [program, found]
  obtain ⟨inst, kinds, result, codeEq, partialArgs, count, fields⟩ :=
    compiled_pap (ctx := ctx) (decl := decl) (f := f) (raw := raw)
      (code := code) pap target lt boxed compiled
  have operands := compiled_capture_operands boxed lt partialArgs
  rw [operands] at codeEq
  refine ⟨d, xs, kinds, result, found, boxed, lt, mapped, len, objects,
    ?_, count, fields, sourceShape, codeEq⟩
  simpa [operands] using partialArgs

/-- Run only the actual PAP operand prefix without a heap budget. The endpoint
is the real import call state, with its target stack decoded to the same object
capture lanes as the source step. This common prefix feeds both PAP success and
exhaustion. -/
theorem partialApply_reachedCall_noBudget
    {time : Nat} {code : List Fir.Wasm.Instruction}
    (ctrl : st.control = .code sc (.let decl tail))
    (compiled : compileCode ctx (.let decl tail) = .ok code)
    (emitted : ∃ program, instructions source fn labels code = .ok program ∧
      before.control = .running ls (program ++ outer))
    (seedExtends : seed.Extends m)
    (heap : HeapRel tables st.rt.heap before.store.host.runtime.heap m)
    (image : LocalImage m sc (fun _ => True) fn ls)
    (saved : before.frames = frames)
    (pap : decl.value = .pap f raw)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (program : ctx.program = mod.program)
    (constAtomic : ∀ value, isAtomic (.const value) = true)
    (getAtomic : ∀ index, isAtomic (.localGet index) = true)
    (start : StructuredWasmState Host)
    (atStart : atTime (targetStepWithTerminal isAtomic
      (fun store => view store.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      start time = .inr before) :
    ∃ (initial : Wasm.Store Host) (d : Spec.Decl) (xs : Array (Spec.Value .bits32))
      (args : Array ConcreteValue) (kinds : Array AbiKind) (result : AbiKind)
      (id index : Nat) (valueCode suffixCode : List Fir.Wasm.Instruction)
      (suffixProgram rest : Wasm.Program),
      seed.Extends m ∧ initial = before.store ∧
        HeapRel tables st.rt.heap initial.host.runtime.heap m ∧
      mod.program.findDecl? f = some d ∧ Spec.boxedABI d = true ∧
      raw.size < d.params.size ∧ raw.mapM sc.arg = .ok xs ∧ xs.size = raw.size ∧
      (∀ value ∈ xs, value.matchesType .tobject = true) ∧
      let allocation := Spec.alloc st.rt.heap (.closure f d.params.size xs)
      next = { st with
        rt.heap := allocation.1
        control := .code {sc with env := (decl.fvarId, allocation.2) :: sc.env} tail } ∧
      compileLetValue ctx decl = .ok valueCode ∧
      valueCode = (raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result))] ∧
      compileCode ctx tail = .ok suffixCode ∧
      instructions source fn labels suffixCode = .ok suffixProgram ∧
      rest = suffixProgram ++ outer ∧
      kinds.size = raw.size ∧ (∀ kind ∈ kinds, kind.isObjectField = true) ∧
      TraceRel (Loads image.locals) (raw.map operand) args ∧
      TraceRel (SpecValueRel m) args xs ∧
      decodePhysicalLanes 0 kinds.toList (fieldValues (args.toList.map (fun arg =>
        match arg with | .word32 word => word | _ => Word32.zero))) =
        .ok (args.toList.map ConcreteValue.toLaneValue) ∧
      callIndex? source (.runtime (.partialApply f d.params.size raw.size kinds result)) = some id ∧
      findFVar? (fn.params.toList ++ fn.locals.toList) decl.fvarId = some index ∧
      instructions source fn labels
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result)),
          .localSet decl.fvarId] = .ok [.call id, .localSet index] ∧
      let atCall : StructuredWasmState Host :=
        ⟨initial, .running {ls with values := (fieldValues (args.toList.map (fun arg =>
          match arg with | .word32 word => word | _ => Word32.zero))).reverse ++ ls.values}
          (.call id :: .localSet index :: rest), frames⟩
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) raw.size before atCall ∧
      atTime (targetStepWithTerminal isAtomic (fun store => view store.host.runtime.trace) terminal
        (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
        start (time + raw.size) = .inr atCall := by
  obtain ⟨emittedProgram, emitted, run⟩ := emitted
  obtain ⟨initial, pc, savedFrames⟩ := before
  have runPc : pc = .running ls (emittedProgram ++ outer) := by simpa using run
  subst pc
  have savedFramesEq : savedFrames = frames := by simpa using saved
  subst savedFrames
  obtain ⟨valueCode, suffixCode, valueCompiled, tailCompiled, rfl⟩ :=
    compileCode_let_inv compiled
  obtain ⟨d, xs, kinds, result, found, boxed, lt, mapped, len, objects,
    partialArgs, count, fields, sourceShape, codeShape⟩ :=
    partialApply_code_shape pap ctrl step valueCompiled program
  have read : ReadsLocals m sc image.locals raw := image.arguments (fun _ _ => trivial)
  obtain ⟨args, loads, values⟩ := read.arguments mapped
  obtain ⟨wordFields, argsWords, lanesWords⟩ := related_object_array_words values objects
  have fieldsList : ∀ kind ∈ kinds.toList, kind.isObjectField = true := by
    intro kind member
    exact fields kind (by simpa using member)
  have argsSize : args.size = wordFields.size := by
    rw [argsWords]
    simp
  have descriptorSize : kinds.size = wordFields.size :=
    count.trans (len.symm.trans (values.1.symm.trans argsSize))
  have decoder := decode_word32_fields 0 kinds.toList wordFields.toList
    (by simpa using descriptorSize) fieldsList
  have argsEq : args = (wordFields.toList.map ConcreteValue.word32).toArray := by
    calc
      args = wordFields.map ConcreteValue.word32 := argsWords
      _ = (wordFields.toList.map ConcreteValue.word32).toArray := by
        apply Array.ext
        · simp
        · intro index below _
          simp
  have loadsWords : TraceRel (Loads image.locals) (raw.map operand)
      (wordFields.toList.map ConcreteValue.word32).toArray := by
    simpa [argsEq] using loads
  have lanesList : args.toList.map ConcreteValue.toLaneValue =
      wordFields.toList.map LaneValue.word32 := by
    simpa [Array.toList_map] using congrArg Array.toList lanesWords
  have codeEq : valueCode ++ [.localSet decl.fvarId] ++ suffixCode =
      (((raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result)),
          .localSet decl.fvarId]) ++ suffixCode) := by
    rw [codeShape]
    simp [List.append_assoc]
  obtain ⟨prefixProgram, suffixProgram, prefixEmitted, suffixEmitted, emittedEq⟩ :=
    split_program (show instructions source fn labels
      (((raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result)),
          .localSet decl.fvarId]) ++ suffixCode) = .ok emittedProgram from by
          rw [← codeEq]
          exact emitted)
  obtain ⟨loadProgram, callSetProgram, loadEmitted, callSetEmitted, prefixEq⟩ :=
    split_program (show instructions source fn labels
      ((raw.map operand).toList ++
        [.call (.runtime (.partialApply f d.params.size raw.size kinds result)),
          .localSet decl.fvarId]) = .ok prefixProgram from prefixEmitted)
  obtain ⟨id, index, called, foundLocal, callSetEq⟩ := adapted_call_set callSetEmitted
  have shape : fn.params.size + fn.locals.size = ls.params.length + ls.locals.length := image.shape
  have mapping : Word32LocalMap image.locals (fn.params.toList ++ fn.locals.toList) ls :=
    fun {_ _} get => image.physical get
  have loaded := load_segment isAtomic (fun store => view store.host.runtime.trace) terminal
    (classifyHeapTrap (viewEvents view) fallback) loadsWords loadEmitted constAtomic getAtomic
    target.wasmModule hosts.env initial ls mapping
    (callSetProgram ++ suffixProgram ++ outer) frames
  have callSetShape : callSetProgram = [.call id, .localSet index] := callSetEq
  refine ⟨initial, d, xs, args, kinds, result, id, index, valueCode, suffixCode, suffixProgram,
    suffixProgram ++ outer, seedExtends, ?_, ?_, found, boxed, lt, mapped, len, objects,
    sourceShape, valueCompiled, codeShape, tailCompiled, suffixEmitted, rfl,
    count, fields, loads, values,
    ?_, called, foundLocal, ?_, ?_, ?_⟩
  · rfl
  · simpa using heap
  · have physicalEq : args.toList.map (fun arg =>
        match arg with | .word32 word => word | _ => Word32.zero) = wordFields.toList := by
      rw [argsEq]
      simp [Function.comp_def]
    calc
      decodePhysicalLanes 0 kinds.toList
          (fieldValues (args.toList.map (fun arg =>
            match arg with | .word32 word => word | _ => Word32.zero))) =
          decodePhysicalLanes 0 kinds.toList (fieldValues wordFields.toList) := by rw [physicalEq]
      _ = .ok (wordFields.toList.map LaneValue.word32) := decoder
      _ = .ok (args.toList.map ConcreteValue.toLaneValue) := by rw [← lanesList]
  · simpa [callSetShape] using callSetEmitted
  · simpa [List.append_assoc, callSetShape, argsEq, Function.comp_def,
      Array.toArray_toList, fieldValues, emittedEq, prefixEq] using loaded.1
  · have atLoadedStart : atTime (targetStepWithTerminal isAtomic
        (fun store => view store.host.runtime.trace) terminal
        (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
        start time = .inr ⟨initial, .running ls
          (loadProgram ++ callSetProgram ++ suffixProgram ++ outer), frames⟩ := by
      simpa [List.append_assoc, emittedEq, prefixEq] using atStart
    have atCall := loaded.2 start time (by simpa [List.append_assoc] using atLoadedStart)
    simpa [List.append_assoc, callSetShape, argsEq, Function.comp_def,
      Array.toArray_toList, fieldValues] using atCall

end FirTalos.HostedSteps
