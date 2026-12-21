import FirBlueprint.Targets.PipelineArity
import FirBlueprint.Targets.PapValidatedRead
import FirBlueprint.Targets.PapForwarded
import FirBlueprint.Targets.PapParameterFrame
import FirBlueprint.Targets.PapImmediateWrites

/-!
# From physical capture operands to the receiver's indirect call

Each module uses its own adapter output, table indices and initial state.
Start before reading the captures, with a matching source and target frame.
The receiver boxes one UInt64, with checked immediate writes on either side.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- Invocation data available before the partial application. A single
start fixes the module, the caller and the related physical frame. -/
structure HopStart (s : MachineState) where
  /-- Symbolic module whose table entries and imports will be used. -/
  sm : Fir.Wasm.Module
  /-- Numeric module for this invocation. -/
  m : AdaptedModule
  /-- Host environment for the runtime calls in this module. -/
  hosts : FirTalos.Concrete.ResolvedHosts
  /-- The adapter assigned these numeric functions and imports. -/
  adapted : FirTalos.adapt sm = .ok m
  /-- Host resolution used the same symbolic module as adaptation. -/
  resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts
  /-- Function containing the partial application. -/
  caller : Fir.Wasm.Function
  /-- Context at the binding site, including the available locals. -/
  ctx : Fir.Wasm.Context
  /-- Source lookup in this context uses the running program. -/
  program : ctx.program = s.program
  /-- Resolved locals occupy the corresponding caller slots. -/
  aligned : LocalLayoutAligned ctx caller
  /-- Labels surrounding the caller code when it is adapted. -/
  labels : LabelContext
  /-- Store before reading the first captured argument. -/
  initial : Wasm.Store Host
  /-- Caller locals and value stack saved across the named call. -/
  ls : Wasm.Locals
  /-- Initial map from source locations to physical addresses, with tables. -/
  w : RefinementWitness
  /-- The frame and store represent the state at the allocation site. -/
  state : FirTalos.Concrete.StateRelated caller s.runtime s.env initial ls w
  /-- The witness uses the host’s target numbering. -/
  dispatch : w.closureDispatch = initial.host.closureDispatch
  /-- The witness decodes captures with the host’s field layouts. -/
  descriptors : w.closureDescriptors = initial.host.closureDescriptors
  /-- The host uses the target table from the lowered module. -/
  installed : initial.host.closureDispatch = sm.closureDispatch
  /-- The host uses the descriptor table from the lowered module. -/
  layouts : initial.host.closureDescriptors = sm.closureDescriptors

/-- Rows recovered from the actual compilation of the caller and receiver.
The PAP arguments include erased slots. -/
structure HopRows (h : NamedHop a) (n : UInt64) (start : HopStart s) where
  /-- Symbolic operands after the compiler handles void formals. -/
  raw : List Fir.Wasm.Instruction
  /-- Kinds of stored fields, including erased positions. -/
  fields : Array AbiKind
  /-- Adapted instructions that put these operands on the stack. -/
  captures : Wasm.Program
  /-- Partial application produced the operands and layout together. -/
  partialArgs : compilePartialArguments start.ctx d a.args = .ok (raw, fields)
  /-- Resolve the operands in the original caller and label context. -/
  operands : instructions start.sm start.caller start.labels raw = .ok captures
  /-- Result kind in the signature of the allocation import. -/
  kind : AbiKind
  /-- Import index for this closure allocation. -/
  pap : Nat
  /-- The import fixes the target, arity and capture layout. -/
  papIndex : callIndex? start.sm (.runtime (.partialApply fn d.params.size caps.size fields kind)) =
    some pap
  /-- Caller destination for the fresh closure pointer. -/
  slot : Nat
  /-- The destination belongs to the source PAP binder. -/
  binder : findFVar? (functionBindings start.caller) a.decl.fvarId = some slot
  /-- Count instructions between allocation and the named arguments. -/
  retain : Wasm.Program
  /-- These instructions implement the caller’s chosen transfer. -/
  retained : PassCode a start.sm slot retain
  /-- Argument instructions for the named call, including the closure. -/
  named : Wasm.Program
  /-- Lower and adapt against the actual receiver declaration. -/
  namedArgs : ∃ code kinds, compileDeclarationArguments start.ctx h.receiver h.args = .ok (code, kinds) ∧
    instructions start.sm start.caller start.labels code = .ok named
  /-- Receiver function index, including the import prefix. -/
  call : Nat
  /-- Lookup of the named declaration yields this index. -/
  namedIndex : callIndex? start.sm (.declaration h.name) = some call
  /-- Internal numeric function that will apply the closure. -/
  receiver : Wasm.Function
  /-- Subtract the imports when indexing the module’s defined functions. -/
  found : start.m.wasmModule.funcs[call - start.m.wasmModule.imports.length]? = some receiver
  /-- Receiver parameter position used by the UInt64 box. -/
  input : Nat
  /-- The evaluated argument at this position carries the required bits. -/
  inputValue : I64Argument h.values[input]? n
  /-- Import index for boxing the scalar in the receiver. -/
  boxId : Nat
  /-- Result kind on the receiver’s box import. -/
  boxKind : AbiKind
  /-- The import boxes a UInt64 with that result kind. -/
  boxIndex : callIndex? start.sm (.runtime (.box .uint64 boxKind)) = some boxId
  /-- Receiver local for the new box pointer. -/
  dst : Nat
  /-- The caller can write the fresh closure to its destination. -/
  fits : slot < start.ls.params.length + start.ls.locals.length
  /-- Allocation can encode both IDs and leave room for the receiver box. -/
  resources : ClosureResources start.initial.host.runtime.heap start.initial.host.closureDispatch
    start.initial.host.closureDescriptors fn d.params.size fields boxScalarAllocationBytes

/-- The complete physical witness, with the original projections. -/
structure NumericHop (h : NamedHop a) (n : UInt64)
    extends HopStart s, HopRows h n toHopStart

variable {h : NamedHop a} {n : UInt64}

/-- Package the recovered rows without changing the invocation. -/
def HopRows.hop {start : HopStart s} (rows : HopRows h n start) : NumericHop h n :=
  { toHopStart := start, toHopRows := rows }

def NumericHop.addr (p : NumericHop h n) : Word32 := closureAddress p.initial.host.runtime.heap

/-- The two facts used to call the receiver without a lowering assumption. -/
def NumericHop.ReceiverCall (p : NumericHop h n) : Prop :=
  p.m.wasmModule.imports.length ≤ p.call ∧ p.named.length = p.receiver.numParams

/-- A real lowering with unique names supplies both facts, even when
the receiver has no effective result kind. -/
theorem NumericHop.receiverCall (p : NumericHop h n) {filter : Option (Array Name)}
    (unique : s.program.NamesUnique)
    (lowered : lowerWithClosureTargetFilter s.program filter = .ok p.sm) :
    p.ReceiverCall := by
  have index := internal_call_index unique lowered h.found h.internal p.namedIndex
  obtain ⟨bound, _, _, _, _, _, _, hit, arity, _⟩ :=
    lowered_internal_function unique h.found (distinct_parameter_names h.distinct)
      h.params lowered p.adapted index
  cases Option.some.inj (p.found.symm.trans hit)
  obtain ⟨_, _, compiled, adapted⟩ := p.namedArgs
  have len := constructorArgs_target_length
    (ConstructorArgsCompiled.ofCompileArgs (declarationArguments_normalized compiled)) adapted
  have size : h.args.size = h.receiver.params.size :=
    (evalArgs_size_of_ok h.read).symm.trans (NamedEntry.bindParams_size_eq h.bound)
  exact ⟨bound, by simpa [arity, declarationParameterKinds?_size_of_some h.params,
    normalizePapArgs_length, size] using len⟩

/-- The instruction prefix through the in-module call, before its continuation. -/
def NumericHop.code (p : NumericHop h n) : Wasm.Program :=
  p.captures ++ .call p.pap :: .localSet p.slot :: (p.retain ++ p.named ++ [.call p.call])

/-- The local written by the receiver holds the physical value of
the new source allocation under a witness for the resulting runtime. -/
def BoxedLocal (before : RuntimeState) (n : UInt64) (dst : Nat)
    (last : ConcreteRuntimeState) (w : RefinementWitness) (ls : Wasm.Locals) : Prop :=
  ∃ next v, w.Extends next ∧ ConcreteRuntimeRel last next (replayBoxes before (receiverBox n)) ∧
    ls.get dst = some v ∧ PhysicalValueRel next .tobject v (.object (.heap before.nextLocation))

/-- The closure occupies its actual parameter index. A distinct producer
cannot overwrite it, even if its destination is itself a parameter. -/
theorem NamedHop.distinctBoxSlot (h : NamedHop a)
    {sf : Fir.Wasm.Function} {dst : Nat} {box : FVarId}
    (names : sf.params.toList.map Prod.fst = h.receiver.params.toList.map (·.fvarId))
    (different : h.parameter.name ≠ box.name)
    (slot : findFVar? (functionBindings sf) box = some dst) :
    h.index ≠ dst :=
  findFVar?_ne_of_name_ne _ different (parameterIndex h.distinct names h.valid) slot

/-- One allocating box surrounded by immediate assignments. Until the
box, protect the scalar input. Afterwards protect the output instead.
The closure parameter stays in its original slot throughout. -/
def NumericHop.receiverPrefix (p : NumericHop h n) (code : Wasm.Program) : Prop :=
  let bound := p.receiver.numParams + p.receiver.locals.length
  h.index ≠ p.dst ∧
  ∃ pre post : Wasm.Program,
    immediateWrites p.sm bound h.index p.input pre = true ∧
    immediateWrites p.sm bound h.index p.dst post = true ∧
    code = pre ++ .localGet p.input :: .call p.boxId :: .localSet p.dst :: post

/-- The receiver keeps its frame size. The caller saved by the internal
call contains the pointer written at the PAP binding and exactly the
argument row read from those locals, above the original stack. -/
def NumericHop.framesAtDispatch (p : NumericHop h n) (ls saved : Wasm.Locals) : Prop :=
  ls.params.length + ls.locals.length = p.receiver.numParams + p.receiver.locals.length ∧
  ∃ bound vs,
    p.ls.set? p.slot (.i32 (UInt32.ofNat p.addr.value)) = some bound ∧
    ConstructorArgsReady {bound with values := p.ls.values} p.named vs ∧
    saved = {bound with values := vs.reverse ++ p.ls.values}

/-- The capture layout is sized by the number of values. A void parameter
uses one erased slot, even when its operand began as a variable. -/
theorem Capture.fieldCount (a : Capture s fn d ks caps)
    {ctx : Fir.Wasm.Context} {raw : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (program : ctx.program = s.program)
    (row : compilePartialArguments ctx d a.args = .ok (raw, fields)) :
    fields.size = caps.size := by
  have params : declarationParameterKinds? ctx.program d = some ks := program.symm ▸ a.params
  have operands := papOperands_typed params a.allocate.2.2 row a.read
  obtain ⟨_, _, compiled, read⟩ := operands _ _ row a.short.le
  exact (compileArgs_size_of_ok compiled).trans (evalArgs_size_of_ok read).symm

/-- The allocation charge can be computed from the source operand kinds.
Only the field count enters the W6 layout, including erased fields. -/
theorem Capture.allocationBytes (a : Capture s fn d ks caps)
    {ctx : Fir.Wasm.Context} {raw : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (program : ctx.program = s.program)
    (row : compilePartialArguments ctx d a.args = .ok (raw, fields)) :
    (ClosureLayout.ofCaptures fields).allocationBytes =
      (ClosureLayout.ofCaptures a.actual).allocationBytes := by
  have length : fields.size = a.actual.size := by
    rw [a.fieldCount program row, evalArgs_size_of_ok a.read]
    exact (supportedArgumentKinds_size_of_some a.classified).symm
  simp only [ClosureLayout.ofCaptures, length]

/-- A caller can reserve any additional address space that fits alongside
the closure and the receiver's box. No particular tail is required. -/
def NumericHop.reserve (p : NumericHop h n) (after : MemoryState) : Prop :=
  ∀ tail, p.initial.host.runtime.heap.AddressSpaceBudget
    ((ClosureLayout.ofCaptures a.actual).allocationBytes + boxScalarAllocationBytes + tail) →
    after.AddressSpaceBudget tail

/-- The receiver reaches the indirect call with a related store and the
mapped address in its local. The caller continuation remains on the stack. -/
theorem NumericHop.reach (p : NumericHop h n) (room : RetainRoom a)
    (callee : p.ReceiverCall)
    {front body : Wasm.Program}
    (shape : p.receiverPrefix front)
    (entry : p.receiver.body = front ++ body)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    ∃ (post : Wasm.Store Host) (next : RefinementWitness) (ls saved : Wasm.Locals),
      ReceiverStores h.before.runtime (receiverBox n) post.host.runtime next ∧
      BoxedLocal h.before.runtime n p.dst post.host.runtime next ls ∧
      p.w.Extends next ∧
      next.closureDispatch = post.host.closureDispatch ∧
      next.closureDescriptors = post.host.closureDescriptors ∧
      post.host.closureDispatch = p.sm.closureDispatch ∧
      post.host.closureDescriptors = p.sm.closureDescriptors ∧
      next.locations.lookup? s.runtime.nextLocation = some p.addr ∧
      ls.get h.index = some (.i32 (UInt32.ofNat p.addr.value)) ∧
      ls.values = [] ∧ clearFailure post = post ∧ p.framesAtDispatch ls saved ∧
      p.reserve post.host.runtime.heap ∧
      FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) (p.code.length + front.length)
        ⟨p.initial, .running p.ls (p.code ++ rest), frames⟩
        ⟨post, .running ls body,
          .call p.receiver.results.length p.ls.values saved rest :: frames⟩ := by
  have params : declarationParameterKinds? p.ctx.program d = some ks := p.program.symm ▸ a.params
  have actual := papOperands_typed params a.allocate.2.2 p.partialArgs a.read
  obtain ⟨_, _, compiled, evaluated⟩ := actual _ _ p.partialArgs a.short.le
  obtain ⟨args, reads, count, row⟩ :=
    constructorArgsReady_of_compileArgs p.aligned compiled p.operands evaluated p.state
  -- Pay for both allocations once. Any caller budget is bounded by the
  -- maximal reserve threaded through the two allocation operations.
  let tail := wordModulus - (p.initial.host.runtime.heap.heapCursor +
    ((ClosureLayout.ofCaptures p.fields).allocationBytes + boxScalarAllocationBytes))
  have available : p.initial.host.runtime.heap.AddressSpaceBudget
      ((ClosureLayout.ofCaptures p.fields).allocationBytes + (tail + boxScalarAllocationBytes)) := by
    refine ⟨p.resources.budget.cursorPositive, ?_⟩
    have := p.resources.budget.endWithinAddressSpace
    unfold tail
    omega
  obtain ⟨_, st, w, _, reserve, call, pass, ext, mapped, related⟩ :=
    h.allocate_store (reserve := tail + boxScalarAllocationBytes) room p.state.1 row
      p.dispatch p.descriptors ⟨p.resources.width, p.resources.ids, available⟩
  let ptr := Wasm.Value.i32 (UInt32.ofNat p.addr.value)
  obtain ⟨bound, write⟩ := locals_set?_exists (value := ptr) p.fits
  let caller := {bound with values := p.ls.values}
  have update : LocalUpdate p.ls caller p.slot ptr := by
    exact localUpdate_of_set? (after := bound) write
  obtain ⟨_, _, compiledNamed, adaptedNamed⟩ := p.namedArgs
  obtain ⟨passes, ⟨old, prior⟩, lane⟩ :=
    h.forwarded p.state.2.2 p.binder p.fits compiledNamed adaptedNamed
  obtain ⟨vs, named⟩ := readsAfterSet prior update
  have size := (readLength named).trans callee.2
  have cap := readAt named passes update.1
  obtain ⟨_, instruction, separate, word⟩ := (lane p.input n).mp p.inputValue
  have scalar := readAt named instruction ((update.2 separate).trans word)
  have papPath := importSet (step := partialApplyStep fn d.params.size caps.size p.fields p.kind)
    (frames := frames) (rest := p.retain ++ (p.named ++ .call p.call :: rest))
    reads p.adapted p.resolved p.papIndex papContract count.symm rfl (call p.kind) write
  obtain ⟨cursor, dispatch, layouts, clean, retainPath⟩ :=
    pass.path (frames := frames) (rest := p.named ++ .call p.call :: rest)
      h.control p.adapted p.resolved p.retained update.1
  have enter := enterReceiver (st := st) (env := p.hosts.env) (frames := frames)
    (rest := rest) named callee.1 p.found callee.2
  obtain ⟨protectedSlot, pre, post, left, right, rfl⟩ := shape
  have dstBound := adapted_local_in_bounds p.adapted p.found
    (show Wasm.Instruction.localSet p.dst ∈ p.receiver.body by simp [entry]) (.inr rfl)
  rw [entry, List.append_assoc] at enter
  obtain ⟨last, boxes, remaining⟩ :=
    PhysicalBoxes.of_budget related (reserve := tail) (receiverBox_valid n)
      (by simpa [receiverBox] using reserve.of_heapCursor_eq cursor)
  let stack := StructuredWasmFrame.call p.receiver.results.length caller.values
    {caller with values := vs.reverse ++ caller.values} rest :: frames
  have width : (p.receiver.toLocals vs).params.length + (p.receiver.toLocals vs).locals.length =
      p.receiver.numParams + p.receiver.locals.length := by simp [Wasm.Function.toLocals, size]
  obtain ⟨mid, count, ci, input, empty, before⟩ := immediateWrites_path
    (rest := .localGet p.input :: .call p.boxId :: .localSet p.dst :: (post ++ body))
    (frames := stack) p.adapted p.resolved (clean rfl) width left
  obtain ⟨heap, out, _, eq, hit, boxed, written, same, boxPath⟩ :=
    boxPrefix (rest := post ++ body) (frames := stack) p.adapted p.resolved p.boxIndex boxes
      (input.trans (read_param scalar)) (ci.trans (read_param cap)) (count.symm ▸ dstBound) protectedSlot
  obtain ⟨ls, finalSize, closure, dst, values, finalPath⟩ := immediateWrites_path
    (ls := {out with values := mid.values}) (st := replaceHeap st heap)
    (rest := body) (frames := stack) p.adapted p.resolved rfl (same.trans count) right
  rw [← eq] at boxes remaining
  obtain ⟨rt, val, next, growth, _, after, value, src⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.boxScalar related boxed
  rw [semanticBox_heap_eq_of_tagged_disallowed _ _ rfl] at src
  cases Except.ok.inj src
  refine ⟨replaceHeap st heap, w, ls,
    {caller with values := vs.reverse ++ caller.values}, ⟨_, related, boxes⟩,
    ⟨next, _, growth, after, dst.trans written, .word32 value⟩, ext,
    ext.closureDispatch.trans (p.dispatch.trans dispatch.symm),
    ext.closureDescriptors.trans (p.descriptors.trans layouts.symm),
    dispatch.trans p.installed, layouts.trans p.layouts, mapped, closure.trans hit,
    values.trans empty, rfl, ⟨finalSize, bound, vs, write, named, rfl⟩, ?_, ?_⟩
  · intro requested fits
    apply remaining.weaken
    have := fits.endWithinAddressSpace
    unfold tail
    rw [a.allocationBytes p.program p.partialArgs]
    omega
  have path := ((((papPath.trans retainPath).trans enter).trans before).trans boxPath).trans finalPath
  simpa only [NumericHop.code, List.length_append, List.length_cons, List.length_nil,
    List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm, stack, caller, Wasm.Function.toLocals] using path

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
