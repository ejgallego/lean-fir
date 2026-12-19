import FirBlueprint.Targets.PapVoidOperands
import FirBlueprint.Targets.PapNumericPrefix

/-!
# From physical capture operands to the receiver's indirect call

Each module uses its own adapter output, table indices and initial state.
Start before reading the captures, with a matching source and target frame.
The receiver prefix consists of a single UInt64 box.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

variable {s : MachineState} {fn : Name} {d : LCNF.Decl .impure}
  {ks : Array AbiKind} {caps : Array Value} {a : Capture s fn d ks caps}

/-- Static adapter data and pre-allocation inputs of one compiled call.
The PAP uses the actual partial-argument compiler, including erased slots.
The named call reads the closure at the tracked argument position. -/
structure NumericHop (h : NamedHop a) (n : UInt64) where
  sm : Fir.Wasm.Module
  m : AdaptedModule
  hosts : FirTalos.Concrete.ResolvedHosts
  adapted : FirTalos.adapt sm = .ok m
  resolved : FirTalos.Concrete.resolveHosts sm = .ok hosts
  caller : Fir.Wasm.Function
  ctx : Fir.Wasm.Context
  program : ctx.program = s.program
  aligned : LocalLayoutAligned ctx caller
  labels : LabelContext
  raw : List Fir.Wasm.Instruction
  fields : Array AbiKind
  captures : Wasm.Program
  partialArgs : compilePartialArguments ctx d a.args = .ok (raw, fields)
  operands : instructions sm caller labels raw = .ok captures
  kind : AbiKind
  supported : kind = .object ∨ kind = .tobject
  pap : Nat
  papIndex : callIndex? sm (.runtime (.partialApply fn d.params.size caps.size fields kind)) =
    some pap
  slot : Nat
  binder : findFVar? (functionBindings caller) a.decl.fvarId = some slot
  retain : Wasm.Program
  retained : PassCode a sm slot retain
  named : Wasm.Program
  namedArgs : ∃ code kinds, compileDeclarationArguments ctx h.receiver h.args = .ok (code, kinds) ∧
    instructions sm caller labels code = .ok named
  passes : named[h.index]? = some (.localGet slot)
  call : Nat
  namedIndex : callIndex? sm (.declaration h.name) = some call
  internal : m.wasmModule.imports.length ≤ call
  receiver : Wasm.Function
  found : m.wasmModule.funcs[call - m.wasmModule.imports.length]? = some receiver
  arity : named.length = receiver.numParams
  input : Nat
  inputSlot : Nat
  scalar : named[input]? = some (.localGet inputSlot)
  separate : inputSlot ≠ slot
  boxId : Nat
  boxKind : AbiKind
  boxIndex : callIndex? sm (.runtime (.box .uint64 boxKind)) = some boxId
  dst : Nat
  valid : dst < receiver.numParams + receiver.locals.length
  localDst : receiver.numParams ≤ dst
  initial : Wasm.Store Host
  ls : Wasm.Locals
  w : RefinementWitness
  state : FirTalos.Concrete.StateRelated caller s.runtime s.env initial ls w
  fits : slot < ls.params.length + ls.locals.length
  available : ∃ old, ConstructorArgsReady ls named old
  read : ls.get inputSlot = some (.i64 n)
  dispatch : w.closureDispatch = initial.host.closureDispatch
  descriptors : w.closureDescriptors = initial.host.closureDescriptors
  installed : initial.host.closureDispatch = sm.closureDispatch
  layouts : initial.host.closureDescriptors = sm.closureDescriptors
  addr : Word32
  heap : MemoryState
  allocated : ∀ args lanes, ConstructorArgsReady ls captures args →
    decodePhysicalLanes 0 fields.toList args = .ok lanes →
    allocateClosure initial.host.runtime.heap initial.host.closureDispatch
      initial.host.closureDescriptors fn d.params.size fields lanes.toArray = .ok (heap, addr)
  budget : heap.AddressSpaceBudget boxScalarAllocationBytes

variable {h : NamedHop a} {n : UInt64}

/-- The instruction prefix through the in-module call, before its continuation. -/
def NumericHop.code (p : NumericHop h n) : Wasm.Program :=
  p.captures ++ .call p.pap :: .localSet p.slot :: (p.retain ++ p.named ++ [.call p.call])

/-- The local written by the receiver holds the physical value of
the new source allocation under a witness for the resulting runtime. -/
def BoxedLocal (before : RuntimeState) (n : UInt64) (dst : Nat)
    (last : ConcreteRuntimeState) (w : RefinementWitness) (ls : Wasm.Locals) : Prop :=
  ∃ next v, w.Extends next ∧ ConcreteRuntimeRel last next (replayBoxes before (receiverBox n)) ∧
    ls.get dst = some v ∧ PhysicalValueRel next .tobject v (.object (.heap before.nextLocation))

/-- The receiver reaches the indirect call with a related store and the
mapped address in its local. The caller continuation remains on the stack. -/
theorem NumericHop.reach (p : NumericHop h n) (room : RetainRoom a)
    {body : Wasm.Program}
    (entry : p.receiver.body =
      .localGet p.input :: .call p.boxId :: .localSet p.dst :: body)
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
      ls.values = [] ∧ clearFailure post = post ∧
      FinitePath (StructuredWasmStep p.m.wasmModule p.hosts.env) (p.code.length + 3)
        ⟨p.initial, .running p.ls (p.code ++ rest), frames⟩
        ⟨post, .running ls body,
          .call p.receiver.results.length p.ls.values saved rest :: frames⟩ := by
  have params : declarationParameterKinds? p.ctx.program d = some ks := p.program.symm ▸ a.params
  have actual := papOperands_typed params a.allocate.2.2 p.partialArgs a.read
  obtain ⟨_, _, compiled, evaluated⟩ := actual _ _ p.partialArgs a.short.le
  obtain ⟨args, reads, count, row⟩ :=
    constructorArgsReady_of_compileArgs p.aligned compiled p.operands evaluated p.state
  obtain ⟨st, w, call, pass, ext, mapped, related⟩ :=
    h.allocate_store room p.state.1 p.supported row p.dispatch p.descriptors
      (fun _ => p.allocated args _ reads)
  let ptr := Wasm.Value.i32 (UInt32.ofNat p.addr.value)
  obtain ⟨bound, write⟩ := locals_set?_exists (value := ptr) p.fits
  let caller := {bound with values := p.ls.values}
  have update : LocalUpdate p.ls caller p.slot ptr := by
    exact localUpdate_of_set? (after := bound) write
  obtain ⟨old, prior⟩ := p.available
  obtain ⟨vs, named⟩ := readsAfterSet prior update
  have size := (readLength named).trans p.arity
  have cap := readAt named p.passes update.1
  have scalar := readAt named p.scalar ((update.2 p.separate).trans p.read)
  have papPath := importSet (step := partialApplyStep fn d.params.size caps.size p.fields p.kind)
    (frames := frames) (rest := p.retain ++ (p.named ++ .call p.call :: rest))
    reads p.adapted p.resolved p.papIndex papContract count.symm rfl call write
  obtain ⟨cursor, dispatch, layouts, retainPath⟩ :=
    pass.path (frames := frames) (rest := p.named ++ .call p.call :: rest)
      h.control p.adapted p.resolved p.retained update.1
  have enter := enterReceiver (st := st) (env := p.hosts.env) (frames := frames)
    (rest := rest) named p.internal p.found p.arity
  rw [entry] at enter
  have budget : st.host.runtime.heap.AddressSpaceBudget boxScalarAllocationBytes := by
    constructor <;> rw [cursor]
    · exact p.budget.cursorPositive
    · exact p.budget.endWithinAddressSpace
  obtain ⟨last, boxes, _⟩ :=
    PhysicalBoxes.of_budget related (reserve := 0) (receiverBox_valid n) (by simpa [receiverBox] using budget)
  have fit : p.dst < (p.receiver.toLocals vs).params.length +
      (p.receiver.toLocals vs).locals.length := by
    simpa [Wasm.Function.toLocals, size] using p.valid
  obtain ⟨heap, ls, _, eq, hit, boxed, written, boxPath⟩ :=
    boxPrefix (rest := body) (frames := .call p.receiver.results.length caller.values
      {caller with values := vs.reverse ++ caller.values} rest :: frames)
      p.adapted p.resolved p.boxIndex boxes (read_param scalar) (read_param cap) fit (by
        have lt := (List.getElem?_eq_some_iff.mp cap).choose
        exact Nat.ne_of_lt ((show h.index < p.receiver.numParams from size ▸ lt).trans_le p.localDst))
  rw [← eq] at boxes
  obtain ⟨rt, val, next, growth, _, after, value, src⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.boxScalar related boxed
  rw [semanticBox_heap_eq_of_tagged_disallowed _ _ rfl] at src
  cases Except.ok.inj src
  refine ⟨replaceHeap st heap, w, {ls with values := []},
    {caller with values := vs.reverse ++ caller.values}, ⟨_, related, boxes⟩,
    ⟨next, _, growth, after, written, .word32 value⟩, ext,
    ext.closureDispatch.trans (p.dispatch.trans dispatch.symm),
    ext.closureDescriptors.trans (p.descriptors.trans layouts.symm),
    dispatch.trans p.installed, layouts.trans p.layouts, mapped, hit, rfl, rfl, ?_⟩
  have path := ((papPath.trans retainPath).trans enter).trans boxPath
  simpa only [NumericHop.code, List.length_append, List.length_cons, List.length_nil,
    List.append_assoc, List.cons_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.add_left_comm,
    Nat.add_comm, caller, Wasm.Function.toLocals] using path

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
