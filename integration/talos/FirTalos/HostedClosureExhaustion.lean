module

public import Fir.Compiler.HeapClosureSteps
public import FirTalos.HostedBalancedRC
import all FirTalos.HostedAllocation

/-!
# Actual heap exhaustion while creating or extending a closure

The table keys and arity fields are checked before the allocator runs.
Once those checks pass, a short heap causes the concrete allocator's
address-space trap. The matching hosted cut is at the real import index
after operand evaluation, with the allocator's aligned byte count.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private classified from FirTalos.HostedAllocation
open FirTalos.HostedSteps (failedStore)
open FirTalos.Concrete (representedKind)

variable {m : AddrMap} {h : Spec.Heap .bits32} {f : Name} {arity fixed : Nat}
  {ks : Array AbiKind} {xs : Array (Spec.Value .bits32)} {lanes : Array LaneValue}
  {source : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String}
  {hosts : FirTalos.Concrete.ResolvedHosts} {store : Wasm.Store Host}
  {args : List Wasm.Value} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {callId n : Nat} {kind : AbiKind}

theorem closure_out_of_room {tables : ClosureTables} {mem : MemoryState}
    (rel : HeapRel tables h mem m)
    (res : tables.resolves f ks = true)
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (lack : wordModulus - mem.heapCursor < (ClosureLayout.ofCaptures ks).allocationBytes) :
    allocateClosure mem tables.dispatch tables.descriptors f arity ks lanes =
      .error (.target (.addressSpaceExhausted
        (mem.heapCursor + (ClosureLayout.ofCaptures ks).allocationBytes))) := by
  obtain ⟨i,j,hi,hj⟩ := ClosureTables.ids res
  have count := caps.count.trans caps.size.symm
  have lt' : lanes.size < arity := by rwa [caps.size]
  let bytes := (ClosureLayout.ofCaptures ks).allocationBytes
  have lower : headerBytes + captureSlotBytes * ks.size ≤ bytes := align8_ge _
  have minimum : headerBytes ≤ bytes := by omega
  have aligned : align8 bytes = bytes := align8_align8 _
  have cursor : align8 mem.heapCursor = mem.heapCursor :=
    align8_eq_of_mod_eq_zero _ (by simpa [Fir.Wasm.Concrete.target] using rel.frontier.cursorAligned)
  have alloc : align8 (headerBytes + (bytes - headerBytes)) = bytes := by
    rw [Nat.add_sub_of_le minimum, aligned]
  have short : wordModulus < mem.heapCursor + bytes := by omega
  have failed : mem.allocateObject .closure (bytes - headerBytes) false i
      (UInt32.ofNat arity) (UInt32.ofNat lanes.size) j =
        .error (.addressSpaceExhausted (mem.heapCursor + bytes)) := by
    unfold MemoryState.allocateObject MemoryState.allocate
    dsimp only
    rw [alloc, aligned, cursor, ite_eq_right (Nat.not_lt.mpr minimum), ite_eq_left short]
    rfl
  unfold allocateClosure
  simp [count, lt', hi, hj, uint32Field, fits, Nat.lt_trans lt' fits]
  change (do
    let (middle, actual) ← liftMemory <| mem.allocateObject .closure (bytes - headerBytes) false
      i (UInt32.ofNat arity) (UInt32.ofNat lanes.size) j
    let memory ← liftMemory <| middle.memory.writeClosureCaptures actual.value 0
      (ks.toList.zip lanes.toList)
    return ({middle with memory}, actual)) = _
  rw [failed]
  rfl

/-- At the offending import, derive the actual trap and strict cut.
The last conjunct excludes this path under the source headroom bound. -/
theorem partialApply_exhaustion
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.partialApply f arity fixed ks kind)) = some callId)
    (dispatch : store.host.closureDispatch = source.closureDispatch)
    (descriptors : store.host.closureDescriptors = source.closureDescriptors)
    (rel : HeapRel (.ofModule source) h store.host.runtime.heap m)
    (shape : (f,ks) ∈ moduleClosures source)
    (caps : Captures m ks xs lanes) (lt : xs.size < arity) (fits : arity < UInt32.size)
    (fixedEq : fixed = ks.size) (count : args.length = ks.size)
    (decoded : decodePhysicalLanes 0 ks.toList args = .ok lanes.toList)
    (lack : wordModulus - store.host.runtime.heap.heapCursor <
      (ClosureLayout.ofCaptures ks).allocationBytes)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start n =
      .inr ⟨store,.running {ls with values := args.reverse ++ ls.values}
        (.call callId :: rest),frames⟩) :
    ∃ (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env start n),
      witness.stepIndex = n ∧
      classifyHeapTrap (viewEvents id) trap n cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start n = .inr cut.state ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (n+1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness) ∧
      ¬(WithinCharge store.host.runtime.heap h ∧
        heapBase + heapBytes (Spec.alloc h (.closure f arity xs)).1 ≤ wordModulus) := by
  have failed := closure_out_of_room rel (mem_moduleClosures.mp shape).2 caps lt fits lack
  let bytes := (ClosureLayout.ofCaptures ks).allocationBytes
  have selected : hostFn? (.partialApply f arity fixed ks kind) =
      some (partialApplyFn f arity fixed ks kind) := by
    simp [hostFn?, representedKind]
  have invoke : ∃ message, (partialApplyFn f arity fixed ks kind).invoke store args =
      .Trap (failedStore store bytes) message := by
    have size := count.trans fixedEq.symm
    simp only [ClosureTables.ofModule] at failed
    simp only [partialApplyFn,partialApplyStep, size, ↓reduceIte, decoded,
      Array.toArray_toList,clearFailure,dispatch,descriptors,failed,
      FirTalos.Concrete.trap,ConcreteError.toTrap,failedStore]
    exact ⟨_,rfl⟩
  obtain ⟨message,invoke⟩ := invoke
  obtain ⟨exec,stop⟩ := trap_step (args := args) hostedAtomic
    (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) trap) adapted resolved called selected
    (by simp [RuntimeOp.signature,count]) invoke ls ls.values rest frames
  obtain ⟨row,found,_⟩ := runtimeImport_at_of_callIndex called
  let cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env start n :=
    { state := ⟨store,.running {ls with values := args.reverse ++ ls.values}
        (.call callId :: rest),frames⟩
      locals := {ls with values := args.reverse ++ ls.values}
      rest, id := callId, imp := importDecl row, trapStore := failedStore store bytes
      message, path := finitePath_of_atTime_returnMachine reached
      control := rfl, imported := adaptedImport_at adapted found, failed := exec }
  let witness : ExhaustionWitness := ⟨.heapMemory,"allocateObject",n,bytes,
    wordModulus - store.host.runtime.heap.heapCursor,lack⟩
  have result : classifyHeapTrap (viewEvents id) trap n cut.trapStore =
      .exhausted store.host.runtime.trace store.host.runtime.world witness :=
    classified (viewEvents id) trap lack
  refine ⟨witness,cut,rfl,result,reached,?_,?_⟩
  · rw [atTime_succ,reached]
    exact (stop n).trans (congrArg Sum.inl result)
  · rintro ⟨budget,room⟩
    unfold WithinCharge at budget
    rw [heapBytes_alloc, objectBytes_closure _ _ _ ks caps.count] at room
    omega

end FirTalos.HostedSteps
