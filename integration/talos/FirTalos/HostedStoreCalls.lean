module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedStoreAlloc
public import FirTalos.HostedGeneralLiteral
import all Fir.Compiler.HeapLiterals
import all FirTalos.HostedGeneralLiteral
import all FirTalos.HostedContinuation
import all FirTalos.HostedConstructors

/-!
# Simulation steps that allocate, with reuse

A literal, a box or a constructor compiles to the load of its operands, one
call and one assignment. The call ends in one of two ways, and `call_grown`
treats both once: the local gets the new object, or the run ends at the call
because the address space has no room. The three cases of the simulation
differ only in the operands.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private literal_compiled from Fir.Compiler.HeapLiterals
open private source_runtimeLiteral_step from FirTalos.HostedGeneralLiteral
open private split_program from FirTalos.HostedContinuation
open private load_constructor from FirTalos.HostedConstructors

variable {tables : ClosureTables} {spell : Name → String} {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {store : Wasm.Store Host} {wFrames : List StructuredWasmFrame} {initial : StructuredWasmState Host}
  {ls : Wasm.Locals} {am : AddrMap} {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {sc : Spec.Scope .bits32} {x : FVarId} {v : Spec.Value .bits32} {h h' : Spec.Heap .bits32}
  {program outer : Wasm.Program} {time : Nat} {guard : CallGuard}

/-- The two ends of an allocating step that starts with source heap `h` and ends with `h'`. -/
def Allocated (tables : ClosureTables) (target : AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts)
    (fn : Fir.Wasm.Function) (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (initial : StructuredWasmState Host) (store : Wasm.Store Host) (ls : Wasm.Locals) (outer : Wasm.Program)
    (wFrames : List StructuredWasmFrame) (am : AddrMap) (h h' : Spec.Heap .bits32) (sc : Spec.Scope .bits32)
    (finish : Nat) : Prop :=
  (∃ out heap blocks am',
      am.Extends am' ∧ StoreRel tables h' (setHeap store heap blocks) am' ∧
      (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes h + reserve →
        heap.heapCursor ≤ heapBase + heapBytes h' + reserve) ∧
      Nonempty (LocalImage am' sc (fun _ => True) fn out) ∧ out.values = ls.values ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) initial finish =
        .inr ⟨setHeap store heap blocks, .running out outer, wFrames⟩) ∨
  (∃ (failAt : Nat) (witness : ExhaustionWitness)
      (cut : ValidCut (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env initial failAt),
    (∀ reserve : Nat, store.host.runtime.heap.heapCursor ≤ heapBase + heapBytes h + reserve →
      ¬ (heapBase + heapBytes h' + reserve ≤ wordModulus)) ∧
    witness.stepIndex = failAt ∧
    classifyHeapTrap (viewEvents id) trap failAt cut.trapStore =
      .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
    (∃ s, atTime (returnMachine cache trap target.wasmModule hosts.env) initial failAt = .inr s) ∧
    atTime (returnMachine cache trap target.wasmModule hosts.env) initial (failAt + 1) =
      .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness))

/-- One allocating call and the assignment of its result. -/
theorem call_grown {op : RuntimeOp} {f : Wasm.HostFn Host} {args : List Wasm.Value} {bytes : Nat}
    (adapted : adapt source spell = .ok target) (resolved : FirTalos.Concrete.resolveHostsIn (.lists guard) source = .ok hosts)
    (emitted : instructions source fn labels [.call (.runtime op), .localSet x] = .ok program)
    (selected : FirTalos.Concrete.hostFnIn? (.lists guard) op = some f)
    (params : op.signature.params.size = args.length) (output : op.signature.results.size = 1)
    (image : LocalImage am sc (fun _ => True) fn ls)
    (cost : heapBytes h + bytes ≤ heapBytes h')
    (ends : Grown tables h h' store am v (f.invoke store args) ∨ Full store bytes (f.invoke store args))
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running { ls with values := args.reverse ++ ls.values } (program ++ outer), wFrames⟩) :
    Allocated tables target hosts fn cache trap initial store ls outer wFrames am h h' (Spec.boundScope sc x v)
      (time + 2) := by
  rcases ends with ⟨heap, blocks, a, am', ran, ext, rel, val, spent⟩ | full
  · left
    obtain ⟨_, out, found, update, pars, locals, values, _, times⟩ :=
      call_set hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
        adapted resolved emitted selected params output ran ls image.shape (fun _ => rfl) outer wFrames
    let img := image.assign found ext val update pars locals
    exact ⟨out, heap, blocks, am', ext, rel, fun reserve budget => by omega,
      ⟨{ img with reads := fun _ get => img.reads (.inr trivial) get }⟩, values, times initial time targetAt⟩
  · right
    obtain ⟨call, index, called, _, rfl⟩ := adapted_call_set emitted
    have lack := full.1
    obtain ⟨witness, cut, at_, class_, live, stopped⟩ :=
      full_call adapted resolved called selected params full targetAt
    exact ⟨time, witness, cut, fun reserve budget fits => by omega, at_, class_, live, stopped⟩

section Steps

variable {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32} {d : LCNF.LetDecl .impure} {tail : Spec.Code}
  {tDecl : ImpureType} {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
  {ctx : Fir.Wasm.Context} {code : List Fir.Wasm.Instruction}

theorem literal_allocated {lit : LCNF.LitValue} {p : Payload} (runtime : RuntimeLiteral lit p)
    (literal : d.value = .lit lit) (type : ImpureType.ofExpr? d.type = some tDecl)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn (.lists guard) source = .ok hosts) (rel : StoreRel tables rt.heap store am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ v, next = ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := next.rt.heap }⟩ ∧
      p.source rt.heap = .ok (next.rt.heap, v) ∧ (∃ obj, v = .object obj) ∧ v.matchesType tDecl = true ∧
      Allocated tables target hosts fn cache trap initial store ls outer wFrames am rt.heap next.rt.heap
        (Spec.boundScope sc d.fvarId v) (time + 2) := by
  obtain ⟨v, payload, matched, object, state⟩ := source_runtimeLiteral_step runtime literal type rfl step compiled
  obtain ⟨kind, _, _, shape⟩ := literal_compiled literal compiled
  cases shape.trans (runtime.emitted kind)
  obtain ⟨direct, f, selected, run⟩ := literal_host (guard := guard) kind runtime rel
  refine ⟨v, state, payload, object, matched, call_grown (args := []) (bytes := p.bytes) adapted resolved
    (by simpa using emitted) selected rfl rfl image (p.cost payload) ?_ (by simpa using targetAt)⟩
  rw [run]
  exact payload_step rel direct payload

theorem box_allocated {type : Expr} {y : FVarId} (boxed : d.value = .box type y)
    (typed : ImpureType.ofExpr? d.type = some tDecl) (kept : tDecl ≠ .erased ∧ tDecl ≠ .void)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn (.lists guard) source = .ok hosts) (rel : StoreRel tables rt.heap store am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ v scalar, next = ⟨.code (Spec.boundScope sc d.fvarId v) tail, sFrames, { rt with heap := next.rt.heap }⟩ ∧
      (Payload.box scalar).source rt.heap = .ok (next.rt.heap, v) ∧ (∃ obj, v = .object obj) ∧
      v.matchesType tDecl = true ∧
      Allocated tables target hosts fn cache trap initial store ls outer wFrames am rt.heap next.rt.heap
        (Spec.boundScope sc d.fvarId v) (time + 3) := by
  obtain ⟨scalar, v, get, ann, payload, matched, object, state⟩ := source_box_step_general rfl boxed typed kept step
  obtain ⟨scalarKind, result, _, kind, _, shape⟩ := compiled_box boxed compiled
  cases Except.ok.inj (kind.symm.trans (checked_box_scalar_kind ann))
  obtain ⟨c, localC, related⟩ := image.reads trivial get
  obtain ⟨index, found, physical⟩ := image.physical localC
  have load : instructions source fn labels [.localGet y] = .ok [.localGet index] := by
    simp [FirTalos.instructions, FirTalos.instruction, found, Bind.bind, Except.bind, pure, Except.pure]
  have whole : instructions source fn labels ([.localGet y] ++
      [.call (.runtime (.box (boxKind scalar).abiKind result)), .localSet d.fvarId]) = .ok program := by
    simpa [shape] using emitted
  obtain ⟨pre, post, preEmit, postEmit, rfl⟩ := split_program whole
  cases preEmit.symm.trans load
  have decoded : decodeBoxedScalar (boxKind scalar) (physicalOfLane c.toLaneValue) = .ok (boxInput scalar) := by
    rw [← boxInput_kind scalar, scalar_lane related]
    exact decodeBoxedScalar_physicalOfLane (boxInput scalar)
  obtain ⟨f, selected, run⟩ := box_host (guard := guard) result related decoded rel
  have loaded : Wasm.execOne 1 target.wasmModule store ls (.localGet index) hosts.env =
      .Fallthrough store { ls with values := physicalOfLane c.toLaneValue :: ls.values } := by
    simp only [Wasm.execOne.eq_def, physical]
  have atCall : atTime (returnMachine cache trap target.wasmModule hosts.env) initial (time + 1) =
      .inr ⟨store, .running { ls with values := physicalOfLane c.toLaneValue :: ls.values } (post ++ outer), wFrames⟩ := by
    rw [atTime_succ, targetAt]
    simp only [List.cons_append, List.nil_append, returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte, loaded]
  refine ⟨v, scalar, state, payload, object, matched, call_grown (args := [physicalOfLane c.toLaneValue])
    (bytes := (Payload.box scalar).bytes) adapted resolved postEmit selected rfl rfl image
    ((Payload.box scalar).cost payload) ?_ (by simpa using atCall)⟩
  rw [run]
  exact payload_step (p := .box scalar) rel trivial payload

private theorem ctor_cost {info : LCNF.CtorInfo} {xs : Array (Spec.Value .bits32)} (size : xs.size = info.size) :
    heapBytes h + (ConstructorLayout.ofInfo info).allocationBytes ≤ heapBytes (Spec.alloc h (.ctor (newCtor info xs))).1 := by
  have same : (ConstructorLayout.ofInfo info).allocationBytes = cellBytes (.ctor (newCtor info xs)) := by
    simp [ConstructorLayout.ofInfo, cellBytes, payloadBytes, newCtor, size, Concrete.target, Nat.add_assoc]
  rw [heapBytes_alloc, same]
  exact Nat.add_le_add_left (cellBytes_le _) _

theorem ctor_allocated {entry : Name} {input : SourceInput} {n : Nat} {info : LCNF.CtorInfo} {raw : Array Spec.Arg}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (ctor : d.value = .ctor info raw) (ref : info.isRef = true)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr next)
    (compiled : compileLetValue ctx d = .ok code)
    (emitted : instructions source fn labels (code ++ [.localSet d.fvarId]) = .ok program)
    (image : LocalImage am sc (fun _ => True) fn ls) (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn (.lists guard) source = .ok hosts) (rel : StoreRel tables rt.heap store am)
    (targetAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running ls (program ++ outer), wFrames⟩) :
    ∃ xs, let new := Spec.alloc rt.heap (.ctor (newCtor info xs))
      next = ⟨.code (Spec.boundScope sc d.fvarId new.2) tail, sFrames, { rt with heap := new.1 }⟩ ∧
      Allocated tables target hosts fn cache trap initial store ls outer wFrames am rt.heap new.1
        (Spec.boundScope sc d.fvarId new.2) (time + (raw.size + 2)) := by
  obtain ⟨xs, fields, kinds, result, call, index, fits, size, arity, count, words, _, post, state, _, load⟩ :=
    load_constructor (isAtomic := hostedAtomic) (viewEvents id) (readReturn cache) trap target
      hosts store outer wFrames accepted admissible entryArgs owned reached rfl ctor ref step
      compiled emitted image (fun _ _ => trivial) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨f, selected, run⟩ := ctor_host (guard := guard) (info := info) result count rel
  refine ⟨xs, state, ?_⟩
  rw [show time + (raw.size + 2) = time + raw.size + 2 by omega]
  refine call_grown (args := fieldValues fields) adapted resolved post selected
    (by simp [RuntimeOp.signature, fieldValues, count]) rfl image (ctor_cost size) ?_ (load initial time targetAt)
  rw [run]
  exact ctor_grown rel fits ref (by simpa using arity) size words

end Steps
end FirTalos.HostedReuse
