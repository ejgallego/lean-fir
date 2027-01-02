module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedStoreSteps
public import FirTalos.HostedGeneralSimulationHelpers
import all FirTalos.HostedAllocation

/-!
# Allocating calls of the hosts with reuse

An allocation returns the new object, in a released block or at the frontier.
Otherwise the address space has no room at the frontier, and the run ends with
exactly that report. The caller learns the change of the frontier in terms of
the bytes that the source counts.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.HostedReuse
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation FirTalos.HostedTrace
open private classified from FirTalos.HostedAllocation
open FirTalos.HostedSteps (failedStore)
open FirTalos.Concrete (boxedScalarKind?)

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {m : AddrMap} {store : Wasm.Store Host} {guard : CallGuard}

/-- A step that returns the related value `v` in a store with released blocks. -/
def Grown (tables : ClosureTables) (h h' : Spec.Heap .bits32) (store : Wasm.Store Host) (m : AddrMap)
    (v : Spec.Value .bits32) (result : Wasm.HostResult Host) : Prop :=
  ∃ heap blocks a m', result = .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧ m.Extends m' ∧
    StoreRel tables h' (setHeap store heap blocks) m' ∧ SpecValueRel m' (.word32 a) v ∧
    heap.heapCursor + heapBytes h ≤ store.host.runtime.heap.heapCursor + heapBytes h'

/-- A step that fails because the frontier has no room for `bytes`. -/
def Full (store : Wasm.Store Host) (bytes : Nat) (result : Wasm.HostResult Host) : Prop :=
  wordModulus - store.host.runtime.heap.heapCursor < bytes ∧ ∃ message, result = .Trap (failedStore store bytes) message

theorem allocStep_clear (op : MemoryState → Except ConcreteError (MemoryState × Word32)) :
    allocStep op (clearFailure store) = allocStep op store := by
  unfold allocStep
  dsimp only [clearFailure]
  cases allocateIn op store.host.runtime.heap.released store.host.runtime.heap <;> rfl

private theorem grown_of_alloc {obj : Spec.HeapObject .bits32} {result : Wasm.HostResult Host}
    (ran : ∃ heap blocks a, result = .Return [.i32 (UInt32.ofNat a.value)] (setHeap store heap blocks) ∧
      Alloc tables h store (setHeap store heap blocks) m a obj) :
    Grown tables h (Spec.alloc h obj).1 store m (Spec.alloc h obj).2 result := by
  obtain ⟨heap, blocks, a, ok, new⟩ := ran
  refine ⟨heap, blocks, a, _, ok, new.ext, new.rel, new.val, ?_⟩
  have := new.spent
  change heap.heapCursor ≤ _ at this
  rw [heapBytes_alloc]; omega

private theorem grown_same (rel : StoreRel tables h store m) {v : Spec.Value .bits32} {a : Word32}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)} (same : ∀ s, op s = .ok (s, a))
    (val : SpecValueRel m (.word32 a) v) : Grown tables h h store m v (allocStep op store) :=
  ⟨store.host.runtime.heap, store.host.runtime.heap.released, a, m, tagged_step rel same, .refl _, ⟨rel.heap, rel.free⟩, val, Nat.le_refl _⟩

/-- Heap integers have no source instruction, so they are left out. -/
def Direct : Payload → Prop
  | .heapInteger _ => False
  | _ => True

theorem Payload.no_room {p : Payload} (direct : Direct p) {s : MemoryState} (rel : HeapRel tables h s m)
    (lack : wordModulus - s.heapCursor < p.bytes) :
    p.run s = .error (.target (.addressSpaceExhausted (s.heapCursor + p.bytes))) := by
  cases p with
  | string str => exact Payload.string_insufficient str rel lack
  | natural n => exact Payload.natural_insufficient n rel lack
  | heapInteger => exact direct.elim
  | box x =>
    rcases (Payload.box x).insufficient rel lack with full | ⟨_, _, _, wide⟩
    · exact full
    exfalso
    dsimp only [Payload.run] at wide
    by_cases tag : x.type.boxIsTagged .bits32
    · simp [Payload.bytes, tag] at lack
    have off := (boxInput_tagged x).trans (Bool.eq_false_iff.mpr tag)
    rw [boxScalar_of_tagged_disallowed _ _ off] at wide
    unfold allocateBoxedScalar at wide
    rw [Payload.bytes, ite_eq_right tag] at lack
    have aligned : align8 s.heapCursor = s.heapCursor := align8_eq_of_mod_eq_zero _ rel.frontier.cursorAligned
    have least := align8_ge (headerBytes + boxedPayloadBytes)
    unfold MemoryState.allocateObject MemoryState.allocate at wide
    dsimp only at wide
    rw [align8_align8, aligned, ite_eq_right (by unfold boxScalarAllocationBytes at lack; omega),
      ite_eq_left (by unfold boxScalarAllocationBytes at lack; omega)] at wide
    unfold liftMemory ConcreteError.ofMemory at wide
    cases wide

/-- Literals and boxes. -/
theorem payload_step (rel : StoreRel tables h store m) {p : Payload} (direct : Direct p) {v : Spec.Value .bits32}
    (source : p.source h = .ok (h', v)) :
    Grown tables h h' store m v (allocStep (p.run ·) store) ∨ Full store p.bytes (allocStep (p.run ·) store) := by
  have fails {e} (error : p.run store.host.runtime.heap = .error e)
      (ran : allocStep (p.run ·) store = trap store (.runtime e.toTrap)) :
      Full store p.bytes (allocStep (p.run ·) store) := by
    have lack : wordModulus - store.host.runtime.heap.heapCursor < p.bytes := by
      apply Nat.lt_of_not_ge
      intro room
      obtain ⟨t, a, ok⟩ := p.enough rel.heap room
      cases ok.symm.trans error
    cases error.symm.trans (Payload.no_room direct rel.heap lack)
    exact ⟨lack, _, ran⟩
  have fresh {o : Spec.HeapObject .bits32} (fine : Primitives.answerable (.leaf o) = true)
      (run : ∀ s, p.run s = Primitives.allocateLeaf s o) (made : p.source h = .ok (Spec.alloc h o)) :
      Grown tables h h' store m v (allocStep (p.run ·) store) ∨ Full store p.bytes (allocStep (p.run ·) store) := by
    have same : (p.run ·) = (Primitives.allocateLeaf · o) := funext run
    cases Except.ok.inj (source.symm.trans made)
    rcases leaf_step rel fine with ok | ⟨e, error, ran⟩
    · exact .inl (same ▸ grown_of_alloc ok)
    · exact .inr (fails (e := e) (run _ ▸ error) (same ▸ ran))
  cases p with
  | heapInteger => exact direct.elim
  | string str => exact fresh (o := .string str) rfl (fun _ => rfl) rfl
  | natural n =>
    by_cases small : n ≤ WordSize.bits32.maxTaggedPayload
    · have eq : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt small (by decide))
      have fits : (UInt64.ofNat n).toNat ≤ maxImmediatePayload := by rw [eq]; exact small
      have made : Spec.literal h (.nat n) = .ok (h, .object (.tagged n small)) := by
        simp only [Spec.literal, Spec.tag, small, ↓reduceIte, ↓reduceDIte]; rfl
      cases Except.ok.inj (source.symm.trans made)
      refine .inl (grown_same rel (a := Word32.encodeImmediate _ fits) (fun s => ?_) ?_)
      · change allocateNatural s n = _
        rw [allocateNatural, ite_eq_left (show n ≤ Impure.maxTaggedPayload from small), encodeTagged_immediate _ _ fits]
      · simpa only [eq] using SpecValueRel.tagged (addrMap := m) n small
    · refine fresh (o := .natural n) (decide_eq_true (Nat.lt_of_not_ge small)) (fun _ => rfl) ?_
      change Spec.literal h (.nat n) = _
      simp only [Spec.literal, small, ↓reduceIte]; rfl
  | box x =>
    by_cases tag : x.type.boxIsTagged .bits32
    · have small := tagged_bits tag
      have fits : (boxInput x).payload.toNat ≤ Impure.maxTaggedPayload := by rw [boxInput_bits]; exact small
      have made : (Payload.box x).source h = .ok (h, .object (.tagged x.bits small)) := by
        simp only [Payload.source, tag, Spec.tag, small, ↓reduceIte, ↓reduceDIte]; rfl
      cases Except.ok.inj (source.symm.trans made)
      refine .inl (grown_same rel (a := Word32.encodeImmediate _ fits) (fun s => ?_) ?_)
      · change boxScalar s (boxInput x) = _
        rw [boxScalar_of_tagged _ _ ((boxInput_tagged x).trans tag) fits, encodeTagged_immediate _ _ fits]
      · simpa only [boxInput_bits] using SpecValueRel.tagged (addrMap := m) x.bits small
    · refine fresh (o := .boxed x) (by simp [Primitives.answerable, tag]) (fun _ => rfl) ?_
      simp only [Payload.source, tag]; rfl

/-! ## The three host functions -/

theorem literal_host {lit : LCNF.LitValue} {p : Payload} (kind : AbiKind) (runtime : RuntimeLiteral lit p)
    (rel : StoreRel tables h store m) :
    Direct p ∧ ∃ f, hostFnIn? (.lists guard) (.literal lit kind) = some f ∧ f.invoke store [] = allocStep (p.run ·) store := by
  have mem : Fir.Compiler.Primitives.MemRel (Hosting.lists guard) tables h store.host.runtime.heap m := ⟨rel.heap, rel.free⟩
  cases runtime with
  | nat n => exact ⟨trivial, _, rfl, (Hosting.wrap_quiet mem rfl).trans (allocStep_clear _)⟩
  | str s => exact ⟨trivial, _, rfl, (Hosting.wrap_quiet mem rfl).trans (allocStep_clear _)⟩

theorem box_host {x : Spec.ScalarValue .bits32} (result : AbiKind) {c : ConcreteValue}
    (scalar : SpecValueRel m c (.scalar x))
    (decoded : decodeBoxedScalar (boxKind x) (physicalOfLane c.toLaneValue) = .ok (boxInput x)) (rel : StoreRel tables h store m) :
    ∃ f, hostFnIn? (.lists guard) (.box (boxKind x).abiKind result) = some f ∧
      f.invoke store [physicalOfLane c.toLaneValue] = allocStep ((Payload.box x).run ·) store := by
  have key : boxedScalarKind? (boxKind x).abiKind = some (boxKind x) := by cases boxKind x <;> rfl
  refine ⟨guard.wrap (.box (boxKind x).abiKind result) { boxFn (boxKind x) result with invoke := boxReuse (boxKind x) }, ?_, ?_⟩
  · simp only [hostFnIn?, reusingFn?, hostFn?, reuseStep?, key, Option.map_some]
  · refine (Hosting.wrap_box (hosting := .lists guard) (tables := tables) (h := h) (am := m) ⟨rel.heap, rel.free⟩ scalar).trans ?_
    simp only [boxReuse, decoded]
    exact allocStep_clear _

theorem ctor_host {info : LCNF.CtorInfo} {kinds : Array AbiKind} (result : AbiKind) {fields : List Word32}
    (count : fields.length = kinds.size) (rel : StoreRel tables h store m) :
    ∃ f, hostFnIn? (.lists guard) (.allocCtor info kinds result) = some f ∧
      f.invoke store (fieldValues fields) = allocStep (allocateConstructor · info fields.toArray) store := by
  refine ⟨_, rfl, ?_⟩
  refine (Hosting.wrap_quiet (hosting := .lists guard) (tables := tables) (h := h) (am := m) ⟨rel.heap, rel.free⟩ rfl).trans ?_
  have size : (fieldValues fields).length = kinds.size := by simp [fieldValues, count]
  change allocCtorReuse info kinds store (fieldValues fields) = _
  simp only [allocCtorReuse, size, ↓reduceIte, decode_fieldValues]
  exact allocStep_clear _

/-- Constructors with fields. -/
theorem ctor_grown (rel : StoreRel tables h store m) {info : LCNF.CtorInfo} {fields : Array Word32}
    {xs : Array (Spec.Value .bits32)} (fits : Spec.layoutFits .bits32 .leanC info = true) (ref : info.isRef = true)
    (arity : fields.size = info.size) (count : xs.size = info.size)
    (words : ∀ (i : Nat) (x : Spec.Value .bits32), xs[i]? = some x → ∃ w, fields[i]? = some w ∧ SpecObjectRel m w x) :
    let new := Spec.alloc h (.ctor (newCtor info xs))
    Grown tables h new.1 store m new.2 (allocStep (allocateConstructor · info fields) store) ∨
      Full store (ConstructorLayout.ofInfo info).allocationBytes (allocStep (allocateConstructor · info fields) store) := by
  rcases ctor_step rel fits ref arity count words with ok | ⟨e, error, ran⟩
  · exact .inl (grown_of_alloc ok)
  have lack : wordModulus - store.host.runtime.heap.heapCursor < (ConstructorLayout.ofInfo info).allocationBytes := by
    apply Nat.lt_of_not_ge
    intro room
    have pos : 0 < (ConstructorLayout.ofInfo info).allocationBytes := by
      simp [ConstructorLayout.ofInfo, align8, headerBytes]; omega
    obtain ⟨t, a, ok⟩ := spec_allocCtor_eq_ok_of_capacity rel.heap.constructors info fields fits ref arity (by omega)
    cases ok.symm.trans error
  cases error.symm.trans (spec_allocCtor_eq_exhausted_of_no_capacity rel.heap.constructors info fields fits ref arity (by omega))
  exact .inr ⟨lack, _, ran⟩

/-! ## The end of a run at a full address space -/

/-- A call that fails for lack of room ends the run with that report. -/
theorem full_call {source : Fir.Wasm.Module} {target : AdaptedModule} {spell : Name → String} {reuse : FirTalos.Concrete.Hosting}
    {hosts : FirTalos.Concrete.ResolvedHosts} {op : RuntimeOp} {f : Wasm.HostFn Host} {call bytes time : Nat}
    {args : List Wasm.Value} {ls : Wasm.Locals} {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome} {initial : StructuredWasmState Host}
    (adapted : adapt source spell = .ok target) (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (called : callIndex? source (.runtime op) = some call) (selected : FirTalos.Concrete.hostFnIn? reuse op = some f)
    (params : op.signature.params.size = args.length) (full : Full store bytes (f.invoke store args))
    (targetAt : atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time =
      .inr ⟨store, .running { ls with values := args.reverse ++ ls.values } (.call call :: rest), frames⟩) :
    ∃ (witness : ExhaustionWitness)
        (cut : ValidCut (classifyHeapTrap (viewEvents id) fallback) target.wasmModule hosts.env initial time),
      witness.stepIndex = time ∧
      classifyHeapTrap (viewEvents id) fallback time cut.trapStore =
        .exhausted store.host.runtime.trace store.host.runtime.world witness ∧
      (∃ s, atTime (returnMachine cache fallback target.wasmModule hosts.env) initial time = .inr s) ∧
      atTime (returnMachine cache fallback target.wasmModule hosts.env) initial (time + 1) =
        .inl (.exhausted store.host.runtime.trace store.host.runtime.world witness) := by
  obtain ⟨lack, message, ran⟩ := full
  obtain ⟨row, found, _⟩ := runtimeImport_at_of_callIndex called
  obtain ⟨exec, step⟩ := trap_step (args := args) hostedAtomic (fun s => s.host.runtime.trace) (readReturn cache)
    (classifyHeapTrap (viewEvents id) fallback) adapted resolved called selected params ran ls ls.values rest frames
  have class_ := classified (observe := viewEvents id) (fallback := fallback) (initial := store) (n := time) lack
  refine ⟨⟨.heapMemory, "allocateObject", time, bytes, wordModulus - store.host.runtime.heap.heapCursor, lack⟩,
    { state := _, path := finitePath_of_atTime_returnMachine targetAt, locals := _, id := call, rest := rest, control := rfl,
      imp := importDecl row, imported := adaptedImport_at adapted found, trapStore := failedStore store bytes,
      message := message, failed := exec }, rfl, class_, ⟨_, targetAt⟩, ?_⟩
  rw [atTime_succ, targetAt]
  exact (step time).trans (congrArg Sum.inl class_)

end FirTalos.HostedReuse
