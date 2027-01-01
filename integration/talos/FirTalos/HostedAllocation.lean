module

public import FirTalos.HostedSteps

/-!
# Constructor exhaustion at an actual hosted call

The import at the current instruction selects the constructor layout.
The concrete resolver decodes the operand stack, and the allocator itself
generates a trap with the requested end address. The classifier reads that
trap and the unchanged cursor to reconstruct a strict byte shortage.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

variable {E R : Type}

/-- Recognize a checked linear-memory shortage or an explicit external
limit. The interpreter supplies the step index in both cases. The host
supplies the resource, operation and quantities for the latter. -/
def classifyHeapTrap (observe : ConcreteRuntimeState → Array E)
    (fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (n : Nat) (store : Wasm.Store Host) : Behavior E R ExhaustionWitness :=
  match store.host.failure? with
  | some (.runtime (.target (.memory (.addressSpaceExhausted requestedEnd)))) =>
    let state := store.host.runtime
    let cursor := state.heap.heapCursor
    let bytes := requestedEnd - cursor
    let room := wordModulus - cursor
    if shortage : room < bytes then
      .exhausted (observe state) state.world ⟨.heapMemory, "allocateObject", n, bytes, room, shortage⟩
    else fallback n store
  | some (.runtime (.target (.hostExhausted witness))) =>
    .exhausted (observe store.host.runtime) store.host.runtime.world
      { witness with stepIndex := n }
  | _ => fallback n store

/-- A host limit preserves its evidence and all observations up to the
call, including when it is reached at a different interpreter step. -/
theorem classify_host_exhaustion (observe : ConcreteRuntimeState → Array E)
    (fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (n : Nat) (store : Wasm.Store Host) (witness : ExhaustionWitness)
    (reported : store.host.failure? = some (.runtime (.target (.hostExhausted witness)))) :
    classifyHeapTrap observe fallback n store =
      .exhausted (observe store.host.runtime) store.host.runtime.world
        { witness with stepIndex := n } := by
  simp [classifyHeapTrap, reported]

/-- Changing the interpreter's clock either runs the ordinary trap policy
or updates just the step index of a fixed resource witness. -/
theorem classifyHeapTrap_cases (observe : ConcreteRuntimeState → Array E)
    (fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (store : Wasm.Store Host) :
    (∀ n, classifyHeapTrap observe fallback n store = fallback n store) ∨
    ∃ witness : ExhaustionWitness, ∀ n, classifyHeapTrap observe fallback n store =
      .exhausted (observe store.host.runtime) store.host.runtime.world
        { witness with stepIndex := n } := by
  unfold classifyHeapTrap
  cases store.host.failure? with
  | none => exact .inl fun _ => rfl
  | some fail =>
    cases fail with
    | runtime tr =>
      cases tr with
      | target tf =>
        cases tf with
        | hostExhausted w => exact .inr ⟨w, fun _ => rfl⟩
        | memory mem =>
          cases mem with
          | addressSpaceExhausted limit =>
            let cursor := store.host.runtime.heap.heapCursor
            by_cases short : wordModulus - cursor < limit - cursor
            · exact .inr ⟨⟨.heapMemory, "allocateObject", 0, limit - cursor, wordModulus - cursor,
                short⟩, fun _ => by dsimp [cursor] at short; simp [short, cursor]⟩
            · exact .inl fun _ => by dsimp [cursor] at short; simp [short]
          | _ => exact .inl fun _ => rfl
        | _ => exact .inl fun _ => rfl
      | _ => exact .inl fun _ => rfl
    | _ => exact .inl fun _ => rfl

/-- All concrete errors which can introduce a resource cut. -/
inductive CapacityFault where
  | allocation (requestedEnd : Nat)
  | external (witness : ExhaustionWitness)

def CapacityFault.error : CapacityFault → ConcreteError
  | .allocation n => .target (.addressSpaceExhausted n)
  | .external w => .hostExhausted w

def failedStore (initial : Wasm.Store Host) (bytes : Nat) : Wasm.Store Host :=
  let requestedEnd := initial.host.runtime.heap.heapCursor + bytes
  { initial with host := { initial.host with
      failure? := some (.runtime (.target (.memory (.addressSpaceExhausted requestedEnd)))) } }

variable (observe : ConcreteRuntimeState → Array E)
  (fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
  {initial : Wasm.Store Host} {bytes : Nat}

private theorem classified {n : Nat}
    (lack : wordModulus - initial.host.runtime.heap.heapCursor < bytes) :
    classifyHeapTrap observe fallback n (failedStore initial bytes) =
      .exhausted (observe initial.host.runtime) initial.host.runtime.world
        ⟨.heapMemory, "allocateObject", n, bytes,
          wordModulus - initial.host.runtime.heap.heapCursor, lack⟩ := by
  simp [classifyHeapTrap, failedStore, lack]

def fieldValues (fields : List Word32) : List Wasm.Value :=
  fields.map fun w => .i32 (UInt32.ofNat w.value)

theorem decode_fieldValues (fields : List Word32) (index : Nat) :
    decodeConstructorWords index (fieldValues fields) = .ok fields := by
  induction fields generalizing index with
  | nil => rfl
  | cons w ws ih =>
    change decodeConstructorWords index
      (.i32 (UInt32.ofNat w.value) :: fieldValues ws) = _
    simp only [decodeConstructorWords, ih, bind, Except.bind, Word32.ofUInt32_ofNat_value]
    rfl

variable {info : LCNF.CtorInfo} {kinds : Array AbiKind} {result : AbiKind}
  {fields : List Word32}

private theorem alloc_trap (count : fields.length = kinds.size)
    (failed : allocateConstructor initial.host.runtime.heap info fields.toArray =
      .error (.target (.addressSpaceExhausted (initial.host.runtime.heap.heapCursor + bytes))))
    (kind : AbiKind) :
    ∃ message, (allocCtorFn info kinds kind).invoke initial (fieldValues fields) =
      .Trap (failedStore initial bytes) message := by
  have size : (fieldValues fields).length = kinds.size := by simp [fieldValues, count]
  simp only [allocCtorFn, allocCtorStep, size, ↓reduceIte, decode_fieldValues, clearFailure,
    failed, trap, ConcreteError.toTrap, failedStore]
  exact ⟨_, rfl⟩

variable {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts} {id n : Nat}
  {tables : ClosureTables} {h : Spec.Heap .bits32} {m : AddrMap}
  {start : StructuredWasmState Host} {ls : Wasm.Locals}
  {rest : Wasm.Program} {frames : List StructuredWasmFrame}

/-- The exact stack shape before calling an allocation import. -/
def allocSite (initial : Wasm.Store Host) (ls : Wasm.Locals) (fields : List Word32)
    (id : Nat) (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    StructuredWasmState Host :=
  ⟨initial, .running {ls with values := (fieldValues fields).reverse ++ ls.values}
    (.call id :: rest), frames⟩

def allocWitness (initial : Wasm.Store Host) (n : Nat) (info : LCNF.CtorInfo)
    (lack : wordModulus - initial.host.runtime.heap.heapCursor <
      (ConstructorLayout.ofInfo info).allocationBytes) : ExhaustionWitness :=
  ⟨.heapMemory, "allocateObject", n, (ConstructorLayout.ofInfo info).allocationBytes,
    wordModulus - initial.host.runtime.heap.heapCursor, lack⟩

variable (isAtomic : Wasm.Instruction → Bool)
  (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)

/-- The witness at a reached constructor call follows from the real
import, well-formed layout, operand count and capacity inequality. There
is no trap, cut, classifier equation or target run among the premises. -/
theorem constructor_cut
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.allocCtor info kinds result)) = some id)
    (rel : HeapRel tables h initial.host.runtime.heap m)
    (fits : Spec.layoutFits .bits32 .leanC info = true)
    (ref : info.isRef = true) (arity : fields.length = info.size)
    (count : fields.length = kinds.size)
    (lack : wordModulus - initial.host.runtime.heap.heapCursor <
      (ConstructorLayout.ofInfo info).allocationBytes)
    (path : FinitePath (StructuredWasmStep target.wasmModule hosts.env) n start
      (allocSite initial ls fields id rest frames)) :
    ∃ (cut : ValidCut (classifyHeapTrap observe fallback) target.wasmModule hosts.env start n),
      cut.state = allocSite initial ls fields id rest frames ∧ cut.id = id ∧
      (∃ row, source.imports[cut.id]? = some row ∧
        row.key = .runtime (.allocCtor info kinds result)) ∧
      (∀ time, targetStepWithTerminal isAtomic (fun s => observe s.host.runtime) terminal
        (classifyHeapTrap observe fallback) target.wasmModule hosts.env time cut.state =
          .inl (classifyHeapTrap observe fallback time cut.trapStore)) ∧
      classifyHeapTrap observe fallback n cut.trapStore =
        .exhausted (observe initial.host.runtime) initial.host.runtime.world
          (allocWitness initial n info lack) := by
  obtain ⟨row, found, key⟩ := runtimeImport_at_of_callIndex called
  have failed := spec_allocCtor_eq_exhausted_of_no_capacity rel.constructors info
    fields.toArray fits ref (by simpa using arity) (by omega)
  obtain ⟨message, invoked⟩ := alloc_trap count failed result
  have chosen : FirTalos.Concrete.hostFn? (.allocCtor info kinds result) =
      some (allocCtorFn info kinds result) := rfl
  obtain ⟨exec, step⟩ := trap_step (args := fieldValues fields) isAtomic
    (fun s => observe s.host.runtime) terminal
    (classifyHeapTrap observe fallback) adapted resolved called chosen
    (by simp [RuntimeOp.signature, fieldValues, count]) invoked ls ls.values rest frames
  let cut : ValidCut (classifyHeapTrap observe fallback) target.wasmModule hosts.env start n := {
    state := allocSite initial ls fields id rest frames
    locals := {ls with values := (fieldValues fields).reverse ++ ls.values}
    rest, id, imp := importDecl row
    trapStore := failedStore initial (ConstructorLayout.ofInfo info).allocationBytes
    message, path, control := rfl, imported := adaptedImport_at adapted found
    failed := exec }
  exact ⟨cut, rfl, rfl, ⟨row, found, key⟩, step, classified observe fallback lack⟩

open Fir.Compiler.Contract

variable {fn : Fir.Wasm.Function} {labels : LabelContext}
  {x : FVarId} {program : Wasm.Program} {xs : Array (Spec.Value .bits32)}

private theorem alloc_return (count : fields.length = kinds.size)
    {mem : MemoryState} {a : Word32}
    (ok : allocateConstructor initial.host.runtime.heap info fields.toArray = .ok (mem, a))
    (kind : AbiKind) :
    (allocCtorFn info kinds kind).invoke initial (fieldValues fields) =
      .Return [.i32 (UInt32.ofNat a.value)] (replaceHeap initial mem) := by
  have size : (fieldValues fields).length = kinds.size := by simp [fieldValues, count]
  simp only [allocCtorFn, allocCtorStep, size, ↓reduceIte, decode_fieldValues,
    clearFailure, ok, replaceHeap]

/-- A heap constructor within the charged capacity returns the address
of a new related cell and writes it to the actual destination. The caller
provides the field lanes in declaration order on top of the operand stack. -/
theorem constructor_set
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (emitted : instructions source fn labels
      [.call (.runtime (.allocCtor info kinds result)), .localSet x] = .ok program)
    (rel : HeapRel tables h initial.host.runtime.heap m)
    (budget : WithinCharge initial.host.runtime.heap h)
    (fits : Spec.layoutFits .bits32 .leanC info = true)
    (ref : info.isRef = true) (arity : fields.length = info.size)
    (count : fields.length = kinds.size) (size : xs.size = info.size)
    (words : ∀ (i : Nat) v, xs[i]? = some v → ∃ w, fields.toArray[i]? = some w ∧ SpecObjectRel m w v)
    (room : heapBase + heapBytes (Spec.alloc h (.ctor (newCtor info xs))).1 ≤ wordModulus)
    (shape : fn.params.size + fn.locals.size = ls.params.length + ls.locals.length)
    (atomic : ∀ i, isAtomic (.localSet i) = true)
    (rest : Wasm.Program) (frames : List StructuredWasmFrame) :
    let allocated := Spec.alloc h (.ctor (newCtor info xs))
    ∃ index out mem a m',
      findFVar? (fn.params.toList ++ fn.locals.toList) x = some index ∧
      m.Extends m' ∧ HeapRel tables allocated.1 mem m' ∧ WithinCharge mem allocated.1 ∧
      SpecValueRel m' (.word32 a) allocated.2 ∧
      LocalUpdate ls out index (.i32 (UInt32.ofNat a.value)) ∧
      out.params.length = ls.params.length ∧ out.locals.length = ls.locals.length ∧
      out.values = ls.values ∧
      let before : StructuredWasmState Host :=
        ⟨initial, .running {ls with values := (fieldValues fields).reverse ++ ls.values}
          (program ++ rest), frames⟩
      let after : StructuredWasmState Host := ⟨replaceHeap initial mem, .running out rest, frames⟩
      let machine := targetStepWithTerminal isAtomic (fun s => observe s.host.runtime)
        terminal (classifyHeapTrap observe fallback) target.wasmModule hosts.env
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 before after ∧
        ∀ start time, atTime machine start time = .inr before →
          atTime machine start (time + 2) = .inr after := by
  obtain ⟨mem, a, next, ok, ext, image, related, within⟩ :=
    rel.ctor_of_charge (fields := fields.toArray) budget fits ref (by simpa using arity) size words room
  have chosen : FirTalos.Concrete.hostFn? (.allocCtor info kinds result) =
      some (allocCtorFn info kinds result) := rfl
  have invoke := alloc_return count ok result
  obtain ⟨index, out, found, update, pars, locals, values, path, times⟩ :=
    call_set isAtomic (fun s => observe s.host.runtime) terminal (classifyHeapTrap observe fallback)
      adapted resolved emitted chosen (by simp [RuntimeOp.signature, fieldValues, count])
      rfl invoke ls shape atomic rest frames
  exact ⟨index, out, mem, a, next, found, ext, image, within, related, update, pars,
    locals, values, path, times⟩

/-- The failed constructor import determines the exact maximal run, at
time `n+1`. A different instruction that the target excludes could already
have gone wrong earlier. Only that possibility is excluded here. -/
theorem constructor_run
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.allocCtor info kinds result)) = some id)
    (rel : HeapRel tables h initial.host.runtime.heap m)
    (fits : Spec.layoutFits .bits32 .leanC info = true)
    (ref : info.isRef = true) (arity : fields.length = info.size)
    (count : fields.length = kinds.size)
    (lack : wordModulus - initial.host.runtime.heap.heapCursor <
      (ConstructorLayout.ofInfo info).allocationBytes)
    (path : FinitePath (StructuredWasmStep target.wasmModule hosts.env) n start
      (allocSite initial ls fields id rest frames)) :
    let machine := targetStepWithTerminal isAtomic (fun s => observe s.host.runtime) terminal
      (classifyHeapTrap observe fallback) target.wasmModule hosts.env
    let behavior : Behavior E R ExhaustionWitness :=
      .exhausted (observe initial.host.runtime) initial.host.runtime.world
        (allocWitness initial n info lack)
    (∀ tr, atTime machine start n ≠ .inl (.goesWrong tr)) →
      atTime machine start (n + 1) = .inl behavior ∧
      TraceRuns machine (fun s => observe s.store.host.runtime)
        (fun s => s.store.host.runtime.world) start behavior := by
  obtain ⟨cut, _, _, _, step, classified⟩ :=
    constructor_cut observe fallback isAtomic terminal adapted resolved called rel fits
      ref arity count lack path
  intro machine behavior safe
  have reach : atTime machine start n = .inr cut.state := by
    rcases followWithTerminal isAtomic (fun s => observe s.host.runtime) terminal
        (classifyHeapTrap observe fallback) (completeWithTerminal _ _ _ _) cut.path with
        reached | ⟨tr, wrong⟩
    · exact reached
    · exact False.elim (safe tr wrong)
  have stopped : atTime machine start (n + 1) = .inl behavior := by
    rw [atTime_succ, reach]
    exact (step n).trans (congrArg Sum.inl classified)
  exact ⟨stopped, TraceRuns.finite stopped⟩

end FirTalos.HostedSteps
