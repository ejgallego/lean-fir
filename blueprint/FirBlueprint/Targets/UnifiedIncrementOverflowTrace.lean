import FirBlueprint.Targets.UnifiedIncrementFirstOverflow
import Fir.Wasm.Concrete.ReferenceCountCorrectness

/-! Generic first-overflow trace for the concrete increment import. The source
sequence is unbounded; a safe prefix updates the checked header, and the next
actual Wasm import call traps with its attempted value while retaining the
last representable header. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.IncrementSequence
open FirBlueprint.Targets.UnifiedFragment.Increment
open FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace

def total : List Nat → Nat
  | [] => 0
  | amount :: rest => amount + total rest

/-- The W6 state after a statically specified prefix of ordinary increments. -/
def applyPrefix (object : Word32) (heap : MemoryState) : List Nat →
    Except ConcreteError MemoryState
  | [] => .ok heap
  | amount :: rest => do
      let next ← incrementReference heap object amount true
      applyPrefix object next rest

/-- Every increment in a fitting prefix updates the checked reference count
while preserving the concrete box's dynamic UInt64 payload. -/
theorem applyPrefix_boxed (object : Word32) (heap : MemoryState)
    (payload : UInt64) (header : Header) (count : Nat) (amounts : List Nat)
    (related : BoxedObjectRel heap object .uint64 (.uint64 payload) header)
    (frontier : heap.FrontierInvariant)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (bound : count + total amounts < UInt32.size) :
    ∃ finalHeap,
      applyPrefix object heap amounts = .ok finalHeap ∧
      finalHeap.FrontierInvariant ∧
      ∃ finalHeader,
        BoxedObjectRel finalHeap object .uint64 (.uint64 payload) finalHeader ∧
        finalHeader.persistent = false ∧
        finalHeader.refCount.toNat = count + total amounts := by
  induction amounts generalizing heap header count with
  | nil =>
      refine ⟨heap, rfl, frontier, header, related, nonpersistent, ?_⟩
      simpa [total] using headerCount
  | cons amount rest ih =>
      have bound' : count + amount + total rest < UInt32.size := by
        simpa [total, Nat.add_assoc] using bound
      have stepBound : count + amount < UInt32.size := by omega
      obtain ⟨middle, middleHeader, operation, headerEq, middleFrontier,
          middleRelated⟩ :=
        related.incrementReference frontier count amount headerCount
          nonpersistent stepBound true
      have middleCount : middleHeader.refCount.toNat = count + amount := by
        rw [headerEq]
        simp [stepBound]
      have middlePersistent : middleHeader.persistent = false := by
        rw [headerEq]
        exact nonpersistent
      obtain ⟨finalHeap, restOperation, finalFrontier,
          finalHeader, finalRelated, finalPersistent, finalCount⟩ :=
        ih (heap := middle) (header := middleHeader) (count := count + amount)
          middleRelated middleFrontier middlePersistent middleCount
          (by simpa [total, Nat.add_assoc] using bound')
      refine ⟨finalHeap, ?_, finalFrontier, finalHeader, finalRelated,
        finalPersistent, ?_⟩
      · simp [applyPrefix, operation, restOperation, Bind.bind, Except.bind]
      · simpa [total, Nat.add_assoc] using finalCount

def overflowError (value : Nat) : MemoryError :=
  .headerValueOverflow "reference count" value

def overflowTrap (value : Nat) : HostFailure :=
  .runtime (.target (.memory (overflowError value)))

theorem incrementReference_overflow (heap : MemoryState) (object : Word32)
    (header : Header) (count amount : Nat)
    (heapAddress : object.classify = .heap)
    (read : heap.readLiveHeader object = .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    incrementReference heap object amount true =
      .error (.target (overflowError (count + amount))) := by
  unfold incrementReference
  rw [heapAddress]
  simp only
  rw [read]
  simp only [Bind.bind, Except.bind, liftMemory]
  rw [ite_eq_right (by simp [ordinary])]
  rw [ite_eq_right (by simp [nonpersistent])]
  rw [headerCount]
  simp [uint32Field, overflowError, overflow]

theorem incrementStep_overflow (store : Wasm.Store Host) (bits : UInt32)
    (header : Header) (count amount : Nat)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    incrementStep amount true store [.i32 bits] =
      trap (clearFailure store)
        (.runtime (.target (.memory (overflowError (count + amount))))) := by
  have failure := incrementReference_overflow store.host.runtime.heap
    (Word32.ofUInt32 bits) header count amount heapAddress read ordinary
    nonpersistent headerCount overflow
  change (match incrementReference (clearFailure store).host.runtime.heap
      (Word32.ofUInt32 bits) amount true with
    | .ok heap => (Wasm.HostResult.Return []
        (replaceHeap (clearFailure store) heap) : Wasm.HostResult Host)
    | .error failure => (trap (clearFailure store)
        (.runtime failure.toTrap) : Wasm.HostResult Host)) = _
  rw [show (clearFailure store).host.runtime.heap = store.host.runtime.heap by rfl,
    failure]
  rfl

def incrementImport : Wasm.ImportDecl :=
  { «module» := "fir", name := "incrementReference", params := [.i32], results := [] }

def incrementFunction : Wasm.Function :=
  { params := [.i32], results := [], body := [.localGet 0, .call 0] }

def incrementExportModule : Wasm.Module :=
  { funcs := [incrementFunction]
    exports := [{ name := "increment", funcIdx := 1 }]
    imports := [incrementImport] }

def oneIncrementEnv (amount : Nat) : Wasm.HostEnv Host :=
  { funcs := [incrementFn amount true] }

def failureStore (store : Wasm.Store Host) (value : Nat) : Wasm.Store Host :=
  { store with host := { store.host with failure? := some (overflowTrap value) } }

def failureMessage (value : Nat) : String :=
  s!"FIR concrete host failure: {repr (overflowTrap value)}"

/-- The overflow is observable through a minimal exported Wasm function with
the `localGet; call` shape emitted for LCNF `.inc`, wired to the installed
concrete W6 increment function. The full compiler-to-module import resolution
is not composed in this target. -/
theorem wasmImportedIncrement_overflow (store : Wasm.Store Host)
    (bits : UInt32) (header : Header) (count amount : Nat)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    Wasm.run 1 incrementExportModule 1 store [.i32 bits] (oneIncrementEnv amount) =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
  have absent : incrementExportModule.imports[1]? = none := by rfl
  have found : incrementExportModule.funcs[1 - incrementExportModule.imports.length]? =
      some incrementFunction := by rfl
  have imported : incrementExportModule.imports[0]? = some incrementImport := by rfl
  have installed : (oneIncrementEnv amount).funcs[0]? =
      some (incrementFn amount true) := by rfl
  have operation := incrementStep_overflow store bits header count amount
    heapAddress read ordinary nonpersistent headerCount overflow
  rw [Wasm.run_eq absent]
  simp only [found]
  have importedCall : Wasm.exec 1 incrementExportModule store
      { params := [.i32 bits], locals := [], values := [.i32 bits] }
      [.call 0] (oneIncrementEnv amount) =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
    rw [Wasm.exec_call_host_cons imported installed]
    simp only [incrementImport]
    have argsEq : (([Wasm.Value.i32 bits] : List Wasm.Value).take
        [Wasm.ValueType.i32].length).reverse =
        [Wasm.Value.i32 bits] := by simp
    have fault : (incrementFn amount true).invoke store [.i32 bits] =
        trap (clearFailure store)
          (.runtime (.target (.memory (overflowError (count + amount))))) := by
      change incrementStep amount true store [.i32 bits] = _
      exact operation
    rw [argsEq, fault]
    simp [failureStore, failureMessage, overflowTrap, overflowError,
      clearFailure, trap]
  have bodyRun : Wasm.exec 1 incrementExportModule store
      { params := [.i32 bits], locals := [], values := [] }
      incrementFunction.body (oneIncrementEnv amount) =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
    change Wasm.exec 1 incrementExportModule store
      { params := [.i32 bits], locals := [], values := [] }
      [.localGet 0, .call 0] (oneIncrementEnv amount) = _
    have localStep : Wasm.exec 1 incrementExportModule store
        { params := [.i32 bits], locals := [], values := [] }
        [.localGet 0, .call 0] (oneIncrementEnv amount) =
        Wasm.exec 1 incrementExportModule store
          { params := [.i32 bits], locals := [], values := [.i32 bits] }
          [.call 0] (oneIncrementEnv amount) := by
      simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
    rw [localStep]
    exact importedCall
  have localsEq : incrementFunction.toLocals
      (List.take incrementFunction.numParams [.i32 bits]).reverse =
        { params := [.i32 bits], locals := [], values := [] } := by
    simp [incrementFunction, Wasm.Function.numParams, Wasm.Function.toLocals]
  rw [localsEq]
  rw [bodyRun]

/-- Apply any bounded prefix through the checked W6 memory operation, then run
the actual Wasm host import call for the first overflowing increment. The final
trap retains the header count reached by the safe prefix. This theorem is
independent of the boxed payload; the source return theorem below is for the
whole arbitrary increment list. -/
theorem firstOverflowCall (store : Wasm.Store Host) (heap : MemoryState)
    (bits : UInt32) (payload : UInt64) (header : Header) (count : Nat)
    (prefixAmounts : List Nat) (amount : Nat)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (boxed : BoxedObjectRel heap (Word32.ofUInt32 bits)
      .uint64 (.uint64 payload) header)
    (frontier : heap.FrontierInvariant)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (safePrefix : count + total prefixAmounts < UInt32.size)
    (firstOverflow : ¬ count + total prefixAmounts + amount < UInt32.size) :
    ∃ priorHeap priorHeader,
      applyPrefix (Word32.ofUInt32 bits) heap prefixAmounts = .ok priorHeap ∧
      BoxedObjectRel priorHeap (Word32.ofUInt32 bits)
        .uint64 (.uint64 payload) priorHeader ∧
      priorHeap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader ∧
      priorHeader.refCount.toNat = count + total prefixAmounts ∧
      priorHeader.isPromotedTag = false ∧ priorHeader.persistent = false ∧
      Wasm.run 1 incrementExportModule 1 (replaceHeap store priorHeap)
        [.i32 bits] (oneIncrementEnv amount) =
        .Trap (failureStore (replaceHeap store priorHeap)
          (count + total prefixAmounts + amount))
          (failureMessage (count + total prefixAmounts + amount)) ∧
      (failureStore (replaceHeap store priorHeap)
          (count + total prefixAmounts + amount)).host.runtime.heap.readLiveHeader
            (Word32.ofUInt32 bits) = .ok priorHeader := by
  obtain ⟨priorHeap, prefixRun, priorFrontier, priorHeader,
      priorBoxed, priorPersistent, priorCount⟩ :=
    applyPrefix_boxed (Word32.ofUInt32 bits) heap payload header count
      prefixAmounts boxed frontier nonpersistent headerCount safePrefix
  have priorRead : priorHeap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader :=
    priorBoxed.headerRead
  have priorOrdinary : priorHeader.isPromotedTag = false := by
    have kindNe : (ObjectKind.boxed == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, priorBoxed.headerKind, kindNe]
  have priorStoreRead :
      (replaceHeap store priorHeap).host.runtime.heap.readLiveHeader
        (Word32.ofUInt32 bits) = .ok priorHeader := by
    simpa [replaceHeap] using priorRead
  have run := wasmImportedIncrement_overflow (replaceHeap store priorHeap)
    bits priorHeader (count + total prefixAmounts) amount heapAddress priorStoreRead
    priorOrdinary priorPersistent priorCount firstOverflow
  refine ⟨priorHeap, priorHeader, prefixRun, priorBoxed, priorRead,
    priorCount, priorOrdinary, priorPersistent, run, ?_⟩
  simp [failureStore, replaceHeap, priorRead]

/-- Raw FIR still completes the whole list for every payload, including when
the compiled concrete host first overflows partway through it. -/
theorem sourceReturns (amounts : List Nat) (payload : UInt64) :
    ∃ fuel, ∀ n ≥ fuel,
      runProgram n validationExternals (IncrementSequence.program amounts)
        IncrementSequence.entry (IncrementSequence.initialArgs payload) {} =
      .done (ReturnedObservation
        (Increment.finalRuntime payload (IncrementSequence.total amounts))
        Increment.pointer) :=
  IncrementSequence.sourceRawReturns amounts payload

end FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace
