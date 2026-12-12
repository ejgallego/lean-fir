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
    (bound : count + IncrementSequence.total amounts < UInt32.size) :
    ∃ finalHeap,
      applyPrefix object heap amounts = .ok finalHeap ∧
      finalHeap.FrontierInvariant ∧
      ∃ finalHeader,
        BoxedObjectRel finalHeap object .uint64 (.uint64 payload) finalHeader ∧
        finalHeader.persistent = false ∧
        finalHeader.refCount.toNat = count + IncrementSequence.total amounts := by
  induction amounts generalizing heap header count with
  | nil =>
      refine ⟨heap, rfl, frontier, header, related, nonpersistent, ?_⟩
      · simpa [IncrementSequence.total] using headerCount
  | cons amount rest ih =>
      have bound' : count + amount + IncrementSequence.total rest < UInt32.size := by
        simpa [IncrementSequence.total, Nat.add_assoc] using bound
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
          (by simpa [IncrementSequence.total, Nat.add_assoc] using bound')
      refine ⟨finalHeap, ?_, finalFrontier, finalHeader, finalRelated,
        finalPersistent, ?_⟩
      · simp [applyPrefix, operation, restOperation, Bind.bind, Except.bind]
      · simpa [IncrementSequence.total, Nat.add_assoc] using finalCount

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

/-- Each source increment receives its own statically configured runtime import,
so this interpreter module executes the same ordered calls as a lowered list. -/
def incrementSequenceImports : List Nat → List Wasm.ImportDecl
  := fun amounts => amounts.map fun _ => incrementImport

def incrementSequenceHosts : List Nat → List (Wasm.HostFn Host)
  := fun amounts => amounts.map fun amount => incrementFn amount true

def incrementSequenceCodeFrom (amounts : List Nat) (index : Nat) : Wasm.Program :=
  match amounts with
  | [] => []
  | _ :: rest =>
      .localGet 0 :: .call index :: incrementSequenceCodeFrom rest (index + 1)

def incrementSequenceCode (amounts : List Nat) : Wasm.Program :=
  incrementSequenceCodeFrom amounts 0

theorem incrementSequenceCodeFrom_append (left right : List Nat) (index : Nat) :
    incrementSequenceCodeFrom (left ++ right) index =
      incrementSequenceCodeFrom left index ++
        incrementSequenceCodeFrom right (index + left.length) := by
  induction left generalizing index with
  | nil => simp [incrementSequenceCodeFrom]
  | cons amount rest ih =>
      simp only [List.cons_append, incrementSequenceCodeFrom]
      rw [ih (index := index + 1)]
      apply congrArg (List.cons (Wasm.Instruction.localGet 0))
      apply congrArg (List.cons (Wasm.Instruction.call index))
      apply congrArg (List.append (incrementSequenceCodeFrom rest (index + 1)))
      simp only [List.length_cons]
      have indices : index + 1 + rest.length = index + (rest.length + 1) := by omega
      rw [indices]

def incrementSequenceFunction (amounts : List Nat) : Wasm.Function :=
  { params := [.i32], results := [], body := incrementSequenceCode amounts }

def incrementSequenceModule (amounts : List Nat) : Wasm.Module :=
  { funcs := [incrementSequenceFunction amounts]
    exports := [{ name := "incrementSequence", funcIdx := amounts.length }]
    imports := incrementSequenceImports amounts }

def incrementSequenceEnv (amounts : List Nat) : Wasm.HostEnv Host :=
  { funcs := incrementSequenceHosts amounts }

/-- The production provider returns the checked updated heap for a successful
increment, preserving the rest of the concrete store. -/
theorem incrementStep_ok (store : Wasm.Store Host) (bits : UInt32)
    (amount : Nat) (nextHeap : MemoryState) :
    incrementReference store.host.runtime.heap (Word32.ofUInt32 bits) amount true =
      .ok nextHeap →
    incrementStep amount true store [.i32 bits] =
      .Return [] (replaceHeap store nextHeap) := by
  intro operation
  simp [incrementStep, operation, replaceHeap, clearFailure]

def IncrementRows (module : Wasm.Module) (env : Wasm.HostEnv Host) :
    List Nat → Nat → Prop := fun amounts offset =>
  ∀ index amount, amounts[index]? = some amount →
    module.imports[offset + index]? = some incrementImport ∧
    env.funcs[offset + index]? = some (incrementFn amount true)

theorem incrementSequenceRows (amounts : List Nat) :
    IncrementRows (incrementSequenceModule amounts) (incrementSequenceEnv amounts)
      amounts 0 := by
  intro index amount found
  constructor
  · have indexLt : index < amounts.length :=
      (List.getElem?_eq_some_iff.mp found).1
    simp [incrementSequenceModule, incrementSequenceImports, indexLt]
  · simp [incrementSequenceEnv, incrementSequenceHosts, found]

/-- A successful W6 prefix is also an actual Wasm sequence of the installed
increment imports. The interpreter keeps the caller's object word in local 0;
each successful import returns with the operand stack empty for the next call. -/
theorem wasmPrefix (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (bits : UInt32) (amounts : List Nat) (index : Nat) (tail : Wasm.Program)
    (store : Wasm.Store Host) (heap finalHeap : MemoryState)
    (rows : IncrementRows module env amounts index)
    (heapRead : store.host.runtime.heap = heap)
    (operation : applyPrefix (Word32.ofUInt32 bits) heap amounts = .ok finalHeap) :
    ∃ finalStore,
      Wasm.exec 1 module store
        { params := [.i32 bits], locals := [], values := [] }
        (incrementSequenceCodeFrom amounts index ++ tail) env =
        Wasm.exec 1 module finalStore
          { params := [.i32 bits], locals := [], values := [] } tail env ∧
      finalStore.host.runtime.heap = finalHeap := by
  induction amounts generalizing index tail store heap finalHeap with
  | nil =>
      have sameHeap : heap = finalHeap := by simpa [applyPrefix] using operation
      subst finalHeap
      exact ⟨store, by simp [incrementSequenceCodeFrom], heapRead⟩
  | cons amount rest ih =>
      have imported : module.imports[index]? = some incrementImport := by
        have row := rows 0 amount (by simp)
        simpa using row.1
      have installed : env.funcs[index]? = some (incrementFn amount true) := by
        have row := rows 0 amount (by simp)
        simpa using row.2
      have restRows : IncrementRows module env rest (index + 1) := by
        intro i value found
        have row := rows (i + 1) value (by simpa using found)
        constructor
        · have indices : index + (i + 1) = (index + 1) + i := by omega
          rw [← indices]
          exact row.1
        · have indices : index + (i + 1) = (index + 1) + i := by omega
          rw [← indices]
          exact row.2
      cases step : incrementReference heap (Word32.ofUInt32 bits) amount true with
      | error error =>
          simp [applyPrefix, step] at operation
          contradiction
      | ok nextHeap =>
          have restOperation : applyPrefix (Word32.ofUInt32 bits) nextHeap rest =
              .ok finalHeap := by
            simpa [applyPrefix, step, Bind.bind, Except.bind] using operation
          have operationAtStore : incrementReference store.host.runtime.heap
              (Word32.ofUInt32 bits) amount true = .ok nextHeap := by
            rw [heapRead, step]
          have hostStep := incrementStep_ok store bits amount nextHeap operationAtStore
          obtain ⟨finalStore, execution, finalHeapRead⟩ :=
            ih (index := index + 1) (store := replaceHeap store nextHeap)
              (heap := nextHeap) (finalHeap := finalHeap) (tail := tail) restRows
              (by simp [replaceHeap]) restOperation
          refine ⟨finalStore, ?_, finalHeapRead⟩
          change Wasm.exec 1 module store
              { params := [.i32 bits], locals := [], values := [] }
              (.localGet 0 :: .call index ::
                (incrementSequenceCodeFrom rest (index + 1) ++ tail)) env = _
          have localStep : Wasm.exec 1 module store
              { params := [.i32 bits], locals := [], values := [] }
              (.localGet 0 :: .call index ::
                (incrementSequenceCodeFrom rest (index + 1) ++ tail)) env =
              Wasm.exec 1 module store
                { params := [.i32 bits], locals := [], values := [.i32 bits] }
                (.call index :: (incrementSequenceCodeFrom rest (index + 1) ++ tail)) env := by
            simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
          rw [localStep, Wasm.exec_call_host_cons imported installed]
          simp only [incrementImport]
          have argsEq : (([Wasm.Value.i32 bits] : List Wasm.Value).take
              [Wasm.ValueType.i32].length).reverse = [Wasm.Value.i32 bits] := by simp
          have invoked : (incrementFn amount true).invoke store [.i32 bits] =
              .Return [] (replaceHeap store nextHeap) := by
            change incrementStep amount true store [.i32 bits] = _
            exact hostStep
          rw [argsEq, invoked]
          simpa [incrementImport] using execution

def failureStore (store : Wasm.Store Host) (value : Nat) : Wasm.Store Host :=
  { store with host := { store.host with failure? := some (overflowTrap value) } }

def failureMessage (value : Nat) : String :=
  s!"FIR concrete host failure: {repr (overflowTrap value)}"

/-- Exact trap for an indexed production increment import, leaving the Wasm
continuation after that call unexecuted. -/
theorem execImportedIncrement_overflow (module : Wasm.Module)
    (env : Wasm.HostEnv Host) (store : Wasm.Store Host) (bits : UInt32)
    (index amount count : Nat) (header : Header) (tail : Wasm.Program)
    (imported : module.imports[index]? = some incrementImport)
    (installed : env.funcs[index]? = some (incrementFn amount true))
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (read : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (overflow : ¬ count + amount < UInt32.size) :
    Wasm.exec 1 module store
        { params := [.i32 bits], locals := [], values := [.i32 bits] }
        (.call index :: tail) env =
      .Trap (failureStore store (count + amount))
        (failureMessage (count + amount)) := by
  have operation := incrementStep_overflow store bits header count amount
    heapAddress read ordinary nonpersistent headerCount overflow
  rw [Wasm.exec_call_host_cons imported installed]
  simp only [incrementImport]
  have argsEq : (([Wasm.Value.i32 bits] : List Wasm.Value).take
      [Wasm.ValueType.i32].length).reverse = [Wasm.Value.i32 bits] := by simp
  have fault : (incrementFn amount true).invoke store [.i32 bits] =
      trap (clearFailure store)
        (.runtime (.target (.memory (overflowError (count + amount))))) := by
    change incrementStep amount true store [.i32 bits] = _
    exact operation
  rw [argsEq, fault]
  simp [failureStore, failureMessage, overflowTrap, overflowError,
    clearFailure, trap]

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
    (safePrefix : count + IncrementSequence.total prefixAmounts < UInt32.size)
    (firstOverflow : ¬ count + IncrementSequence.total prefixAmounts + amount < UInt32.size) :
    ∃ priorHeap priorHeader,
      applyPrefix (Word32.ofUInt32 bits) heap prefixAmounts = .ok priorHeap ∧
      BoxedObjectRel priorHeap (Word32.ofUInt32 bits)
        .uint64 (.uint64 payload) priorHeader ∧
      priorHeap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader ∧
      priorHeader.refCount.toNat = count + IncrementSequence.total prefixAmounts ∧
      priorHeader.isPromotedTag = false ∧ priorHeader.persistent = false ∧
      Wasm.run 1 incrementExportModule 1 (replaceHeap store priorHeap)
        [.i32 bits] (oneIncrementEnv amount) =
        .Trap (failureStore (replaceHeap store priorHeap)
          (count + IncrementSequence.total prefixAmounts + amount))
          (failureMessage (count + IncrementSequence.total prefixAmounts + amount)) ∧
      (failureStore (replaceHeap store priorHeap)
          (count + IncrementSequence.total prefixAmounts + amount)).host.runtime.heap.readLiveHeader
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
    bits priorHeader (count + IncrementSequence.total prefixAmounts) amount heapAddress priorStoreRead
    priorOrdinary priorPersistent priorCount firstOverflow
  refine ⟨priorHeap, priorHeader, prefixRun, priorBoxed, priorRead,
    priorCount, priorOrdinary, priorPersistent, run, ?_⟩
  simp [failureStore, replaceHeap, priorRead]

/-- Source FIR returns for the full arbitrary list, while the actual Wasm
function executes the same prefix of installed increment imports and traps at
the first overflowing call. The attempted value appears in the host failure;
the memory keeps the count reached by the safe prefix. -/
theorem wasmSequenceFirstOverflow (store : Wasm.Store Host) (heap : MemoryState)
    (bits : UInt32) (payload : UInt64) (header : Header) (count : Nat)
    (prefixAmounts suffix : List Nat) (amount : Nat)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (boxed : BoxedObjectRel heap (Word32.ofUInt32 bits)
      .uint64 (.uint64 payload) header)
    (frontier : heap.FrontierInvariant)
    (nonpersistent : header.persistent = false)
    (headerCount : header.refCount.toNat = count)
    (safePrefix : count + IncrementSequence.total prefixAmounts < UInt32.size)
    (firstOverflow :
      ¬ count + IncrementSequence.total prefixAmounts + amount < UInt32.size) :
    (∃ fuel, ∀ n ≥ fuel,
      runProgram n validationExternals
        (IncrementSequence.program (prefixAmounts ++ amount :: suffix))
        IncrementSequence.entry (IncrementSequence.initialArgs payload) {} =
      .done (ReturnedObservation
        (Increment.finalRuntime payload
          (IncrementSequence.total (prefixAmounts ++ amount :: suffix)))
        Increment.pointer)) ∧
    ∃ priorHeap priorHeader finalStore,
      applyPrefix (Word32.ofUInt32 bits) heap prefixAmounts = .ok priorHeap ∧
      BoxedObjectRel priorHeap (Word32.ofUInt32 bits)
        .uint64 (.uint64 payload) priorHeader ∧
      priorHeader.refCount.toNat = count + IncrementSequence.total prefixAmounts ∧
      priorHeader.isPromotedTag = false ∧ priorHeader.persistent = false ∧
      Wasm.run 1 (incrementSequenceModule (prefixAmounts ++ amount :: suffix))
        (prefixAmounts ++ amount :: suffix).length
        (replaceHeap store heap)
        [.i32 bits]
        (incrementSequenceEnv (prefixAmounts ++ amount :: suffix)) =
        .Trap (failureStore finalStore
          (count + IncrementSequence.total prefixAmounts + amount))
          (failureMessage (count + IncrementSequence.total prefixAmounts + amount)) ∧
      finalStore.host.runtime.heap = priorHeap ∧
      finalStore.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader := by
  refine ⟨IncrementSequence.sourceRawReturns (prefixAmounts ++ amount :: suffix) payload,
    ?_⟩
  let allAmounts := prefixAmounts ++ amount :: suffix
  let module := incrementSequenceModule allAmounts
  let env := incrementSequenceEnv allAmounts
  obtain ⟨priorHeap, prefixRun, priorFrontier, priorHeader,
      priorBoxed, priorPersistent, priorCount⟩ :=
    applyPrefix_boxed (Word32.ofUInt32 bits) heap payload header count
      prefixAmounts boxed frontier nonpersistent headerCount safePrefix
  have priorRead : priorHeap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader :=
    priorBoxed.headerRead
  have priorOrdinary : priorHeader.isPromotedTag = false := by
    have kindNe : (ObjectKind.boxed == ObjectKind.natural) = false := by decide
    simp [Header.isPromotedTag, priorBoxed.headerKind, kindNe]
  have rowsPrefix : IncrementRows module env prefixAmounts 0 := by
    intro index prefixAmount found
    have indexLt : index < prefixAmounts.length :=
      (List.getElem?_eq_some_iff.mp found).1
    have foundAll : allAmounts[index]? = some prefixAmount := by
      rw [List.getElem?_append_left indexLt]
      exact found
    have row := incrementSequenceRows allAmounts index prefixAmount foundAll
    constructor
    · simpa [module] using row.1
    · simpa [env] using row.2
  let tail := incrementSequenceCodeFrom (amount :: suffix) prefixAmounts.length
  have codeEq : incrementSequenceCode allAmounts =
      incrementSequenceCodeFrom prefixAmounts 0 ++ tail := by
    simp only [allAmounts, incrementSequenceCode]
    rw [incrementSequenceCodeFrom_append prefixAmounts (amount :: suffix) 0]
    simp [tail, incrementSequenceCodeFrom]
  have heapEq : (replaceHeap store heap).host.runtime.heap = heap := by
    simp [replaceHeap]
  obtain ⟨finalStore, wasmPrefixRun, finalHeapEq⟩ :=
    wasmPrefix module env bits prefixAmounts 0 tail
      (replaceHeap store heap) heap priorHeap rowsPrefix heapEq prefixRun
  have prefixExecution :
      Wasm.exec 1 module (replaceHeap store heap)
        { params := [.i32 bits], locals := [], values := [] }
        (incrementSequenceCode allAmounts) env =
      Wasm.exec 1 module finalStore
        { params := [.i32 bits], locals := [], values := [] } tail env := by
    rw [codeEq]
    simpa [tail] using wasmPrefixRun
  have boundaryAt : allAmounts[prefixAmounts.length]? = some amount := by
    dsimp [allAmounts]
    rw [List.getElem?_append_right (by omega : prefixAmounts.length ≤ prefixAmounts.length)]
    simp
  have boundaryRow := incrementSequenceRows allAmounts prefixAmounts.length amount boundaryAt
  have importedAt : module.imports[prefixAmounts.length]? = some incrementImport := by
    simpa [module] using boundaryRow.1
  have installedAt : env.funcs[prefixAmounts.length]? =
      some (incrementFn amount true) := by
    simpa [env] using boundaryRow.2
  have finalHeapRead : finalStore.host.runtime.heap = priorHeap := by
    exact finalHeapEq
  have finalHeaderRead :
      finalStore.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) = .ok priorHeader := by
    rw [finalHeapRead]
    exact priorRead
  have importedTrap := execImportedIncrement_overflow module env finalStore bits
    prefixAmounts.length amount (count + IncrementSequence.total prefixAmounts)
    priorHeader (incrementSequenceCodeFrom suffix (prefixAmounts.length + 1))
    importedAt installedAt heapAddress finalHeaderRead priorOrdinary priorPersistent
    priorCount firstOverflow
  have localStep : Wasm.exec 1 module finalStore
      { params := [.i32 bits], locals := [], values := [] }
      (.localGet 0 :: .call prefixAmounts.length ::
        incrementSequenceCodeFrom suffix (prefixAmounts.length + 1)) env =
      Wasm.exec 1 module finalStore
        { params := [.i32 bits], locals := [], values := [.i32 bits] }
        (.call prefixAmounts.length ::
          incrementSequenceCodeFrom suffix (prefixAmounts.length + 1)) env := by
    simp [Wasm.exec, Wasm.execOne.eq_def, Wasm.Locals.get]
  have tailEq : tail = .localGet 0 :: .call prefixAmounts.length ::
      incrementSequenceCodeFrom suffix (prefixAmounts.length + 1) := by
    simp [tail, incrementSequenceCodeFrom]
  have trace : Wasm.exec 1 module (replaceHeap store heap)
      { params := [.i32 bits], locals := [], values := [] }
      (incrementSequenceCode allAmounts) env =
      .Trap (failureStore finalStore
        (count + IncrementSequence.total prefixAmounts + amount))
        (failureMessage (count + IncrementSequence.total prefixAmounts + amount)) := by
    rw [prefixExecution]
    rw [tailEq, localStep]
    exact importedTrap
  have runTrace : Wasm.run 1 module allAmounts.length
      (replaceHeap store heap) [.i32 bits] env =
      .Trap (failureStore finalStore
        (count + IncrementSequence.total prefixAmounts + amount))
        (failureMessage (count + IncrementSequence.total prefixAmounts + amount)) := by
    have absent : module.imports[allAmounts.length]? = none := by
      simp [module, allAmounts, incrementSequenceModule, incrementSequenceImports]
    have found : module.funcs[allAmounts.length - module.imports.length]? =
        some (incrementSequenceFunction allAmounts) := by
      simp [module, allAmounts, incrementSequenceModule, incrementSequenceImports]
    rw [Wasm.run_eq absent]
    simp only [found]
    have localsEq : (incrementSequenceFunction allAmounts).toLocals
        (List.take (incrementSequenceFunction allAmounts).numParams [.i32 bits]).reverse =
          { params := [.i32 bits], locals := [], values := [] } := by
      simp [incrementSequenceFunction, Wasm.Function.numParams, Wasm.Function.toLocals]
    rw [localsEq]
    simp only [incrementSequenceFunction]
    rw [trace]
  refine ⟨priorHeap, priorHeader, finalStore, prefixRun, priorBoxed,
    priorCount, priorOrdinary, priorPersistent, ?_, finalHeapRead, finalHeaderRead⟩
  simpa [module, env, allAmounts] using runTrace

end FirBlueprint.Targets.UnifiedFragment.IncrementOverflowTrace
