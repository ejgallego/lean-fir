import FirBlueprint.Targets.UnifiedIncrementSequence
import FirBlueprint.Targets.UnifiedReuseClosureExtension

/-! The first reference-count overflow is reached by a successful increment
to `UInt32.size - 1` followed by an increment of one. The source machine
returns with the unbounded count; the installed concrete host traps while
encoding the second count in its checked header. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow

open FirBlueprint.Targets.UnifiedFragment.IncrementSequence
open FirBlueprint.Targets.UnifiedFragment.Increment
open FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples

def amounts : List Nat := [UInt32.size - 2, 1]

theorem total : IncrementSequence.total amounts = UInt32.size - 1 := by
  norm_num [amounts, IncrementSequence.total, UInt32.size]

theorem firstCount : 1 + (UInt32.size - 2) = UInt32.size - 1 := by
  norm_num [UInt32.size]

theorem attemptedCount : (UInt32.size - 1) + 1 = UInt32.size := by
  norm_num [UInt32.size]

theorem sourceReturns (payload : UInt64) :
    ∃ limit, ∀ fuel ≥ limit,
      runProgram fuel validationExternals (IncrementSequence.program amounts)
        IncrementSequence.entry (IncrementSequence.initialArgs payload) {} =
        .done (ReturnedObservation
          (Increment.finalRuntime payload (IncrementSequence.total amounts))
          Increment.pointer) := by
  exact IncrementSequence.sourceRawReturns amounts payload

theorem sourceFinalReferenceCount (payload : UInt64) :
    Increment.finalRuntime payload (IncrementSequence.total amounts) =
      Increment.boxedRuntime payload UInt32.size := by
  simp [Increment.finalRuntime, Increment.boxedRuntime, Increment.boxCell, total]

def overflowError : MemoryError :=
  .headerValueOverflow "reference count" UInt32.size

def overflowFailure : HostFailure :=
  .runtime (.target (.memory overflowError))

/-- The W6 operation called by the installed host refuses exactly the first
count outside its UInt32 header. The premise states the live header observed
at the failing call, so this also records that its previous count was the
successful first increment's `UInt32.size - 1`. -/
theorem concreteHostFirstOverflow (heap : MemoryState) (object : Word32)
    (header : Header)
    (heapAddress : object.classify = .heap)
    (read : heap.readLiveHeader object = .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (prior : header.refCount.toNat = UInt32.size - 1) :
    incrementReference heap object 1 true =
      .error (.target overflowError) := by
  unfold incrementReference
  rw [heapAddress]
  simp only
  rw [read]
  simp only [Bind.bind, Except.bind, liftMemory]
  rw [ite_eq_right (by simp [ordinary])]
  rw [ite_eq_right (by simp [nonpersistent])]
  rw [prior, Nat.sub_add_cancel (by decide : 1 ≤ UInt32.size)]
  simp [uint32Field, overflowError]

theorem installedHostFirstOverflow (store : Wasm.Store Host)
    (bits : UInt32) (header : Header)
    (heapAddress : (Word32.ofUInt32 bits).classify = .heap)
    (runtime : store.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) =
      .ok header)
    (ordinary : header.isPromotedTag = false)
    (nonpersistent : header.persistent = false)
    (prior : header.refCount.toNat = UInt32.size - 1) :
    incrementStep 1 true store [.i32 bits] =
      trap (clearFailure store) (.runtime (.target (.memory overflowError))) := by
  have failure := concreteHostFirstOverflow store.host.runtime.heap
    (Word32.ofUInt32 bits) header heapAddress runtime ordinary nonpersistent prior
  change (match incrementReference (clearFailure store).host.runtime.heap
      (Word32.ofUInt32 bits) 1 true with
    | .ok heap => (Wasm.HostResult.Return []
        (replaceHeap (clearFailure store) heap) : Wasm.HostResult Host)
    | .error failure => (trap (clearFailure store)
        (.runtime failure.toTrap) : Wasm.HostResult Host)) = _
  rw [show (clearFailure store).host.runtime.heap = store.host.runtime.heap by rfl,
    failure]
  rfl

private def exportStart (symbolic : Fir.Wasm.Module) (wasm : Wasm.Module) :
    Wasm.Store Host :=
  replaceHeap (initialStore symbolic wasm unifiedProvider)
    { memory := Array.replicate (heapBase + 128) 0 }

private def OverflowOutcome : Wasm.Result Host → Prop
  | .Trap final message =>
      final.host.failure? = some overflowFailure ∧
      message = s!"FIR concrete host failure: {repr overflowFailure}" ∧
      final.host.runtime.heap.heapCursor = heapBase + 40 ∧
      ∃ header,
        Header.read final.host.runtime.heap.memory
            (Word32.ofUInt32 (UInt32.ofNat heapBase)) =
          .ok header ∧
        header.kind = .boxed ∧ header.live = true ∧ header.persistent = false ∧
        header.refCount.toNat = UInt32.size - 1
  | _ => False

private def generated : { sym : Fir.Wasm.Module //
    lowerSupported (IncrementSequence.program amounts) = .ok sym } := by
  exact ⟨_, by conv_lhs => cbv⟩

private theorem valid : validateModule generated.1 = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, lower, validation, _⟩ :=
    unifiedCompilerAcceptance_sourceOnly (IncrementSequence.admitted amounts)
  rw [Except.ok.inj (generated.2.symm.trans lower)]
  exact validation

private def checkCompiledRun : Prop :=
  match checkUnifiedCompilation (IncrementSequence.program amounts) with
  | .error _ => False
  | .ok compiled =>
    let wasm := compiled.target.wasmModule
    match wasm.findExport IncrementSequence.entry.toString with
    | none => False
    | some index =>
      OverflowOutcome (Wasm.run 64 wasm index
        (exportStart compiled.symbolic wasm)
        [.i64 (UInt64.ofNat 4294967299)] compiled.hosts.env)

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
set_option cbv.maxSteps 2000000

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec
  Wasm.Mem.empty LinearMemory.withPages
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2
  Wasm.execOne.eq_def

private theorem computedCompiledRun : checkCompiledRun := by
  simp only [checkCompiledRun, checkUnifiedCompilation, generated.2,
    FirTalos.adapt, resolveHosts, valid, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  cbv
  let priorHeader : Header := {
    kind := .boxed
    persistent := false
    live := true
    refCount := UInt32.ofNat (UInt32.size - 1)
    allocationBytes := UInt32.ofNat 40
    aux0 := BoxedScalarKind.uint64.code
    aux1 := UInt32.ofNat 8
    aux2 := 0
    aux3 := 0 }
  refine ⟨priorHeader, ?_⟩
  constructor
  · cbv
  · simp [priorHeader, UInt32.size]

/-- The compiled named export does not return: its second imported increment
traps with the exact installed-host `headerValueOverflow`. Since the first
increment succeeds, the trap store still contains the prior count
`UInt32.size - 1`. This is a concrete execution theorem, not an inference
from failure of the refined-return postcondition. -/
theorem compiledExportFirstOverflow :
    ∃ compiled index,
      checkUnifiedCompilation (IncrementSequence.program amounts) = .ok compiled ∧
      compiled.target.wasmModule.findExport IncrementSequence.entry.toString =
        some index ∧
      OverflowOutcome (Wasm.run 64 compiled.target.wasmModule index
        (exportStart compiled.symbolic compiled.target.wasmModule)
        [.i64 (UInt64.ofNat 4294967299)] compiled.hosts.env) := by
  have checked := computedCompiledRun
  unfold checkCompiledRun at checked
  split at checked
  · contradiction
  · rename_i compiled ok
    dsimp only at checked
    split at checked
    · contradiction
    · exact ⟨compiled, _, ok, ‹_ = some _›, checked⟩

end FirBlueprint.Targets.UnifiedFragment.IncrementFirstOverflow
