import Batteries.Tactic.OpenPrivate
import Fir.Compiler.HeapClosureSteps
import FirTalos.HostedContinuation

/-!
# Allocation by a hosted partial-application import

The import uses the closure tables installed in the actual host store. Keep
their agreement with the symbolic module explicit while composing a successful
allocation with the following local write.
-/

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open private representedKind from FirTalos.ConcreteResolver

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
