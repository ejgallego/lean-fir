import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntime

/-! Capture-slot address recovery from production `FirTalos.Concrete.StateRelated`
at `PairProgram`'s entry function `entryRow q.steps` and caller environment
`q.callerEnv`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Any two reads of the same local slot equating a `Word32` encoding with
`heapBase` identify `address.value = heapBase`. -/
private theorem word32_value_eq_heapBase_of_get
    {locals : Wasm.Locals} {slot : Nat} {address : Word32}
    (atAddress : locals.get slot = some (.i32 (UInt32.ofNat address.value)))
    (atBase : locals.get slot = some (.i32 (UInt32.ofNat heapBase))) :
    address.value = heapBase := by
  have hSome :
      (some (Wasm.Value.i32 (UInt32.ofNat address.value)) : Option Wasm.Value) =
        some (.i32 (UInt32.ofNat heapBase)) :=
    atAddress.symm.trans atBase
  have hU32 : UInt32.ofNat address.value = UInt32.ofNat heapBase :=
    Wasm.Value.i32.inj (Option.some.inj hSome)
  have hWord := congrArg (fun u => (Word32.ofUInt32 u).value) hU32
  simpa [Word32.ofUInt32_ofNat_value, heapBase] using hWord

/-- From production `StateRelated` at `entryRow q.steps`, `q.liveHeap n`, and
`q.callerEnv`, recover the concrete wasm32 heap address `address` mapped to
source location `0` in `w`, its exact encoding in local slot `2`, and its
`.heap` classification. -/
theorem slot_address
    (q : Invocation) {n : Nat} {st : Wasm.Store Host} {locals : Wasm.Locals}
    {w : RefinementWitness}
    (related : FirTalos.Concrete.StateRelated (entryRow q.steps) (q.liveHeap n)
      q.callerEnv st locals w) :
    ∃ address : Word32,
      w.locations.lookup? 0 = some address ∧
      locals.get 2 = some (.i32 (UInt32.ofNat address.value)) ∧
      address.classify = .heap := by
  have sourceLookup : lookup q.callerEnv c = some (.object (.heap 0)) := by
    simp [callerEnv, Fir.LeanIR.Impure.bind, lookup]
  have slotFound : FirTalos.findFVar? (functionBindings (entryRow q.steps)) c = some 2 := rfl
  have kindAt :
      (functionBindings (entryRow q.steps))[2]?.map Prod.snd = some .tobject := rfl
  obtain ⟨physical, localGet, physicalRel⟩ :=
    related.resolve sourceLookup slotFound kindAt
  cases physicalRel with
  | word32 valueRel =>
      cases valueRel with
      | tobject objRel =>
          cases objRel with
          | heap heapRel =>
              cases heapRel with
              | mapped locLookup =>
                  exact ⟨_, locLookup, localGet,
                    related.1.heap.witnessWellFormed.locationHeap 0 _ locLookup⟩
  | word64 valueRel => cases valueRel
  | float32Bits valueRel => cases valueRel
  | float64Bits valueRel => cases valueRel

/-- When local slot `2` holds `UInt32.ofNat heapBase`, the address mapped to
source location `0` in `w` under production `StateRelated` has value
`heapBase`. -/
theorem slot_address_value_eq_heapBase
    (q : Invocation) {n : Nat} {st : Wasm.Store Host} {locals : Wasm.Locals}
    {w : RefinementWitness} {address : Word32}
    (related : FirTalos.Concrete.StateRelated (entryRow q.steps) (q.liveHeap n)
      q.callerEnv st locals w)
    (mapped : w.locations.lookup? 0 = some address)
    (atBase : locals.get 2 = some (.i32 (UInt32.ofNat heapBase))) :
    address.value = heapBase := by
  obtain ⟨actual, actualMapped, actualGet, _⟩ := q.slot_address related
  have eqAddr : address = actual := Option.some.inj (mapped.symm.trans actualMapped)
  subst eqAddr
  exact word32_value_eq_heapBase_of_get actualGet atBase

/-- Combined form when local slot `2` holds `UInt32.ofNat heapBase`: recover
`address` for source location `0` in `w` with `address.value = heapBase` and
`address.classify = .heap`. -/
theorem slot_address_at_heapBase
    (q : Invocation) {n : Nat} {st : Wasm.Store Host} {locals : Wasm.Locals}
    {w : RefinementWitness}
    (related : FirTalos.Concrete.StateRelated (entryRow q.steps) (q.liveHeap n)
      q.callerEnv st locals w)
    (atBase : locals.get 2 = some (.i32 (UInt32.ofNat heapBase))) :
    ∃ address : Word32,
      w.locations.lookup? 0 = some address ∧
      address.value = heapBase ∧
      address.classify = .heap := by
  obtain ⟨address, mapped, localGet, isHeap⟩ := q.slot_address related
  exact ⟨address, mapped, word32_value_eq_heapBase_of_get localGet atBase, isHeap⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
