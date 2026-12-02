import FirBlueprint.Targets.ReuseFragmentAcceptance
import FirBlueprint.Targets.CoreFragmentUniversal

/-! Source evaluation and concrete runtime checks for the two blocked exports. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Correctness
open FirBlueprint.Targets.CoreFragment (AllObjectFields)
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.ReuseFragment.Examples

open private someInfo pairInfo from FirBlueprint.Targets.ReuseFragmentAcceptance

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option cbv.maxSteps 1000000

private def nat (value : UInt64) : Value := .object (.tagged value)
private def input : Value := .object (.heap 0)

private def ctorCell (info : LCNF.CtorInfo) (fields : Array Value) (rc : Nat := 1) : HeapCell :=
  { object := .ctor { tag := info.cidx, objectFields := fields, usizeFields := #[], scalarFields := [] }
    rc }

private def inputRuntime (info : LCNF.CtorInfo) (fields : Array Value) (rc : Nat) : RuntimeState :=
  { heap := [(0, ctorCell info fields rc)], nextLocation := 1 }

private def someInputRuntime (rc : Nat) : RuntimeState := inputRuntime someInfo #[nat 7] rc

private def optionFinal (shared : Bool) : RuntimeState :=
  { heap := if shared then [(1, ctorCell someInfo #[nat 8]), (0, ctorCell someInfo #[nat 7])]
      else [(0, ctorCell someInfo #[nat 8])]
    nextLocation := if shared then 2 else 1
    trace := #[{ name := ``Nat.add, args := #[nat 7, nat 1], result := nat 8 }] }

private theorem inputRuntime_objectFields (info : LCNF.CtorInfo) (fields : Array Value) (rc : Nat)
    (objects : ∀ field ∈ fields, ∃ ref, field = .object ref) :
    AllObjectFields (inputRuntime info fields rc) := by
  intro location cell ctor member eq
  simp only [inputRuntime, List.mem_singleton] at member
  cases member
  cases eq
  exact objects

/-- On the unique input, the source returns its original location containing
`some 8`. At reference count two, it returns a fresh location, and the original
location still contains `some 7` with its reference count decremented to one. -/
theorem optionInPlaceIncSourceExecution (shared : Bool) :
    AllObjectFields (someInputRuntime (if shared then 2 else 1)) ∧
    ExecEvaluates validationExternals
      (initialState optionInPlaceIncProgram optionInPlaceIncEntry #[input]
        (someInputRuntime (if shared then 2 else 1)))
      (ReturnedObservation (optionFinal shared) (.object (.heap (if shared then 1 else 0)))) := by
  refine ⟨inputRuntime_objectFields _ _ _ (by simp [nat]), ?_⟩
  apply run_done_sound _ _ 32
  cases shared <;> cbv

theorem optionInPlaceIncNoneExecution :
    ExecEvaluates validationExternals
      (initialState optionInPlaceIncProgram optionInPlaceIncEntry #[nat 0])
      (ReturnedObservation {} (nat 0)) := by
  apply run_done_sound _ _ 12
  cbv

private def pairInputRuntime : RuntimeState := inputRuntime pairInfo #[nat 7, nat 11] 1
private def pairFinal : RuntimeState := inputRuntime pairInfo #[nat 11, nat 7] 1

/-- The source swap returns the same pair location with the field order
reversed. The inputs have object-valued fields. -/
theorem pairSwapSourceExecution :
    AllObjectFields pairInputRuntime ∧
    ExecEvaluates validationExternals
      (initialState pairSwapProgram pairSwapEntry #[input] pairInputRuntime)
      (ReturnedObservation pairFinal input) := by
  refine ⟨inputRuntime_objectFields _ _ _ (by simp [nat]), ?_⟩
  apply run_done_sound _ _ 16
  cbv

private def immediate (n : Nat) (fits : n ≤ maxImmediatePayload := by decide) : Word32 :=
  Word32.encodeImmediate n fits

/-- Observe the address choices, exact cursor change, and the two payloads
after using the executable reset and reuse routines called by Talos. -/
private structure ConcreteReuseObservation where
  inputAddress : Nat
  token : Nat
  outputAddress : Nat
  allocatedBytes : Int
  inputRefCount : Nat
  inputFields : List Word32
  outputFields : List Word32

-- All fixture addresses fit inside this small linear-memory segment.
private def fixtureBase : Nat := 8

private def observeConcreteReuse (info : LCNF.CtorInfo)
    (before after : Array Word32) (shared : Bool) :
    Except ConcreteError ConcreteReuseObservation := do
  let (allocated, input) ← allocateConstructor
    { memory := Array.replicate 112 0, heapCursor := fixtureBase } info before
  let initial ← if shared then incrementReference allocated input 1 true else pure allocated
  let (reset, token) ← resetObject initial info.size input
  let (final, output) ← reuseObject reset token info true after
  let header ← liftMemory (final.readLiveHeader input)
  let fields := List.range info.size
  return {
    inputAddress := input.value
    token := token.value
    outputAddress := output.value
    allocatedBytes := (final.heapCursor : Int) - initial.heapCursor
    inputRefCount := header.refCount.toNat
    inputFields := ← fields.mapM (readObjectField final input)
    outputFields := ← fields.mapM (readObjectField final output) }

/-- The actual concrete reset and reuse routines retain the unique option
address, update its payload, and consume zero allocation bytes. -/
theorem optionInPlaceIncUniqueRuntime :
    observeConcreteReuse someInfo #[immediate 7] #[immediate 8] false = .ok {
      inputAddress := fixtureBase
      token := fixtureBase
      outputAddress := fixtureBase
      allocatedBytes := 0
      inputRefCount := 1
      inputFields := [immediate 8]
      outputFields := [immediate 8] } := by
  cbv

/-- The shared option produces the zero token. Its original payload remains
intact, and the new address consumes exactly one constructor allocation. -/
theorem optionInPlaceIncSharedRuntime :
    observeConcreteReuse someInfo #[immediate 7] #[immediate 8] true = .ok {
      inputAddress := fixtureBase
      token := 0
      outputAddress := fixtureBase + constructorAllocationBytes someInfo
      allocatedBytes := constructorAllocationBytes someInfo
      inputRefCount := 1
      inputFields := [immediate 7]
      outputFields := [immediate 8] } := by
  cbv

/-- The concrete swap replaces the fields at the retained pair address and
consumes zero allocation bytes. -/
theorem pairSwapInPlaceRuntime :
    observeConcreteReuse pairInfo #[immediate 7, immediate 11] #[immediate 11, immediate 7] false = .ok {
      inputAddress := fixtureBase
      token := fixtureBase
      outputAddress := fixtureBase
      allocatedBytes := 0
      inputRefCount := 1
      inputFields := [immediate 11, immediate 7]
      outputFields := [immediate 11, immediate 7] } := by
  cbv

end FirBlueprint.Targets.ReuseFragment.Examples
