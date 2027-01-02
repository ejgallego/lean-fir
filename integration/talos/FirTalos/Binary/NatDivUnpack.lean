import FirTalos.Binary.JointNatDivInputs

/-! # Recover operand separation before the external host discards source locations

The ordinary two-argument return and exhaustion inversions of JointNatBitwise
are strengthened here with the frame from `typed_inputs`. -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.LinkerNatArith FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerStringRead
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linking.Joint.NatDiv
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

theorem unpack_return {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args vs : List Wasm.Value} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Return vs a') :
    ∃ (uL uR : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      WideFrame tMem (Word32.ofUInt32 uL) (Word32.ofUInt32 uR) x y ∧
      hostedServices.observe (typedTarget mod tables (tableHostIn mod)) e = none ∧
      ((∃ hFits : opFn x y ≤ maxImmediatePayload,
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (opFn x y) hFits).value)] ∧
          a' = replaceRuntime (clearFailure a)
            { a.host.runtime with trace := a.host.runtime.trace.push e }) ∨
       (∃ (_ : maxImmediatePayload < opFn x y) (s' : MemoryState)
          (rest : ReleasedBlockIndex) (addr : Word32),
          allocateIn (allocateNatural · (opFn x y)) a.host.runtime.heap.released a.host.runtime.heap =
            .ok (s', rest, addr) ∧
          vs = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime (setHeap (clearFailure a) s' rest)
            { (setHeap (clearFailure a) s' rest).host.runtime with
              trace := a.host.runtime.trace.push e })) := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err => simp [hDec, trap] at hInv
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, separate, hTgt⟩ :=
                  typed_inputs prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                  cases hInv
                  refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, separate, ?_,
                    .inl ⟨hFits, rfl, rfl⟩⟩
                  simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                    typedTarget, hTC, hCallEq, hFits]
                · simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | error err =>
                    rw [hAl] at hInv
                    by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor <
                        cellBytes (Spec.HeapObject.natural (opFn x y))
                    · simp [hLack, trap] at hInv
                    · simp [hLack, trap] at hInv
                  | ok res =>
                    obtain ⟨s', rest, addr⟩ := res
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane, ConcreteRuntimeState.applyExternalResponse] at hInv
                    cases hInv
                    refine ⟨uL, uR, x, y, _, rfl, hRepL, hRepR, hBlkL, hBlkR, separate, ?_,
                      .inr ⟨Nat.lt_of_not_le hFits, s', rest, addr, hAl, rfl, rfl⟩⟩
                    simp [hostedServices, ConcreteExternalRequest.event, ConcreteValue.ofLaneValue,
                      typedTarget, hTC, hCallEq, hFits, Primitives.place, hAl]
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

/-- Unpack an `externalFn op .tobject` invocation trapping with `HostedExhausted a'`
for a binary `Nat` op. -/
theorem unpack_trap {mod : Spec.Module} {entry : Name} {tables : ClosureTables}
    {a a' : Store Host} {tMem : MemoryState} {start : Nat} {op : ExternalOperation}
    {args : List Wasm.Value} {msg : String} {opFn : Nat → Nat → Nat}
    (prog : ProgramFacts mod entry)
    (hRow : leafTable op.name = some (fn2 opFn))
    (hNotRead : isArrayRead op.name = false)
    (hArgTypes : Spec.argTypes .bits32 op.name = some [.nat, .nat])
    (hOwnedFor : Spec.resultModeFor op.name = .owned)
    (hTwo : TwoObjects mod op.name)
    (hPin : a.host.externals = hostedServices.externals (typedTarget mod tables (tableHostIn mod)))
    (hNotPanic : op.isPanicCore = false)
    (hParams : op.signature.params = #[.tobject, .tobject])
    (hView : Mirrors start a.host.runtime.heap tMem)
    (hBase : heapBase ≤ start)
    (hInv : (externalFn op .tobject).invoke a args = .Trap a' msg)
    (hEx : HostedExhausted a') :
    ∃ (uL uR : UInt32) (x y : Nat),
      args = [.i32 uL, .i32 uR] ∧
      NaturalRep tMem (Word32.ofUInt32 uL) x ∧ NaturalRep tMem (Word32.ofUInt32 uR) y ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uL) x ∧
      LiveNaturalBlock a.host.runtime.heap (Word32.ofUInt32 uR) y ∧
      WideFrame tMem (Word32.ofUInt32 uL) (Word32.ofUInt32 uR) x y ∧
      maxImmediatePayload < opFn x y ∧
      ∃ err, allocateIn (allocateNatural · (opFn x y)) a.host.runtime.heap.released a.host.runtime.heap =
        .error err := by
  simp only [externalFn, externalStep, hParams,
    show (#[AbiKind.tobject, AbiKind.tobject]).toList = [.tobject, .tobject] from rfl] at hInv
  cases hDec : decodePhysicalLanes 0 [.tobject, .tobject] args with
  | error err =>
    rw [hDec] at hInv; simp only [trap] at hInv; cases hInv
    have hBad := decodePhysicalLanes_error_not_runtime hDec
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (hBad _))
  | ok lanes =>
    rw [hDec] at hInv
    cases args with
    | nil => simp [decodePhysicalLanes] at hDec
    | cons v0 rest0 =>
      cases rest0 with
      | nil =>
        cases v0 <;> simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
          bind, Except.bind] at hDec
      | cons v1 rest1 =>
        cases rest1 with
        | cons _ _ =>
          cases v0 <;> cases v1 <;>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec
        | nil =>
          cases v0 with
          | i32 uL =>
            cases v1 with
            | i32 uR =>
              simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hDec
              subst hDec
              have hArrMap : Array.map ConcreteValue.ofLaneValue
                  #[LaneValue.word32 (Word32.ofUInt32 uL), LaneValue.word32 (Word32.ofUInt32 uR)] =
                  #[ConcreteValue.word32 (Word32.ofUInt32 uL),
                    ConcreteValue.word32 (Word32.ofUInt32 uR)] := by
                simp [ConcreteValue.ofLaneValue]
              simp only [ConcreteExternalImpl.invoke, hPin, hostedServices,
                concreteExternalRequest, hNotPanic, Bool.false_eq_true, ↓reduceIte,
                typedTarget] at hInv
              rw [hArrMap] at hInv
              by_cases hTC : TypedCall mod tables op.name
                  #[.word32 (Word32.ofUInt32 uL), .word32 (Word32.ofUInt32 uR)]
                  a.host.runtime.heap
              · obtain ⟨x, y, hRepL, hRepR, hBlkL, hBlkR, separate, hTgt⟩ :=
                  typed_inputs prog hRow hNotRead hArgTypes hOwnedFor hTwo hView hBase hTC
                have hCallEq := hTgt a.host.runtime.world
                simp only [hTC, ↓reduceIte, hCallEq] at hInv
                by_cases hFits : opFn x y ≤ maxImmediatePayload
                · simp only [hFits, ↓reduceDIte, bind, Except.bind, pure, Except.pure,
                    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                    physicalOfLane] at hInv
                  cases hInv
                · have hLarge : maxImmediatePayload < opFn x y := Nat.lt_of_not_le hFits
                  simp only [hFits, ↓reduceDIte, Primitives.place] at hInv
                  cases hAl : allocateIn (allocateNatural · (opFn x y))
                      a.host.runtime.heap.released a.host.runtime.heap with
                  | ok res =>
                    rw [hAl] at hInv
                    simp only [bind, Except.bind, pure, Except.pure,
                      ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
                      physicalOfLane] at hInv
                    cases hInv
                  | error err =>
                    exact ⟨uL, uR, x, y, rfl, hRepL, hRepR, hBlkL, hBlkR, separate, hLarge, err, hAl⟩
              · simp only [hTC, ↓reduceIte, trap] at hInv
                cases hInv
                rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
            | _ =>
              simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
                bind, Except.bind] at hDec
          | _ =>
            simp [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              bind, Except.bind] at hDec

end FirTalos.Binary.NatDivGeneric
