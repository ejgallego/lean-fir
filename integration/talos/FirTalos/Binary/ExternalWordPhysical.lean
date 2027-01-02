module

public import FirTalos.Binary.ExternalArgumentBounds
public import FirTalos.Binary.ExternalGuardGrowth
public import FirTalos.Binary.LinkerFixedWidth

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.LinkerFixedWidth

open Lean (Name)
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.ExternalOracleBridge (boundedArgs guardedTarget)
open FirTalos.Binary.ExternalOracleBridge

open FirTalos.Binary.LinkerFixedWidth (uint8PureDecls uint16PureDecls)

/-- Physical argument limit for the narrow fixed-width helpers. -/
def narrowLimit (name : Name) : Option Nat :=
  if uint8PureDecls.contains name then some 256
  else if uint16PureDecls.contains name then some 65536
  else none

private theorem decodePhysicalLanes_i32_mem {start : Nat} {kinds : List AbiKind}
    {args : List Wasm.Value} {lanes : List LaneValue} {u : UInt32}
    (decoded : decodePhysicalLanes start kinds args = .ok lanes)
    (member : Wasm.Value.i32 u ∈ args) :
    ∃ w, LaneValue.word32 w ∈ lanes ∧ w.value = u.toNat := by
  induction kinds generalizing start args lanes with
  | nil =>
      cases args with
      | nil => simp at member
      | cons physical rest => simp [decodePhysicalLanes] at decoded
  | cons kind kinds ih =>
      cases args with
      | nil => simp [decodePhysicalLanes] at decoded
      | cons physical rest =>
          simp only [decodePhysicalLanes] at decoded
          cases hLane : decodePhysicalLane kind physical with
          | error e => cases e <;> simp [hLane, Bind.bind, Except.bind] at decoded
          | ok lane =>
              cases hTail : decodePhysicalLanes (start + 1) kinds rest with
              | error e => simp [hLane, hTail, Bind.bind, Except.bind] at decoded
              | ok tail =>
                  simp only [hLane, hTail, Bind.bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq] at decoded
                  rcases List.mem_cons.mp member with hHead | hRest
                  · cases hHead
                    cases hKind : kind.valueType with
                    | i32 =>
                        simp only [decodePhysicalLane, hKind, Except.ok.injEq] at hLane
                        subst lane
                        cases decoded
                        exact ⟨Word32.ofUInt32 u, by simp, rfl⟩
                    | i64 => simp [decodePhysicalLane, hKind] at hLane
                    | f32 => simp [decodePhysicalLane, hKind] at hLane
                    | f64 => simp [decodePhysicalLane, hKind] at hLane
                  · obtain ⟨w, hMem, hValue⟩ := ih hTail hRest
                    cases decoded
                    exact ⟨w, by simp [hMem], hValue⟩

/-- A successful non-panic external call through the guarded scalar service
can return only after the narrow physical arguments satisfy `CanonicalArgs`. -/
theorem guarded_external_return_canonical
    (mod : Fir.LeanIR.Spec.Module)
    {R : Wasm.Store Host → Wasm.Store Unit → Prop}
    {op : ExternalOperation} {kind : AbiKind}
    {a : Wasm.Store Host} {b : Wasm.Store Unit}
    {args vs : List Wasm.Value} {a' : Wasm.Store Host}
    (_rel : R a b)
    (externals : a.host.externals = hostedServices.externals
      (guardedTarget (boundedArgs narrowLimit) (scalarExternalTarget mod)))
    (notPanic : op.isPanicCore = false)
    (returned : (externalFn op kind).invoke a args = .Return vs a') :
    CanonicalArgs op.name args := by
  cases hDecode : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e =>
      simp [externalFn, externalStep, trap, hDecode] at returned
  | ok lanes =>
      have hGuard := FirTalos.Binary.ExternalOracleBridge.guard_of_return
        (check := boundedArgs narrowLimit) (tgt := scalarExternalTarget mod)
        externals notPanic hDecode returned
      unfold CanonicalArgs
      by_cases h8 : uint8PureDecls.contains op.name = true
      · simp only [h8, ↓reduceIte]
        intro u hMember
        obtain ⟨w, hLane, hValue⟩ := decodePhysicalLanes_i32_mem hDecode hMember
        have hAll := hGuard
        simp only [boundedArgs, narrowLimit, h8, ↓reduceIte] at hAll
        have hLaneArray : LaneValue.word32 w ∈ lanes.toArray :=
          List.mem_toArray.mpr hLane
        have hMapMember : ConcreteValue.word32 w ∈
            lanes.toArray.map ConcreteValue.ofLaneValue :=
          Array.mem_map.mpr ⟨LaneValue.word32 w, hLaneArray, rfl⟩
        have hBound := (Array.all_eq_true'.mp hAll) _ hMapMember
        have hBound' : w.value < 256 := by simpa using hBound
        simpa [hValue] using hBound'
      · have h8False : uint8PureDecls.contains op.name = false :=
          Bool.eq_false_iff.mpr h8
        by_cases h16 : uint16PureDecls.contains op.name = true
        · simp only [h8False, ↓reduceIte, h16, ↓reduceIte]
          intro u hMember
          obtain ⟨w, hLane, hValue⟩ := decodePhysicalLanes_i32_mem hDecode hMember
          have hAll := hGuard
          simp only [boundedArgs, narrowLimit, h8False, h16,
            Bool.false_eq_true, ↓reduceIte] at hAll
          have hLaneArray : LaneValue.word32 w ∈ lanes.toArray :=
            List.mem_toArray.mpr hLane
          have hMapMember : ConcreteValue.word32 w ∈
              lanes.toArray.map ConcreteValue.ofLaneValue :=
            Array.mem_map.mpr ⟨LaneValue.word32 w, hLaneArray, rfl⟩
          have hBound := (Array.all_eq_true'.mp hAll) _ hMapMember
          have hBound' : w.value < 65536 := by simpa using hBound
          simpa [hValue] using hBound'
        · have h16False : uint16PureDecls.contains op.name = false := Bool.eq_false_iff.mpr h16
          have h8NotMem : op.name ∉ uint8PureDecls := by
            intro member
            exact h8 (Array.contains_eq_true_of_mem member)
          have h16NotMem : op.name ∉ uint16PureDecls := by
            intro member
            exact h16 (Array.contains_eq_true_of_mem member)
          simp [h8NotMem, h16NotMem]

end FirTalos.Binary.LinkerFixedWidth
