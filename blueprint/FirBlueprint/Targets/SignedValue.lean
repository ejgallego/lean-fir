import FirBlueprint.Targets.NatAddProvider

/-! The signed-32 tag convention in the validation dispatcher.
The tag describes source values. Its high bit can force a
persistent tag allocation at the wasm32 boundary. -/

open private immediateIntPayload? int32SignBit int32Mask encodeIntValue
  decodeImmediateInt externalInt from Fir.Validation.LCNF

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.Signed

variable {rt : RuntimeState} {req : ExternalRequest} {res : ExternalResponse}
  {val : Value} {z : Int} {n : Nat} {payload : UInt64}


def small (z : Int) : Prop := -2147483648 ≤ z ∧ z ≤ 2147483647

def tag? : Int → Option Nat
  | .ofNat n => if n < 2147483648 then some n else none
  | .negSucc n => if n < 2147483648 then some (4294967295 - n) else none

def signed (n : Nat) : Int :=
  if n < 2147483648 then .ofNat n else .negSucc (4294967295 - n)

theorem tag_iff : tag? z = some n ↔ n ≤ 4294967295 ∧ signed n = z := by
  cases z <;> simp only [tag?, signed] <;> split_ifs <;> simp <;> omega

theorem none_iff : tag? z = none ↔ ¬small z := by
  cases z <;> simp only [tag?, small] <;> split <;> simp <;> omega

theorem immediate (z : Int) :
    immediateIntPayload? z = (tag? z).map UInt64.ofNat := by
  cases z <;> rename_i k <;> by_cases fit : k < 2147483648 <;>
    simp [immediateIntPayload?, int32Mask, int32SignBit, tag?, fit]

theorem payloadBound (h : tag? z = some n) :
    n ≤ maxTaggedPayload ∧ (UInt64.ofNat n).toNat = n := by
  have b := (tag_iff.mp h).1
  constructor
  · unfold maxTaggedPayload
    omega
  · simp; omega

def response (rt : RuntimeState) (z : Int) : ExternalResponse :=
  match tag? z with
  | some n => semanticNaturalExternalResponse rt n
  | none => semanticIntegerExternalResponse rt z

theorem tagged (rt : RuntimeState) (h : tag? z = some n) :
    response rt z = {
      value := .object (.tagged (UInt64.ofNat n)), heap := rt.heap,
      nextLocation := rt.nextLocation, world := rt.world } := by
  simp [response, h, semanticNaturalExternalResponse, literal, (payloadBound h).1]

theorem encode (rt : RuntimeState) (z : Int) :
    let (rt', v) := encodeIntValue rt z
    ({
      value := v, heap := rt'.heap, nextLocation := rt'.nextLocation,
      world := rt'.world } : ExternalResponse) = response rt z := by
  rw [encodeIntValue, immediate]
  cases h : tag? z with
  | none => rw [response, h]; rfl
  | some n => rw [tagged _ h]; rfl

theorem matches_iff (rt : RuntimeState) (z : Int) :
    (∃ i, response rt z = semanticIntegerExternalResponse rt i) ↔ ¬small z := by
  rw [← none_iff]
  cases h : tag? z with
  | none => exact ⟨fun _ => rfl, fun _ => ⟨z, by rw [response, h]⟩⟩
  | some n =>
    rw [tagged _ h]
    constructor
    · rintro ⟨_, eq⟩
      cases eq
    · simp

inductive Argument (rt : RuntimeState) : Value → Int → Prop
  | tag (payload : UInt64) (valid : payload.toNat ≤ 4294967295) :
      Argument rt (.object (.tagged payload)) (signed payload.toNat)
  | heap (loc : Location) (cell : HeapCell) (z : Int)
      (live : getLiveCell rt loc = .ok cell) (obj : cell.object = .integer z) :
      Argument rt (.object (.heap loc)) z

theorem decode (req : ExternalRequest) :
    externalInt req rt val = .ok z ↔ Argument rt val z := by
  cases val with
  | object ref =>
    cases ref with
    | tagged p =>
      by_cases good : p.toNat ≤ 4294967295
      · have ok : externalInt req rt (.object (.tagged p)) = .ok (signed p.toNat) := by
          by_cases fit : p.toNat < 2147483648 <;>
            simp [externalInt, decodeImmediateInt, int32Mask, int32SignBit, Nat.not_lt.mpr good,
              signed, Pure.pure, Except.pure, fit]
        rw [ok]
        exact ⟨fun eq => Except.ok.inj eq ▸ .tag p good, by rintro ⟨_⟩; rfl⟩
      · have bad := Nat.lt_of_not_ge good
        constructor
        · simp [externalInt, decodeImmediateInt, int32Mask, bad, Bind.bind, Except.bind, throw]
        · intro arg
          cases arg with | tag _ valid => exact (good valid).elim
    | heap loc =>
      constructor
      · intro called
        cases live : getLiveCell rt loc with
        | error e => simp [externalInt, live, Bind.bind, Except.bind] at called
        | ok cell =>
          cases obj : cell.object <;>
            simp [externalInt, live, obj, Bind.bind, Except.bind, Pure.pure, Except.pure] at called
          subst z
          exact .heap loc cell _ live obj
      · intro arg
        cases arg with
        | heap _ cell _ live obj =>
          simp [externalInt, live, obj, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | _ => constructor <;> intro h <;> cases h

end FirBlueprint.Targets.Signed
