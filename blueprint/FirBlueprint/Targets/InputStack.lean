import FirTalos.ConcreteCompilerCorrectness

/-! Linear-time Wasm entry input-stack encoder and its generic soundness and
completeness characterization against `ConstructorArgumentsRelated`. -/

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private def encodeStackGo? (encode : AbiKind → Value → Option Wasm.Value) :
    List AbiKind → List Value → List Wasm.Value → Option (List Wasm.Value)
  | [], [], acc => some acc
  | k :: ks, v :: vs, acc =>
      match encode k v with
      | some raw => encodeStackGo? encode ks vs (raw :: acc)
      | none => none
  | _, _, _ => none

/-- Encode source arguments against expected ABI kinds into Wasm operand-stack
order (reversed) using a linear-time accumulator, rejecting length mismatches
and unencodable arguments. -/
def encodeStack? (encode : AbiKind → Value → Option Wasm.Value)
    (ks : List AbiKind) (vs : List Value) : Option (List Wasm.Value) :=
  encodeStackGo? encode ks vs []

private theorem encodeStackGo?_eq_map_append
    (encode : AbiKind → Value → Option Wasm.Value)
    (ks : List AbiKind) (vs : List Value) (acc : List Wasm.Value) :
    encodeStackGo? encode ks vs acc =
      (encodeStackGo? encode ks vs []).map (· ++ acc) := by
  induction ks generalizing vs acc with
  | nil =>
      cases vs with
      | nil => simp [encodeStackGo?]
      | cons _ _ => rfl
  | cons k ks ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
          simp only [encodeStackGo?]
          cases encode k v with
          | none => rfl
          | some raw =>
              dsimp only
              rw [ih vs (raw :: acc), ih vs [raw]]
              cases encodeStackGo? encode ks vs [] <;> simp

private theorem encodeStack?_cons_cons
    (encode : AbiKind → Value → Option Wasm.Value)
    (k : AbiKind) (ks : List AbiKind) (v : Value) (vs : List Value) :
    encodeStack? encode (k :: ks) (v :: vs) =
      match encode k v with
      | some raw => (encodeStack? encode ks vs).map (· ++ [raw])
      | none => none := by
  unfold encodeStack?
  simp only [encodeStackGo?]
  cases encode k v with
  | none => rfl
  | some raw => exact encodeStackGo?_eq_map_append encode ks vs [raw]

/-- Pointwise soundness lifts to `encodeStack?`, producing reversed physicals
satisfying `ConstructorArgumentsRelated` together with exact list lengths. -/
theorem encodeStack?_sound
    {w : RefinementWitness} {encode : AbiKind → Value → Option Wasm.Value}
    {ks : List AbiKind} {vs : List Value} {inputs : List Wasm.Value}
    (sound : ∀ k v raw, encode k v = some raw → PhysicalValueRel w k raw v)
    (encoded : encodeStack? encode ks vs = some inputs) :
    ConstructorArgumentsRelated w ks inputs.reverse vs ∧
    inputs.length = ks.length ∧
    ks.length = vs.length := by
  induction ks generalizing vs inputs with
  | nil =>
      cases vs with
      | nil =>
          simp only [encodeStack?, encodeStackGo?, Option.some.injEq] at encoded
          subst inputs
          exact ⟨.nil, rfl, rfl⟩
      | cons _ _ =>
          simp [encodeStack?, encodeStackGo?] at encoded
  | cons k ks ih =>
      cases vs with
      | nil =>
          simp [encodeStack?, encodeStackGo?] at encoded
      | cons v vs =>
          rw [encodeStack?_cons_cons] at encoded
          cases hHead : encode k v with
          | none =>
              rw [hHead] at encoded
              cases encoded
          | some raw =>
              rw [hHead] at encoded
              cases hTail : encodeStack? encode ks vs with
              | none =>
                  rw [hTail] at encoded
                  cases encoded
              | some tail =>
                  rw [hTail] at encoded
                  simp only [Option.map_some, Option.some.injEq] at encoded
                  subst inputs
                  obtain ⟨tailRel, tailLen, ksLen⟩ := ih hTail
                  refine ⟨?_, ?_, ?_⟩
                  · simpa [List.reverse_append] using
                      ConstructorArgumentsRelated.cons (sound k v raw hHead) tailRel
                  · simp [tailLen]
                  · simp [ksLen]

private theorem encodeStack?_of_related
    {w : RefinementWitness} {encode : AbiKind → Value → Option Wasm.Value}
    {ks : List AbiKind} {raws : List Wasm.Value} {vs : List Value}
    (complete : ∀ k v, (∃ raw, PhysicalValueRel w k raw v) → ∃ raw, encode k v = some raw)
    (related : ConstructorArgumentsRelated w ks raws vs) :
    ∃ inputs, encodeStack? encode ks vs = some inputs := by
  induction related with
  | nil =>
      exact ⟨[], rfl⟩
  | cons headRel _ ih =>
      obtain ⟨raw', hHead⟩ := complete _ _ ⟨_, headRel⟩
      obtain ⟨tail, hTail⟩ := ih
      refine ⟨tail ++ [raw'], ?_⟩
      rw [encodeStack?_cons_cons, hHead, hTail]
      rfl

/-- Under pointwise soundness and completeness, `encodeStack?` succeeds if and
only if there exists some Wasm input stack relating `ks` and `vs` under `w`. -/
theorem encodeStack?_exists_iff
    {w : RefinementWitness} {encode : AbiKind → Value → Option Wasm.Value}
    {ks : List AbiKind} {vs : List Value}
    (sound : ∀ k v raw, encode k v = some raw → PhysicalValueRel w k raw v)
    (complete : ∀ k v, (∃ raw, PhysicalValueRel w k raw v) → ∃ raw, encode k v = some raw) :
    (∃ inputs, encodeStack? encode ks vs = some inputs) ↔
    (∃ inputs : List Wasm.Value, ConstructorArgumentsRelated w ks inputs.reverse vs) := by
  constructor
  · rintro ⟨inputs, encoded⟩
    exact ⟨inputs, (encodeStack?_sound sound encoded).1⟩
  · rintro ⟨inputs, related⟩
    exact encodeStack?_of_related complete related

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
