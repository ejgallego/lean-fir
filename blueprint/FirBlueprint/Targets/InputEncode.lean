import FirBlueprint.Targets.InputReference
import FirBlueprint.Targets.InputScalar
import FirBlueprint.Targets.InputStack

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Encode an argument using only the supplied witness. No allocation or
promotion is attempted. For a promoted tag the chosen address need not
be the only address denoting the payload. -/
def encodeInput? (w : RefinementWitness) : AbiKind → Value → Option Wasm.Value
  | .object, .object (.heap l)
  | .reuseToken, .reuseToken (some l) =>
      (w.locations.lookup? l).map fun a => physicalOfLane (.word32 a)
  | .tagged, .object (.tagged n) =>
      (encodeRef? w (.tagged n)).map fun a => physicalOfLane (.word32 a)
  | .tobject, .object ref =>
      (encodeRef? w ref).map fun a => physicalOfLane (.word32 a)
  | k, v => (basicLane? k v).map physicalOfLane

variable {w : RefinementWitness} {k : AbiKind} {v : Value}

/-- Every selected word has the requested semantic value and ABI. -/
theorem encodeInput?_sound {raw : Wasm.Value} (eq : encodeInput? w k v = some raw) :
    PhysicalValueRel w k raw v := by
  unfold encodeInput? at eq
  split at eq <;> obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp eq
  · exact .word32 (.object (.mapped found))
  · exact .word32 (.reuseSome (.mapped found))
  · cases encodeRef?_sound found with
    | tagged rel => exact .word32 (.tagged rel)
  · exact .word32 (.tobject (encodeRef?_sound found))
  · exact physicalOfLane_related (basicLane?_sound found)

/-- The encoder is total on the domain of the physical relation.
Completeness concerns existence and allows another related address. -/
theorem encodeInput?_exists_iff :
    (∃ raw, encodeInput? w k v = some raw) ↔ (∃ raw, PhysicalValueRel w k raw v) := by
  constructor
  · rintro ⟨raw, eq⟩
    exact ⟨raw, encodeInput?_sound eq⟩
  rintro ⟨raw, rel⟩
  obtain ⟨lane, _, related⟩ := decodePhysicalLane_of_related rel
  cases related with
  | object heap | reuseSome heap =>
    cases heap with
    | mapped found => simp [encodeInput?, found]
  | tagged tag =>
    obtain ⟨a, found⟩ := (encodeRef?_exists_iff _ _).mpr ⟨_, .tagged tag⟩
    simp [encodeInput?, found]
  | tobject obj =>
    obtain ⟨a, found⟩ := (encodeRef?_exists_iff _ _).mpr ⟨_, obj⟩
    simp [encodeInput?, found]
  | _ => exact ⟨_, rfl⟩

/-- The input compiler succeeds precisely when an entire parameter row
is representable, including the arity check and Wasm stack order. -/
theorem inputs_exist_iff {ks : List AbiKind} {vs : List Value} :
    (∃ inputs, encodeStack? (encodeInput? w) ks vs = some inputs) ↔
      ∃ inputs : List Wasm.Value, ConstructorArgumentsRelated w ks inputs.reverse vs :=
  encodeStack?_exists_iff (fun _ _ _ => encodeInput?_sound)
    (fun _ _ => encodeInput?_exists_iff.mpr)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
