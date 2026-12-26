import FirTalos.Binary.ExternalWordLimits
import FirTalos.Binary.ExternalWordImports
import FirTalos.Binary.ExternalWordPhysical
import FirTalos.Binary.ExternalBoundedContract

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords
open Lean (Name)
open Fir.LeanIR Fir.Wasm FirTalos.Linking FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.LinkerFixedWidth
open private uint8PureDecls uint16PureDecls from FirTalos.Binary.LinkerFixedWidth

private theorem decode_small {t : Option ImpureType} {k : ScalarType}
    (eq : t.bind impureTypeToAbiKind? = kind k) : t = some (.scalar k) := by
  cases t with
  | none => cases k <;> contradiction
  | some t =>
    cases t with
    | scalar t => cases t <;> cases k <;> first | rfl | contradiction
    | _ => cases k <;> contradiction

theorem TypedWords.bounds {m : Spec.Module} (typed : TypedWords m) :
    DeclaredBounds m narrowLimit := by
  intro n d found attr ext k bounded p mem
  obtain ⟨supp, _, sig⟩ := typed n d found attr ext
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (emittedHelper_isSome supp.1)
  have tag := List.mem_map_of_mem
    (f := fun x : Spec.Param => (ImpureType.ofExpr? x.type).bind impureTypeToAbiKind?)
    (Array.mem_toList_iff.mpr mem)
  rw [(sig f hf).1] at tag
  obtain ⟨byte, short⟩ := narrow_params supp.1 hf _ tag
  unfold narrowLimit at bounded
  split at bounded
  · next yes =>
      cases bounded
      exact .inl ⟨decode_small (k := .uint8) (byte yes), Nat.le_refl _⟩
  · next no =>
      split at bounded
      · next yes =>
          cases bounded
          exact .inr ⟨decode_small (k := .uint16) (short (Bool.eq_false_iff.mpr no) yes), Nat.le_refl _⟩
      · cases bounded

end FirTalos.Binary.ExternalWords
