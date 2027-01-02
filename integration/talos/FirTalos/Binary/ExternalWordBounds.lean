module

public import FirTalos.Binary.ExternalWordLimits
public import FirTalos.Binary.ExternalWordImports
public import FirTalos.Binary.ExternalWordPhysical
public import FirTalos.Binary.ExternalBoundedContract

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords
open Lean (Name)
open Fir.LeanIR Fir.Wasm FirTalos.Linking FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.LinkerFixedWidth
open FirTalos.Binary.LinkerFixedWidth (uint8PureDecls uint16PureDecls)

private theorem decode_small {t : Option ImpureType} {k : ScalarType}
    (eq : t.bind impureTypeToAbiKind? = kind k) : t = some (.scalar k) := by
  cases t with
  | none => cases k <;> simp [kind, impureTypeToAbiKind?] at eq
  | some t =>
    cases t with
    | scalar t => cases t <;> cases k <;> first | rfl | simp [kind, impureTypeToAbiKind?] at eq
    | _ => cases k <;> simp [kind, impureTypeToAbiKind?] at eq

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
