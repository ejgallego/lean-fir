import FirTalos.Binary.LinkerFixedWidth
import FirTalos.Binary.ExternalArgumentBounds

set_option autoImplicit false
namespace FirTalos.Binary.LinkerFixedWidth
open Lean (Name)
open Fir.Wasm
open private uint8PureDecls uint16PureDecls from FirTalos.Binary.LinkerFixedWidth

private def paramsFit (n : Name) : Bool :=
  match emittedHelper n with
  | none => false
  | some f =>
    if uint8PureDecls.contains n then f.params.toList.all (fun p => p.2 == .uint8)
    else if uint16PureDecls.contains n then f.params.toList.all (fun p => p.2 == .uint16)
    else true

set_option maxHeartbeats 1800000 in
private theorem paramsFit_all {n : Name} (pure : PureFixedWidthExt n) :
    paramsFit n = true := by
  apply pureFixedWidthExt_cases (P := fun n => paramsFit n = true) pure
  all_goals decide +kernel

theorem narrow_params {n : Name} {f : Function} (pure : PureFixedWidthExt n)
    (made : emittedHelper n = some f) (a : Option AbiKind)
    (mem : a ∈ f.params.toList.map (fun p => some p.2)) :
    (uint8PureDecls.contains n = true → a = some .uint8) ∧
    (uint8PureDecls.contains n = false → uint16PureDecls.contains n = true → a = some .uint16) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have fit := paramsFit_all pure
  unfold paramsFit at fit
  rw [made] at fit
  constructor
  · intro eight
    simp only [eight, ↓reduceIte, List.all_eq_true, beq_iff_eq] at fit
    exact congrArg some (fit p hp)
  · intro eight sixteen
    simp only [eight, sixteen, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, beq_iff_eq] at fit
    exact congrArg some (fit p hp)

end FirTalos.Binary.LinkerFixedWidth
