module

public import FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation
public import Batteries.Tactic.OpenPrivate
import all Fir.Wasm.Emit.TailCall
import all FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.RuntimeDecrementAdapt

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRelease
open FirTalos.DecrementPass
open private functionBodyFallsThrough_of_checked from Fir.Wasm.Emit.TailCall
open Fir.Wasm.Emit.TailCall (functionBodyFallsThrough)
open private checkInstructions_spec from FirTalos.Binary.RuntimeDecrementAdapt.ReleaseValidation

/-- A specialized body has exactly the same symbolic exit stack. The
original signature table suffices because specialization removes calls. -/
theorem noFall_specialize {m : Fir.Wasm.Module} {f : Function}
    (valid : validateModule m = .ok ()) (member : f ∈ m.functions.toList)
    (original : functionBodyFallsThrough f = false) :
    functionBodyFallsThrough (specializeCheckedDecrementFunction f) = false := by
  obtain ⟨_, _, fl, checkedBody, _, _⟩ :=
    validateFunction_facts (validateFunction_ok_of_validateModule m f valid member)
  let g := specializeCheckedDecrementFunction f
  have after : checkInstructions (validationContext m.checkIndex m g)
      (some []) g.body = .ok fl := by
    refine checkInstructions_spec (ctx := validationContext m.checkIndex m f)
      (ctx' := validationContext m.checkIndex m g)
      rfl rfl rfl (fun _ => rfl) rfl rfl ?_
      (spec_specialize (Fir.Wasm.Emit.ResidentRelease.droppableKinds f) f.body) (fun _ _ => rfl) checkedBody
    intro a o sig found
    change m.checkIndex.callSignature? (checked a o) = some sig at found
    rw [FirTalos.Renaming.checkIndex_signature] at found
    simp only [Fir.Wasm.Module.callSignature?] at found
    split at found
    · exact (Option.some.inj found).symm
    · cases found
  exact (functionBodyFallsThrough_of_checked after).trans
    ((functionBodyFallsThrough_of_checked checkedBody).symm.trans original)

end FirTalos.Binary.RuntimeDecrementAdapt
