import FirTalos.Binary.AllocOpsPlaced
import FirTalos.HostedBackend

/-!
# Ground export with a resident allocation

The nullary body boxes a UInt32 outside the tagged range. Check the front end,
the two compilers and the structural premises of the placement theorem.
This is a `program-instance` control at the `retain-control` stage.
-/

set_option autoImplicit false
namespace FirTalos.Binary.GroundControl
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Compiler Fir.Compiler.Contract

private def groundBox : ImpureProgram :=
  { decls := #[{
      name := `box_answer
      levelParams := []
      type := LCNF.ImpureType.tobject
      params := #[]
      value := .code (.let {
        fvarId := ⟨`x⟩
        binderName := `x
        type := LCNF.ImpureType.uint32
        value := .lit (.uint32 4294967295)
      } (.let {
        fvarId := ⟨`boxed⟩
        binderName := `boxed
        type := LCNF.ImpureType.tobject
        value := .box LCNF.ImpureType.uint32 ⟨`x⟩
      } (.return ⟨`boxed⟩)))
      inlineAttr? := none
    }] }

private def mod : Fir.LeanIR.Spec.Module :=
  Fir.LeanIR.Spec.Module.ofProgram groundBox (fun _ => { initClass := .simpleGround })

#guard (Fir.LeanIR.Spec.checkTier1Ownership .bits32 mod `box_answer).isOk
#guard (FirTalos.hostedBackend.compile groundBox #[`box_answer]).isOk
#guard match compileBinaryArtifact groundBox #[`box_answer] with
  | .error _ => false
  | .ok art =>
      art.source.initializers == #[`box_answer] &&
      art.source.runtimeOperations.any (fun operation =>
        match operation with | .box _ _ => true | _ => false) &&
      art.source.imports.all (fun imp =>
        match imp.key with
        | .runtime (.box _ _) | .runtime (.cacheSet _ _) => true
        | _ => false) &&
      (Fir.Wasm.Emit.BinaryNames.prepare art.source).functions.all fun f =>
        Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementFunction f == f

end FirTalos.Binary.GroundControl
