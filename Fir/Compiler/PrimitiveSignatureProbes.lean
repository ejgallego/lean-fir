module

public import Fir.Compiler.InventoryProbes
public import Fir.Compiler.PrimitiveSignatures
meta import Fir.Compiler.InventoryProbes
meta import Fir.Compiler.PrimitiveSignatures

/-! Compare the declared type and ownership to Lean's own impure signature.
Changing one ownership flag must be observable even when the ABI is unchanged. -/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.PrimitiveSignatures
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit

run_cmd Elab.Command.liftCoreM do
  for r in rows do
    let some sig ← LCNF.getImpureSignature? r.name | throwError "{r.name}: no impure signature"
    let d := InventoryProbes.callee sig
    unless r.Matches d do
      throwError "{r.name}: expected {repr r.expected} → {repr r.result}, got \
        {repr (Spec.RC.signature d.params.toList)} → {repr (ImpureType.ofExpr? d.type)}"
    let m := Spec.Module.ofProgram (InventoryProbes.singleCall sig) (fun _ => {publicIO := false})
    unless (declared? m r).isSome do throwError "{r.name}: generated caller lacks its declared signature"
    let .ok i := externalImport d | throwError "{r.name}: lowering failed"
    unless i.signature == r.abi && ResidentLinker.implements r.name r.abi do
      throwError "{r.name}: ABI projection disagrees with lowering or resident implementation"
    if let some ts := Spec.argTypes .bits32 r.name then
      unless ts.length == r.params.length do
        throwError "{r.name}: argument condition has wrong arity"
    if r.result == .tagged then
      let wide := { d with type := LCNF.ImpureType.tobject }
      if r.Matches wide then throwError "{r.name}: accepted a general object result instead of a tag"
    for j in [:d.params.size] do
      let changed := { d with params := d.params.modify j fun p => {p with borrow := !p.borrow} }
      let bad := Spec.Module.ofProgram ⟨#[changed]⟩ (fun _ => {publicIO := false})
      if (declared? bad r).isSome then throwError "{r.name}: did not detect borrow change on argument {j}"
      let .ok alt := externalImport changed | throwError "{r.name}: changed signature did not lower"
      unless alt.signature == i.signature do throwError "{r.name}: borrow flag changed the ABI"

end Fir.Compiler.PrimitiveSignatures
