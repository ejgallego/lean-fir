import Fir.Compiler.FloatProbes
import Fir.Wasm.Emit.BitExactFloat

/-! Compile each real private call with an integer transport facade. -/

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.FloatProbes Fir.Wasm

private def bits : S → CoreM UInt64
  | .float u | .uint64 u => pure u
  | .uint8 u => pure u.toUInt64
  | _ => throwError "unexpected float trial lane"

run_cmd Elab.Command.liftCoreM do
  let dir : System.FilePath := ".deps/float-bits"
  IO.FS.createDirAll dir
  let mut rows := ""
  for op in FloatPrimitives.all do
    let m ← wrapper op
    let name := op.entry.name.toString
    let .ok art := compileBinaryArtifact m.program #[`caller] | throwError "{name}: compile"
    let .ok fac := Emit.BitExactFloat.install art.linked (Symbol.binaryName `caller)
      | throwError "{name}: transport"
    let .ok bytes := Emit.encode fac | throwError "{name}: encode"
    IO.FS.writeBinFile (dir / (name ++ ".wasm")) bytes
    for (args, _) in trials op do
      let some result := sourceResult m args | throwError "{name}: source"
      let words ← args.toList.mapM bits
      rows := rows ++ s!"{name} {← bits result} {String.intercalate " " (words.map toString)}\n"
  IO.FS.writeFile (dir / "results") rows
