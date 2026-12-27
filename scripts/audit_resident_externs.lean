import Fir.Compiler.ContractProbes
import Fir.Wasm.Emit.ResidentLibm

/-!
Sample one source call per retained external. Report source acceptance, the
Wasm fragment, binary coverage policy and actual linker behavior independently.
See docs/compiler-failure-patterns.md for the engine check and limitations.
-/

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit ResidentLinker
open Lean.Compiler.LCNF.ImpureType

private def probeType (k : AbiKind) : Option Expr :=
  [object, tagged, tobject, erased, uint8, uint16, uint32, uint64, usize, float32, float].find?
    fun t => (abiKind? t).toOption == some (some k)

def main : IO Unit := do
  let dir : System.FilePath := ".deps/resident-audit"
  IO.FS.createDirAll dir
  let mut rows := "provider\tname\taccepted\tfragment\tresident\tresult\timports\tvalid\tbytes\tdiagnostic\n"
  for name in closedApplicationExternalDeclarations do
    let provider := if ExternalRuntime.coreScalarDeclarations.contains name then "core"
      else if ExternalRuntime.compiledDeclarations.contains name then "libm" else "resident"
    let sig? := (residentSignature? name).orElse fun _ =>
      (ResidentFloat.expectedSignature? name).orElse fun _ => ResidentLibm.signature name
    let some sig := sig? | throw (IO.userError s!"{name} has no probe signature")
    let [t] := sig.results.toList | throw (IO.userError s!"{name} requires a new result fixture")
    let some args := sig.params.toList.mapM probeType | throw (IO.userError s!"{name} inputs")
    let some out := probeType t | throw (IO.userError s!"{name} result")
    let p := Fir.Compiler.ContractProbes.externCall name args out
    let .ok i := externalImport p.decls[1]! | throw (IO.userError s!"{name} has no extern")
    unless i.signature == sig do throw (IO.userError s!"{name} did not round-trip its signature")
    let accepted := (Spec.checkTier1Ownership .bits32 (Spec.Module.ofProgram p) `zero).isOk
    let row := s!"{provider}\t{name}\t{accepted}\t{supportedProgram p}\t{residentExtern p.decls[1]!}"
    let result ← match compileBinaryArtifact p #[`zero] with
    | .error msg => pure ("error\t\t\t\t" ++ (msg.replace "\n" " ").replace "\t" " ")
    | .ok art => do
      IO.FS.writeBinFile (dir / (name.toString ++ ".wasm")) art.bytes
      pure s!"ok\t{art.linked.imports.size}\t{(validateModule art.linked).isOk}\t{art.bytes.size}\t"
    rows := rows ++ row ++ "\t" ++ result ++ "\n"
  IO.FS.writeFile (dir / "results.tsv") rows
  IO.println s!"Wrote {closedApplicationExternalDeclarations.size} probes to {dir}/results.tsv"
