import Lean.Elab.Command
import Fir.LeanIR.Interpreter
import Fir.Compiler.LCNF
import Fir.Wasm.Emit.ClosureDispatch
import Fir.Wasm.Emit.Manifest
import Fir.Wasm.Emit.ResidentLinker

/-!
# A callback with an observable in-place update

The second use must preserve the first answer. Capture the real compiler output
and emit each variant twice, once with host imports and once fully linked.
-/

open Lean Lean.Elab.Command Fir.Wasm Fir.LeanIR.Impure

namespace FirOwnershipProbe

structure Pair where
  a : Nat
  b : Nat

@[noinline] def setA (p : Pair) (k : Nat) : Pair := { p with a := k }
@[noinline, nospecialize] def once (f : Nat → Pair) : Pair := f 1
@[noinline, nospecialize] def twice (f : Nat → Pair) : Pair × Pair := (f 1, f 2)

@[noinline] def directCapture (x : Nat) : Pair := once (setA ⟨0, x⟩)
@[noinline] def retainedCapture (x : Nat) : Pair × Pair := twice (setA ⟨0, x⟩)
@[noinline] def getDirect (x : Nat) : Nat := (directCapture x).a
@[noinline] def getFirst (x : Nat) : Nat := (retainedCapture x).1.a
@[noinline] def getSecond (x : Nat) : Nat := (retainedCapture x).2.a

private def capture (dest : System.FilePath) (name : Name) (deps : Array Name)
    (expected : Nat) : CommandElabM Unit := do
  let a ← liftCoreM <| Fir.Compiler.Lcnf.compileEntry name deps
  let args := #[Value.object (.tagged 41)]
  let .done obs := runProgram 160 rejectExternals a.program name args
    | throwError "{name} exhausted source fuel"
  unless obs.outcome == .returned (.object (.tagged expected.toUInt64)) do
    throwError "{name} unexpected source outcome {repr obs.outcome}"
  let roots := Emit.ClosureDispatch.partialApplicationTargets a.program
  for filtered in [false, true] do
    let id := name.toString ++ if filtered then "-filtered" else "-ordinary"
    let .ok sm := if filtered then lowerSupportedWithClosureTargets a.program roots
        else lowerSupported a.program | throwError "{id} failed to lower"
    let .ok bytes := Emit.encode sm | throwError "{id} failed to encode"
    let .ok desc := Emit.Manifest.artifactJson id name name sm args
      | throwError "{id} failed to emit the manifest"
    let policy := Emit.ResidentLinker.closedApplicationAvailablePolicy sm #[name]
    let .ok linked := Emit.ResidentLinker.linkModule policy sm
      | throwError "{id} failed to link resident helpers"
    unless linked.imports.isEmpty do throwError "{id} linked imports remain"
    let .ok resident := Emit.encode linked | throwError "{id} failed to encode linked module"
    IO.FS.writeBinFile (dest / (id ++ ".wasm")) bytes
    IO.FS.writeFile (dest / (id ++ ".json")) desc.compress
    IO.FS.writeBinFile (dest / (id ++ ".linked.wasm")) resident
    IO.FS.writeFile (dest / (id ++ ".expected")) (toString expected)

run_cmd do
  if let some path ← IO.getEnv "FIR_OWNERSHIP_OUT" then
    let dest := System.FilePath.mk path
    IO.FS.createDirAll dest
    capture dest ``getDirect #[``directCapture, ``once, ``setA] (getDirect 41)
    capture dest ``getFirst #[``retainedCapture, ``twice, ``setA] (getFirst 41)
    capture dest ``getSecond #[``retainedCapture, ``twice, ``setA] (getSecond 41)

end FirOwnershipProbe
