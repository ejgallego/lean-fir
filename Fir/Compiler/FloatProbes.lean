module

public import Fir.Compiler.FloatMeaning
public import Fir.Compiler.InventoryProbes
public import Fir.Compiler.PrimitiveHost
meta import Fir.Compiler.FloatMeaning
meta import Fir.Compiler.InventoryProbes
meta import Fir.Compiler.PrimitiveHost

/-!
# Differential checks for private floating-point calls

Use Lean's real impure signatures to build the caller. Compare the return of
the source interpreter with an independent native calculation. The binary
checks reuse these same programs and operands.
-/

public section

set_option autoImplicit false

namespace Fir.Compiler.FloatProbes
open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.FloatPrimitives Fir.Compiler.Primitives

abbrev S := Spec.ScalarValue .bits32

/-- Executable reference only. The primitive table uses no native arithmetic.
The raw-lane operations are also tested with noncanonical NaN payloads. -/
private def expected (op : Op) (a b : UInt64) : S :=
  let x := Float.ofBits a
  let y := Float.ofBits b
  match op with
  | .fromUInt64 => .float a.toFloat.toBits
  | .ofModel | .ofBits => .float a
  | .add => .float (x + y).toBits
  | .sub => .float (x - y).toBits
  | .mul => .float (x * y).toBits
  | .div => .float (x / y).toBits
  | .neg => .float (a ^^^ 0x8000000000000000)
  | .abs => .float (a &&& 0x7fffffffffffffff)
  | .sqrt => .float x.sqrt.toBits
  | .floor => .float x.floor.toBits
  | .round => .float x.round.toBits
  | .beq => .uint8 (if x == y then 1 else 0)
  | .decLt => .uint8 (if x < y then 1 else 0)
  | .decLe => .uint8 (if x ≤ y then 1 else 0)
  | .toUInt64 => .uint64 x.toUInt64

private def pairs : List (UInt64 × UInt64) := [
  (0x3ff0000000000000, 0x4000000000000000), -- 1 and 2, original failure
  (0, 0x8000000000000000), (0x8000000000000000, 0),
  (1, 0x4000000000000000), (0x8000000000000001, 1),
  (0x000fffffffffffff, 1), (0x0010000000000000, 0x3fe0000000000000),
  (0x3fdfffffffffffff, 0x3fe0000000000000), (0xbfdfffffffffffff, 0x3ff0000000000000),
  (0x3fe0000000000000, 0x3fe0000000000000), (0xbfe0000000000000, 0x3ff0000000000000),
  (0x4330000000000001, 0xbff0000000000000), (0xc330000000000001, 0x4000000000000000),
  (0x43efffffffffffff, 0x43f0000000000000), (0x43f0000000000000, 0x3ff0000000000000),
  (0x7fefffffffffffff, 0x4000000000000000),
  (0x7ff0000000000000, 0xfff0000000000000), (0xfff0000000000000, 0),
  (0x7ff0000000000001, 1), (0xfff8123456789abc, 0x7ff8000000000000),
  (0xffffffffffffffff, 0xffffffffffffffff)]

def trials (op : Op) : List (Array S × S) :=
  pairs.map fun (a, b) => ((floatCall a b op.entry.meaning).args, expected op a b)

def wrapper (op : Op) : CoreM Spec.Module := do
  let name := op.entry.name
  let some sig ← LCNF.getImpureSignature? name | throwError "{name}: missing impure signature"
  let m := Spec.Module.ofProgram (InventoryProbes.singleCall sig) (fun _ => {publicIO := false})
  let .ok i := Fir.Wasm.externalImport (InventoryProbes.callee sig) | throwError "{name}: no import"
  unless some i.signature == Fir.Wasm.Emit.ResidentFloat.expectedSignature? name do
    throwError "{name}: lowered signature disagrees with source type"
  if let .error e := Spec.checkTier1Ownership .bits32 m `caller then
    throwError "{name}: {e}"
  return m

def sourceResult (m : Spec.Module) (args : Array S) : Option S :=
  match Spec.atTime m (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
      (Spec.start m `caller (args.map Spec.Value.scalar) {}) 7 with
  | .inl (.terminates tr 0 (.scalar result)) =>
    if (Spec.publicTrace m tr).isEmpty then some result else none
  | _ => none

run_cmd Elab.Command.liftCoreM do
  for op in FloatPrimitives.all do
    let m ← wrapper op
    for (args, want) in trials op do
      let got := sourceResult m args
      unless got == some want do
        throwError "{op.entry.name} {repr args}: got {repr got}, expected {repr want}"

end Fir.Compiler.FloatProbes
