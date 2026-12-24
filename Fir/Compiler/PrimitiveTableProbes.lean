import Fir.Compiler.InventoryProbes
import Fir.Compiler.PrimitiveTable

/-!
# The primitive table fits the compiled signatures

For every entry this module takes the signature from Lean's own pipeline and
calls the primitive on sample arguments of that signature. A wrong number of
arguments, a wrong width or a wrong result type gives a refusal.
-/

namespace Fir.Compiler.PrimitiveTableProbes

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.InventoryProbes

/-- Three live objects: two strings and a byte array. -/
def heap : Heap .bits32 :=
  #[{ object := .string "abc" }, { object := .string "abd" }, { object := .byteArray ⟨#[7, 8]⟩ }]

def sample (f : Name) (i : Nat) : ImpureType → Option (Value .bits32)
  | .object => some (.object (.heap (if f.getPrefix == ``ByteArray then 2 else i % 2)))
  | .tobject | .tagged => some (.object (.tagged 1 (by decide)))
  | .scalar t => some (.scalar (.ofBits 1 t))
  | .erased => some .erased
  | _ => none

def call (sig : LCNF.Signature .impure) : Option (Reply .bits32) := do
  let args ← sig.params.mapIdxM fun i p => do sample sig.name i (← ImpureType.ofExpr? p.type)
  let result ← ImpureType.ofExpr? sig.type
  return scalarPrimitives.meaning
    { name := sig.name, params := sig.params, result, args, publicIO := false, attr := ⟨[]⟩ } heap 0

run_cmd Elab.Command.liftCoreM do
  let mut answered : Nat := 0
  let mut absent : Array Name := #[]
  for name in inventory do
    if (leafTable name).isNone then absent := absent.push name; continue
    let some sig ← LCNF.getImpureSignature? name | throwError "{name}: no signature"
    match call sig with
    | some (.ok ..) => answered := answered + 1
    | some (.refuse s) => throwError "{name}: {s}"
    | _ => throwError "{name}: no sample call"
  unless answered == 118 do throwError "{answered} answered; without an entry: {absent}"

end Fir.Compiler.PrimitiveTableProbes
