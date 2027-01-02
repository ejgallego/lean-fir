module

public import Fir.Compiler.InventoryProbes
public import Fir.Compiler.OwnedArguments
meta import Fir.Compiler.InventoryProbes
meta import Fir.Compiler.OwnedArguments

/-!
# The primitive table fits the compiled signatures

For every entry this module takes the signature from Lean's own pipeline and
calls the primitive on sample arguments of that signature. A wrong number of
arguments, a wrong width or a wrong result type gives a refusal.
-/

@[expose] public section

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

/-- Known omissions from the *leaf* table. Some have separate, stateful
semantics. Libm is linked separately. Keep the outstanding names explicit so
a new omission cannot be hidden by adding an unrelated entry. -/
def outsideLeaf : Array Name := clientDeclarations ++ #[
  `Float.sin, `Float.cos, `Float.acos,
  `Float.atan2, `Float.cbrt, `Float.log2,
  `getObjTagNat, `Array.size, `Array.get!InternalBorrowed,
  `Array.emptyWithCapacity, `Array.mkEmpty, `Array.getInternalBorrowed,
  `Array.push, `Array.get!Internal, `Array.usize,
  `Array.ugetBorrowed, `Array.uget, `Array.uset,
  `Array.replicate, `Array.pop, `Array.getInternal,
  `Array.set, `Array.set!, `Array.swap,
  `Array.mk, `Array.toList, `ByteArray.emptyWithCapacity, `ByteArray.copySlice,
  `ByteArray.mk, `ByteArray.push,
  `String.Internal.pushn, `String.Internal.append, `String.Internal.length,
  `String.Internal.posOf, `String.Internal.offsetOfPos, `String.Internal.extract,
  `String.Internal.next, `String.append, `String.push,
  `String.Pos.next, `String.ofList, `String.extract,
  `String.Internal.contains, `String.Slice.Pattern.Internal.memcmpStr, `String.hash,
  `mixHash, `Lean.Name.beq, `panicCore]

/-- Include calls outside the coverage promise. A successful compilation
still has to refine the source. -/
def retained := Fir.Wasm.Emit.ResidentLinker.closedApplicationExternalDeclarations

def tested := retained.filter fun n => !outsideLeaf.contains n

run_cmd Elab.Command.liftCoreM do
  for name in outsideLeaf do
    unless retained.contains name && (leafTable name).isNone do
      throwError "{name}: stale exception to private primitive testing"
  for name in tested do
    unless (leafTable name).isSome do
      throwError "{name}: retained without a private primitive meaning"
    let some sig ← LCNF.getImpureSignature? name | throwError "{name}: no signature"
    match call sig with
    | some (.ok ..) => pure ()
    | some (.refuse s) => throwError "{name}: {s}"
    | _ => throwError "{name}: no sample call"

example : platformNumBits .bits32 [.tagged 0 (by decide)] = some (.tagged 32 (by decide)) := rfl
example : platformNumBits .bits64 [.tagged 0 (by decide)] = some (.tagged 64 (by decide)) := rfl

/- Exercise the full private dispatch on Unit with the pipeline signature. -/
run_cmd Elab.Command.liftCoreM do
  let some sig ← LCNF.getImpureSignature? `System.Platform.getNumBits | throwError "no platform signature"
  let some result := ImpureType.ofExpr? sig.type | throwError "no platform result"
  let req : Request .bits32 :=
    { name := sig.name, params := sig.params, result, args := #[.object (.tagged 0 (by decide))]
      publicIO := false, attr := ⟨[]⟩ }
  match callPrimitives.meaning req #[] 7 with
  | .ok (.object (.tagged 32 _)) #[] 7 none => pure ()
  | _ => throwError "getNumBits must return tagged 32 without effects"

end Fir.Compiler.PrimitiveTableProbes
