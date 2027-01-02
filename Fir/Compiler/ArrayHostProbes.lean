module

public import Fir.Compiler.ArrayHost
public import Fir.Compiler.PrimitiveHostProbes
meta import Fir.Compiler.ArrayHost
meta import Fir.Compiler.PrimitiveHostProbes

/-!
# Array reads at the compiled signatures

Every array read runs on both sides, on the array `#["abc", 7]` in a small
memory. Each must answer and return the same thing. The reads that check the
index also run out of bounds: they return the default and report the message.
-/

@[expose] public section

namespace Fir.Compiler.ArrayHostProbes

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.InventoryProbes Fir.Wasm.Concrete
open Fir.Compiler.PrimitiveHostProbes (word same)

def seven : Value .bits32 := .object (.tagged 7 (by decide))

/-- A string, an array that holds it, and another string as the default. -/
def heap : Heap .bits32 :=
  #[{ object := .string "abc" }, { object := .array #[.object (.heap 0), seven] },
    { object := .string "default" }]

def image : Except ConcreteError (MemoryState × Array Word32) := do
  let (s, text) ← allocateString .initial "abc"
  let (s, array) ← allocateResidentArray s #[text, .encodeImmediate 7 (by decide)] 2
  let (s, dflt) ← allocateString s "default"
  return (s, #[text, array, dflt])

/-- The arguments of the real signature: a proof is erased, like the type. -/
def arguments (f : Name) (index : Nat) (types : Array ImpureType) : Option (Array (Value .bits32)) :=
  let bang := f == `Array.get!Internal || f == `Array.get!InternalBorrowed
  types.mapIdxM fun i t => match t with
    | .erased => some .erased
    | .object => some (.object (.heap 1))
    | .scalar .usize => some (.scalar (.usize (.ofNat 32 index)))
    | .tobject =>
      if bang && i == 1 then some (.object (.heap 2))
      else if p : index ≤ WordSize.bits32.maxTaggedPayload then some (.object (.tagged index p)) else none
    | _ => none

/-- Call both sides and compare. The answer is the common report. -/
def call (sig : LCNF.Signature .impure) (index : Nat) : Except String (Option String) := do
  let decl : Spec.Decl := { sig with value := .extern ⟨[]⟩, inlineAttr? := none }
  let mode := resultModeFor sig.name
  let m : Spec.Module := { program := { decls := #[decl] }, metaOf := fun _ => { resultMode := mode } }
  let some result := ImpureType.ofExpr? sig.type | throw "no result type"
  let some types := sig.params.mapM fun p => ImpureType.ofExpr? p.type | throw "no parameter type"
  let some args := arguments sig.name index types | throw "no arguments"
  let .ok (s, as) := image | throw "no memory image"
  let some words := args.mapM (word as) | throw "no words"
  let q : Request .bits32 :=
    { name := sig.name, params := sig.params, result, args, publicIO := false, attr := ⟨[]⟩, resultMode := mode }
  match tablePrimitives.meaning q heap 0, tableHost m sig.name words s 0 with
  | .ok v h _ r, .ok x t _ e =>
    let (some expected, some found) := (content h v, decode t result x) | throw "no content"
    unless same expected found do throw "different results"
    match r, e with
    | none, none => return none
    | some a, some (.report b) => if a == b then return a else throw "different reports"
    | _, _ => throw "a report on one side only"
  | .refuse a, .refuse b => throw s!"refused: {a}, {b}"
  | _, _ => throw "no answer"

run_cmd Elab.Command.liftCoreM do
  let mut answered : Nat := 0
  for name in inventory do
    unless isArrayRead name do continue
    let some sig ← LCNF.getImpureSignature? name | throwError "{name}: no signature"
    for index in [0, 1] do
      match call sig index with
      | .ok none => pure ()
      | .ok (some r) => throwError "{name}: report {r} in bounds"
      | .error e => throwError "{name}: {e}"
    match readOp name, call sig 2 with
    | some (.bang _), .ok (some "Error: index out of bounds") => pure ()
    | some (.get _), .error _ | some .size, .ok none | some .usize, .ok none => pure ()
    | _, _ => throwError "{name}: wrong answer out of bounds"
    answered := answered + 1
  unless answered == 8 do throwError "{answered} array reads"

end Fir.Compiler.ArrayHostProbes
