import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTableProbes

/-!
# The Wasm32 host answers at the compiled signatures

The proof in `PrimitiveHost` lets a host run out of memory or refuse together
with the source. These runs show real answers: every entry is called on words in
a small memory, and the word it returns decodes to the result in the source.
-/

namespace Fir.Compiler.PrimitiveHostProbes

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Compiler.InventoryProbes Fir.Wasm.Concrete

/-- The heap of `PrimitiveTableProbes` in memory, with its three addresses. -/
def image : Except ConcreteError (MemoryState × Array Word32) :=
  PrimitiveTableProbes.heap.foldlM (init := (.initial, #[])) fun (s, as) c => do
    let (s, a) ← allocateLeaf s c.object
    return (s, as.push a)

def word (as : Array Word32) : Value .bits32 → Option ConcreteValue
  | .object (.heap l) => as[l]?.map .word32
  | .object (.tagged n p) => some (.word32 (.encodeImmediate n p))
  | .erased => some (.word32 .zero)
  | .scalar x => some (lane x)

def same : Content → Content → Bool
  | .erased, .erased => true
  | .scalar x, .scalar y => x == y
  | .tagged n _, .tagged k _ => n == k
  | .leaf x, .leaf y => x == y
  | _, _ => false

/-- Call both sides. The answer says whether the target allocated. -/
def call (sig : LCNF.Signature .impure) (args : Array (Value .bits32)) : Except String Bool := do
  let decl : Spec.Decl := { sig with value := .extern ⟨[]⟩, inlineAttr? := none }
  let m : Spec.Module := { program := { decls := #[decl] }, metaOf := fun _ => {} }
  let some result := ImpureType.ofExpr? sig.type | throw "no result type"
  let .ok (s, as) := image | throw "no memory image"
  let some words := args.mapM (word as) | throw "no words"
  let q : Request .bits32 :=
    { name := sig.name, params := sig.params, result, args, publicIO := false, attr := ⟨[]⟩ }
  match scalarPrimitives.meaning q PrimitiveTableProbes.heap 0, leafHost m scalarTable sig.name words s 0 with
  | .ok v h .., .ok x t _ none =>
    let (some expected, some found) := (content h v, decode t result x) | throw "no content"
    unless same expected found do throw "different results"
    return s.heapCursor < t.heapCursor
  | .refuse r, _ | _, .refuse r => throw r
  | _, _ => throw "no answer"

run_cmd Elab.Command.liftCoreM do
  let mut answered : Nat := 0
  for name in inventory do
    if (leafTable name).isNone then continue
    let some sig ← LCNF.getImpureSignature? name | throwError "{name}: no signature"
    let some args := sig.params.mapIdxM fun i p => do
      PrimitiveTableProbes.sample name i (← ImpureType.ofExpr? p.type) | throwError "{name}: no sample"
    match call sig args with
    | .ok _ => answered := answered + 1
    | .error e => throwError "{name}: {e}"
  unless answered == 118 do throwError "{answered} answered"
  -- A result that needs a new object: 3 ^ 100.
  let some pow ← LCNF.getImpureSignature? ``Nat.pow | throwError "no signature"
  match call pow #[.object (.tagged 3 (by decide)), .object (.tagged 100 (by decide))] with
  | .ok true => pure ()
  | .ok false => throwError "Nat.pow: no allocation"
  | .error e => throwError "Nat.pow: {e}"

end Fir.Compiler.PrimitiveHostProbes
