import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.InputEncode
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open ObjectBoundary.Shape

/-- Values that need no caller-owned source location. Large tags may
still require concrete storage. -/
def Portable : Value → Prop
  | .object (.heap _) | .reuseToken (some _) => False
  | _ => True

/-- Independent embedding charges one promoted cell per large tag. -/
def argumentBytes : Value → Nat
  | .object (.tagged n) => tagBytes n
  | _ => 0

/-- Total space for argument preparation before the body begins. -/
def rowBytes (values : List Value) : Nat := (values.map argumentBytes).sum

/-- Encode a single parameter without borrowing a source location.
The object branch uses the production tag encoder. All other lanes
use the same bit-preserving conversion as fresh entry. -/
def embedLane? (heap : MemoryState) (k : AbiKind) (v : Value) :
    Option (MemoryState × Wasm.Value) :=
  match k, v with
  | .tagged, .object (.tagged n)
  | .tobject, .object (.tagged n) =>
    match encodeTagged heap n with
    | .ok (next, x) => some (next, physicalOfLane (.word32 x))
    | .error _ => none
  | k, v => (basicLane? k v).map fun lane => (heap, physicalOfLane lane)

/-- Process source arguments from left to right. The accumulator is
already in Wasm stack order and may contain a caller suffix. -/
def embedRow? (heap : MemoryState) (ks : List AbiKind) (vs : List Value)
    (tail : List Wasm.Value) : Option (MemoryState × List Wasm.Value) :=
  match ks, vs with
  | [], [] => some (heap, tail)
  | k :: ks, v :: vs => do
    let (next, x) ← embedLane? heap k v
    embedRow? next ks vs (x :: tail)
  | _, _ => none

/-- Select the parameter layout using the compiler's own classifier. -/
def embedInputs? (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (args : Array Value) (initial : MemoryState) :
    Option (MemoryState × List Wasm.Value) := do
  let ks ← declarationParameterKinds? program decl
  embedRow? initial ks.toList args.toList []

theorem rowBytes_cons (v : Value) (vs : List Value) :
    rowBytes (v :: vs) = argumentBytes v + rowBytes vs := by simp [rowBytes]

/-- Encoding does not inspect the caller's stack. -/
theorem embedRow?_suffix (heap : MemoryState) (ks : List AbiKind) (vs : List Value)
    (tail : List Wasm.Value) :
    embedRow? heap ks vs tail =
      (embedRow? heap ks vs []).map fun r => (r.1, r.2 ++ tail) := by
  induction ks generalizing heap vs tail with
  | nil => cases vs <;> rfl
  | cons k ks ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [embedRow?]
      cases h : embedLane? heap k v with
      | none => rfl
      | some pair =>
        obtain ⟨mid, x⟩ := pair
        change embedRow? mid ks vs (x :: tail) =
          (embedRow? mid ks vs [x]).map _
        rw [ih mid vs (x :: tail), ih mid vs [x]]
        cases embedRow? mid ks vs [] <;> simp

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
