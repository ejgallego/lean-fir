import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.ObjectBoundaryKinds

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open ObjectBoundary.Shape

/-- Independent left-to-right row embedding of the `ObjectBoundary` pair
arguments agrees exactly with unshared `prepareTags`, pushing the two encoded
object words in Wasm stack order ahead of any caller suffix. -/
theorem embedRow?_objectBoundary_pair (heap : MemoryState) (a b : UInt64)
    (tail : List Wasm.Value) :
    embedRow? heap [.tobject, .tobject] (ObjectBoundary.pair a b).args.toList tail =
      (ObjectBoundary.Shape.prepareTags heap false a b).toOption.map fun r =>
        (r.1, physicalOfLane (.word32 r.2.2) :: physicalOfLane (.word32 r.2.1) :: tail) := by
  change embedRow? heap [.tobject, .tobject] [.object (.tagged a), .object (.tagged b)] tail = _
  simp only [embedRow?, embedLane?, ObjectBoundary.Shape.prepareTags, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind, Except.bind, pure, Except.pure]
  cases hA : encodeTagged heap a with
  | error e => rfl
  | ok mid =>
    obtain ⟨middle, x⟩ := mid
    dsimp only
    cases hB : encodeTagged middle b with
    | error e => rfl
    | ok done =>
      obtain ⟨final, y⟩ := done
      rfl

/-- Total embedding space for the `ObjectBoundary` pair arguments matches
unshared `inputBytes` for arbitrary immediate or promoted payloads. -/
theorem rowBytes_objectBoundary_pair (a b : UInt64) :
    rowBytes (ObjectBoundary.pair a b).args.toList =
      ObjectBoundary.Shape.inputBytes false a b := by
  change rowBytes [.object (.tagged a), .object (.tagged b)] = _
  simp only [rowBytes, argumentBytes, ObjectBoundary.Shape.inputBytes,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Embedding the `ObjectBoundary.Shape` caller inputs through the compiler's
own parameter classifier matches unshared `prepareTags` across all shapes,
heaps, and arbitrary 64-bit tag payloads. -/
theorem embedInputs?_objectBoundary_caller (s : ObjectBoundary.Shape)
    (a b : UInt64) (heap : MemoryState) :
    embedInputs? s.source s.caller (ObjectBoundary.pair a b).args heap =
      (ObjectBoundary.Shape.prepareTags heap false a b).toOption.map fun r =>
        (r.1, [physicalOfLane (.word32 r.2.2), physicalOfLane (.word32 r.2.1)]) := by
  simp only [embedInputs?, s.caller_declarationParameterKinds?, Bind.bind, Option.bind]
  exact embedRow?_objectBoundary_pair heap a b []

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
