import FirBlueprint.Targets.ExportResult
import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.ObjectBoundaryValues
import FirBlueprint.Targets.PairPhysicalAnswer

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Unconditional consequences of `RefinedReturnPost (pair a b).consumed
(pair a b).answer (kind flag) tail store stack` for either result kind
(`.tobject` or `.tagged`): clear host failure, a single `i32` word pushed onto
`tail` that decodes via `readTag` to `b`, and an exact dichotomy between the
unique 31-bit immediate encoding and a live promoted-tag heap object. -/
theorem refinedReturnPost_pair_answer
    (a b : UInt64) (flag : Bool) {tail : List Wasm.Value}
    {store : Wasm.Store Host} {stack : List Wasm.Value}
    (post : RefinedReturnPost (pair a b).consumed (pair a b).answer (kind flag) tail store stack) :
    store.host.failure? = none ∧
      ∃ word : Word32,
        stack = .i32 (UInt32.ofNat word.value) :: tail ∧
        readTag store.host.runtime.heap word = .ok b ∧
        ((word.value = b.toNat * 2 + 1 ∧ b.toNat ≤ maxImmediatePayload) ∨
          (word.classify = .heap ∧
            ∃ header,
              store.host.runtime.heap.readLiveHeader word = .ok header ∧
              header.isPromotedTag = true)) := by
  obtain ⟨_, _, related, clear, repr, rfl⟩ := post
  exact (pair a b).refinedReturnPost_answer
    ((represented_return_iff related clear repr).mpr (semanticValueAtAbi_tagged false b))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
