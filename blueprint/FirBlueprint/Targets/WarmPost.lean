import FirBlueprint.Targets.ExportResult
import FirBlueprint.Targets.UnifiedFragmentPreservationCore
import FirBlueprint.Targets.ObjectBoundaryValues
import FirBlueprint.Targets.ObjectReturnKind

/-! Warm post-consumption `RefinedReturnPost` and `readTag` readback for
`ObjectBoundary.Shape` covering arbitrary `UInt64` payloads (both 31-bit
immediates and promoted heap tags) without any immediate-only restriction. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Any physical value related to `.object (.tagged tag)` at `kind flag`
(`.tobject` or `.tagged`) under a live concrete heap relation
`LiveHeapRel heap w rt` is an `i32` carrying a `Word32` that `readTag` decodes
back to `tag`, covering both immediate and promoted-tag representations. -/
theorem physicalValueRel_tagged_readTag
    {heap : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {flag : Bool} {bx : Wasm.Value} {tag : UInt64}
    (live : LiveHeapRel heap w rt)
    (related : PhysicalValueRel w (kind flag) bx (.object (.tagged tag))) :
    ∃ word : Word32,
      bx = .i32 (UInt32.ofNat word.value) ∧ readTag heap word = .ok tag := by
  obtain ⟨word, rfl, taggedRel⟩ :=
    (physicalValueRel_tagged_iff_word32 w flag tag bx).mp related
  exact ⟨word, rfl, live.readTaggedReferenceTag_refines taggedRel⟩

variable (s : Shape)

/-- Warm post-consumption return postcondition and `readTag` readback for
arbitrary `s : Shape`, `a b : UInt64`, and caller stack `tail`: from a
post-consumption `ExecutionState` for `(pair a b).consumed` and any `.tobject`
physical witness `bx` refining `.object (.tagged b)` (immediate or promoted),
`RefinedReturnPost` holds at `kind s.taggedBinder` with `bx :: tail`, and
`readTag` decodes the returned `Word32` back to `b`. -/
theorem warm_post
    {provider : ConcreteExternalImpl} {a b : UInt64}
    {final : Wasm.Store Host} {w : RefinementWitness} {bx : Wasm.Value}
    (tail : List Wasm.Value)
    (consumed : ExecutionState provider (pair a b).consumed final w 0)
    (bxRel : PhysicalValueRel w .tobject bx (.object (.tagged b))) :
    RefinedReturnPost (pair a b).consumed (.object (.tagged b))
      (kind s.taggedBinder) tail final (bx :: tail) ∧
    ∃ word : Word32,
      bx = .i32 (UInt32.ofNat word.value) ∧
      readTag final.host.runtime.heap word = .ok b := by
  refine ⟨?_, physicalValueRel_tagged_readTag (flag := false) consumed.related.heap bxRel⟩
  exact (represented_return_iff consumed.related consumed.clear bxRel).mpr
    (semanticValueAtAbi_tagged s.taggedBinder b)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
