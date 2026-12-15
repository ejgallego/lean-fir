import FirBlueprint.Targets.ObjectBoundaryValues

/-! Physical distinctness between any tagged-value word (immediate or promoted,
with no payload bound) and a mapped heap-cell address in both live and consumed
closure states, at both `.tobject` and `.tagged` ABI kinds. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem word32_eq_of_i32_eq {left right : Word32}
    (h : Wasm.Value.i32 (UInt32.ofNat left.value) = Wasm.Value.i32 (UInt32.ofNat right.value)) :
    left = right := by
  have hU32 : UInt32.ofNat left.value = UInt32.ofNat right.value := Wasm.Value.i32.inj h
  have hWord := congrArg Word32.ofUInt32 hU32
  simpa only [Word32.ofUInt32_ofNat_value] using hWord

/-- Under any well-formed refinement witness `w`, a physical `i32` word related
to a semantic tagged value `.object (.tagged tag)` at `kind flag` (either
`.tobject` or `.tagged`, with no payload bound on `tag`) is distinct from every
heap address mapped to a semantic location `loc`. -/
theorem tagged_word_ne_mapped_location
    {w : RefinementWitness} {loc : Location} {flag : Bool}
    {addr word : Word32} {tag : UInt64}
    (valid : w.WellFormed)
    (mapped : w.locations.lookup? loc = some addr)
    (related : PhysicalValueRel w (kind flag) (.i32 (UInt32.ofNat word.value))
      (.object (.tagged tag))) :
    word ≠ addr := by
  obtain ⟨word', vEq, taggedRel⟩ :=
    (physicalValueRel_tagged_iff_word32 w flag tag (.i32 (UInt32.ofNat word.value))).mp related
  have hWord : word = word' := word32_eq_of_i32_eq vEq
  subst hWord
  cases taggedRel with
  | immediate _ fits =>
      intro hEq
      have hHeap : addr.classify = .heap := valid.locationHeap loc addr mapped
      have hImm : addr.classify = .immediate := by
        rw [← hEq]
        exact Word32.classify_encodeImmediate tag.toNat fits
      rw [hImm] at hHeap
      cases hHeap
  | promoted found =>
      exact Ne.symm (valid.locationPromotionDisjoint loc tag addr word mapped found)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
