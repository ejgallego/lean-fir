import FirBlueprint.Targets.WarmPost

/-! Concrete `readTag` readback for arbitrary tagged entries in an ordered
argument row related by `ConstructorArgumentsRelated`, together with
preservation under arbitrary witness extension without assuming word
uniqueness. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem constructorArgumentsRelated_getElem?
    {w : RefinementWitness} {ks : List AbiKind} {xs : List Wasm.Value}
    {vs : List Value}
    (row : ConstructorArgumentsRelated w ks xs vs)
    {i : Nat} {v : Value} (hv : vs[i]? = some v) :
    ∃ k x, ks[i]? = some k ∧ xs[i]? = some x ∧ PhysicalValueRel w k x v := by
  induction row generalizing i with
  | nil =>
      simp at hv
  | cons head _ ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
          subst hv
          exact ⟨_, _, rfl, rfl, head⟩
      | succ j =>
          simp only [List.getElem?_cons_succ] at hv ⊢
          exact ih hv

private theorem physicalValueRel_tagged_kind
    {w : RefinementWitness} {k : AbiKind} {x : Wasm.Value} {n : UInt64}
    (rel : PhysicalValueRel w k x (.object (.tagged n))) :
    k = .tobject ∨ k = .tagged := by
  cases rel.semanticValueAtAbi with
  | tagged => exact Or.inr rfl
  | tobject _ => exact Or.inl rfl

/-- Transport an arbitrary ordered argument row across any refinement-witness
extension without changing the physical words or assuming shared word
uniqueness. -/
theorem embedRow_witnessExtension
    {w w' : RefinementWitness}
    {ks : List AbiKind} {xs : List Wasm.Value} {vs : List Value}
    (ext : w.Extends w')
    (row : ConstructorArgumentsRelated w ks xs vs) :
    ConstructorArgumentsRelated w' ks xs vs := by
  induction row with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.witnessExtension ext) ih

/-- Concrete `readTag` readback for any tagged entry in an arbitrary ordered
row related by `ConstructorArgumentsRelated` against a live concrete heap. -/
theorem embedRow_tagged_readTag
    {heap : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {ks : List AbiKind} {xs : List Wasm.Value} {vs : List Value}
    (row : ConstructorArgumentsRelated w ks xs vs)
    (live : LiveHeapRel heap w rt)
    {i : Nat} {n : UInt64}
    (hv : vs[i]? = some (.object (.tagged n))) :
    ∃ k word,
      ks[i]? = some k ∧
      (k = .tobject ∨ k = .tagged) ∧
      xs[i]? = some (.i32 (UInt32.ofNat word.value)) ∧
      readTag heap word = .ok n := by
  obtain ⟨k, x, hk, hx, rel⟩ := constructorArgumentsRelated_getElem? row hv
  rcases physicalValueRel_tagged_kind rel with rfl | rfl
  · obtain ⟨word, rfl, hread⟩ :=
      ObjectBoundary.Shape.physicalValueRel_tagged_readTag (flag := false) live rel
    exact ⟨.tobject, word, hk, Or.inl rfl, hx, hread⟩
  · obtain ⟨word, rfl, hread⟩ :=
      ObjectBoundary.Shape.physicalValueRel_tagged_readTag (flag := true) live rel
    exact ⟨.tagged, word, hk, Or.inr rfl, hx, hread⟩

/-- Preservation of row-wide tagged `readTag` readback after any refinement
witness extension `w.Extends w'` and corresponding live concrete heap
`LiveHeapRel heap' w' rt'`, with no shared word uniqueness assumption. -/
theorem embedRow_tagged_readTag_witnessExtension
    {heap' : MemoryState} {w w' : RefinementWitness} {rt' : RuntimeState}
    {ks : List AbiKind} {xs : List Wasm.Value} {vs : List Value}
    (row : ConstructorArgumentsRelated w ks xs vs)
    (ext : w.Extends w')
    (live' : LiveHeapRel heap' w' rt')
    {i : Nat} {n : UInt64}
    (hv : vs[i]? = some (.object (.tagged n))) :
    ∃ k word,
      ks[i]? = some k ∧
      (k = .tobject ∨ k = .tagged) ∧
      xs[i]? = some (.i32 (UInt32.ofNat word.value)) ∧
      readTag heap' word = .ok n :=
  embedRow_tagged_readTag (embedRow_witnessExtension ext row) live' hv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
