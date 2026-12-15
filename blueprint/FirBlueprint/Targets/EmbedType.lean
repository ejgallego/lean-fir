import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.InputScalar

/-! Store-independent source-semantic ABI typing and portability facts for
`embedLane?` and `embedRow?`. -/

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem embedType_basicLane?_typed
    {k : AbiKind} {v : Value} {lane : LaneValue}
    (h : basicLane? k v = some lane) :
    SemanticValueAtAbi k v ∧ Portable v := by
  unfold basicLane? at h
  split at h
  · exact ⟨.erased, trivial⟩
  · exact ⟨.reuseNone, trivial⟩
  · exact ⟨.uint8, trivial⟩
  · exact ⟨.uint16, trivial⟩
  · exact ⟨.uint32, trivial⟩
  · exact ⟨.uint64, trivial⟩
  · exact ⟨.float32Bits, trivial⟩
  · exact ⟨.float64Bits, trivial⟩
  · exact ⟨.usize, trivial⟩
  · cases h

/-- Successful single-lane embedding implies source-semantic ABI typing at `k`
and portability of `v`, without any heap or store validity assumptions. -/
theorem embedLane?_typed
    {heap : MemoryState} {k : AbiKind} {v : Value}
    {next : MemoryState} {x : Wasm.Value}
    (h : embedLane? heap k v = some (next, x)) :
    SemanticValueAtAbi k v ∧ Portable v := by
  unfold embedLane? at h
  split at h
  · exact ⟨.tagged, trivial⟩
  · exact ⟨.tobject _, trivial⟩
  · obtain ⟨lane, hbasic, _⟩ := Option.map_eq_some_iff.mp h
    exact embedType_basicLane?_typed hbasic

/-- Successful row embedding for any caller stack suffix `tail` implies
pointwise source-semantic ABI typing of `vs` at `ks` and portability of every
argument in `vs`, without any heap or store validity assumptions. -/
theorem embedRow?_typed
    {heap : MemoryState} {ks : List AbiKind} {vs : List Value}
    {tail : List Wasm.Value} {next : MemoryState} {xs : List Wasm.Value}
    (h : embedRow? heap ks vs tail = some (next, xs)) :
    SemanticValuesAtAbi ks vs ∧ ∀ v ∈ vs, Portable v := by
  induction ks generalizing heap vs tail with
  | nil =>
      cases vs with
      | nil =>
          exact ⟨.nil, fun _ hmem => nomatch hmem⟩
      | cons _ _ =>
          simp [embedRow?] at h
  | cons k ks ih =>
      cases vs with
      | nil =>
          simp [embedRow?] at h
      | cons v vs =>
          simp only [embedRow?] at h
          cases hlane : embedLane? heap k v with
          | none =>
              rw [hlane] at h
              cases h
          | some pair =>
              rcases pair with ⟨mid, x⟩
              rw [hlane] at h
              obtain ⟨hvTyped, hvPort⟩ := embedLane?_typed hlane
              obtain ⟨hrestTyped, hrestPort⟩ := ih h
              refine ⟨.cons hvTyped hrestTyped, ?_⟩
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hmem
              · exact hvPort
              · exact hrestPort w hmem

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
