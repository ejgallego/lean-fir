import Fir.Wasm.Concrete.Refinement

/-! Executable concrete word encoding for semantic `ObjectRef` values at a
current `RefinementWitness`, together with soundness and exact existence
completeness against `ObjectReferenceRel`. -/

open Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Executable encoder from a semantic `ObjectRef` to a concrete wasm32 word
under `w`: heap locations map to `w.locations.lookup? loc`; tagged payloads
fitting in 31 bits encode as immediates; larger tagged payloads select the
first matching promoted address in `w.promotedTags`. -/
def encodeRef? (w : RefinementWitness) : ObjectRef → Option Word32
  | .heap loc => w.locations.lookup? loc
  | .tagged payload =>
      if h : payload.toNat ≤ maxImmediatePayload then
        some (Word32.encodeImmediate payload.toNat h)
      else
        w.promotedTags.findSome? fun entry =>
          if entry.1 = payload then some entry.2 else none

private theorem findSome?_promotedTags_contains
    {tags : PromotedTags} {payload : UInt64} {word : Word32}
    (h : tags.findSome? (fun entry => if entry.1 = payload then some entry.2 else none) =
      some word) :
    tags.Contains payload word := by
  induction tags with
  | nil =>
      simp at h
  | cons entry rest ih =>
      rcases entry with ⟨candidate, address⟩
      by_cases hEq : candidate = payload
      · simp [hEq] at h
        subst hEq h
        exact List.Mem.head _
      · simp [hEq] at h
        exact List.Mem.tail _ (ih h)

private theorem findSome?_promotedTags_exists_of_contains
    {tags : PromotedTags} {payload : UInt64} {address : Word32}
    (h : tags.Contains payload address) :
    ∃ word,
      tags.findSome? (fun entry => if entry.1 = payload then some entry.2 else none) =
        some word := by
  induction tags with
  | nil =>
      cases h
  | cons entry rest ih =>
      rcases entry with ⟨candidate, headAddress⟩
      by_cases hEq : candidate = payload
      · refine ⟨headAddress, ?_⟩
        simp [hEq]
      · rcases List.mem_cons.mp h with hHead | hTail
        · exact False.elim (hEq (congrArg Prod.fst hHead).symm)
        · obtain ⟨word, hWord⟩ := ih hTail
          refine ⟨word, ?_⟩
          simp [hEq, hWord]

/-- On heap references, `encodeRef?` returns the exact address lookup in
`w.locations`. -/
theorem encodeRef?_heap (w : RefinementWitness) (loc : Location) :
    encodeRef? w (.heap loc) = w.locations.lookup? loc := rfl

/-- On tagged payloads that fit in 31 bits, `encodeRef?` returns the exact
immediate encoding `Word32.encodeImmediate`. -/
theorem encodeRef?_tagged_immediate (w : RefinementWitness) (payload : UInt64)
    (fits : payload.toNat ≤ maxImmediatePayload) :
    encodeRef? w (.tagged payload) = some (Word32.encodeImmediate payload.toNat fits) := by
  simp [encodeRef?, fits]

/-- Soundness of `encodeRef?`: any concrete word produced by `encodeRef?`
satisfies `ObjectReferenceRel` for the source reference at `w`. -/
theorem encodeRef?_sound
    {w : RefinementWitness} {ref : ObjectRef} {word : Word32}
    (h : encodeRef? w ref = some word) :
    ObjectReferenceRel w word ref := by
  cases ref with
  | heap loc =>
      exact .heap (.mapped h)
  | tagged payload =>
      unfold encodeRef? at h
      by_cases fits : payload.toNat ≤ maxImmediatePayload
      · simp [fits] at h
        subst h
        exact .tagged (.immediate payload fits)
      · simp [fits] at h
        exact .tagged (.promoted (findSome?_promotedTags_contains h))

/-- Exact existence completeness of `encodeRef?`: `encodeRef? w ref` succeeds
if and only if some concrete word relates to `ref` under `ObjectReferenceRel`,
without assuming tag-promotion injectivity. -/
theorem encodeRef?_exists_iff (w : RefinementWitness) (ref : ObjectRef) :
    (∃ word, encodeRef? w ref = some word) ↔ (∃ word, ObjectReferenceRel w word ref) := by
  constructor
  · rintro ⟨word, h⟩
    exact ⟨word, encodeRef?_sound h⟩
  · rintro ⟨word, hRel⟩
    cases ref with
    | heap loc =>
        cases hRel with
        | heap hHeap =>
            cases hHeap with
            | mapped found =>
                exact ⟨word, found⟩
    | tagged payload =>
        cases hRel with
        | tagged hTagged =>
            cases hTagged with
            | immediate _ fits =>
                exact ⟨Word32.encodeImmediate payload.toNat fits,
                  encodeRef?_tagged_immediate w payload fits⟩
            | promoted found =>
                by_cases fits : payload.toNat ≤ maxImmediatePayload
                · exact ⟨Word32.encodeImmediate payload.toNat fits,
                    encodeRef?_tagged_immediate w payload fits⟩
                · obtain ⟨firstWord, hFirst⟩ :=
                    findSome?_promotedTags_exists_of_contains found
                  refine ⟨firstWord, ?_⟩
                  simp [encodeRef?, fits, hFirst]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
