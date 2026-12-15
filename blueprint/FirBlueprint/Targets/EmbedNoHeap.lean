import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.InputReference
import FirBlueprint.Targets.InputFresh
import FirBlueprint.Targets.InputTyped

/-! Necessary portability and exact representability of semantic arguments when
the semantic heap is empty (`LiveHeapRel heap w {}`), or more generally under
any witness `w` with no mapped semantic heap locations
(`∀ l, w.locations.lookup? l = none`).

Notably, `LiveHeapRel heap w ({} : RuntimeState)` forces `w.locations = []`
(hence `∀ l, w.locations.lookup? l = none`) via `LiveHeapRel.concreteToSemantic`,
while still permitting promoted tags in `w.promotedTags`. Thus representability
at an empty semantic heap requires `Portable` (no heap locations or nonempty
reuse tokens), together with `TagAvailable w` (every large tagged payload
must already have a promoted representation recorded in `w.promotedTags`). -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Tag-availability side condition for representing a semantic value under a
witness `w` with no mapped heap locations: every tagged payload either fits in
wasm32's 31-bit immediate range or already has a promoted concrete address in
`w.promotedTags`. -/
def TagAvailable (w : RefinementWitness) : Value → Prop
  | .object (.tagged payload) =>
      payload.toNat ≤ maxImmediatePayload ∨
        ∃ addr, w.promotedTags.Contains payload addr
  | _ => True

private theorem no_heapRef_of_no_locations
    {w : RefinementWitness} (hNoLoc : ∀ l, w.locations.lookup? l = none)
    {word : Word32} {loc : Location}
    (hHeap : HeapReferenceRel w word loc) : False := by
  cases hHeap with
  | mapped found =>
      rw [hNoLoc loc] at found
      cases found

private theorem tagAvailable_of_taggedReferenceRel
    {w : RefinementWitness} {word : Word32} {payload : UInt64}
    (hTag : TaggedReferenceRel w word payload) :
    TagAvailable w (.object (.tagged payload)) := by
  cases hTag with
  | immediate _ fits => exact .inl fits
  | promoted found => exact .inr ⟨word, found⟩

private theorem constructorArgumentsRelated_reverse_exists_iff
    {w : RefinementWitness} {ks : List AbiKind} {vs : List Value} :
    (∃ inputs : List Wasm.Value, ConstructorArgumentsRelated w ks inputs.reverse vs) ↔
      ∃ xs : List Wasm.Value, ConstructorArgumentsRelated w ks xs vs := by
  constructor
  · rintro ⟨inputs, h⟩
    exact ⟨inputs.reverse, h⟩
  · rintro ⟨xs, h⟩
    exact ⟨xs.reverse, by simpa using h⟩

/-- Any witness related to the empty semantic heap has no mapped semantic
locations. -/
theorem liveHeapRel_empty_no_locations
    {heap : MemoryState} {w : RefinementWitness}
    (hHeap : LiveHeapRel heap w ({} : RuntimeState)) :
    ∀ l, w.locations.lookup? l = none := by
  intro l
  cases hLookup : w.locations.lookup? l with
  | none => rfl
  | some addr =>
      obtain ⟨cell, hFind, _⟩ := hHeap.concreteToSemantic l addr hLookup
      simp [findCell?] at hFind

/-- Equivalently, any witness related to the empty semantic heap has an empty
location map `w.locations = []`. -/
theorem liveHeapRel_empty_locations_nil
    {heap : MemoryState} {w : RefinementWitness}
    (hHeap : LiveHeapRel heap w ({} : RuntimeState)) :
    w.locations = [] := by
  cases hLocs : w.locations with
  | nil => rfl
  | cons entry rest =>
      rcases entry with ⟨l, addr⟩
      have hNone := liveHeapRel_empty_no_locations hHeap l
      simp [hLocs, LocationMap.lookup?] at hNone

/-- At `initialWitness` (where `promotedTags = []`), `Portable ∧ TagAvailable`
collapses to `FreshEncodable`. -/
theorem portable_and_tagAvailable_initialWitness_iff
    (dispatch : ClosureDispatchTable) (desc : ClosureDescriptorTable) (v : Value) :
    (Portable v ∧ TagAvailable (initialWitness dispatch desc) v) ↔
      FreshEncodable v := by
  cases v with
  | object ref =>
      cases ref with
      | heap _ => simp [Portable, FreshEncodable]
      | tagged payload =>
          simp [Portable, TagAvailable, FreshEncodable,
            initialWitness, RefinementWitness.withClosureTables, PromotedTags.Contains]
  | usize _ => simp [Portable, TagAvailable, FreshEncodable]
  | scalar _ => simp [Portable, TagAvailable, FreshEncodable]
  | erased => simp [Portable, TagAvailable, FreshEncodable]
  | reuseToken loc? =>
      cases loc? <;> simp [Portable, TagAvailable, FreshEncodable]

/-- On tagged values, `encodeRef?` succeeds if and only if `TagAvailable`
holds for the witness `w`. -/
theorem encodeRef?_tagged_exists_iff_tagAvailable
    (w : RefinementWitness) (payload : UInt64) :
    (∃ word, encodeRef? w (.tagged payload) = some word) ↔
      TagAvailable w (.object (.tagged payload)) := by
  rw [encodeRef?_exists_iff]
  constructor
  · rintro ⟨word, hObj⟩
    cases hObj with
    | tagged hTag => exact tagAvailable_of_taggedReferenceRel hTag
  · rintro (fits | ⟨addr, found⟩)
    · exact ⟨Word32.encodeImmediate payload.toNat fits, .tagged (.immediate payload fits)⟩
    · exact ⟨addr, .tagged (.promoted found)⟩

/-- Any physically represented semantic value under a witness with no mapped
locations is necessarily `Portable`. -/
theorem physicalValueRel_portable_of_no_locations
    {w : RefinementWitness}
    (hNoLoc : ∀ l, w.locations.lookup? l = none)
    {k : AbiKind} {raw : Wasm.Value} {v : Value}
    (hRel : PhysicalValueRel w k raw v) :
    Portable v := by
  obtain ⟨_, _, rel⟩ := decodePhysicalLane_of_related hRel
  cases rel with
  | object heapRel => exact (no_heapRef_of_no_locations hNoLoc heapRel).elim
  | tagged _ => trivial
  | tobject objRel =>
      cases objRel with
      | heap heapRel => exact (no_heapRef_of_no_locations hNoLoc heapRel).elim
      | tagged _ => trivial
  | erased => trivial
  | reuseNone => trivial
  | reuseSome heapRel => exact (no_heapRef_of_no_locations hNoLoc heapRel).elim
  | uint8 _ => trivial
  | uint16 _ => trivial
  | uint32 _ => trivial
  | uint64 => trivial
  | float32Bits => trivial
  | float64Bits => trivial
  | usize => trivial

/-- Exact representability characterization for a single physical Wasm operand
under any witness `w` with no mapped semantic locations. -/
theorem physicalValueRel_exists_iff_of_no_locations
    {w : RefinementWitness}
    (hNoLoc : ∀ l, w.locations.lookup? l = none)
    {k : AbiKind} {v : Value} :
    (∃ raw : Wasm.Value, PhysicalValueRel w k raw v) ↔
      SemanticValueAtAbi k v ∧ Portable v ∧ TagAvailable w v := by
  constructor
  · rintro ⟨raw, hRel⟩
    refine ⟨hRel.semanticValueAtAbi,
      physicalValueRel_portable_of_no_locations hNoLoc hRel, ?_⟩
    obtain ⟨_, _, rel⟩ := decodePhysicalLane_of_related hRel
    cases rel with
    | tagged tagRel => exact tagAvailable_of_taggedReferenceRel tagRel
    | tobject objRel =>
        cases objRel with
        | heap heapRel => exact (no_heapRef_of_no_locations hNoLoc heapRel).elim
        | tagged tagRel => exact tagAvailable_of_taggedReferenceRel tagRel
    | _ => trivial
  · rintro ⟨typed, port, avail⟩
    by_cases obj : ∃ ref, v = .object ref
    · obtain ⟨ref, rfl⟩ := obj
      cases ref with
      | heap _ => exact port.elim
      | tagged n =>
        obtain ⟨word, found⟩ := (encodeRef?_tagged_exists_iff_tagAvailable w n).mpr avail
        apply encodeInput?_exists_iff.mp
        cases typed with
        | tagged | tobject => simp [encodeInput?, found]
    · have ordinary : ∀ ref, v ≠ .object ref := fun ref eq => obj ⟨ref, eq⟩
      have token : ∀ l, v ≠ .reuseToken (some l) := by
        intro l eq
        subst v
        exact port
      obtain ⟨lane, _, repr⟩ :=
        exists_basicLane?_of_semanticValueAtAbi typed ordinary token
      exact ⟨physicalOfLane lane, physicalOfLane_related (repr w)⟩

/-- Exact representability characterization for a physical argument row under
any witness `w` with no mapped semantic locations. -/
theorem constructorArgumentsRelated_exists_iff_of_no_locations
    {w : RefinementWitness}
    (hNoLoc : ∀ l, w.locations.lookup? l = none)
    {ks : List AbiKind} {vs : List Value} :
    (∃ xs : List Wasm.Value, ConstructorArgumentsRelated w ks xs vs) ↔
      SemanticValuesAtAbi ks vs ∧ ∀ v ∈ vs, Portable v ∧ TagAvailable w v := by
  constructor
  · rintro ⟨xs, hRel⟩
    induction hRel with
    | nil => exact ⟨.nil, fun _ hm => nomatch hm⟩
    | cons head _ ih =>
        obtain ⟨typedHead, portHead, availHead⟩ :=
          (physicalValueRel_exists_iff_of_no_locations hNoLoc).mp ⟨_, head⟩
        refine ⟨.cons typedHead ih.1, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨portHead, availHead⟩
        · exact ih.2 u hu'
  · rintro ⟨typed, cond⟩
    induction typed with
    | nil => exact ⟨[], .nil⟩
    | cons head _ ih =>
        obtain ⟨portHead, availHead⟩ := cond _ List.mem_cons_self
        obtain ⟨raw, hraw⟩ :=
          (physicalValueRel_exists_iff_of_no_locations hNoLoc).mpr
            ⟨head, portHead, availHead⟩
        obtain ⟨raws, hraws⟩ :=
          ih (fun u hu => cond u (List.mem_cons_of_mem _ hu))
        exact ⟨raw :: raws, .cons hraw hraws⟩

/-- Entry-level exact representability criterion for any generated internal
declaration at an empty semantic heap, connecting the executable stack encoder
(`encodeStack? (encodeInput? w)`), parameter-binding typing (`InputTyped`),
portability, and tag availability. -/
theorem encodeStack?_exists_iff_paramBindings_of_liveHeapRel_empty
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {ctx : Fir.Wasm.Context} {body : LCNF.Code .impure}
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : AdaptedModule}
    {kinds : Array AbiKind} {args : Array Value} {env : Env}
    {heap : MemoryState} {w : RefinementWitness}
    (row : ConcreteGeneratedInternalDeclaration p d ctx body sym fn target)
    (known : declarationParameterKinds? p d = some kinds)
    (bound : bindParams d.params args = .ok env)
    (hHeap : LiveHeapRel heap w ({} : RuntimeState)) :
    (∃ inputs, encodeStack? (encodeInput? w) kinds.toList args.toList = some inputs) ↔
      (∀ entry ∈ fn.params.toList, SemanticBindingAtAbi env entry.1 entry.2) ∧
        ∀ v ∈ args.toList, Portable v ∧ TagAvailable w v := by
  rw [inputs_exist_iff, constructorArgumentsRelated_reverse_exists_iff,
    constructorArgumentsRelated_exists_iff_of_no_locations (liveHeapRel_empty_no_locations hHeap),
    semanticValuesAtAbi_iff_paramBindings row known bound]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
