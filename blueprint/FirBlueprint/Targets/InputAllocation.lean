import FirTalos.ConcreteRuntime

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Exact witness-level characterization of physical representability for a
semantic heap reference: `PhysicalValueRel w k raw (.object (.heap loc))` holds
if and only if the ABI kind is `.object` or `.tobject` and `w.locations` maps
`loc` to a concrete 32-bit address encoded by `raw`. -/
theorem physicalValueRel_heap_iff
    {w : RefinementWitness} {k : AbiKind} {raw : Wasm.Value} {loc : Location} :
    PhysicalValueRel w k raw (.object (.heap loc)) ↔
      (k = .object ∨ k = .tobject) ∧
        ∃ addr : Word32,
          w.locations.lookup? loc = some addr ∧
          raw = .i32 (UInt32.ofNat addr.value) := by
  constructor
  · intro h
    cases h with
    | word32 vr =>
        cases vr with
        | object hr =>
            cases hr with
            | mapped found =>
                exact ⟨Or.inl rfl, _, found, rfl⟩
        | tobject or =>
            cases or with
            | heap hr =>
                cases hr with
                | mapped found =>
                    exact ⟨Or.inr rfl, _, found, rfl⟩
    | word64 vr => cases vr
    | float32Bits vr => cases vr
    | float64Bits vr => cases vr
  · rintro ⟨hk, addr, found, rfl⟩
    rcases hk with rfl | rfl
    · exact .word32 (.object (.mapped found))
    · exact .word32 (.tobject (.heap (.mapped found)))

/-- The `.tagged` ABI rejects every semantic heap reference regardless of
refinement witness or raw Wasm value. -/
theorem not_physicalValueRel_tagged_heap
    {w : RefinementWitness} {raw : Wasm.Value} {loc : Location} :
    ¬ PhysicalValueRel w .tagged raw (.object (.heap loc)) := by
  intro h
  obtain ⟨hk, _⟩ := physicalValueRel_heap_iff.mp h
  rcases hk with hEq | hEq <;> cases hEq

/-- Any semantic heap cell present in `rt.heap` under `LiveHeapRel` (whether
live or dead) is mapped in `w.locations` and physically representable at both
`.object` and `.tobject`. -/
theorem liveHeapRel_heap_representable_of_findCell
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {cell : HeapCell}
    (related : LiveHeapRel state w rt)
    (found : findCell? rt.heap loc = some cell) :
    ∃ addr : Word32,
      w.locations.lookup? loc = some addr ∧
      CellRel state w addr cell ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) := by
  obtain ⟨addr, mapped, cellRel⟩ := related.semanticToConcrete loc cell found
  exact ⟨addr, mapped, cellRel,
    .word32 (.object (.mapped mapped)),
    .word32 (.tobject (.heap (.mapped mapped)))⟩

/-- A live semantic heap input under `ConcreteRuntimeRel` recovers its concrete
witness address, its `LiveCellRel` payload invariant, and physical
representability at both `.object` and `.tobject`. -/
theorem concreteRuntimeRel_live_heap_representable
    {concreteRt : ConcreteRuntimeState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {cell : HeapCell}
    (related : ConcreteRuntimeRel concreteRt w rt)
    (found : findCell? rt.heap loc = some cell)
    (live : cell.live = true) :
    ∃ addr : Word32,
      w.locations.lookup? loc = some addr ∧
      LiveCellRel concreteRt.heap w addr cell ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) := by
  obtain ⟨addr, mapped, cellRel, objRel, tobjRel⟩ :=
    liveHeapRel_heap_representable_of_findCell related.heap found
  exact ⟨addr, mapped, cellRel.live_of_eq_true live, objRel, tobjRel⟩

/-- Witness-level characterization of unrepresentability: `.object (.heap loc)`
is excluded from `PhysicalValueRel` at every ABI kind and every raw Wasm value
if and only if `w.locations.lookup? loc = none`. -/
theorem not_physicalValueRel_heap_iff_lookup_none
    {w : RefinementWitness} {loc : Location} :
    (∀ k raw, ¬ PhysicalValueRel w k raw (.object (.heap loc))) ↔
      w.locations.lookup? loc = none := by
  constructor
  · intro hNone
    cases hLookup : w.locations.lookup? loc with
    | none => rfl
    | some addr =>
        exact False.elim (hNone .object (.i32 (UInt32.ofNat addr.value))
          (.word32 (.object (.mapped hLookup))))
  · intro hNone k raw hRel
    obtain ⟨_, addr, found, _⟩ := physicalValueRel_heap_iff.mp hRel
    rw [hNone] at found
    cases found

/-- Under `LiveHeapRel`, a location is unmapped in `w.locations` if and only if
it is absent from `rt.heap`. -/
theorem liveHeapRel_lookup_none_iff_findCell_none
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location}
    (related : LiveHeapRel state w rt) :
    w.locations.lookup? loc = none ↔ findCell? rt.heap loc = none := by
  constructor
  · intro hLookup
    cases hCell : findCell? rt.heap loc with
    | none => rfl
    | some cell =>
        obtain ⟨addr, mapped, _⟩ := related.semanticToConcrete loc cell hCell
        rw [hLookup] at mapped
        cases mapped
  · intro hCell
    cases hLookup : w.locations.lookup? loc with
    | none => rfl
    | some addr =>
        obtain ⟨cell, found, _⟩ := related.concreteToSemantic loc addr hLookup
        rw [hCell] at found
        cases found

/-- Under `LiveHeapRel`, `.object (.heap loc)` is unrepresentable at every ABI
kind and raw Wasm value if and only if `findCell? rt.heap loc = none`. -/
theorem liveHeapRel_unrepresentable_heap_iff_findCell_none
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location}
    (related : LiveHeapRel state w rt) :
    (∀ k raw, ¬ PhysicalValueRel w k raw (.object (.heap loc))) ↔
      findCell? rt.heap loc = none :=
  not_physicalValueRel_heap_iff_lookup_none.trans
    (liveHeapRel_lookup_none_iff_findCell_none related)

/-- Under `ConcreteRuntimeRel`, `.object (.heap loc)` is unrepresentable at
every ABI kind and raw Wasm value if and only if `findCell? rt.heap loc = none`. -/
theorem concreteRuntimeRel_unrepresentable_heap_iff_findCell_none
    {concreteRt : ConcreteRuntimeState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location}
    (related : ConcreteRuntimeRel concreteRt w rt) :
    (∀ k raw, ¬ PhysicalValueRel w k raw (.object (.heap loc))) ↔
      findCell? rt.heap loc = none :=
  liveHeapRel_unrepresentable_heap_iff_findCell_none related.heap

/-- Dead cells in `rt.heap` (`cell.live = false`) are STILL mapped in
`w.locations` under `LiveHeapRel`, and therefore remain physically
representable at both `.object` and `.tobject` despite carrying `DeadCellRel`
and failing `readLiveHeader` with `.error (.deadObject addr)`. -/
theorem liveHeapRel_dead_heap_still_mapped_and_representable
    {state : MemoryState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {cell : HeapCell}
    (related : LiveHeapRel state w rt)
    (found : findCell? rt.heap loc = some cell)
    (dead : cell.live = false) :
    ∃ addr : Word32,
      w.locations.lookup? loc = some addr ∧
      DeadCellRel state addr ∧
      state.readLiveHeader addr = .error (.deadObject addr) ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) := by
  obtain ⟨addr, mapped, _, objRel, tobjRel⟩ :=
    liveHeapRel_heap_representable_of_findCell related found
  have deadRel : DeadCellRel state addr :=
    related.deadCellRel (.mapped mapped) found dead
  exact ⟨addr, mapped, deadRel, deadRel.readLiveHeader_eq, objRel, tobjRel⟩

/-- `ConcreteRuntimeRel` form of dead-cell persistence in `w.locations`: a dead
semantic heap cell remains mapped and physically representable at `.object` and
`.tobject`, while concrete live-header decoding rejects it as `.deadObject`. -/
theorem concreteRuntimeRel_dead_heap_still_mapped_and_representable
    {concreteRt : ConcreteRuntimeState} {w : RefinementWitness} {rt : RuntimeState}
    {loc : Location} {cell : HeapCell}
    (related : ConcreteRuntimeRel concreteRt w rt)
    (found : findCell? rt.heap loc = some cell)
    (dead : cell.live = false) :
    ∃ addr : Word32,
      w.locations.lookup? loc = some addr ∧
      DeadCellRel concreteRt.heap addr ∧
      concreteRt.heap.readLiveHeader addr = .error (.deadObject addr) ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) :=
  liveHeapRel_dead_heap_still_mapped_and_representable related.heap found dead

private theorem exists_concreteRuntimeRel_dead_cell :
    ∃ (concreteRt : ConcreteRuntimeState) (w : RefinementWitness) (rt : RuntimeState)
      (loc : Location) (addr : Word32) (cell : HeapCell),
      ConcreteRuntimeRel concreteRt w rt ∧
      findCell? rt.heap loc = some cell ∧
      cell.live = false ∧
      w.locations.lookup? loc = some addr ∧
      DeadCellRel concreteRt.heap addr ∧
      concreteRt.heap.readLiveHeader addr = .error (.deadObject addr) ∧
      PhysicalValueRel w .object (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) ∧
      PhysicalValueRel w .tobject (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) := by
  have initHeapRel : LiveHeapRel MemoryState.initial (initialWitness #[] #[]) ({} : RuntimeState) :=
    LiveHeapRel.initial #[] #[]
  have budget : MemoryState.initial.AddressSpaceBudget boxScalarAllocationBytes := {
    cursorPositive := by
      simp [MemoryState.initial, heapBase]
    endWithinAddressSpace := by
      simp [MemoryState.initial, heapBase, boxScalarAllocationBytes, align8,
        headerBytes, target, wordModulus] }
  obtain ⟨heap1, addr, boxed, _⟩ :=
    MemoryState.initial_frontierInvariant.boxScalar_eq_ok_of_budget (.usize 0)
      budget (Nat.le_refl _)
  obtain ⟨_, heapRel1, _⟩ :=
    boxUSize_liveHeapRel MemoryState.initial heap1 (initialWitness #[] #[])
      ({} : RuntimeState) 0 addr initHeapRel boxed
  let rt1 : RuntimeState := semanticBoxResult ({} : RuntimeState) (.usize 0)
  let w1 : RefinementWitness := (initialWitness #[] #[]).bindBoxed 0 addr .usize
  have mapped1 : w1.locations.lookup? 0 = some addr := by
    simp [w1]
  let cell1 : HeapCell := semanticBoxCell (.usize 0)
  let deadCell : HeapCell := { cell1 with rc := 0, live := false }
  let rt2 : RuntimeState := { rt1 with heap := [(0, deadCell)] }
  have deleteSem : Fir.LeanIR.Impure.deleteValue rt1 (.object (.heap 0)) = .ok rt2 := by
    simp [Fir.LeanIR.Impure.deleteValue, getLiveCell, setCell, replaceCell,
      findCell?, rt1, rt2, semanticBoxResult, semanticBoxCell, cell1, deadCell,
      Bind.bind, Except.bind]
  obtain ⟨heap2, _, heapRel2⟩ :=
    heapRel1.deleteObject_refines mapped1 deleteSem
  have rtRel2 :
      ConcreteRuntimeRel
        { heap := heap2, globals := ConcreteGlobals.declare [] } w1 rt2 :=
    ConcreteRuntimeRel.initial heapRel2 rfl rfl rfl []
  have deadFound : findCell? rt2.heap 0 = some deadCell := by
    simp [rt2, findCell?]
  have deadFalse : deadCell.live = false := rfl
  obtain ⟨addr', mapped', deadRel, deadHeader, objRel, tobjRel⟩ :=
    concreteRuntimeRel_dead_heap_still_mapped_and_representable rtRel2 deadFound deadFalse
  exact ⟨{ heap := heap2, globals := ConcreteGlobals.declare [] },
    w1, rt2, 0, addr', deadCell,
    rtRel2, deadFound, deadFalse, mapped', deadRel, deadHeader, objRel, tobjRel⟩

/-- Non-vacuity separation theorem: physical representability under
`ConcreteRuntimeRel` at either `.object` or `.tobject` does NOT imply that the
referenced heap cell is live (`representability ≠ liveness`). -/
theorem concreteRuntimeRel_heap_representable_not_implies_live
    {k : AbiKind} (hk : k = .object ∨ k = .tobject) :
    ¬ (∀ (concreteRt : ConcreteRuntimeState) (w : RefinementWitness) (rt : RuntimeState)
        (raw : Wasm.Value) (loc : Location),
      ConcreteRuntimeRel concreteRt w rt →
      PhysicalValueRel w k raw (.object (.heap loc)) →
      ∃ cell, findCell? rt.heap loc = some cell ∧ cell.live = true) := by
  intro hAll
  obtain ⟨concreteRt, w, rt, loc, addr, cell, rtRel, found, dead, _, _, _, objRel, tobjRel⟩ :=
    exists_concreteRuntimeRel_dead_cell
  have hRepr : PhysicalValueRel w k (.i32 (UInt32.ofNat addr.value)) (.object (.heap loc)) := by
    rcases hk with rfl | rfl
    · exact objRel
    · exact tobjRel
  obtain ⟨cell', found', live'⟩ := hAll concreteRt w rt _ loc rtRel hRepr
  rw [found] at found'
  cases Option.some.inj found'
  rw [dead] at live'
  cases live'

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
