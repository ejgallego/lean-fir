import FirBlueprint.Targets.PairInvariant
import Fir.Wasm.Concrete.HeapRefinement

/-! Any live semantic closure cell represented by `LiveHeapRel` exposes its
witness-mapped concrete address, live header, header fields (`kind`, `refCount`,
`persistent`, fixed-capture count `aux2`), and both closure descriptor lookups
(`w.closureDescriptors.lookup? header.aux3` and `w.descriptors.lookup? address`).
Specializing to `Invocation.liveHeap n` yields `q.liveHeap_header` for every `n`
without any extra bound hypothesis on `n`. -/

open Lean Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- A live semantic closure cell in a `LiveHeapRel`-related heap has a mapped
concrete address whose live header records `.closure`, exact reference count,
persistence flag, fixed-capture count in `aux2`, and matching closure descriptor
table and allocation descriptor lookups. -/
theorem liveClosureHeader_of_liveHeapRel
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {cell : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures) :
    ∃ address header kinds,
      w.locations.lookup? loc = some address ∧
      heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧
      header.refCount.toNat = cell.rc ∧
      header.persistent = cell.persistent ∧
      header.aux2.toNat = captures.size ∧
      w.closureDescriptors.lookup? header.aux3 = some kinds ∧
      w.descriptors.lookup? address = some (.closure fn arity kinds) ∧
      kinds.size = captures.size := by
  obtain ⟨address, locLookup, cellRel⟩ := related.semanticToConcrete loc cell found
  have liveRel : LiveCellRel heap w address cell := cellRel.live_of_eq_true live
  cases liveRel with
  | constructor _ storedEq _ _ _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | boxed _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | natural _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | integer _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | string _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | array _ storedEq _ _ _ _ =>
      rw [objectEq] at storedEq
      contradiction
  | closure closureRel =>
      cases closureRel with
      | closure storedEq objectRel headerRead headerKind descriptorLookup
          fixedCount _ refCount persistent _ =>
          rw [objectEq] at storedEq
          injection storedEq with fnEq arityEq capturesEq
          subst fnEq arityEq capturesEq
          exact ⟨address, _, _, locLookup, headerRead, headerKind, refCount,
            persistent, fixedCount, descriptorLookup, objectRel.descriptor,
            objectRel.captureKindsSize⟩

/-- Any heap refinement of `q.liveHeap n` maps location `0` to a concrete
address with a live `.closure` header whose reference count is `n`,
`persistent = false`, `aux2 = 1`, and whose `aux3` and witness allocation
descriptors agree on the 1-capture closure of `` `project `` with arity `2`. -/
theorem liveHeap_header
    (q : Invocation) (n : Nat) {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w (q.liveHeap n)) :
    ∃ address header kinds,
      w.locations.lookup? 0 = some address ∧
      heap.readLiveHeader address = .ok header ∧
      header.kind = .closure ∧
      header.refCount.toNat = n ∧
      header.persistent = false ∧
      header.aux2 = 1 ∧
      w.closureDescriptors.lookup? header.aux3 = some kinds ∧
      w.descriptors.lookup? address = some (.closure `project 2 kinds) ∧
      kinds.size = 1 := by
  obtain ⟨address, header, kinds, locLookup, headerRead, headerKind, refCount,
      persistent, fixedCount, descriptorLookup, descLookup, kindsSize⟩ :=
    liveClosureHeader_of_liveHeapRel related
      (loc := 0)
      (cell := { semanticClosureCell `project 2 #[q.left] with rc := n })
      (fn := `project) (arity := 2) (captures := #[q.left])
      (by simp [liveHeap, findCell?]) rfl rfl
  have aux2Eq : header.aux2 = 1 := by
    apply UInt32.toNat_inj.mp
    simpa using fixedCount
  exact ⟨address, header, kinds, locLookup, headerRead, headerKind, refCount,
    persistent, aux2Eq, descriptorLookup, descLookup, by simpa using kindsSize⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
