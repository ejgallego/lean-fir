import FirTalos.ConcreteRuntime
import FirBlueprint.Targets.PairHeader
import FirBlueprint.Targets.PairTransfer

/-! Post-application closure header characterization and converse discriminators
for arbitrary `Invocation` schedules `q`.

Because every balanced schedule leaves a positive owner count (`0 < q.owners`),
consuming location `0` in `q.consumed` splits exhaustively into two concrete
outcomes:
- `q.owners = 1`: location `0` maps to a canonical released cell (`DeadCellRel`)
  whose checked live-header read fails with `.error (.deadObject addr)` and
  causes any subsequent `closureMatchesStep` at `addr` to trap.
- `1 < q.owners`: location `0` maps to a live, nonpersistent `.closure` header
  with `refCount = q.owners - 1`, arity `2`, fixed-capture count `1`, and
  matching dispatch and descriptor lookups.

Both branches have exact converse discriminators from `heap.readLiveHeader addr`. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem owners_lt_uint32_size (q : Invocation) : q.owners < UInt32.size :=
  (rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced).2.1

private theorem consumed_eq_liveHeap_of_one_lt_owners (q : Invocation) (hGt : 1 < q.owners) :
    q.consumed = q.liveHeap (q.owners - 1) := by
  simp [consumed, liveHeap, semanticClosureCell, hGt]

private theorem closureAux01_of_liveHeapRel
    {heap : MemoryState} {w : RefinementWitness} {runtime : RuntimeState}
    {loc : Location} {addr : Word32} {cell : HeapCell} {hdr : Header}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (related : LiveHeapRel heap w runtime)
    (mapped : w.locations.lookup? loc = some addr)
    (found : findCell? runtime.heap loc = some cell)
    (live : cell.live = true)
    (objectEq : cell.object = .closure fn arity captures)
    (headerRead : heap.readLiveHeader addr = .ok hdr) :
    ClosureDispatchTable.lookup? w.closureDispatch hdr.aux0 = some fn ∧
    hdr.aux1.toNat = arity := by
  obtain ⟨mappedCell, found', cellRel⟩ := related.concreteToSemantic loc addr mapped
  rw [found] at found'
  cases Option.some.inj found'
  have liveRel : LiveCellRel heap w addr cell := cellRel.live_of_eq_true live
  cases liveRel with
  | constructor _ storedEq _ _ _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | boxed _ storedEq _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | natural _ storedEq _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | integer _ storedEq _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | string _ storedEq _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | array _ storedEq _ _ _ _ => rw [objectEq] at storedEq; contradiction
  | closure closureRel =>
      cases closureRel with
      | closure storedEq objectRel _ _ _ _ _ _ _ _ =>
          rw [objectEq] at storedEq
          injection storedEq with fnEq arityEq capturesEq
          subst fnEq arityEq capturesEq
          obtain ⟨metadata, metaRead, metaFn, metaArity, _, _⟩ := objectRel.metadata
          have hdrEq : metadata.header = hdr :=
            readClosureMetadata_header_eq metaRead headerRead
          unfold readClosureMetadata at metaRead
          cases hClosure : readClosureHeader heap addr with
          | error err =>
              rw [hClosure] at metaRead
              contradiction
          | ok chdr =>
              rw [hClosure] at metaRead
              simp only [Bind.bind, Except.bind] at metaRead
              cases hDisp : ClosureDispatchTable.lookup? w.closureDispatch chdr.aux0 with
              | none =>
                  rw [hDisp] at metaRead
                  contradiction
              | some resolvedFn =>
                  rw [hDisp] at metaRead
                  dsimp only at metaRead
                  cases hDesc : w.closureDescriptors.lookup? chdr.aux3 with
                  | none =>
                      rw [hDesc] at metaRead
                      contradiction
                  | some resolvedKinds =>
                      rw [hDesc] at metaRead
                      dsimp only at metaRead
                      split at metaRead
                      · have metaEq := Except.ok.inj metaRead
                        subst metaEq
                        dsimp only at hdrEq metaFn metaArity
                        subst hdrEq
                        exact ⟨by simpa [metaFn] using hDisp, metaArity⟩
                      · contradiction

/-- Matching the released address traps before inspecting a candidate. -/
theorem deadHeader_closureMatchesStep_trap
    {st : Wasm.Store Host} {addr : Word32}
    (hHeap : addr.classify = .heap)
    (hDead : st.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr))
    (fn : Lean.Name) (arity fixed : Nat) :
    closureMatchesStep fn arity fixed st [.i32 (UInt32.ofNat addr.value)] =
      trap (clearFailure st) (.runtime (.source (.address (.deadObject addr)))) := by
  have hClosureHdr :
      readClosureHeader st.host.runtime.heap addr =
        .error (.sourceAddress (.deadObject addr)) := by
    unfold readClosureHeader
    simp [hHeap, hDead, liftMemory, ConcreteError.ofMemory, Bind.bind, Except.bind]
  have hMatches :
      closureMatches st.host.runtime.heap st.host.closureDispatch st.host.closureDescriptors
        addr fn arity fixed = .error (.sourceAddress (.deadObject addr)) := by
    unfold closureMatches readClosureMetadata
    simp [hClosureHdr, Bind.bind, Except.bind]
  unfold closureMatchesStep
  simp only [clearFailure, Word32.ofUInt32_ofNat_value]
  rw [hMatches]
  rfl

/-- When a balanced schedule ends with a single owner (`q.owners = 1`), any heap
refinement of `q.consumed` records a canonical freed cell at the mapped address
for location `0`, and `readLiveHeader` fails with `.error (.deadObject addr)`. -/
theorem consumed_dead_of_owners_eq_one
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w q.consumed)
    (mapped : w.locations.lookup? 0 = some addr)
    (hOne : q.owners = 1) :
    DeadCellRel heap addr ∧
    heap.readLiveHeader addr = .error (.deadObject addr) ∧
    (∃ hdr : Header,
      Header.read heap.memory addr = .ok hdr ∧
      addr.classify = .heap ∧
      hdr.kind = .freed ∧
      hdr.persistent = false ∧
      hdr.live = false ∧
      hdr.refCount = 0 ∧
      hdr.aux0 = 0 ∧ hdr.aux1 = 0 ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
      hdr.isCanonicalFreedAt heap addr = true ∧
      headerBytes ≤ hdr.allocationBytes.toNat ∧
      hdr.allocationBytes.toNat % Fir.Wasm.Concrete.target.heapAlignment = 0 ∧
      addr.value + hdr.allocationBytes.toNat ≤ heap.heapCursor) := by
  have hCell :
      findCell? q.consumed.heap 0 =
        some { semanticClosureCell `project 2 #[q.left] with
          rc := q.owners - 1, live := decide (1 < q.owners) } := by
    simp [consumed, findCell?]
  have hDead : decide (1 < q.owners) = false := by
    rw [hOne]
    decide
  have hDeadCell : DeadCellRel heap addr :=
    related.deadCellRel (.mapped mapped) hCell hDead
  have hReadErr : heap.readLiveHeader addr = .error (.deadObject addr) :=
    hDeadCell.readLiveHeader_eq
  obtain ⟨hdr, hRaw, hHeap, hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3,
      hMin, hAlign, hMemBound⟩ := hDeadCell.header
  obtain ⟨_, _, hCellRel⟩ := related.concreteToSemantic 0 addr mapped
  obtain ⟨desc, hDesc⟩ := hCellRel.descriptor
  obtain ⟨regHdr, hRegRead, _, _, hCursorBound⟩ := related.descriptorRegion addr desc hDesc
  rw [hRaw] at hRegRead
  cases Except.ok.inj hRegRead
  have hCanonical : hdr.isCanonicalFreedAt heap addr = true := by
    unfold Header.isCanonicalFreedAt
    simp [hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3, hMin, hAlign, hMemBound]
    decide
  exact ⟨hDeadCell, hReadErr,
    ⟨hdr, hRaw, hHeap, hKind, hPers, hLive, hRc, hAux0, hAux1, hAux2, hAux3,
      hCanonical, hMin, hAlign, hCursorBound⟩⟩

/-- When a balanced schedule retains more than one owner (`1 < q.owners`), any
heap refinement of `q.consumed` exposes a live, nonpersistent `.closure` header
at the mapped address for location `0` with `refCount = q.owners - 1`, arity
`2`, fixed-capture count `1`, and matching dispatch and descriptor lookups. -/
theorem consumed_live_of_one_lt_owners
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w q.consumed)
    (mapped : w.locations.lookup? 0 = some addr)
    (hGt : 1 < q.owners) :
    ∃ hdr kinds,
      heap.readLiveHeader addr = .ok hdr ∧
      hdr.kind = .closure ∧
      hdr.live = true ∧
      hdr.persistent = false ∧
      hdr.refCount.toNat = q.owners - 1 ∧
      hdr.refCount = UInt32.ofNat (q.owners - 1) ∧
      ClosureDispatchTable.lookup? w.closureDispatch hdr.aux0 = some `project ∧
      hdr.aux1 = 2 ∧
      hdr.aux2 = 1 ∧
      w.closureDescriptors.lookup? hdr.aux3 = some kinds ∧
      w.descriptors.lookup? addr = some (.closure `project 2 kinds) ∧
      kinds.size = 1 := by
  have relatedLive : LiveHeapRel heap w (q.liveHeap (q.owners - 1)) := by
    rwa [q.consumed_eq_liveHeap_of_one_lt_owners hGt] at related
  obtain ⟨addr', hdr, kinds, mapped', headerRead, headerKind, refCount, persistent,
      aux2Eq, descriptorLookup, descLookup, kindsSize⟩ :=
    q.liveHeap_header (q.owners - 1) relatedLive
  rw [mapped] at mapped'
  cases Option.some.inj mapped'
  have hdrLive : hdr.live = true :=
    (MemoryState.PrefixExtension.readLiveHeader_facts heap addr hdr headerRead).2.2.1
  have ⟨dispLookup, aux1ToNat⟩ :=
    closureAux01_of_liveHeapRel relatedLive mapped
      (loc := 0)
      (cell := { semanticClosureCell `project 2 #[q.left] with rc := q.owners - 1 })
      (fn := `project) (arity := 2) (captures := #[q.left])
      (by simp [liveHeap, findCell?]) rfl rfl headerRead
  have aux1Eq : hdr.aux1 = 2 := by
    apply UInt32.toNat_inj.mp
    simpa using aux1ToNat
  have rcLt : q.owners - 1 < UInt32.size := by
    have hLt := q.owners_lt_uint32_size
    omega
  have rcEq : hdr.refCount = UInt32.ofNat (q.owners - 1) := by
    apply UInt32.toNat_inj.mp
    rw [refCount, UInt32.toNat_ofNat', Nat.mod_eq_of_lt rcLt]
  exact ⟨hdr, kinds, headerRead, headerKind, hdrLive, persistent, refCount, rcEq,
    dispLookup, aux1Eq, aux2Eq, descriptorLookup, descLookup, kindsSize⟩

/-- From `LiveHeapRel heap w q.consumed` alone, location `0` maps to a concrete
address `addr` that is either a canonical freed cell (`q.owners = 1`) or a live
closure header for `` `project `` with `refCount = q.owners - 1` (`1 < q.owners`). -/
theorem consumed_header_cases
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness}
    (related : LiveHeapRel heap w q.consumed) :
    ∃ addr,
      w.locations.lookup? 0 = some addr ∧
      ((q.owners = 1 ∧
        DeadCellRel heap addr ∧
        heap.readLiveHeader addr = .error (.deadObject addr) ∧
        (∃ hdr : Header,
          Header.read heap.memory addr = .ok hdr ∧
          addr.classify = .heap ∧
          hdr.kind = .freed ∧
          hdr.persistent = false ∧
          hdr.live = false ∧
          hdr.refCount = 0 ∧
          hdr.aux0 = 0 ∧ hdr.aux1 = 0 ∧ hdr.aux2 = 0 ∧ hdr.aux3 = 0 ∧
          hdr.isCanonicalFreedAt heap addr = true ∧
          headerBytes ≤ hdr.allocationBytes.toNat ∧
          hdr.allocationBytes.toNat % Fir.Wasm.Concrete.target.heapAlignment = 0 ∧
          addr.value + hdr.allocationBytes.toNat ≤ heap.heapCursor)) ∨
       (1 < q.owners ∧
        ∃ hdr kinds,
          heap.readLiveHeader addr = .ok hdr ∧
          hdr.kind = .closure ∧
          hdr.live = true ∧
          hdr.persistent = false ∧
          hdr.refCount.toNat = q.owners - 1 ∧
          hdr.refCount = UInt32.ofNat (q.owners - 1) ∧
          ClosureDispatchTable.lookup? w.closureDispatch hdr.aux0 = some `project ∧
          hdr.aux1 = 2 ∧
          hdr.aux2 = 1 ∧
          w.closureDescriptors.lookup? hdr.aux3 = some kinds ∧
          w.descriptors.lookup? addr = some (.closure `project 2 kinds) ∧
          kinds.size = 1)) := by
  have hCell :
      findCell? q.consumed.heap 0 =
        some { semanticClosureCell `project 2 #[q.left] with
          rc := q.owners - 1, live := decide (1 < q.owners) } := by
    simp [consumed, findCell?]
  obtain ⟨addr, mapped, _⟩ := related.semanticToConcrete 0 _ hCell
  refine ⟨addr, mapped, ?_⟩
  by_cases hOne : q.owners = 1
  · exact .inl ⟨hOne, q.consumed_dead_of_owners_eq_one related mapped hOne⟩
  · have hPos := q.owners_pos
    have hGt : 1 < q.owners := by omega
    exact .inr ⟨hGt, q.consumed_live_of_one_lt_owners related mapped hGt⟩

/-- Exact converse discriminator: the observed live-header read at location `0`
returns `.error (.deadObject addr)` if and only if `q.owners = 1`. -/
theorem consumed_readLiveHeader_dead_iff
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w q.consumed)
    (mapped : w.locations.lookup? 0 = some addr) :
    heap.readLiveHeader addr = .error (.deadObject addr) ↔ q.owners = 1 := by
  constructor
  · intro hErr
    by_cases hOne : q.owners = 1
    · exact hOne
    · have hPos := q.owners_pos
      have hGt : 1 < q.owners := by omega
      obtain ⟨_, _, hOk, _⟩ := q.consumed_live_of_one_lt_owners related mapped hGt
      rw [hOk] at hErr
      cases hErr
  · intro hOne
    exact (q.consumed_dead_of_owners_eq_one related mapped hOne).2.1

/-- Exact converse discriminator: `DeadCellRel heap addr` holds at location `0`
if and only if `q.owners = 1`. -/
theorem consumed_deadCellRel_iff
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w q.consumed)
    (mapped : w.locations.lookup? 0 = some addr) :
    DeadCellRel heap addr ↔ q.owners = 1 := by
  constructor
  · intro hDead
    exact (q.consumed_readLiveHeader_dead_iff related mapped).mp hDead.readLiveHeader_eq
  · intro hOne
    exact (q.consumed_dead_of_owners_eq_one related mapped hOne).1

/-- Exact converse discriminator: the observed live-header read at location `0`
succeeds if and only if `1 < q.owners`. -/
theorem consumed_readLiveHeader_isOk_iff
    (q : Invocation) {heap : MemoryState} {w : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w q.consumed)
    (mapped : w.locations.lookup? 0 = some addr) :
    (∃ hdr, heap.readLiveHeader addr = .ok hdr) ↔ 1 < q.owners := by
  constructor
  · rintro ⟨hdr, hOk⟩
    by_cases hOne : q.owners = 1
    · have hErr := (q.consumed_dead_of_owners_eq_one related mapped hOne).2.1
      rw [hErr] at hOk
      cases hOk
    · have hPos := q.owners_pos
      omega
  · intro hGt
    obtain ⟨hdr, _, hOk, _⟩ := q.consumed_live_of_one_lt_owners related mapped hGt
    exact ⟨hdr, hOk⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
