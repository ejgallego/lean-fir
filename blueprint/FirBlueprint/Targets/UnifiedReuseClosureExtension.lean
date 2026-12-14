import FirBlueprint.Targets.UnifiedFragmentEndToEnd
import FirBlueprint.Targets.ReuseFragmentTrackedPreservation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private parameter bindLet declaration someInfo
  from FirBlueprint.Targets.ReuseFragmentAcceptance
open private validationExternals from Fir.Validation.LCNF
open private nat ctorCell from FirBlueprint.Targets.ReuseFragmentPreservation

/-- A PAP allocation, including one made by an underapplication candidate,
requires exactly its header and typed capture slots. A successful descriptor
lookup and the Wasm32 budget suffice to allocate and retain the tail reserve. -/
theorem allocateClosure_withReserve
    {state : MemoryState} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {function : Name} {arity reserve : Nat} {fieldKinds : Array AbiKind}
    {captures : Array LaneValue} {targetId descriptorId : UInt32}
    (valid : state.FrontierInvariant)
    (budget : state.AddressSpaceBudget ((ClosureLayout.ofCaptures fieldKinds).allocationBytes + reserve))
    (targetIdEq : closureTargetId dispatch function = .ok targetId)
    (descriptorIdEq : closureDescriptorId descriptors fieldKinds = .ok descriptorId)
    (count : fieldKinds.size = captures.size)
    (under : captures.size < arity) (arityFits : arity < UInt32.size)
    (typed : ∀ (index : Nat) (kind : AbiKind) (lane : LaneValue),
      fieldKinds[index]? = some kind → captures[index]? = some lane →
      lane.valueType = kind.valueType) :
    ∃ result address,
      allocateClosure state dispatch descriptors function arity fieldKinds captures =
        .ok (result, address) ∧ result.AddressSpaceBudget reserve := by
  let bytes := (ClosureLayout.ofCaptures fieldKinds).allocationBytes
  let payload := bytes - headerBytes
  have minimum : headerBytes ≤ bytes := by
    exact Nat.le_trans (Nat.le_add_right ..) (align8_ge _)
  have aligned : align8 bytes = bytes :=
    Fir.Wasm.Concrete.align8_eq_of_mod_eq_zero bytes (ClosureLayout.ofCaptures_aligned fieldKinds)
  have sizeEq : align8 (headerBytes + payload) = bytes := by
    dsimp only [payload]
    rw [Nat.add_sub_of_le minimum, aligned]
  have capacity : state.AllocationCapacity (align8 (headerBytes + payload)) := by
    apply budget.allocationCapacity
    rw [sizeEq, aligned]
    exact Nat.le_add_right ..
  obtain ⟨headerState, address, allocated⟩ := state.allocateObject_eq_ok_of_capacity
    .closure payload false targetId (UInt32.ofNat arity) (UInt32.ofNat captures.size)
    descriptorId valid.cursorAligned capacity
  let fields := fieldKinds.toList.zip captures.toList
  have bounds : closureCaptureAddress address.value (0 + fields.length) ≤ headerState.memory.size := by
    have length : fields.length = fieldKinds.size := by simp [fields, ← count]
    have extent := MemoryState.allocateObject_extent allocated
    rw [sizeEq] at extent
    have needed : headerBytes + target.semanticSlotBytes * fieldKinds.size ≤ bytes := align8_ge _
    have inBounds := (valid.allocateObject allocated).cursorInBounds
    simp only [Nat.zero_add, length, closureCaptureAddress]
    omega
  obtain ⟨memory, written, _⟩ := headerState.memory.writeClosureCaptures_spec address.value 0 fields
    (fun index kind lane found => by
      obtain ⟨kindAt, laneAt⟩ := Array.lookup_zip_toList found
      exact typed index kind lane kindAt laneAt) bounds
  have fixedFits : captures.size < UInt32.size := Nat.lt_trans under arityFits
  have remaining := budget.allocateObject valid.cursorAligned
    (show align8 (headerBytes + payload) ≤ bytes + reserve by rw [sizeEq]; exact Nat.le_add_right ..)
    allocated
  rw [sizeEq, Nat.add_sub_cancel_left] at remaining
  refine ⟨{ headerState with memory }, address, ?_, remaining.of_heapCursor_eq rfl⟩
  simp [allocateClosure, count, under, targetIdEq, descriptorIdEq, uint32Field, arityFits,
    fixedFits, allocated, liftMemory, written, fields, bytes, payload, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The compiler emits the matcher for this exact target and capture count when
the target is in the selected table and the new arguments fit its ABI suffix.
The branch allocates a closure whose descriptor is the combined parameter prefix. -/
theorem underapplicationCandidate_mem
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {resultId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Fir.Wasm.Instruction} {argumentKinds parameterKinds : Array AbiKind}
    {fixed : Nat}
    (selected : target ∈ (context.closureCandidates?.getD context.program.decls).toList)
    (parameters : declarationParameterKinds? context.program target = some parameterKinds)
    (nonempty : argumentKinds.isEmpty = false)
    (under : fixed + argumentKinds.size < parameterKinds.size)
    (arguments : kindsLeanCompatible argumentKinds
      (parameterKinds.extract fixed (fixed + argumentKinds.size)) = true)
    (heapResult : resultKind = .object ∨ resultKind = .tobject) :
    ([.localGet closureId, .call (.runtime (.closureMatches target.name parameterKinds.size fixed))],
      compileFixedClosureFields closureId target parameterKinds.size fixed parameterKinds ++
        argumentCode ++ [.call (.runtime (.partialApply target.name parameterKinds.size
          (fixed + argumentKinds.size) (parameterKinds.extract 0 (fixed + argumentKinds.size))
          resultKind)), .localSet resultId]) ∈
    (context.closureCandidates?.getD context.program.decls).toList.flatMap (fun callee =>
      compileClosureCandidatesForTarget context.program resultId closureId resultKind
        argumentCode argumentKinds callee) := by
  have heapLike : resultKind.isObjectLike = true := by
    rcases heapResult with rfl | rfl <;> rfl
  have fixedLt : fixed < parameterKinds.size := by omega
  have arityFits : argumentKinds.size ≤ parameterKinds.size := by omega
  have combinedFits : fixed + argumentKinds.size ≤ parameterKinds.size := by omega
  refine List.mem_flatMap.mpr ⟨target, selected, ?_⟩
  simp only [compileClosureCandidatesForTarget, parameters, nonempty, arityFits,
    Nat.not_lt_of_ge, Bool.false_or]
  refine List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr (by omega), ?_⟩
  simp [compileClosureCandidateAt, Nat.not_le.mpr fixedLt, Nat.not_lt.mpr combinedFits,
    arguments, under, heapLike, List.append_assoc]

/-- A closure allocation from related Wasm operands extends the unified runtime
frame. It spends the aligned closure extent, retains the continuation reserve,
and preserves the header capacities needed by subsequent tracked reset and reuse. -/
theorem partialApply_preservesExecutionState
    {provider runtime store witness reserve function arity fieldKinds resultKind}
    {physicalArgs : List Wasm.Value} {semantic : Array Value}
    {targetId descriptorId : UInt32}
    (state : ExecutionState provider runtime store witness
      ((ClosureLayout.ofCaptures fieldKinds).allocationBytes + reserve))
    (heapResult : resultKind = .object ∨ resultKind = .tobject)
    (operands : ConstructorArgumentsRelated witness fieldKinds.toList physicalArgs semantic.toList)
    (under : fieldKinds.size < arity) (arityFits : arity < UInt32.size)
    (targetIdEq : closureTargetId store.host.closureDispatch function = .ok targetId)
    (targetLookup : store.host.closureDispatch.lookup? targetId = some function)
    (descriptorIdEq : closureDescriptorId store.host.closureDescriptors fieldKinds = .ok descriptorId)
    (descriptorLookup : store.host.closureDescriptors.lookup? descriptorId = some fieldKinds) :
    ∃ (next : Wasm.Store Host) (word : Word32) (nextWitness : RefinementWitness),
      (partialApplyFn function arity fieldKinds.size fieldKinds resultKind).invoke store physicalArgs =
        .Return [.i32 (UInt32.ofNat word.value)] next ∧
      ExecutionState provider (semanticClosureResult runtime function arity semantic)
        next nextWitness reserve ∧
      PhysicalValueRel nextWitness resultKind (.i32 (UInt32.ofNat word.value))
        (.object (.heap runtime.nextLocation)) ∧
      witness.Extends nextWitness ∧
      HeaderCapacityTransport store.host.runtime.heap next.host.runtime.heap witness ∧
      nextWitness = witness.bindClosure runtime.nextLocation word function arity fieldKinds := by
  obtain ⟨captures, decoded, length, semanticLength, related⟩ := operands.decodePhysicalLanes 0
  have count : fieldKinds.size = captures.toArray.size := by simpa using length.symm
  have semanticCount : semantic.size = captures.toArray.size := by
    rw [← count]
    simpa using semanticLength
  have capturesRelated (index : Nat) (kind : AbiKind) (lane : LaneValue) (value : Value)
      (kindAt : fieldKinds[index]? = some kind) (laneAt : captures.toArray[index]? = some lane)
      (valueAt : semantic[index]? = some value) : ValueRel witness kind lane value := by
    exact related index kind lane value (by simpa using kindAt) (by simpa using laneAt)
      (by simpa using valueAt)
  have typed (index : Nat) (kind : AbiKind) (lane : LaneValue)
      (kindAt : fieldKinds[index]? = some kind) (laneAt : captures.toArray[index]? = some lane) :
      lane.valueType = kind.valueType := by
    have inBounds : index < semantic.size :=
      semanticCount.symm ▸ (getElem?_eq_some_iff.mp laneAt).choose
    obtain ⟨value, valueAt⟩ : ∃ value, semantic[index]? = some value :=
      ⟨_, getElem?_pos semantic index inBounds⟩
    cases capturesRelated index kind lane value kindAt laneAt valueAt <;> rfl
  have capturesUnder : captures.toArray.size < arity := count ▸ under
  obtain ⟨heap, word, allocated, budget⟩ :=
    allocateClosure_withReserve state.related.heap.frontier state.budget targetIdEq
      descriptorIdEq count capturesUnder arityFits typed
  obtain ⟨growth, invoked, post, clear, result, capacity, _⟩ :=
    partialApplyStep_of_capacityPreservingRefines state.related heapResult
      (show physicalArgs.length = fieldKinds.size by simpa using operands.physicalLength)
      decoded count semanticCount capturesUnder targetIdEq targetLookup descriptorIdEq
      descriptorLookup state.tables.dispatch state.tables.descriptors.symm arityFits
      (Nat.lt_trans capturesUnder arityFits) typed capturesRelated allocated
  have fields : FirBlueprint.Targets.CoreFragment.AllObjectFields
      (semanticClosureResult runtime function arity semantic) := by
    intro location cell ctor member objectEq
    rcases List.mem_cons.mp member with new | old
    · cases new
      cases objectEq
    · exact state.objects location cell ctor old objectEq
  refine ⟨_, word, _, invoked, ⟨post, fields, state.installed, clear, ?_, budget⟩,
    result, growth, capacity, rfl⟩
  exact ⟨growth.closureDispatch.trans state.tables.dispatch,
    state.tables.descriptors.trans growth.closureDescriptors.symm⟩

private def targetName : Name := .num .anonymous 1

private def targetDecl : LCNF.Decl .impure :=
  declaration targetName #[parameter `captured, parameter `second, parameter `third] (.code <|
    bindLet `field (.oproj 0 ⟨`captured⟩) <|
    .dec ⟨`captured⟩ 1 true false none <|
    .return ⟨`field⟩)

def mixedEntry : Name := .num .anonymous 2

private def mixedDecl : LCNF.Decl .impure :=
  declaration mixedEntry #[parameter `input] (.code <|
    bindLet `original (.ctor someInfo #[.fvar ⟨`input⟩]) <|
    bindLet `token (.reset 1 ⟨`original⟩) <|
    bindLet `replacement (.lit (.nat 7)) <|
    bindLet `updated (.reuse ⟨`token⟩ someInfo true #[.fvar ⟨`replacement⟩]) <|
    bindLet `closure (.pap targetName #[.fvar ⟨`updated⟩]) <|
    bindLet `secondArg (.lit (.nat 8)) <|
    bindLet `extended (.fvar ⟨`closure⟩ #[.fvar ⟨`secondArg⟩]) <|
    bindLet `thirdArg (.lit (.nat 9)) <|
    bindLet `answer (.fvar ⟨`extended⟩ #[.fvar ⟨`thirdArg⟩]) <|
    .return ⟨`answer⟩)

def mixedProgram : ImpureProgram := ⟨#[targetDecl, mixedDecl]⟩

private def released (cell : HeapCell) : HeapCell := { cell with rc := 0, live := false }

def mixedFinal : RuntimeState :=
  { heap :=
      [(2, released (semanticClosureCell targetName 3 #[.object (.heap 0), nat 8])),
       (1, released (semanticClosureCell targetName 3 #[.object (.heap 0)])),
       (0, released (ctorCell someInfo #[nat 7]))]
    nextLocation := 3 }

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 2000000

/-- The reused cell becomes the first capture. Underapplication extends the
closure, saturation reads the updated field, and all three cells are released. -/
theorem reuseThenApply_source :
    ExecEvaluates validationExternals (initialState mixedProgram mixedEntry #[nat 2])
      (ReturnedObservation mixedFinal (nat 7)) := by
  apply run_done_sound _ _ 32
  cbv

private theorem compilationEquations {program : ImpureProgram} {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation program = .ok compiled) :
    lowerSupported program = .ok compiled.symbolic ∧
    validateModule compiled.symbolic = .ok () ∧
    FirTalos.adapt compiled.symbolic = .ok compiled.target ∧
    resolveHosts compiled.symbolic = .ok compiled.hosts := by
  cases lowered : lowerSupported program with
  | error =>
    simp [checkUnifiedCompilation, lowered, Except.mapError, Bind.bind, Except.bind] at checked
  | ok symbolic =>
    cases adapted : FirTalos.adapt symbolic with
    | error =>
      simp [checkUnifiedCompilation, lowered, adapted, Except.mapError, Bind.bind,
        Except.bind] at checked
    | ok target =>
      cases resolved : resolveHosts symbolic with
      | error =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind,
          Except.bind] at checked
      | ok hosts =>
        simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind,
          Except.bind, Pure.pure, Except.pure] at checked
        subst compiled
        refine ⟨rfl, ?_, adapted, resolved⟩
        cases validated : validateModule symbolic with
        | error => simp [resolveHosts, validated, Bind.bind, Except.bind] at resolved
        | ok value => cases value; rfl

private def mixedEnd : Nat :=
  heapBase + constructorAllocationBytes someInfo +
    (ClosureLayout.ofCaptures #[.tobject]).allocationBytes +
    (ClosureLayout.ofCaptures #[.tobject, .tobject]).allocationBytes

/-- Only the prefix exercised by this fixture is required in the host heap.
The generated module still uses the normal Wasm initial store and host tables. -/
private def mixedStore (symbolic : Fir.Wasm.Module) (wasm : Wasm.Module) : Wasm.Store Host :=
  replaceHeap (initialStore symbolic wasm unifiedProvider) { memory := Array.replicate mixedEnd 0 }

private def releasedHeader (bytes : UInt32) : Header :=
  { kind := .freed, persistent := false, live := false, refCount := 0, allocationBytes := bytes }

private def ctorAddr := Word32.ofUInt32 1024
private def firstClosureAddr := Word32.ofUInt32 1064
private def secondClosureAddr := Word32.ofUInt32 1104

private structure MixedWasmPost (final : Wasm.Store Host) (values : List Wasm.Value) : Prop where
  returned : values = [.i32 15]
  clear : final.host.failure? = none
  cursor : final.host.runtime.heap.heapCursor = mixedEnd
  size : final.host.runtime.heap.memory.size = mixedEnd
  ctor : Header.read final.host.runtime.heap.memory ctorAddr = .ok (releasedHeader 40)
  firstClosure : Header.read final.host.runtime.heap.memory firstClosureAddr = .ok (releasedHeader 40)
  secondClosure : Header.read final.host.runtime.heap.memory secondClosureAddr = .ok (releasedHeader 48)
  globals : final.host.runtime.globals = ConcreteGlobals.declare []
  world : final.host.runtime.world = 0
  trace : final.host.runtime.trace = #[]

private def mixedWitness (final : Wasm.Store Host) : RefinementWitness :=
  (initialWitness final.host.closureDispatch final.host.closureDescriptors
    |>.bindConstructor 0 ctorAddr someInfo #[.tobject]
    |>.bindClosure 1 firstClosureAddr targetName 3 #[.tobject]
    |>.bindClosure 2 secondClosureAddr targetName 3 #[.tobject, .tobject])

private theorem mixedLocation {final : Wasm.Store Host} {location : Location} {address : Word32}
    (found : (mixedWitness final).locations.lookup? location = some address) :
    (location = 0 ∧ address = ctorAddr) ∨ (location = 1 ∧ address = firstClosureAddr) ∨
      (location = 2 ∧ address = secondClosureAddr) := by
  simp only [mixedWitness, initialWitness, RefinementWitness.bindConstructor,
    RefinementWitness.bindClosure, LocationMap.lookup?] at found
  split at found
  · exact .inr (.inr ⟨Eq.symm (by assumption), Option.some.inj found |>.symm⟩)
  split at found
  · exact .inr (.inl ⟨Eq.symm (by assumption), Option.some.inj found |>.symm⟩)
  split at found
  · exact .inl ⟨Eq.symm (by assumption), Option.some.inj found |>.symm⟩
  · contradiction

private theorem mixedDescriptor {final : Wasm.Store Host} {address : Word32}
    {descriptor : AllocationDescriptor}
    (found : (mixedWitness final).descriptors.lookup? address = some descriptor) :
    address = ctorAddr ∨ address = firstClosureAddr ∨ address = secondClosureAddr := by
  simp only [mixedWitness, initialWitness, RefinementWitness.bindConstructor,
    RefinementWitness.bindClosure, DescriptorMap.lookup?] at found
  have same {a b : Word32} (eq : a.value = b.value) : a = b := by
    cases a
    cases b
    cases eq
    rfl
  split at found
  · exact .inr (.inr (same (by assumption)).symm)
  split at found
  · exact .inr (.inl (same (by assumption)).symm)
  split at found
  · exact .inl (same (by assumption)).symm
  · contradiction

private theorem mixedCellIndex {location : Location} {cell : HeapCell}
    (found : findCell? mixedFinal.heap location = some cell) : location < 3 := by
  by_cases two : location = 2
  · subst location
    decide
  by_cases one : location = 1
  · subst location
    decide
  by_cases zero : location = 0
  · subst location
    decide
  simp [mixedFinal, findCell?, Ne.symm two, Ne.symm one, Ne.symm zero] at found

private theorem mixedHeaders {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : MixedWasmPost final values) (address : Word32)
    (present : address = ctorAddr ∨ address = firstClosureAddr ∨ address = secondClosureAddr) :
    ∃ header, Header.read final.host.runtime.heap.memory address = .ok header ∧
      address.classify = .heap ∧
      header = releasedHeader (if address.value = 1104 then 48 else 40) ∧
      headerBytes ≤ header.allocationBytes.toNat ∧
      header.allocationBytes.toNat % target.heapAlignment = 0 ∧
      address.value + header.allocationBytes.toNat ≤ final.host.runtime.heap.heapCursor := by
  rcases present with rfl | rfl | rfl
  · exact ⟨_, post.ctor, rfl, rfl, by decide, rfl, post.cursor ▸ (by decide)⟩
  · exact ⟨_, post.firstClosure, rfl, rfl, by decide, rfl, post.cursor ▸ (by decide)⟩
  · exact ⟨_, post.secondClosure, rfl, rfl, by decide, rfl, post.cursor ▸ (by decide)⟩

private theorem mixedCellRelation {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : MixedWasmPost final values) {location : Location} {cell : HeapCell} {address : Word32}
    (found : findCell? mixedFinal.heap location = some cell)
    (mapped : (mixedWitness final).locations.lookup? location = some address) :
    CellRel final.host.runtime.heap (mixedWitness final) address cell := by
  have dead : ∀ {address : Word32} {cell : HeapCell},
      cell.rc = 0 → cell.live = false →
      (∃ descriptor, (mixedWitness final).descriptors.lookup? address = some descriptor) →
      (address = ctorAddr ∨ address = firstClosureAddr ∨ address = secondClosureAddr) →
      CellRel final.host.runtime.heap (mixedWitness final) address cell := by
    intro address cell rc live descriptor present
    obtain ⟨header, read, classified, rfl, minimum, aligned, extent⟩ := mixedHeaders post address present
    refine .dead rc live descriptor ⟨⟨_, read, classified, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      minimum, aligned, ?_⟩, ?_⟩
    · simpa only [post.size, post.cursor] using extent
    · omega
  rcases mixedLocation mapped with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    cases found
    exact dead rfl rfl ⟨_, rfl⟩ (by simp)

private theorem mixedRuntimeRelated {final : Wasm.Store Host} {values : List Wasm.Value}
    (post : MixedWasmPost final values) :
    ConcreteRuntimeRel final.host.runtime (mixedWitness final) mixedFinal := by
  refine ⟨?_, ?_, post.world, ?_⟩
  · refine {
      frontier := ⟨?_, ?_, ?_⟩
      frontierBase := ?_
      witnessWellFormed := ?_
      locationsBeforeNext := fun _ _ found => mixedCellIndex found
      releaseFuelBound := ?_
      descriptorsOwned := ?_
      descriptorRegion := ?_
      descriptorDisjoint := ?_
      semanticToConcrete := ?_
      concreteToSemantic := ?_
      promoted := by intro _ _ present; cases present }
    · rw [post.cursor]; decide
    · rw [post.cursor, post.size]
    · intro address lower upper
      rw [post.cursor] at lower
      rw [post.size] at upper
      omega
    · rw [post.cursor]; decide
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro _ _ found
        rcases mixedLocation found with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      · intro left right address l r
        rcases mixedLocation l with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases mixedLocation r with ⟨rfl, eq⟩ | ⟨rfl, eq⟩ | ⟨rfl, eq⟩ <;>
          first | rfl | cases eq
      · intro _ _ found; cases found
      · intro _ _ _ found; cases found
      · intro _ _ _ _ _ found; cases found
    · rw [post.cursor]; decide
    · intro address descriptor found
      obtain ⟨_, _, _, _, minimum, _, extent⟩ := mixedHeaders post address (mixedDescriptor found)
      omega
    · intro address descriptor found
      obtain ⟨header, read, _, _, minimum, aligned, extent⟩ :=
        mixedHeaders post address (mixedDescriptor found)
      exact ⟨header, read, minimum, aligned, extent⟩
    · intro left right leftDescriptor rightDescriptor leftFound rightFound distinct leftH rightH l r
      obtain ⟨_, lread, _, rfl, _⟩ := mixedHeaders post left (mixedDescriptor leftFound)
      obtain ⟨_, rread, _, rfl, _⟩ := mixedHeaders post right (mixedDescriptor rightFound)
      rw [lread] at l
      rw [rread] at r
      cases l
      cases r
      rcases mixedDescriptor leftFound with rfl | rfl | rfl <;>
        rcases mixedDescriptor rightFound with rfl | rfl | rfl <;>
        first | exact (distinct rfl).elim | decide
    · intro location cell found
      have index := mixedCellIndex found
      interval_cases location <;> exact ⟨_, rfl, mixedCellRelation post found rfl⟩
    · intro location address found
      rcases mixedLocation found with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨_, rfl, mixedCellRelation post rfl found⟩
  · rw [post.globals]
    exact ConcreteGlobalsRel.declared _ []
  · rw [post.trace]
    exact ConcreteTraceRel.empty _

private def mixedWasmCheck : Prop :=
  match checkUnifiedCompilation mixedProgram with
  | .error _ => False
  | .ok compiled =>
    let wasm := compiled.target.wasmModule
    match wasm.findExport mixedEntry.toString with
    | none => False
    | some index =>
      match Wasm.run 64 wasm index (mixedStore compiled.symbolic wasm)
          [.i32 5] compiled.hosts.env with
      | .Success values final => MixedWasmPost final values
      | _ => False

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec
  Wasm.Mem.empty LinearMemory.withPages
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

private theorem mixedWasmComputes : mixedWasmCheck := by
  cbv
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The production Wasm export returns the replacement field after PAP
creation, underapplication, and saturation. Its final runtime refines all
three released source cells. The constructor and two closures account for
the entire cursor advance. -/
theorem reuseThenApply_wasm :
    ∃ symbolic target hosts,
      lowerSupported mixedProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule mixedEntry.toString
        (mixedStore symbolic target.wasmModule) [.i32 5] (fun final values =>
          RefinedReturnPost mixedFinal (nat 7) .tobject [] final values ∧
            final.host.runtime.heap.heapCursor = mixedEnd) := by
  have computed := mixedWasmComputes
  unfold mixedWasmCheck at computed
  split at computed
  · contradiction
  · rename_i compiled checked
    obtain ⟨lowered, validated, adapted, resolved⟩ := compilationEquations checked
    dsimp only at computed
    split at computed
    · contradiction
    · rename_i index exported
      refine ⟨_, _, _, lowered, validated, adapted, resolved, index, exported, ?_⟩
      split at computed
      · rename_i values final ran
        refine Wasm.TerminatesWith.of_run 64 values final ran ⟨?_, computed.cursor⟩
        exact ⟨mixedWitness final, .i32 15, mixedRuntimeRelated computed, computed.clear,
          .word32 (.tobject (.tagged (.immediate 7 (by decide)))), computed.returned⟩
      · contradiction

private def taggedEntry : Name := .num .anonymous 3

private def taggedDecl : LCNF.Decl .impure :=
  let decl := declaration taggedEntry #[parameter `input] (.code <|
    .let { fvarId := ⟨`taggedClosure⟩, binderName := `taggedClosure
           type := LCNF.ImpureType.tagged, value := .pap targetName #[.fvar ⟨`input⟩] } <|
      .return ⟨`taggedClosure⟩)
  { decl with type := LCNF.ImpureType.tagged }

def taggedProgram : ImpureProgram := ⟨#[targetDecl, taggedDecl]⟩

private def taggedFinal : RuntimeState := semanticClosureResult {} targetName 3 #[nat 2]

/-- At the tagged ABI, even a successful raw i32 closure return cannot satisfy
the unified result relation for a semantic heap reference. -/
theorem taggedHeapReturn_impossible {runtime : RuntimeState} {location : Location}
    {store : Wasm.Store Host} {results : List Wasm.Value} :
    ¬ RefinedReturnPost runtime (.object (.heap location)) .tagged [] store results := by
  rintro ⟨_, _, _, _, related, _⟩
  cases related <;> rename_i value <;> cases value

/-- Production source admission and the selected result kind allow this PAP,
but its source execution returns a heap closure. An extension needs a stricter
closure-result admission rule or a change to the shared ABI contract. -/
theorem taggedPartialApplication_boundary :
    supportedProgram taggedProgram = true ∧
    effectiveDeclarationResultKind? taggedDecl = some .tagged ∧
    ExecEvaluates validationExternals (initialState taggedProgram taggedEntry #[nat 2])
      (ReturnedObservation taggedFinal (.object (.heap 0))) ∧
    ∃ symbolic target hosts,
      lowerSupported taggedProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule taggedEntry.toString
        (initialStore symbolic target.wasmModule unifiedProvider) [.i32 5]
        (RefinedReturnPost taggedFinal (.object (.heap 0)) .tagged []) := by
  refine ⟨by cbv, rfl, ?_, ?_⟩
  · apply run_done_sound _ _ 8
    cbv
  · have checked : (checkUnifiedCompilation taggedProgram).isOk = true := by cbv
    cases equation : checkUnifiedCompilation taggedProgram with
    | error => simp [equation, Except.isOk, Except.toBool] at checked
    | ok compiled =>
      obtain ⟨lowered, validated, adapted, resolved⟩ := compilationEquations equation
      refine ⟨_, _, _, lowered, validated, adapted, resolved, ?_⟩
      intro terminates
      obtain ⟨_, _, fuel, runs⟩ := terminates
      obtain ⟨_, _, _, post⟩ := runs fuel (Nat.le_refl fuel)
      exact taggedHeapReturn_impossible post

private def missingCandidateEntry : Name := .num .anonymous 4
private def missingCandidateCallee : Name := .num .anonymous 5

private def scalarCallee : LCNF.Decl .impure :=
  declaration missingCandidateCallee
    #[parameter `captured, { parameter `unused with type := LCNF.ImpureType.uint64 }]
    (.code (.return ⟨`captured⟩))

private def missingCandidateDecl : LCNF.Decl .impure :=
  declaration missingCandidateEntry #[parameter `input] (.code <|
    bindLet `closure (.pap missingCandidateCallee #[.fvar ⟨`input⟩]) <|
    bindLet `answer (.fvar ⟨`closure⟩ #[.fvar ⟨`input⟩]) <|
    .return ⟨`answer⟩)

private def missingCandidateProgram : ImpureProgram := ⟨#[scalarCallee, missingCandidateDecl]⟩

private def missingCandidateFinal : RuntimeState :=
  { heap := [(0, released (semanticClosureCell missingCandidateCallee 2 #[nat 2]))]
    nextLocation := 1 }

private def candidateStore (symbolic : Fir.Wasm.Module) (wasm : Wasm.Module) : Wasm.Store Host :=
  replaceHeap (initialStore symbolic wasm unifiedProvider)
    { memory := Array.replicate (heapBase + (ClosureLayout.ofCaptures #[.tobject]).allocationBytes) 0 }

private def missingCandidateCheck : Prop :=
  match checkUnifiedCompilation missingCandidateProgram with
  | .error _ => False
  | .ok compiled =>
    let wasm := compiled.target.wasmModule
    let start := candidateStore compiled.symbolic wasm
    (.partialApply missingCandidateCallee 2 1 #[.tobject] .tobject) ∈
        compiled.symbolic.runtimeOperations.toList ∧
      (.closureMatches missingCandidateCallee 2 1) ∉ compiled.symbolic.runtimeOperations.toList ∧
      match wasm.findExport missingCandidateEntry.toString with
      | none => False
      | some index =>
        match Wasm.run 64 wasm index start [.i32 5] compiled.hosts.env with
        | .Trap final message => message = "unreachable" ∧ final.host.failure? = none
        | _ => False

private theorem missingCandidateComputes : missingCandidateCheck := by
  cbv
  refine ⟨.head _, ?_, trivial⟩
  intro member
  cases member with
  | tail _ rest =>
    cases rest with
    | tail _ rest =>
      cases rest with
      | tail _ rest => cases rest

/-- Local closure-flow admission and heap-compatible PAP results still allow a
call for which dispatch has no matcher at the actual capture count. The source
ignores the mismatched argument and returns the capture. The generated export
traps with its own tables installed, even before any host failure. -/
theorem saturatedClosureCandidate_boundary :
    supportedProgram missingCandidateProgram = true ∧
    ExecEvaluates validationExternals (initialState missingCandidateProgram missingCandidateEntry #[nat 2])
      (ReturnedObservation missingCandidateFinal (nat 2)) ∧
    ∃ symbolic target hosts,
      lowerSupported missingCandidateProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      (.partialApply missingCandidateCallee 2 1 #[.tobject] .tobject) ∈
        symbolic.runtimeOperations.toList ∧
      (.closureMatches missingCandidateCallee 2 1) ∉ symbolic.runtimeOperations.toList ∧
      let start := candidateStore symbolic target.wasmModule
      ClosureTablesAgree start
        (initialWitness (closureDispatch symbolic) (closureDescriptors symbolic)) ∧
      start.host.failure? = none ∧
      start.host.runtime.heap.AddressSpaceBudget (ClosureLayout.ofCaptures #[.tobject]).allocationBytes ∧
      (∃ index final,
        target.wasmModule.findExport missingCandidateEntry.toString = some index ∧
        Wasm.run 64 target.wasmModule index start [.i32 5] hosts.env = .Trap final "unreachable" ∧
        final.host.failure? = none) ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule missingCandidateEntry.toString
        start [.i32 5] (RefinedReturnPost missingCandidateFinal (nat 2) .tobject []) := by
  refine ⟨by cbv, ?_, ?_⟩
  · apply run_done_sound _ _ 16
    cbv
  · have computed := missingCandidateComputes
    unfold missingCandidateCheck at computed
    split at computed
    · contradiction
    · rename_i compiled checked
      obtain ⟨lowered, validated, adapted, resolved⟩ := compilationEquations checked
      obtain ⟨allocates, noMatcher, traps⟩ := computed
      have budget : MemoryState.AddressSpaceBudget
          (candidateStore compiled.symbolic compiled.target.wasmModule).host.runtime.heap
          (ClosureLayout.ofCaptures #[.tobject]).allocationBytes := by
        constructor
        · change 0 < heapBase
          decide
        · change heapBase + (ClosureLayout.ofCaptures #[.tobject]).allocationBytes ≤ wordModulus
          decide
      refine ⟨_, _, _, lowered, validated, adapted, resolved, allocates, noMatcher, ⟨rfl, rfl⟩,
        rfl, budget, ?_⟩
      split at traps
      · exact traps.elim
      · rename_i index exported
        split at traps
        · rename_i final message ran
          have failure : Wasm.run 64 compiled.target.wasmModule index
              (candidateStore compiled.symbolic compiled.target.wasmModule)
              [.i32 5] compiled.hosts.env = .Trap final "unreachable" := by
            simpa only [traps.1] using ran
          refine ⟨⟨index, final, exported, failure, traps.2⟩, ?_⟩
          rintro ⟨otherIndex, otherExport, bound, returns⟩
          have sameIndex := Option.some.inj (otherExport.symm.trans exported)
          subst otherIndex
          obtain ⟨_, _, success, _⟩ := returns (max bound 64) (Nat.le_max_left _ _)
          have completed : Wasm.run 64 compiled.target.wasmModule index
              (candidateStore compiled.symbolic compiled.target.wasmModule)
              [.i32 5] compiled.hosts.env ≠ .OutOfFuel := by
            rw [failure]
            intro different
            cases different
          have trap := Wasm.run_fuel_mono (Nat.le_max_right bound 64) completed
          cases success.symm.trans (trap.trans failure)
        all_goals exact traps.elim

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
