import FirBlueprint.Targets.ScalarFragmentUniversalPreservation
import FirTalos.ConcreteSupportedPipeline

/-! Heap invariants across reference-count operations in the unified fragment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirBlueprint.Targets.CoreFragment

namespace FirBlueprint.Targets.UnifiedFragment

private theorem findOfLive {runtime : RuntimeState} {location : Location} {cell : HeapCell}
    (live : getLiveCell runtime location = .ok cell) : findCell? runtime.heap location = some cell := by
  unfold getLiveCell at live
  split at live <;> try contradiction
  split at live <;> cases live
  assumption

private theorem cellObjectFrame {heap post : Heap} {id : Location} {old cell : HeapCell}
    (found : findCell? heap id = some old) (same : cell.object = old.object)
    (replaced : replaceCell heap id cell = some post) :
    ∀ location newCell, (location, newCell) ∈ post →
      ∃ oldCell, (location, oldCell) ∈ heap ∧ newCell.object = oldCell.object := by
  induction heap generalizing post with
  | nil => simp [findCell?] at found
  | cons row rest ih =>
    obtain ⟨index, head⟩ := row
    by_cases atHead : index = id
    · subst index
      simp [findCell?] at found
      subst old
      simp [replaceCell] at replaced
      subst post
      intro loc newCell member
      rcases List.mem_cons.mp member with hit | other
      · cases hit
        exact ⟨head, by simp, same⟩
      · exact ⟨newCell, List.mem_cons_of_mem _ other, rfl⟩
    · have tailFound : findCell? rest id = some old := by simpa [findCell?, atHead] using found
      cases replacedTail : replaceCell rest id cell with
      | none => simp [replaceCell, atHead, replacedTail] at replaced
      | some newTail =>
        simp [replaceCell, atHead, replacedTail] at replaced
        subst post
        intro loc newCell member
        rcases List.mem_cons.mp member with hit | other
        · cases hit
          exact ⟨head, by simp, rfl⟩
        · obtain ⟨prior, present, object⟩ := ih tailFound replacedTail loc newCell other
          exact ⟨prior, List.mem_cons_of_mem _ present, object⟩

private theorem fieldsAfterSet {before after : RuntimeState} {location : Location}
    {old newCell : HeapCell} (fields : AllObjectFields before)
    (found : findCell? before.heap location = some old) (same : newCell.object = old.object)
    (updated : setCell before location newCell = .ok after) : AllObjectFields after := by
  unfold setCell at updated
  split at updated
  · rename_i post replaced
    cases updated
    intro id cell ctor member kind
    obtain ⟨prior, present, object⟩ := cellObjectFrame found same replaced id cell member
    exact fields id prior ctor present (object.symm.trans kind)
  · contradiction

private theorem fieldsAfterIncrement {before after : RuntimeState} {object : Value} {amount : Nat}
    (fields : AllObjectFields before) (updated : incValue before object amount true = .ok after) :
    AllObjectFields after := by
  cases object with
  | object ref =>
    cases ref with
    | tagged _ => cases updated; exact fields
    | heap location =>
      change incLocation before location amount = .ok after at updated
      unfold incLocation at updated
      cases hit : getLiveCell before location with
      | error _ => simp [hit, Bind.bind, Except.bind] at updated
      | ok cell =>
        have found := findOfLive hit
        simp only [hit, Bind.bind, Except.bind] at updated
        split at updated
        · cases updated; exact fields
        · refine fieldsAfterSet fields found ?_ updated; rfl
  | _ => cases updated

private theorem fieldsAfterFold {α : Type} {step : RuntimeState → α → Except RuntimeFault RuntimeState}
    (preserves : ∀ {before after item}, AllObjectFields before →
      step before item = .ok after → AllObjectFields after)
    {items : List α} {before after : RuntimeState} (fields : AllObjectFields before)
    (updated : items.foldlM step before = .ok after) : AllObjectFields after := by
  induction items generalizing before with
  | nil => cases updated; exact fields
  | cons item rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at updated
    cases hit : step before item with
    | error _ => simp [hit] at updated
    | ok middle =>
      rw [hit] at updated
      exact ih (preserves fields hit) updated

private theorem fieldsAfterRelease {fuel location : Nat} {before after : RuntimeState}
    (fields : AllObjectFields before) (updated : decLocationFuel fuel before location = .ok after) :
    AllObjectFields after := by
  induction fuel generalizing before after location with
  | zero => cases updated
  | succ fuel ih =>
    simp only [decLocationFuel] at updated
    cases hit : getLiveCell before location with
    | error _ => simp [hit, Bind.bind, Except.bind] at updated
    | ok cell =>
      have found := findOfLive hit
      simp only [hit, Bind.bind, Except.bind] at updated
      split at updated
      · cases updated; exact fields
      split at updated
      · cases updated
      split at updated
      · refine fieldsAfterSet fields found ?_ updated; rfl
      · cases set : setCell before location {cell with rc := 0, live := false} with
        | error _ => rw [set] at updated; contradiction
        | ok middle =>
          rw [set] at updated
          dsimp only at updated
          rw [← Array.foldlM_toList] at updated
          have kept : AllObjectFields middle := fieldsAfterSet fields found (by rfl) set
          refine fieldsAfterFold ?_ kept updated
          · intro start stop value objects release
            cases value with
            | object ref =>
              cases ref with
              | heap child => exact ih objects release
              | tagged _ => cases release; exact objects
            | _ => cases release; exact objects

private theorem fieldsAfterDecrement {before after : RuntimeState} {object : Value} {amount : Nat}
    (fields : AllObjectFields before) (updated : decValue before object amount true = .ok after) :
    AllObjectFields after := by
  apply fieldsAfterFold (fun {start stop value} objects release => ?_) fields updated
  cases value with
  | object ref =>
    cases ref with
    | tagged _ => cases release; exact objects
    | heap _ => exact fieldsAfterRelease objects release
  | _ => cases release

/-- The state required by a continuation after a local operation. -/
structure ExecutionState (provider : ConcreteExternalImpl) (runtime : RuntimeState)
    (store : Wasm.Store Host) (witness : RefinementWitness) (reserve : Nat) : Prop where
  related : ConcreteRuntimeRel store.host.runtime witness runtime
  objects : AllObjectFields runtime
  installed : store.host.externals = provider
  clear : store.host.failure? = none
  tables : ClosureTablesAgree store witness
  budget : store.host.runtime.heap.AddressSpaceBudget reserve

private theorem ExecutionState.replaceHeap {provider runtime store witness reserve}
    (state : ExecutionState provider runtime store witness reserve)
    {heap : MemoryState} {after : RuntimeState}
    (related : ConcreteRuntimeRel (replaceHeap store heap).host.runtime witness after)
    (objects : AllObjectFields after) (cursor : heap.heapCursor = store.host.runtime.heap.heapCursor) :
    ExecutionState provider after (replaceHeap store heap) witness reserve :=
  ⟨related, objects, state.installed, rfl, ⟨state.tables.dispatch, state.tables.descriptors⟩,
    by exact ⟨cursor.symm ▸ state.budget.cursorPositive, cursor.symm ▸ state.budget.endWithinAddressSpace⟩⟩

theorem ExecutionState.increment {provider runtime store witness reserve}
    (state : ExecutionState provider runtime store witness reserve)
    {word : Word32} {value : Value} {amount : Nat} {after : RuntimeState}
    (operand : ValueRel witness .tobject (.word32 word) value)
    (updated : incValue runtime value amount true = .ok after)
    (fits : ∀ location cell, value = .object (.heap location) →
      findCell? runtime.heap location = some cell → cell.rc + amount < UInt32.size) :
    ∃ next, (incrementFn amount true).invoke store [physicalOfLane (.word32 word)] = .Return [] next ∧
      ExecutionState provider after next witness reserve := by
  obtain ⟨heap, invoked, post, cursor, _⟩ := incrementStep_of_refines_with_capacity state.related operand updated fits
  exact ⟨_, invoked, state.replaceHeap post (fieldsAfterIncrement state.objects updated) cursor⟩

theorem ExecutionState.decrement {provider runtime store witness reserve}
    (state : ExecutionState provider runtime store witness reserve)
    {word : Word32} {value : Value} {amount : Nat} {after : RuntimeState}
    (fields : Option Nat) (operand : ValueRel witness .tobject (.word32 word) value)
    (updated : decValue runtime value amount true = .ok after) :
    ∃ next, (decrementFn amount true fields).invoke store [physicalOfLane (.word32 word)] = .Return [] next ∧
      ExecutionState provider after next witness reserve := by
  obtain ⟨heap, invoked, post, cursor, _⟩ := decrementStep_of_refines_with_capacity
    (objectFields? := fields) state.related operand state.tables.descriptors updated
  exact ⟨_, invoked, state.replaceHeap post (fieldsAfterDecrement state.objects updated) cursor⟩

open private FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget FirBlueprint.Targets.ScalarFragment.scalarFieldsAfterBox from FirBlueprint.Targets.ScalarFragmentUniversalPreservation
open private FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor from FirBlueprint.Targets.CoreFragmentUniversal
open FirBlueprint.Contracts.CoreFragment (ObjectConstructor)
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

/-- Scalar boxes consume the charge determined by their concrete representation. -/
theorem ExecutionState.boxScalar {provider runtime store witness reserve} {s : BoxedScalar}
    {middle : RuntimeState} {value : Value}
    (state : ExecutionState provider runtime store witness (scalarBoxAllocationBytes value + reserve))
    (boxed : box runtime s.kind.semanticType s.semanticValue = .ok (middle, value)) :
    let kind := boxResultKind s.kind.semanticType .tobject
    ∃ after word next, witness.Extends next ∧
      (boxFn s.kind kind).invoke store [physicalOfLane s.lane] =
        .Return [physicalOfLane (.word32 word)] after ∧
      ExecutionState provider middle after next reserve ∧ ValueRel next kind (.word32 word) value := by
  obtain ⟨heap, word, allocated, rest⟩ := FirBlueprint.Targets.ScalarFragment.scalarBoxWithinBudget
    state.related.heap.frontier boxed state.budget
  obtain ⟨_, _, next, growth, _, related, repr, source⟩ := FirTalos.Concrete.ConcreteRuntimeRel.boxScalarAtResultKind state.related allocated
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (source.symm.trans boxed))
  obtain ⟨invoked, post, result⟩ := boxStep_of_refines rfl allocated boxed related repr
  exact ⟨_, word, next, growth, invoked, ⟨post,
    FirBlueprint.Targets.ScalarFragment.scalarFieldsAfterBox state.objects rfl boxed,
    state.installed, rfl, ⟨growth.closureDispatch.trans state.tables.dispatch,
      state.tables.descriptors.trans growth.closureDescriptors.symm⟩, rest⟩, result⟩

private theorem allocCtorTables {info kinds kind st args values final}
    (returned : allocCtorStep info kinds kind st args = .Return values final) :
    final.host.closureDispatch = st.host.closureDispatch ∧
      final.host.closureDescriptors = st.host.closureDescriptors := by
  simp only [allocCtorStep] at returned
  split at returned <;> try contradiction
  split at returned <;> try contradiction
  split at returned <;> cases returned
  exact ⟨rfl, rfl⟩

theorem ExecutionState.constructor {provider runtime store witness reserve}
    {info : LCNF.CtorInfo} {fields : Array Value} {words : List Word32} {fieldKinds : Array AbiKind}
    {middle : RuntimeState} {value : Value}
    (state : ExecutionState provider runtime store witness (constructorAllocationBytes info + reserve))
    (layout : ObjectConstructor info fields.size) (lanes : fieldKinds.size = fields.size)
    (operands : List.Forall₂ (fun word value => ValueRel witness .tobject (.word32 word) value)
      words fields.toList)
    (source : allocCtor runtime info fields = .ok (middle, value)) :
    ∃ final word next, witness.Extends next ∧
      (allocCtorFn info fieldKinds .tobject).invoke store (words.map (fun w => physicalOfLane (.word32 w))) =
        .Return [physicalOfLane (.word32 word)] final ∧
      ExecutionState provider middle final next reserve ∧
      PhysicalValueRel next .tobject (physicalOfLane (.word32 word)) value := by
  obtain ⟨after, word, next, _, _, step, invoked, post, result, growth, prov, clear, budget⟩ :=
    FirBlueprint.Targets.CoreFragment.constructorHostStep state.related layout lanes operands state.budget
      (Nat.le_add_right ..)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (step.symm.trans source))
  have tables := allocCtorTables (kind := .tobject) invoked
  have allObjects {xs ys} (pairs : List.Forall₂
      (fun word value => ValueRel witness .tobject (.word32 word) value) xs ys) :
      ∀ v ∈ ys, ∃ ref, v = .object ref := by
    induction pairs with
    | nil => simp
    | cons h _ ih =>
      intro v member
      rcases List.mem_cons.mp member with rfl | tail
      · cases h
        exact ⟨_, rfl⟩
      · exact ih v tail
  have objects (v : Value) (mem : v ∈ fields) := allObjects operands v (Array.mem_toList_iff.mpr mem)
  exact ⟨after, word, next, growth, invoked, ⟨post,
    FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor state.objects objects source,
    prov.trans state.installed, clear, ⟨growth.closureDispatch.trans (state.tables.dispatch.trans tables.1.symm),
      tables.2.trans (state.tables.descriptors.trans growth.closureDescriptors.symm)⟩, by simpa using budget⟩,
    result⟩

end FirBlueprint.Targets.UnifiedFragment
