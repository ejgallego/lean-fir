import FirBlueprint.Targets.UnifiedPushDomain
import FirBlueprint.Targets.UnifiedIncrementFirstOverflow

/-! The installed Array read retains the selected element or the
fallback. Only the selected, ordinary heap object can overflow. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument decodeNaturalLane decodeNaturalLane_refines)
open private mappedObject from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def Live (s : RuntimeState) (value : Value) : Prop :=
  ∀ l, value = .object (.heap l) →
    ∃ cell, findCell? s.heap l = some cell ∧ cell.live = true

def Full (s : RuntimeState) (value : Value) : Prop :=
  ∃ l cell, value = .object (.heap l) ∧ findCell? s.heap l = some cell ∧
    cell.persistent = false ∧ cell.rc = UInt32.size - 1

variable {s : RuntimeState} {w : RefinementWitness} {heap : MemoryState}
  {word : Word32} {value : Value}

theorem retain (related : LiveHeapRel heap w s)
    (repr : ValueRel w .tobject (.word32 word) value) (live : Live s value) :
    ∃ after, incValue s value 1 true = .ok after ∧
      ((Full s value ∧ incrementReference heap word 1 true =
        .error (.target IncrementFirstOverflow.overflowError)) ∨
      (¬Full s value ∧ ∃ result, incrementReference heap word 1 true = .ok result ∧
        LiveHeapRel result w after ∧ result.heapCursor = heap.heapCursor)) := by
  cases repr with
  | tobject object =>
    cases object with
    | tagged tag =>
      exact ⟨s, rfl, .inr ⟨by simp [Full], heap, related.incrementReference_tagged tag 1 true,
        related, rfl⟩⟩
    | @heap location ref =>
      cases ref with
      | mapped mapped =>
        obtain ⟨cell, found, active⟩ := live location rfl
        obtain ⟨_, old, relation⟩ := related.concreteToSemantic _ _ mapped
        cases Option.some.inj (found.symm.trans old)
        have target := relation.live_of_eq_true active
        cases persistent : cell.persistent with
        | true =>
          exact ⟨s, target.incValue_persistent_eq persistent s location found 1 true,
            .inr ⟨by simp [Full, found, persistent], heap,
              target.incrementReference_persistent_eq persistent 1 true, related, rfl⟩⟩
        | false =>
          by_cases fits : cell.rc + 1 < UInt32.size
          · obtain ⟨result, after, inc, semantic, post, cursor, _⟩ :=
              related.incrementReference_refines_with_capacity mapped found active 1 fits true
            exact ⟨after, semantic, .inr ⟨by simp [Full, found, persistent]; unfold UInt32.size at fits; omega,
              result, inc, post, cursor⟩⟩
          · obtain ⟨header, read, _, normal, pers, rc⟩ := target.ownershipHeader
            have prior : cell.rc = UInt32.size - 1 := by
              have bound := UInt32.toNat_lt_size header.refCount
              omega
            obtain ⟨after, changed, _⟩ := Fir.LeanIR.Impure.setCell_spec_of_find s location cell
              {cell with rc := cell.rc + 1} found
            have source : incValue s (.object (.heap location)) 1 true = .ok after := by
              simpa [incValue, incLocation, getLiveCell, found, active, persistent,
                Bind.bind, Except.bind] using changed
            have physical := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1
            exact ⟨after, source, .inl ⟨⟨location, cell, rfl, found, persistent, prior⟩,
              IncrementFirstOverflow.concreteHostFirstOverflow heap word header physical read
                normal (pers.trans persistent) (rc.trans prior)⟩⟩

/-- Selection does not require the unused fallback or other elements to
have reference-count headroom. It imposes no liveness on the result. -/
inductive Selected (s : RuntimeState) (w : RefinementWitness)
    (request : ConcreteExternalRequest) : Value → Prop where
  | read {l cell data cap fallback index pos} {f a i : Word32}
      (array : LiveArray s l cell data cap)
      (argument : NatArgument s index pos)
      (defaultRel : ValueRel w .tobject (.word32 f) fallback)
      (receiver : ValueRel w .tobject (.word32 a) (.object (.heap l)))
      (indexRel : ValueRel w .tobject (.word32 i) index)
      (name : request.name = ``Array.get!Internal)
      (result : request.resultKind = .tobject)
      (args : request.args = #[.word32 .zero, .word32 f, .word32 a, .word32 i]) :
      Selected s w request (data[pos]?.getD fallback)

variable {before : ConcreteRuntimeState} {request : ConcreteExternalRequest}

theorem select (related : LiveHeapRel before.heap w s) (read : Selected s w request value) :
    ∃ word, ValueRel w .tobject (.word32 word) value ∧
      unifiedProvider.call request before = do
        let result ← incrementReference before.heap word 1 true
        return concreteNaturalExternalResponse before result word := by
  cases read with
  | @read l cell data cap fallback index pos f a i array argument defaultRel receiver indexRel
      name result args =>
    have mapped := mappedObject receiver
    have size := related.readResidentArraySize_refines mapped array.found array.live array.shape
    have decoded := decodeNaturalLane_refines related indexRel argument
    by_cases inside : pos < data.size
    · have item := Array.getElem?_eq_getElem inside
      obtain ⟨selected, got, repr, _⟩ :=
        related.readResidentArrayElementBorrowed_refines mapped array.found array.live array.shape item
      refine ⟨selected, by simpa [item] using repr, ?_⟩
      simp [unifiedProvider, arrayExternalProvider, name, result, args, Word32.zero,
        FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName, size, decoded, inside,
        got, Bind.bind, Except.bind]
    · have absent : data[pos]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt inside)
      refine ⟨f, by simpa [absent] using defaultRel, ?_⟩
      simp [unifiedProvider, arrayExternalProvider, name, result, args, Word32.zero,
        FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName, size, decoded, inside,
        Bind.bind, Except.bind]
      rfl

theorem outcome (related : LiveHeapRel before.heap w s) (read : Selected s w request value)
    (live : Live s value) :
    ∃ after, incValue s value 1 true = .ok after ∧
      ((Full s value ∧ unifiedProvider.call request before =
        .error (.target IncrementFirstOverflow.overflowError)) ∨
      (¬Full s value ∧ ∃ result word, unifiedProvider.call request before =
          .ok (concreteNaturalExternalResponse before result word) ∧
        ValueRel w .tobject (.word32 word) value ∧ LiveHeapRel result w after ∧
        result.heapCursor = before.heap.heapCursor)) := by
  obtain ⟨word, repr, call⟩ := select related read
  obtain ⟨after, inc, cases⟩ := retain related repr live
  refine ⟨after, inc, ?_⟩
  rcases cases with ⟨full, bad⟩ | ⟨room, result, done, post, cursor⟩
  · exact .inl ⟨full, by rw [call, bad]; rfl⟩
  · exact .inr ⟨room, result, word, by rw [call, done]; rfl, repr, post, cursor⟩

theorem success_iff (related : LiveHeapRel before.heap w s) (read : Selected s w request value)
    (live : Live s value) :
    (∃ response, unifiedProvider.call request before = .ok response) ↔ ¬ Full s value := by
  obtain ⟨_, _, cases⟩ := outcome related read live
  rcases cases with ⟨full, bad⟩ | ⟨room, _, _, done, _⟩
  · simp [full, bad]
  · exact iff_of_true ⟨_, done⟩ room

theorem error_iff (related : LiveHeapRel before.heap w s) (read : Selected s w request value)
    (live : Live s value) (err : ConcreteError) :
    unifiedProvider.call request before = .error err ↔
      Full s value ∧ err = .target IncrementFirstOverflow.overflowError := by
  obtain ⟨_, _, cases⟩ := outcome related read live
  rcases cases with ⟨full, bad⟩ | ⟨room, _, _, done, _⟩
  · simp [full, bad, eq_comm]
  · simp [room, done]


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
