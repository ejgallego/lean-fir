import FirBlueprint.Targets.UnifiedGuardCheck

/-! Exact domain and rejection modes of the unified concrete Array push. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open private mappedObject headerOfLiveArray readUniqueArray uniqueArrayHeader
  from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic

variable {before : ConcreteRuntimeState} {s : RuntimeState} {w : RefinementWitness}
  {l : Location} {receiver word : Word32} {c : HeapCell} {data : Array Value} {cap : Nat}
  {request : ConcreteExternalRequest}

private theorem pushCall (name : request.name = ``Array.push)
    (kind : request.resultKind = .tobject)
    (args : request.args = #[.word32 .zero, .word32 receiver, .word32 word]) :
    unifiedProvider.call request before = do
      let _ ← uniqueArrayHeader before.heap receiver
      let heap ← pushResidentArrayElementInPlaceRaw before.heap receiver word
      return concreteArrayPushResponse before heap receiver := by
  simp [unifiedProvider, arrayExternalProvider, name, kind, args, Word32.zero,
    FirBlueprint.Contracts.UnifiedFragment.NatOperation.ofName]

theorem pushOwnershipFault (related : LiveHeapRel before.heap w s)
    (repr : ValueRel w .tobject (.word32 receiver) (.object (.heap l)))
    (array : LiveArray s l c data cap)
    (name : request.name = ``Array.push) (kind : request.resultKind = .tobject)
    (args : request.args = #[.word32 .zero, .word32 receiver, .word32 word])
    (bad : c.persistent = true ∨ c.rc ≠ 1) :
    unifiedProvider.call request before = .error (.source .expectedObject) := by
  obtain ⟨header, layout, rc, persistent⟩ := headerOfLiveArray related (mappedObject repr) array
  rw [pushCall name kind args]
  have fail : header.persistent = true ∨ header.refCount ≠ 1 := by
    rcases bad with pers | shared
    · exact .inl (persistent.trans pers)
    · exact .inr fun eq => shared (rc.symm.trans (congrArg UInt32.toNat eq))
  rcases fail with pers | shared
  · simp [uniqueArrayHeader, layout.readHeader, pers, Bind.bind, Except.bind]
    rfl
  · simp [uniqueArrayHeader, layout.readHeader, shared, Bind.bind, Except.bind]
    rfl

theorem pushCapacityFault (related : LiveHeapRel before.heap w s)
    (repr : ValueRel w .tobject (.word32 receiver) (.object (.heap l)))
    (array : LiveArray s l c data cap)
    (name : request.name = ``Array.push) (kind : request.resultKind = .tobject)
    (args : request.args = #[.word32 .zero, .word32 receiver, .word32 word])
    (ordinary : c.persistent = false) (unique : c.rc = 1) (full : data.size = cap) :
    unifiedProvider.call request before =
      .error (.source (.objectFieldOutOfBounds data.size cap)) := by
  have mapped := mappedObject repr
  obtain ⟨header, layout, _, _⟩ := headerOfLiveArray related mapped array
  obtain ⟨_, read⟩ := readUniqueArray related mapped array ordinary unique
  have size := related.readResidentArraySize_refines mapped array.found array.live array.shape
  rw [pushCall name kind args]
  simp [read, pushResidentArrayElementInPlaceRaw, size, writeResidentArrayCapacityElementRaw,
    layout.readHeader, layout.physicalCapacity, full, Bind.bind, Except.bind]
  rfl

theorem pushSuccess_iff {item}
    (related : LiveHeapRel before.heap w s)
    (repr : ValueRel w .tobject (.word32 receiver) (.object (.heap l)))
    (value : ValueRel w .tobject (.word32 word) item)
    (array : LiveArray s l c data cap)
    (name : request.name = ``Array.push) (kind : request.resultKind = .tobject)
    (args : request.args = #[.word32 .zero, .word32 receiver, .word32 word]) :
    (∃ response, unifiedProvider.call request before = .ok response) ↔
      c.persistent = false ∧ c.rc = 1 ∧ data.size < cap := by
  constructor
  · rintro ⟨response, success⟩
    have good : ¬ (c.persistent = true ∨ c.rc ≠ 1) := by
      intro bad
      rw [pushOwnershipFault related repr array name kind args bad] at success
      contradiction
    simp at good
    refine ⟨good.1, good.2, ?_⟩
    by_contra insufficient
    have full := Nat.le_antisymm array.sizeFits (Nat.le_of_not_gt insufficient)
    rw [pushCapacityFault related repr array name kind args good.1 good.2 full] at success
    contradiction
  · rintro ⟨ordinary, unique, spare⟩
    have mapped := mappedObject repr
    have descriptor := arrayDescriptor_of_mapped related mapped array.found array.live array.shape
    obtain ⟨_, read⟩ := readUniqueArray related mapped array ordinary unique
    obtain ⟨_, _, pushed, _⟩ :=
      related.pushResidentArrayElementInPlaceRaw_refines mapped array.found array.live array.shape
        descriptor _ _ spare value
    rw [pushCall name kind args]
    simp [read, pushed, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.Diagnostic
