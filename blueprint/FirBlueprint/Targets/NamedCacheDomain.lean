import FirBlueprint.Targets.UnifiedNullary
import FirTalos.ConcreteObservationSensitivity

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

variable {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
  {st : Wasm.Store Host} {inputs : List Wasm.Value}
  {rt rt' : RuntimeState} {v v' : Value} {kind kind' : AbiKind}
  {tail tail' : List Wasm.Value}

/-- Two refinements of the very same export invocation agree on which
globals are initialized, even with different witnesses and result ABIs. -/
theorem cache_domain
    (left : ConcreteExportTerminatesWith env m label st inputs (RefinedReturnPost rt v kind tail))
    (right : ConcreteExportTerminatesWith env m label st inputs (RefinedReturnPost rt' v' kind' tail'))
    (name : Name) :
    (∃ val, findGlobal? rt.globals name = some val) ↔
      ∃ val, findGlobal? rt'.globals name = some val := by
  obtain ⟨_, _, ⟨_, _, lhs, _⟩, ⟨_, _, rhs, _⟩⟩ := left.postconditions_overlap right
  constructor
  · rintro ⟨val, found⟩
    obtain ⟨slot, lane, atSlot, full, _⟩ := lhs.globals.semanticToConcrete name val found
    obtain ⟨w, seen, _⟩ := rhs.globals.concreteToSemantic name slot lane atSlot full
    exact ⟨w, seen⟩
  · rintro ⟨val, found⟩
    obtain ⟨slot, lane, atSlot, full, _⟩ := rhs.globals.semanticToConcrete name val found
    obtain ⟨w, seen, _⟩ := lhs.globals.concreteToSemantic name slot lane atSlot full
    exact ⟨w, seen⟩

/-- Publishing a previously absent result changes the required postcondition
even when the heap, world, trace and returned value all stay the same.
Absence is tested at the body exit, since the body may itself fill a slot. -/
theorem publication_boundary {name : Name}
    (body : ConcreteExportTerminatesWith env m label st inputs (RefinedReturnPost rt v kind tail))
    (absent : findGlobal? rt.globals name = none) :
    (ReturnedObservation (rt.setGlobal name v) v = ReturnedObservation rt v ↔
      (rt.markPersistent v).heap = rt.heap) ∧
    ¬ ConcreteExportTerminatesWith env m label st inputs
      (RefinedReturnPost (rt.setGlobal name v) v kind tail) := by
  refine ⟨Nullary.observation_iff rt name v, ?_⟩
  intro named
  obtain ⟨_, present⟩ := (cache_domain body named name).mpr ⟨v, Nullary.published rt name v⟩
  rw [absent] at present
  contradiction

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
