import FirBlueprint.Targets.UnifiedNaturalEntry
import FirBlueprint.Targets.CapturedRealAlgorithms

/-! A concrete encoder for the two captured list functions. Each cons is
allocated after its tail and its head, using the actual constructor host. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment (ObjectConstructor)
open FirBlueprint.Targets.UnifiedFragment
open private consInfo natValue immediateRelated relatedWord
  from FirBlueprint.Targets.CoreFragmentPreservation
open private fixtureRuntime fixtureInput fixtureNext
  from FirBlueprint.Targets.CapturedRealAlgorithms

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

/-- Input cost includes a promoted natural for each head above the
immediate limit. There is one constructor per nonempty suffix. -/
def bytes : List Nat → Nat
  | [] => 0
  | n :: ns => bytes ns + (naturalAllocationBytes n + constructorAllocationBytes consInfo)

def prepend? (st : Wasm.Store Host) (n : Nat) (tail : Word32) :
    Option (Wasm.Store Host × Word32) := do
  let (heap, head) ← (allocateNatural st.host.runtime.heap n).toOption
  let fields := [physicalOfLane (.word32 head), physicalOfLane (.word32 tail)]
  match (allocCtorFn consInfo #[.tobject, .tobject] .tobject).invoke (replaceHeap st heap) fields with
  | .Return [.i32 bits] after => some (after, Word32.ofUInt32 bits)
  | _ => none

def encode? (start : Wasm.Store Host) : List Nat → Option (Wasm.Store Host × Word32)
  | [] => some (start, Word32.encodeImmediate 0 (by decide))
  | n :: ns => do
    let (st, tail) ← encode? start ns
    prepend? st n tail

private theorem promote {s st w n reserve}
    (state : ExecutionState unifiedProvider s st w (naturalAllocationBytes n + reserve))
    (small : n ≤ maxTaggedPayload) :
    ∃ heap word next, allocateNatural st.host.runtime.heap n = .ok (heap, word) ∧
      w.Extends next ∧ ExecutionState unifiedProvider s (replaceHeap st heap) next reserve ∧
      ValueRel next .tobject (.word32 word) (natValue n) := by
  obtain ⟨heap, word, made, rest⟩ :=
    state.related.heap.frontier.allocateNatural_eq_ok_of_budget n state.budget (Nat.le_add_right ..)
  obtain ⟨next, grow, _, after, val⟩ := ConcreteRuntimeRel.allocateNatural state.related made
  simp only [literal, small, ↓reduceIte] at after val
  have room : heap.AddressSpaceBudget reserve := by simpa using rest
  exact ⟨_, _, _, made, grow, ⟨after, state.objects, state.installed, rfl,
    ⟨grow.closureDispatch.trans state.tables.dispatch,
     state.tables.descriptors.trans grow.closureDescriptors.symm⟩, room⟩, val⟩

theorem prepend {ns st w tail n reserve}
    (state : ExecutionState unifiedProvider (fixtureRuntime ns) st w
      (naturalAllocationBytes n + (constructorAllocationBytes consInfo + reserve)))
    (related : ValueRel w .tobject (.word32 tail) (fixtureInput ns))
    (small : n ≤ maxTaggedPayload) :
    ∃ after word next, prepend? st n tail = some (after, word) ∧
      ExecutionState unifiedProvider (fixtureRuntime (n :: ns)) after next reserve ∧
      ValueRel next .tobject (.word32 word) (fixtureInput (n :: ns)) := by
  obtain ⟨heap, head, middle, made, extension, ready, h⟩ := promote state small
  let fields := #[natValue n, fixtureInput ns]
  have layout : ObjectConstructor consInfo fields.size :=
    show ObjectConstructor consInfo 2 by decide +kernel
  have operands : List.Forall₂ (fun word value =>
      ValueRel middle .tobject (.word32 word) value) [head, tail] fields.toList :=
    .cons h (.cons (related.witnessExtension extension) .nil)
  have allocated := allocCtor_nonempty_eq (fixtureRuntime ns) consInfo fields rfl (by decide +kernel)
  obtain ⟨after, word, next, _, invoked, final, repr⟩ := ready.constructor
    (fieldKinds := #[.tobject, .tobject]) layout rfl operands allocated
  refine ⟨after, word, next, ?_, final, ?_⟩
  · simp only [List.map_cons, List.map_nil] at invoked
    simp only [prepend?, made, Except.toOption, Bind.bind, Option.bind_some, invoked]
    simp [physicalOfLane, Word32.ofUInt32_ofNat_value]
  · simpa only [fixtureInput, fixtureNext] using relatedWord repr

/-- Start with a fresh module, including its own closure tables and globals.
All allocation steps are performed by the executable encoder. -/
theorem encode (sym : Fir.Wasm.Module) (m : Wasm.Module)
    (xs : List Nat) (small : ∀ n ∈ xs, n ≤ maxTaggedPayload) {reserve : Nat}
    (room : heapBase + (bytes xs + reserve) ≤ wordModulus) :
    ∃ st word w, encode? (initialStore sym m unifiedProvider) xs = some (st, word) ∧
      ExecutionState unifiedProvider (fixtureRuntime xs) st w reserve ∧
      ValueRel w .tobject (.word32 word) (fixtureInput xs) := by
  induction xs generalizing reserve with
  | nil =>
    have fits : heapBase + reserve ≤ wordModulus := by simpa [bytes] using room
    exact ⟨_, _, initialWitness (closureDispatch sym) (closureDescriptors sym), rfl,
      ⟨ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym),
        by simp [fixtureRuntime, FirBlueprint.Targets.CoreFragment.AllObjectFields],
        rfl, rfl, ⟨rfl, rfl⟩, ⟨show 0 < heapBase by decide, fits⟩⟩,
      immediateRelated _ (n := 0) (by decide)⟩
  | cons n ns ih =>
    obtain ⟨st, tail, w, encoded, state, related⟩ :=
      ih (fun m mem => small m (by simp [mem]))
        (reserve := naturalAllocationBytes n + (constructorAllocationBytes consInfo + reserve))
        (by simpa only [bytes, Nat.add_assoc] using room)
    obtain ⟨after, word, next, step, ready, repr⟩ := prepend state related (small n (by simp))
    exact ⟨after, word, next, by simp [encode?, encoded, step], ready, repr⟩


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
