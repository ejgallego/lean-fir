import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.PairCaptureStore

/-! Exact initial closure allocation address, post-capture heap cursor, and
extended witness lookups for `ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

private theorem word32_eq_heapBase_of_uint32_eq {word : Word32}
    (h : UInt32.ofNat word.value = UInt32.ofNat heapBase) :
    word.value = heapBase := by
  have hval : (Word32.ofUInt32 (UInt32.ofNat word.value)).value =
      (Word32.ofUInt32 (UInt32.ofNat heapBase)).value :=
    congrArg (fun u => (Word32.ofUInt32 u).value) h
  rw [Word32.ofUInt32_ofNat_value] at hval
  exact hval.trans (by decide)

/-- Any successful capture invocation of `partialApplyFn `project 2 1 #[.tobject] .tobject`
on the initial store `initialStore s.symbolic (s.physical s.symbolic) provider`
returns the concrete word at `heapBase`, advances the heap cursor to
`heapBase + 40`, and yields exact location-`0` and closure-descriptor lookups
in the extended initial witness. -/
theorem capture_address
    {provider : ConcreteExternalImpl} {args : List Wasm.Value}
    {word : Word32} {live : Wasm.Store Host}
    (invoked :
      (partialApplyFn `project 2 1 #[.tobject] .tobject).invoke
        (initialStore s.symbolic (s.physical s.symbolic) provider) args =
        .Return [.i32 (UInt32.ofNat word.value)] live) :
    let w := (initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
      0 word `project 2 #[.tobject]
    word.value = heapBase ∧
    live.host.runtime.heap.heapCursor = heapBase + 40 ∧
    w.locations.lookup? 0 = some word ∧
    w.descriptors.lookup? word = some (.closure `project 2 #[.tobject]) := by
  dsimp only
  have frontier :
      (initialStore s.symbolic (s.physical s.symbolic) provider).host.runtime.heap.FrontierInvariant :=
    MemoryState.initial_frontierInvariant
  obtain ⟨_, _, _, _, hCursor, hWord⟩ :=
    Invocation.partialApplyFn_return_store_and_cursor frontier invoked
  have hStartCursor :
      (initialStore s.symbolic (s.physical s.symbolic) provider).host.runtime.heap.heapCursor =
        heapBase := rfl
  have hAllocBytes : (ClosureLayout.ofCaptures #[.tobject]).allocationBytes = 40 := rfl
  rw [hStartCursor] at hWord hCursor
  rw [hAllocBytes] at hCursor
  exact ⟨word32_eq_heapBase_of_uint32_eq hWord, hCursor,
    RefinementWitness.lookup_bindClosure_location _ _ _ _ _ _,
    RefinementWitness.lookup_bindClosure_descriptor _ _ _ _ _ _⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
