import FirBlueprint.Targets.ObjectPhysicalErasure
import FirBlueprint.Targets.WarmCursor

/-! Exact initial closure allocation address, post-capture heap cursor, and
extended witness lookups for `ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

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
  exact warm_cursor (initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors)
    frontier invoked

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
