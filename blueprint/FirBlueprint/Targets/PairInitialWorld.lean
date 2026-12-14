import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PapInitialState
import FirBlueprint.Targets.PipelineStack

/-! Production initial-state facts for the pair program, independent of
execution. Starting from `initialStore (symbolic q.first) wasm provider`,
these lemmas construct the initial `ExecutionState` for the exact
single-`.tobject` closure allocation reserve (with no installation, space,
or runtime-relation assumptions) and establish the `.tobject` argument
correspondence and source parameter bindings for arbitrary immediate-admissible
actuals `q.a` and `q.b`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- The module-entry store and witness for `symbolic q.first` establish the
initial `ExecutionState` for the pair program's exact single-`.tobject`
closure allocation reserve and closure ABI alignment for `q.source`, without
assuming provider installation, heap space, or runtime refinement. -/
theorem initialExecutionState
    (wasm : Wasm.Module) (provider : ConcreteExternalImpl) :
    ExecutionState provider {} (initialStore (symbolic q.first) wasm provider)
        (initialWitness (symbolic q.first).closureDispatch
          (symbolic q.first).closureDescriptors)
        (ClosureLayout.ofCaptures #[.tobject]).allocationBytes ∧
      ClosureAllocationsAbiAligned q.source
        (initialWitness (symbolic q.first).closureDispatch
          (symbolic q.first).closureDescriptors) :=
  papInitial_state (symbolic q.first) wasm q.source provider
    (ClosureLayout.ofCaptures #[.tobject]).allocationBytes (by decide)

/-- For arbitrary immediate-admissible `q.a` and `q.b`, the encoded `.tobject`
words correspond pointwise and on the reversed caller stack to `q.left`,
`q.right`, and `q.args`, and binding `(entry q.steps).params` produces
`q.parameters` with exact evaluation of `u`, `p`, and `(u, p)`. -/
theorem initialArguments
    (ha : q.a.toNat ≤ maxImmediatePayload)
    (hb : q.b.toNat ≤ maxImmediatePayload) :
    let w := initialWitness (symbolic q.first).closureDispatch
      (symbolic q.first).closureDescriptors
    let wa : UInt32 := UInt32.ofNat (q.a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (q.b.toNat * 2 + 1)
    let inputs : List Wasm.Value := [.i32 wb, .i32 wa]
    inputs.reverse = [.i32 wa, .i32 wb] ∧
    q.args.isEmpty = false ∧
    PhysicalValueRel w .tobject (.i32 wa) q.left ∧
    PhysicalValueRel w .tobject (.i32 wb) q.right ∧
    ConstructorArgumentsRelated w [.tobject, .tobject] [.i32 wa, .i32 wb] [q.left, q.right] ∧
    ConstructorArgumentsRelated w [.tobject, .tobject] inputs.reverse q.args.toList ∧
    bindParams (entry q.steps).params q.args = .ok q.parameters ∧
    evalArgs q.parameters #[.fvar u] = .ok #[q.left] ∧
    evalArgs q.parameters #[.fvar p] = .ok #[q.right] ∧
    evalArgs q.parameters #[.fvar u, .fvar p] = .ok q.args := by
  dsimp only
  obtain ⟨hRev, hNonempty, hArgs, hStack, hBind, hEvalU, hEvalP, hEvalBoth⟩ :=
    projection_two_inputs (symbolic q.first)
      (p₁ := param u ty) (p₂ := param p ty) (by decide) q.a q.b ha hb
  have hPointwise :
      PhysicalValueRel
          (initialWitness (symbolic q.first).closureDispatch
            (symbolic q.first).closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (q.a.toNat * 2 + 1))) q.left ∧
        PhysicalValueRel
          (initialWitness (symbolic q.first).closureDispatch
            (symbolic q.first).closureDescriptors)
          .tobject (.i32 (UInt32.ofNat (q.b.toNat * 2 + 1))) q.right := by
    cases hArgs with
    | cons hLeft hRest =>
      cases hRest with
      | cons hRight _ => exact ⟨hLeft, hRight⟩
  exact ⟨hRev, hNonempty, hPointwise.1, hPointwise.2, hArgs, hStack,
    hBind, hEvalU, hEvalP, hEvalBoth⟩

/-- Complete production initial-world facts for `q` at
`initialStore (symbolic q.first) wasm provider`, independent of execution:
initial `ExecutionState` for the exact closure allocation reserve,
`ConcreteRuntimeRel` to the empty runtime, `ClosureTablesAgree`,
`AddressSpaceBudget` for the closure allocation, `ClosureAllocationsAbiAligned`,
and the `.tobject` argument correspondence and source parameter binding for
arbitrary immediate-admissible `q.a` and `q.b`. -/
theorem initialWorld
    (wasm : Wasm.Module) (provider : ConcreteExternalImpl)
    (ha : q.a.toNat ≤ maxImmediatePayload)
    (hb : q.b.toNat ≤ maxImmediatePayload) :
    let store := initialStore (symbolic q.first) wasm provider
    let w := initialWitness (symbolic q.first).closureDispatch
      (symbolic q.first).closureDescriptors
    let reserve := (ClosureLayout.ofCaptures #[.tobject]).allocationBytes
    let wa : UInt32 := UInt32.ofNat (q.a.toNat * 2 + 1)
    let wb : UInt32 := UInt32.ofNat (q.b.toNat * 2 + 1)
    let inputs : List Wasm.Value := [.i32 wb, .i32 wa]
    ExecutionState provider {} store w reserve ∧
    ConcreteRuntimeRel store.host.runtime w {} ∧
    ClosureTablesAgree store w ∧
    store.host.runtime.heap.AddressSpaceBudget reserve ∧
    ClosureAllocationsAbiAligned q.source w ∧
    PhysicalValueRel w .tobject (.i32 wa) q.left ∧
    PhysicalValueRel w .tobject (.i32 wb) q.right ∧
    ConstructorArgumentsRelated w [.tobject, .tobject] inputs.reverse q.args.toList ∧
    bindParams (entry q.steps).params q.args = .ok q.parameters ∧
    evalArgs q.parameters #[.fvar u] = .ok #[q.left] ∧
    evalArgs q.parameters #[.fvar p] = .ok #[q.right] := by
  dsimp only
  obtain ⟨hState, hAligned⟩ := q.initialExecutionState wasm provider
  obtain ⟨_, _, hLeft, hRight, _, hStack, hBind, hEvalU, hEvalP, _⟩ :=
    q.initialArguments ha hb
  exact ⟨hState, hState.related, hState.tables, hState.budget, hAligned,
    hLeft, hRight, hStack, hBind, hEvalU, hEvalP⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
