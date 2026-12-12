import FirBlueprint.Targets.UnifiedFailureExamples
import FirBlueprint.Targets.UnifiedNamedExecution

/-! A boxed UInt64 followed by one variable reference-count increment.
The source operation is unbounded, while the compiled export has the exact
32-bit headroom condition for the invocation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples (rcBound)
open LCNF.ImpureType (tobject uint64)

namespace FirBlueprint.Targets.UnifiedFragment.Increment

def entry : Name := `incrementBoxedUInt64

private def param : LCNF.Param .impure :=
  { fvarId := ⟨`input⟩, binderName := `input, type := uint64, borrow := false }

def boxDecl : LCNF.LetDecl .impure :=
  { fvarId := ⟨`boxed⟩, binderName := `boxed, type := tobject,
    value := .box uint64 ⟨`input⟩ }

def body (amount : Nat) : LCNF.Code .impure :=
  .let boxDecl <| .inc ⟨`boxed⟩ amount true false (.return ⟨`boxed⟩)

def declaration (amount : Nat) : LCNF.Decl .impure :=
  { name := entry, type := tobject, inlineAttr? := none, levelParams := [],
    params := #[param], value := .code (body amount) }

def program (amount : Nat) : ImpureProgram := ⟨#[declaration amount]⟩

def boxCell (payload : UInt64) (rc : Nat) : HeapCell :=
  { object := .boxed uint64 (.scalar (.uint64 payload)), rc }

def pointer : Value := .object (.heap 0)

def boxedRuntime (payload : UInt64) (rc : Nat) : RuntimeState :=
  { heap := [(0, boxCell payload rc)], nextLocation := 1 }

def finalRuntime (payload : UInt64) (amount : Nat) : RuntimeState :=
  boxedRuntime payload (1 + amount)

def initialArgs (payload : UInt64) : Array Value := #[.scalar (.uint64 payload)]

def initialEnv (payload : UInt64) : Env :=
  [(⟨`input⟩, .scalar (.uint64 payload))]

theorem admitted (amount : Nat) : UnifiedProgram (program amount) entry := by
  apply (checkUnifiedProgram_iff _ _).mp
  cbv

theorem rawReturns (amount : Nat) (payload : UInt64) :
    runProgram 5 validationExternals (program amount) entry
        (initialArgs payload) {} =
      .done (ReturnedObservation (finalRuntime payload amount) pointer) := by
  cbv

theorem execution (amount : Nat) (payload : UInt64)
    (headroom : 1 + amount < UInt32.size) :
    UnifiedExecutionBudget (program amount) [] {} (initialEnv payload) (body amount)
      (finalRuntime payload amount) (.returned pointer) boxScalarAllocationBytes := by
  have boxed : Fir.LeanIR.Impure.box {} uint64 (.scalar (.uint64 payload)) =
      .ok (boxedRuntime payload 1, pointer) := by
    rw [Fir.LeanIR.Impure.box]
    simp [Fir.LeanIR.Impure.boxUsesTaggedRepresentation_uint64,
      Fir.LeanIR.Impure.alloc, boxedRuntime, boxCell, pointer]
  have updated : incValue (boxedRuntime payload 1) pointer amount true =
      .ok (finalRuntime payload amount) := by
    rfl
  refine .letBind (headBytes := boxScalarAllocationBytes) (tailBytes := 0)
    (.box rfl rfl boxed) ?_
  refine .inc ?_ updated ?_ (.ret ?_)
  · simp [boxDecl, initialEnv, pointer, Fir.LeanIR.Impure.bind, lookup]
  · intro location cell object found
    simp only [pointer, Value.object.injEq, ObjectRef.heap.injEq] at object
    subst location
    have cellEq : cell = boxCell payload 1 := by
      simpa [boxedRuntime, findCell?] using found.symm
    subst cell
    simpa [boxCell] using headroom
  · simp [boxDecl, initialEnv, pointer, Fir.LeanIR.Impure.bind, lookup]

private theorem initialStateBudget :
    ExecutionState unifiedProvider {} Capacity.initial (initialWitness #[] #[])
      boxScalarAllocationBytes := by
  refine ⟨ConcreteRuntimeRel.moduleInitial #[] #[] [], ?_, rfl, rfl, ⟨rfl, rfl⟩,
    ?_⟩
  · simp [FirBlueprint.Targets.CoreFragment.AllObjectFields]
  · constructor <;> decide +kernel

private theorem inputNotErased (amount : Nat) :
    erasedOnlyParameter (program amount) (declaration amount) param = false := by
  cases h : erasedOnlyParameter (program amount) (declaration amount) param with
  | false => rfl
  | true =>
    have impossible := (erasedOnlyParameter_code_eq_true_iff
      (program amount) (declaration amount) param (body amount) rfl).mp h
    have carrier : erasedParameterCarrierType param.type = true := impossible.1
    change erasedParameterCarrierType uint64 = true at carrier
    rw [erasedParameterCarrierType_uint64] at carrier
    cases carrier

/-- One compiled export returns with refinements for every payload when this
invocation's source reference count fits the 32-bit target representation. -/
theorem safeExport (amount : Nat) (headroom : 1 + amount < UInt32.size) :
    ∃ symbolic target hosts,
      lowerSupported (program amount) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ payload, ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString
        Capacity.initial [.i64 payload]
        (RefinedReturnPost (finalRuntime payload amount) pointer .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, agree⟩ :=
    unifiedNamedExecution (decl := declaration amount) (body := body amount)
      (paramKinds := #[.uint64]) (resultKind := .tobject)
      (admitted amount) rfl rfl (by simp [declaration])
      (by
        unfold declarationParameterKinds?
        rw [show (declaration amount).params = #[param] from rfl,
          Array.mapM_eq_mapM_toList]
        have retained : declarationParamKind? (program amount)
            (declaration amount) param = some .uint64 := by
          have typed : abiKind? param.type = .ok (some .uint64) := by
            simpa [param] using Fir.Wasm.abiKind?_uint64
          simp [declarationParamKind?, typed, inputNotErased amount]
        simp [retained]) rfl
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro payload
  have bound : bindParams (declaration amount).params (initialArgs payload) =
      .ok (initialEnv payload) := by rfl
  have result := agree (runtime := {}) (initial := Capacity.initial)
    (w := initialWitness #[] #[]) (bytes := boxScalarAllocationBytes)
    (args := initialArgs payload) (env := initialEnv payload)
    (final := finalRuntime payload amount) (value := pointer)
    (physical := [physicalOfLane (.word64 payload)])
    initialStateBudget bound (.cons (.word64 .uint64) .nil)
    (execution amount payload headroom)
  simpa [physicalOfLane] using result.2

private theorem impossiblePost (amount : Nat) (payload : UInt64)
    (overflow : ¬ 1 + amount < UInt32.size) {store : Wasm.Store Host}
    {results : List Wasm.Value}
    (post : RefinedReturnPost (finalRuntime payload amount) pointer .tobject [] store results) :
    False := by
  rcases post with ⟨witness, physical, related, clear, repr, result⟩
  have refBound := rcBound (l := 0) (c := boxCell payload (1 + amount)) related.heap
    (by simp [finalRuntime, boxedRuntime, boxCell, findCell?]) (by simp [boxCell])
  have actualBound : 1 + amount < UInt32.size := by simpa [boxCell] using refBound
  exact False.elim (overflow actualBound)

/-- The source interpreter returns for every increment amount because its
reference count is a Nat. At and beyond the target boundary, no refined Wasm
return can represent that final reference count. -/
theorem overflowBoundary (amount : Nat) (payload : UInt64)
    (overflow : ¬ 1 + amount < UInt32.size) :
    ∃ symbolic target hosts,
      lowerSupported (program amount) = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      runProgram 5 validationExternals (program amount) entry (initialArgs payload) {} =
        .done (ReturnedObservation (finalRuntime payload amount) pointer) ∧
      ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString
        Capacity.initial [.i64 payload]
        (RefinedReturnPost (finalRuntime payload amount) pointer .tobject []) := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, validated, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly (admitted amount)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, rawReturns amount payload,
    ?_⟩
  intro terminates
  obtain ⟨index, exported, threshold, runs⟩ := terminates
  obtain ⟨values, store, ran, post⟩ := runs threshold (Nat.le_refl threshold)
  exact impossiblePost amount payload overflow post

end FirBlueprint.Targets.UnifiedFragment.Increment
