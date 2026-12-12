import FirBlueprint.Targets.UnboxAddress
import FirBlueprint.Contracts.SuccessfulExport

/-! A counterexample to the observation-facing successful export contract
using a real box, a real generated function and the full entry frame. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

variable {kind : BoxedScalarKind} {ctx sym fn target hosts}
  (row : ConcreteGeneratedInternalDeclaration (program kind) (declaration kind)
    ctx (body kind) sym fn target)
  (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)

theorem scalarEntry (same : spec.targetFunction = row.targetFunction)
    (x : BoxedScalar) :
    ∃ st w word,
      boxStep x.kind .tobject (initialStore sym target.wasmModule) [physicalOfLane x.lane] =
        .Return [physicalOfLane (.word32 word)] st ∧
      LCNFEntryCondition spec rejectExternals [] 0 (boxed {} x).1
        (env (boxed {} x).2) st w [physicalOfLane (.word32 word)] := by
  let initial := initialStore sym target.wasmModule
  let wit := initialWitness (closureDispatch sym) (closureDescriptors sym)
  have old : ConcreteRuntimeRel initial.host.runtime wit {} :=
    ConcreteRuntimeRel.moduleInitial _ _ (cacheDeclarations sym)
  have budget : initial.host.runtime.heap.AddressSpaceBudget boxScalarAllocationBytes :=
    ⟨show 0 < heapBase by decide, show heapBase + boxScalarAllocationBytes ≤ wordModulus by decide⟩
  obtain ⟨heap, word, allocated, rest⟩ :=
    old.heap.frontier.boxScalar_eq_ok_of_budget x budget (Nat.le_refl _)
  rw [Nat.sub_self] at rest
  obtain ⟨middle, object, w, growth, preserved, rt, repr, boxedEq⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.boxScalar old allocated
  have eq := Except.ok.inj (boxedEq.symm.trans (prepare {} x).1)
  have middleEq : middle = (boxed {} x).1 := congrArg Prod.fst eq
  have objectEq : object = (boxed {} x).2 := congrArg Prod.snd eq
  subst middle object
  obtain ⟨step, rel, repr'⟩ := boxStep_of_refines (initial := initial) rfl allocated boxedEq rt repr
  let st := replaceHeap initial heap
  have tables : ClosureTablesAgree st w := ⟨growth.closureDispatch, growth.closureDescriptors.symm⟩
  have params : bindParams (declaration kind).params #[(boxed {} x).2] =
      .ok (env (boxed {} x).2) := rfl
  have represented : ConstructorArgumentsRelated w [.tobject] [physicalOfLane (.word32 word)]
      [(boxed {} x).2] := .cons (.word32 repr') .nil
  have count := (generatedEntryFrame row (sources kind).2.1 params represented).2
  have cache : LazyCacheGlobalsRel w sym (boxed {} x).1 st := by
    refine LazyCacheGlobalsRel.empty (cacheEmpty spec.lowered) ?_
      (ConcreteGlobals.staticLayout_declare _) ?_ ?_
    · unfold boxed
      split <;> rfl
    all_goals intro _ _ present; simp [noInitializers spec.lowered] at present
  refine ⟨st, w, word, step, ?_⟩
  unfold LCNFEntryCondition
  rw [same]
  exact ⟨count.symm,
    ⟨ownershipFrame row (sources kind).2.1 params represented rel rfl tables rest, cache, tables⟩,
    ClosureAllocationsAbiAligned.ofPersistent
      (ClosureAllocationsAbiAligned.initial ctx.program _ _) preserved⟩

theorem selectedKind : spec.sourceResultKind = kind.abiKind := by
  have mem := Array.mem_of_find?_eq_some spec.sourceDeclarationFound
  simp [program] at mem
  have selected := spec.sourceResultSelected
  rw [mem] at selected
  exact Option.some.inj (selected.symm.trans (by cases kind <;> cbv))


/-- FIR returns the stored value from a heap unbox even if the
declaration requested a different kind. This is a body evaluation,
as required by the successful export property. -/
theorem heapRead (ctx : Fir.Wasm.Context) (kind : BoxedScalarKind) (x : BoxedScalar)
    (heap : x.kind.allowsTaggedRepresentation = false) :
    ExecEvaluates rejectExternals
      (sourceCodeState ctx (boxed {} x).1 (env (boxed {} x).2) (body kind))
      (ReturnedObservation (boxed {} x).1 x.semanticValue) := by
  apply run_done_sound _ _ 3
  simp [boxed, heap, run, executeStep, coreStep, evalLetValue, lookupValue, body, binder,
    sourceCodeState, env, unbox, getLiveCell, semanticBoxResult, semanticBoxCell, findCell?,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

theorem notSuccessful (same : spec.targetFunction = row.targetFunction)
    (x : BoxedScalar) (heap : x.kind.allowsTaggedRepresentation = false)
    (wrong : x.kind ≠ kind) (contract : ExternalSpec) :
    ¬ P_success spec contract rejectExternals := by
  intro success
  obtain ⟨st, w, word, _, entry⟩ := scalarEntry row spec same x
  obtain ⟨_, _, _, _, bound, runs⟩ := success (rejects contract)
    (finite spec.lowered) (addressSafe spec.lowered) row.contextCaches
    [] 0 _ _ st w _ entry _ x.semanticValue (heapRead ctx kind x heap) rfl
  obtain ⟨_, _, _, _, _, _, _, repr, _⟩ := runs bound (Nat.le_refl _)
  have eq := (precise repr).1
  rw [selectedKind spec] at eq
  apply wrong
  generalize x.kind = actual at eq ⊢
  cases actual <;> cases kind <;> cases eq <;> rfl

/-- For each supported result kind a single compiled export refutes
the property for every possible primitive external specification. -/
theorem refutation (kind : BoxedScalarKind) :
    ∃ sym target hosts ctx fn,
      ∃ spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString,
        spec.sourceResultKind = kind.abiKind ∧
        ∀ contract : ExternalSpec, ¬ P_success spec contract rejectExternals := by
  obtain ⟨supported, sym, target, hosts, lower, _, adapt, resolve⟩ := compiler kind
  obtain ⟨_, _, row, spec, same, _⟩ := rowExists supported lower adapt resolve
  let wrong : BoxedScalar := if kind = .uint64 then .usize 7 else .uint64 7
  exact ⟨_, _, _, _, _, spec, selectedKind spec,
    notSuccessful row spec same wrong (by cases kind <;> decide) (by cases kind <;> decide)⟩

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry
