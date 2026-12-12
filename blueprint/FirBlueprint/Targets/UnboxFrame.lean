import FirBlueprint.Targets.UnboxBoundary

/-! Typed reads in the existing cost-indexed Talos law. The frame
tracks the source bindings consulted by this family of unboxes. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos (AdaptedModule LabelContext)
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame

abbrev Reads := FVarId → BoxedScalarKind → Prop

/-- Only the marked reads are constrained, and only on success. -/
def Typed (reads : Reads) (runtime : RuntimeState) (env : Env) : Prop :=
  ∀ {id kind object value}, reads id kind → lookup env id = some object →
    unbox runtime kind.semanticType object = .ok value →
      ∃ scalar : BoxedScalar, value = scalar.semanticValue ∧ scalar.kind = kind

theorem Typed.bindScalar {reads runtime env} (typed : Typed reads runtime env)
    (id : FVarId) (scalar : BoxedScalar) :
    Typed reads runtime (bind env id scalar.semanticValue) := by
  intro operand kind object value selected found success
  simp only [Fir.LeanIR.Impure.bind, lookup] at found
  split at found
  · cases found
    cases scalar <;> contradiction
  · exact typed selected found success

/-- Unboxing preserves any condition on the concrete runtime, witness
and unspent charge, including the ordinary address-space budget. -/
abbrev Resource := Nat → ConcreteRuntimeState → RefinementWitness → Prop

def Frame (keep : Resource) (reads : Reads) (fn : Fir.Wasm.Function) (bytes : Nat) (runtime : RuntimeState)
    (env : Env) (st : Wasm.Store Host) (locals : Wasm.Locals) (w : RefinementWitness) : Prop :=
  ConcreteLocalFrameAligned fn runtime env st locals w ∧
    keep bytes st.host.runtime w ∧ Typed reads runtime env

/-- The selected read and its compiler equations. The dynamic premise
is carried by the frame, which is indexed by the runtime and environment. -/
def Selected (reads : Reads) (ctx : Fir.Wasm.Context) (decl : LCNF.LetDecl .impure) : Prop :=
  ∃ (id : FVarId) (objectKind : AbiKind) (kind : BoxedScalarKind),
    decl.value = .unbox id ∧ decl.type = kind.semanticType ∧
    letValueKind decl = .ok kind.abiKind ∧
    Fir.Wasm.getLocal ctx id = .ok (.localGet id, objectKind) ∧
    objectKind.refines .tobject = true ∧
    Fir.Wasm.getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, kind.abiKind) ∧
    reads id kind

/-- Instantiate the production law using the actual source frame.
The compiler inversion follows the Talos direct-let unbox proof. -/
theorem runtimeLaw (keep : Resource) (reads : Reads)
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {sourceCode : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {target : AdaptedModule}
    {hosts : ResolvedHosts}
    (spec :
      ConcreteSupportedFunction program context sourceCode sourceModule
        sourceFunction target hosts)
    {labels : LabelContext} :
    DirectLetRuntimeRefinesWithCost context sourceModule sourceFunction labels
      target.wasmModule hosts.env (Selected reads context)
      directLetAllocationCost
      (Frame keep reads sourceFunction) := by
  intro sourceRuntime nextRuntime sourceEnv decl sourceValue valueCode
    targetValue targetStore targetLocals resultIndex remainingBytes witness
    supported _ budgeted sourceStep stateRelated valueCompiled valueAdapted
    resultFound
  obtain ⟨aligned, kept, typed⟩ := budgeted
  rcases supported with
    ⟨objectId, objectKind, kind, valueEq, resultTypeEq, valueKind,
      objectCompiled, objectRefines, resultCompiled, selected⟩
  obtain ⟨sourceObject, rfl, sourceLookup, unboxed⟩ :=
    sourceLetResult_unbox_eq valueEq resultTypeEq sourceStep
  have expectedCompiled :
      Fir.Wasm.compileLetValue context decl =
        .ok [.localGet objectId,
          .call (.runtime (.unbox kind.abiKind))] :=
    compileLetValue_unbox valueEq valueKind objectCompiled
  rw [expectedCompiled] at valueCompiled
  injection valueCompiled with valueCodeEq
  subst valueCode
  obtain ⟨indices, callIndex, objectFound, callFound, targetValueEq⟩ :=
    instructions_localGets_call_eq
      (fvarIds := [objectId])
      (operation := .unbox kind.abiKind) valueAdapted
  cases objectFound with
  | cons objectFound noMore =>
      cases noMore
      subst targetValue
      obtain ⟨alignedObjectIndex, alignedObjectFound, objectKindAt⟩ :=
        spec.localsAligned objectCompiled
      rw [objectFound] at alignedObjectFound
      injection alignedObjectFound with objectIndexEq
      subst alignedObjectIndex
      obtain ⟨alignedResultIndex, alignedResultFound, resultKindAt⟩ :=
        spec.localsAligned resultCompiled
      rw [resultFound] at alignedResultFound
      injection alignedResultFound with resultIndexEq
      subst alignedResultIndex
      obtain ⟨objectPhysical, hObject, physicalRelated⟩ :=
        stateRelated.resolve sourceLookup objectFound objectKindAt
      have tobjectRelated := physicalRelated.toTObject objectRefines
      cases tobjectRelated with
      | word32 objectRelated =>
          have compatible := (unboxCompatible_iff unboxed).mpr (typed selected sourceLookup unboxed)
          obtain ⟨scalar, unboxObjectRelated, concreteRead, sourceValueEq⟩ :=
            FirTalos.Concrete.ConcreteRuntimeRel.unboxFacts_of_sourceCompatible
              stateRelated.1 objectRelated compatible unboxed
          subst sourceValue
          obtain ⟨updated, targetSet, nextFrameAligned⟩ :=
            aligned.set?
              (nextRuntime := nextRuntime)
              (nextEnv := bind sourceEnv decl.fvarId scalar.semanticValue)
              (nextStore := clearFailure targetStore)
              (nextWitness := witness)
              (physical := physicalOfLane scalar.lane) resultFound
          obtain ⟨imp, imported, inBounds, contracted, params, results⟩ :=
            spec.unboxCall callFound
          exact ⟨clearFailure targetStore, updated, witness,
            letStepSimulates_unbox valueEq resultTypeEq sourceLookup unboxed
              stateRelated resultFound resultKindAt hObject
              unboxObjectRelated concreteRead imported spec.hostsSatisfy
              inBounds contracted params results targetSet,
            by simp [clearFailure], by simp [clearFailure], rfl,
            nextFrameAligned, by
              simpa [directLetAllocationCost, valueEq, clearFailure] using
                kept, typed.bindScalar _ _⟩
      | word64 valueRelated => cases valueRelated
      | float32Bits valueRelated => cases valueRelated
      | float64Bits valueRelated => cases valueRelated


theorem flat {program ctx src symbolic fn target hosts reads labels decl raw code index}
    (spec : ConcreteSupportedFunction program ctx src symbolic fn target hosts)
    (shape : Selected reads ctx decl)
    (compiled : compileLetValue ctx decl = .ok raw)
    (adapted : FirTalos.instructions symbolic fn labels raw = .ok code) :
    StructuredWasmFlatProgram target.wasmModule (code ++ [.localSet index]) := by
  obtain ⟨_, _, _, eq, _, kind, localGet, _⟩ := shape
  exact spec.structuredFlatProgram_localRuntimeCall_of_compiler
    (compileLetValue_unbox eq kind localGet) compiled adapted

def single (id : FVarId) (kind : BoxedScalarKind) : Reads :=
  fun x k => x = id ∧ k = kind

theorem single_iff {id kind runtime env object value}
    (found : lookup env id = some object)
    (read : unbox runtime (BoxedScalarKind.semanticType kind) object = .ok value) :
    Typed (single id kind) runtime env ↔ SourceUnboxKindCompatible runtime kind object := by
  constructor
  · intro typed
    exact (unboxCompatible_iff read).mpr (typed ⟨rfl, rfl⟩ found read)
  · rintro ok x k o v ⟨rfl, rfl⟩ lookupEq success
    cases Option.some.inj (found.symm.trans lookupEq)
    exact (unboxCompatible_iff success).mp ok

abbrev Spine (reads : Reads) (ctx : Fir.Wasm.Context) (impl : ExternalImpl) :=
  BudgetedSpineEvaluates ctx impl (Selected reads ctx) (fun _ _ _ _ _ _ _ => False)
    directLetAllocationCost

/-- An arbitrary sequence of selected unboxes preserves the typed
read invariant and suffices for actual export execution. -/
theorem spineExport {keep : Resource} {program ctx code symbolic fn target hosts name reads impl runtime env
    result value bytes initial w} {parameters : List Wasm.Value}
    (spec : ConcreteSupportedExport program ctx code symbolic fn target hosts name)
    (run : Spine reads ctx impl runtime env code result value bytes)
    (related : StateRelated fn runtime env initial (spec.targetFunction.toLocals parameters.reverse) w)
    (frame : Frame keep reads fn bytes runtime env initial (spec.targetFunction.toLocals parameters.reverse) w)
    (count : parameters.length = spec.targetFunction.numParams)
    (tail : List Wasm.Value) :
    ExecEvaluates impl (sourceCodeState ctx runtime env code) (ReturnedObservation result value) ∧
    ∃ kind, ConcreteExportTerminatesWith hosts.env target.wasmModule name initial (parameters ++ tail)
      (RefinedReturnPost result value kind tail) := by
  obtain ⟨after, last, kind, physical, wp, rt, clear, repr⟩ :=
    codeWP_of_budgetedSpineEvaluates_exactReturn run spec.bodyAdapted spec.localsAligned related frame
      (runtimeLaw keep reads spec.toConcreteSupportedFunction) (by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ bad
        contradiction)
  obtain ⟨bound, terminates⟩ := spec.terminatesWithExactCore (callerTail := tail) count wp
  refine ⟨run.execEvaluates, kind, spec.targetFunctionIndex, spec.exported, bound, ?_⟩
  intro fuel enough
  obtain ⟨_, _, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, last, physical, rt, clear, repr, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame
