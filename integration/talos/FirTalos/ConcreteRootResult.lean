import FirTalos.ConcreteStructuredValidation

/-!
# Root result identity from the checked caller spine

The existing validated stack agreement already records the selected result ABI
of each suspended caller. Its oldest caller, or the active function when the
spine is empty, identifies the root result. Calls may change the active result
ABI without changing that root. Case labels do not change the caller spine.

This is an internal, root-indexed refinement of the existing stack agreement,
not a new source invariant or an application-supplied provenance map. The real
export entry constructs it below. Precise returns, direct lets and erased
default-only and tested object/UInt8 cases retain it. The validated case
dispatcher derives the applicable family from production validation and
composes those rooted producers without a caller-supplied case classifier.
Persistent and ordinary reference-count operations retain the same root by
reindexing their existing zero-step and two-step successors, respectively.
Validation-derived ordinary increment, decrement and explicit delete derive
their effect facts internally; increment retains its exact refcount headroom
premise. Delete includes erased physical zero through the existing rule.
Constructor-tag mutation likewise derives compiler/heap-shape facts and
retains the root through its existing exact two-step effect rule.
USize and packed-scalar field mutations retain it through their three-step
rules; the packed-scalar rule keeps its existing descriptor-layout premise.
Active-witness FVar and erased object-field writes use the unchanged source
schema bridge and retain its exact typing/agreement premises during root transport.
Named direct-call staging retains that root on its actual ready outcome and
saved caller stack, before callee entry or any caller push.
Named direct entry preserves it through the checked caller push and actual
pushed-frame reindex, even when the active callee has a different result ABI.
Saturated closure and lazy staging likewise preserve the caller root across
zero target steps, retaining their capacity and hit/miss admission premises.
Named saturated entry retains it through the checked saturated push, including
the distinct active/expected callee indices and exact matcher/call frame protocol.
Named lazy-miss entry retains it through the checked lazy push, keeping one
caller ABI entry for the source cache/bind frames and suspended publication.
Bind-caller pop retains it through the existing direct/saturated restoration
and target-only case unwinding, exposing the same checked input spine's tail.
Lazy publication retains it on the actual published bind and popped tail while
preserving the existing cache-set/value/flag state changes and seven-step path.
Returned-state dispatch now chooses those two named rooted successors from
validation alone, retaining their distinct states, checked spines and costs.
Pure-external staging preserves it before the host call, retaining the exact
supported-call/budget premises and keeping caller and host result ABIs distinct.
Preservation through the other global transitions is still separate; the
unindexed global relation cannot recover root identity after existentially
hiding the caller spine.
-/

namespace FirTalos.Concrete

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness

/-- Recover the oldest caller's selected result ABI. The spine is the existing
non-proof index of `ConcreteStructuredValidatedStackAgreement`, not new runtime
state. Its optional kinds describe immediate consumers, not the root ABI. -/
def concreteStructuredRootResultKind (active : AbiKind) :
    List (AbiKind × Option AbiKind) → AbiKind
  | [] => active
  | (caller, _) :: spine => concreteStructuredRootResultKind caller spine

@[simp] theorem concreteStructuredRootResultKind_nil (active : AbiKind) :
    concreteStructuredRootResultKind active [] = active := rfl

/-- One law covers direct calls, saturated closure calls, and lazy initializer
calls: all three checked constructors push the same caller ABI pair. Read in
reverse, it is the corresponding return/pop law. Callee and caller result ABIs
need not be equal. -/
@[simp] theorem concreteStructuredRootResultKind_push
    (callee caller : AbiKind) (expected : Option AbiKind)
    (spine : List (AbiKind × Option AbiKind)) :
    concreteStructuredRootResultKind callee ((caller, expected) :: spine) =
      concreteStructuredRootResultKind caller spine := rfl

section Stack

variable
    {program : Fir.LeanIR.ImpureProgram} {sourceModule : Fir.Wasm.Module}
    {targetModule : AdaptedModule} {hosts : ResolvedHosts}
    {externals : ExternalImpl} {entryRuntime : RuntimeState}
    {entryStore : Wasm.Store Host} {entryWitness : RefinementWitness}
    {functionResult : AbiKind} {expectedResult : Option AbiKind}
    {sourceFrames : List Frame} {targetFrames : List StructuredWasmFrame}
    {supported : ConcreteStructuredSupportedFrameStack program sourceModule
      targetModule hosts functionResult expectedResult sourceFrames targetFrames}
    {resources : ConcreteStructuredSuspendedResourceStack externals program
      entryRuntime entryStore entryWitness functionResult expectedResult
      sourceFrames targetFrames}
    {agrees : supported.Agrees resources}
    {validation : ConcreteStructuredSuspendedValidation program functionResult
      expectedResult sourceFrames}

/-- Source termination empties the ABI spine even if target-only case labels
still need to unwind. The proof uses checked stack constructors, not a guessed
correspondence between source-frame count and target-frame count. -/
theorem ConcreteStructuredValidatedStackAgreement.spine_eq_nil_of_empty
    {spine : List (AbiKind × Option AbiKind)}
    (aligned : ConcreteStructuredValidatedStackAgreement spine agrees validation)
    (empty : sourceFrames = []) : spine = [] := by
  induction aligned with
  | nil => rfl
  | case _ ih => exact ih empty
  | direct => cases empty
  | saturated => cases empty
  | lazy => cases empty

/-- Retain root identity when hiding the checked caller spine. The root is an
explicit non-proof index; it is not extracted from a proof by computation.
Validation and runtime facts are reused unchanged. -/
def ConcreteStructuredValidationAgreesAtRoot (rootResult : AbiKind)
    (agrees : supported.Agrees resources)
    (validation : ConcreteStructuredSuspendedValidation program functionResult
      expectedResult sourceFrames) : Prop :=
  ∃ spine, ConcreteStructuredValidatedStackAgreement spine agrees validation ∧
    concreteStructuredRootResultKind functionResult spine = rootResult

theorem ConcreteStructuredValidationAgreesAtRoot.toValidationAgrees
    {rootResult : AbiKind}
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult agrees validation) :
    ConcreteStructuredValidationAgrees agrees validation := by
  obtain ⟨spine, aligned, _⟩ := rooted
  exact ⟨spine, aligned⟩

/-- At an unframed root, the ordinary checked relation establishes root identity
itself. This is used at the compiler-produced export entry below. -/
theorem ConcreteStructuredValidationAgrees.atRoot_of_empty
    (aligned : ConcreteStructuredValidationAgrees agrees validation)
    (empty : sourceFrames = []) :
    ConcreteStructuredValidationAgreesAtRoot functionResult agrees validation := by
  obtain ⟨spine, aligned⟩ := aligned
  exact ⟨spine, aligned, by rw [aligned.spine_eq_nil_of_empty empty]; rfl⟩

/-- An empty source continuation identifies the active selected result ABI
with the preserved root ABI. No compatibility-to-refinement conversion is
used: compatibility with `none` would be insufficient. -/
theorem ConcreteStructuredValidationAgreesAtRoot.functionResult_eq_of_empty
    {rootResult : AbiKind}
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult agrees validation)
    (empty : sourceFrames = []) : functionResult = rootResult := by
  obtain ⟨spine, aligned, rootEq⟩ := rooted
  simpa [aligned.spine_eq_nil_of_empty empty] using rootEq

/-- Pushing target-only case labels preserves the exact root index and the
existing ABI spine. -/
theorem ConcreteStructuredValidationAgreesAtRoot.case
    {rootResult : AbiKind} {belowStack : List Wasm.Value}
    {targetRest : Wasm.Program} {testCount : Nat}
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult agrees validation) :
    ConcreteStructuredValidationAgreesAtRoot rootResult
      (.case (belowStack := belowStack) (targetRest := targetRest)
        (testCount := testCount) supported resources agrees) validation := by
  obtain ⟨spine, aligned, rootEq⟩ := rooted
  exact ⟨spine, .case aligned, rootEq⟩

/-- Ordinary frame reindexing retains the same root, rather than obtaining a
fresh existential spine from a different agreement proof. -/
theorem ConcreteStructuredValidationAgreesAtRoot.reindex
    {rootResult : AbiKind}
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult agrees validation)
    {nextSourceFrames : List Frame} {nextTargetFrames : List StructuredWasmFrame}
    (sourceFramesEq : nextSourceFrames = sourceFrames)
    (targetFramesEq : nextTargetFrames = targetFrames)
    {nextSupported : ConcreteStructuredSupportedFrameStack program sourceModule
      targetModule hosts functionResult expectedResult nextSourceFrames nextTargetFrames}
    {nextResources : ConcreteStructuredSuspendedResourceStack externals program
      entryRuntime entryStore entryWitness functionResult expectedResult
      nextSourceFrames nextTargetFrames}
    (nextAgrees : nextSupported.Agrees nextResources)
    (nextValidation : ConcreteStructuredSuspendedValidation program functionResult
      expectedResult nextSourceFrames) :
    ConcreteStructuredValidationAgreesAtRoot rootResult nextAgrees nextValidation := by
  subst nextSourceFrames
  subst nextTargetFrames
  exact rooted

end Stack

/-- The actual supported export constructor establishes the root index without
an additional client premise. Entry runtime compatibility is exactly the
existing `validatedCodeRoot` contract. -/
theorem ConcreteSupportedExport.validatedCodeRoot_rootResult
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sourceCode : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport program context sourceCode sourceModule
      sourceFunction targetModule hosts exportName)
    (contextCaches : context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program)
    {externals : ExternalImpl} {facts : ReuseCapacityFacts} {remainingBytes : Nat}
    {sourceRuntime : RuntimeState} {sourceEnv : Env} {initial : Wasm.Store Host}
    {initialWitness : RefinementWitness} {parameters : List Wasm.Value}
    (invariant : ConcreteReuseCapacityCacheAbiFrame context sourceModule
      sourceFunction externals facts remainingBytes sourceRuntime sourceEnv
      initial (spec.targetFunction.toLocals parameters.reverse) initialWitness) :
    let related := spec.validatedCodeRoot contextCaches invariant
    ConcreteStructuredValidationAgreesAtRoot spec.sourceResultKind
      related.agrees related.frames.validation := by
  exact (spec.validatedCodeRoot contextCaches invariant).validationAgrees.atRoot_of_empty rfl

/-- Precise local return evidence plus the preserved checked root index gives
an exact root-ABI yield. This is an internal terminal consumer; the global
dispatcher must still preserve the root index and producer precision. -/
theorem ConcreteStructuredValidatedReturnedOutcome.yieldAtRoot_of_empty
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl} {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState} {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness} {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind} {facts : ReuseCapacityFacts}
    {remainingBytes : Nat} {sourceEnv : Env} {sourceValue : Value}
    {targetLocals : Wasm.Locals} {physical : Wasm.Value} {source : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult callerExpectedResult
      facts remainingBytes sourceRuntime sourceEnv sourceValue targetStore targetLocals
      witness functionResult physical source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (empty : source.frames = []) :
    ConcreteStructuredYieldFocus context sourceFunction sourceRuntime sourceEnv sourceValue
      targetStore targetLocals witness rootResult physical source target := by
  have resultEq := rooted.functionResult_eq_of_empty empty
  simpa only [resultEq] using related.yielded

/-- Preserve the compiler-owned root index through one successful return.
The represented kind stays exactly `functionResult`; the dependent existential
retains the returned stack proof needed to state its root agreement. This adds
no execution assumption to the precise return rule: `rooted` is internal
metadata constructed at export entry and transported by the simulation.
The target path, witness, and unchanged-frame equations are reused verbatim. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_returnPreciseAtRoot_of_step
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl} {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState} {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness} {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind} {facts : ReuseCapacityFacts}
    {remainingBytes : Nat} {sourceEnv : Env} {result : Lean.FVarId}
    {targetLocals : Wasm.Locals} {targetCode : Wasm.Program}
    {source sourceAfter : MachineState} {target : StructuredWasmState Host}
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult callerExpectedResult
      facts remainingBytes sourceRuntime sourceEnv (.return result)
      targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (admitted : ConcreteStructuredCodeStepAdmission context sourceModule
      externals functionResult facts sourceRuntime sourceEnv 0 (.return result))
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter sourceValue physical,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target targetAfter ∧
      ∃ returned : ConcreteStructuredValidatedReturnedOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult callerExpectedResult
          facts remainingBytes sourceRuntime sourceEnv sourceValue targetStore targetLocals
          witness functionResult physical sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          returned.agrees returned.frames.validation ∧
        sourceAfter.frames = source.frames ∧ targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, sourceValue, physical, path, returned, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_returnPrecise_of_step activeResult admitted sourceStep
  exact ⟨targetAfter, sourceValue, physical, path, returned,
    rooted.reindex sourceFramesEq targetFramesEq returned.agrees returned.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Exact-root regression and terminal consumer for the return transition.
An empty source continuation derives an exact root-ABI yield from the producer;
no `functionResult = rootResult` or caller-supplied result-precision premise is
needed. This composition would fail if the producer existentially hid either
the represented kind or the root. Target-only labels may remain for the
existing terminal bridge to unwind. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_returnYieldAtRoot_of_step
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl} {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState} {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness} {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind} {facts : ReuseCapacityFacts}
    {remainingBytes : Nat} {sourceEnv : Env} {result : Lean.FVarId}
    {targetLocals : Wasm.Locals} {targetCode : Wasm.Program}
    {source sourceAfter : MachineState} {target : StructuredWasmState Host}
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult callerExpectedResult
      facts remainingBytes sourceRuntime sourceEnv (.return result)
      targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (admitted : ConcreteStructuredCodeStepAdmission context sourceModule
      externals functionResult facts sourceRuntime sourceEnv 0 (.return result))
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter sourceValue physical,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target targetAfter ∧
      ConcreteStructuredYieldFocus context sourceFunction sourceRuntime sourceEnv sourceValue
        targetStore targetLocals witness rootResult physical sourceAfter targetAfter ∧
      sourceAfter.frames = [] ∧ targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, sourceValue, physical, path, returned, rootedAfter,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_returnPreciseAtRoot_of_step activeResult rooted admitted sourceStep
  have emptyAfter : sourceAfter.frames = [] := sourceFramesEq.trans empty
  exact ⟨targetAfter, sourceValue, physical, path,
    returned.yieldAtRoot_of_empty rootedAfter emptyAfter, emptyAfter, targetFramesEq⟩

/-- A direct local binding preserves the compiler-owned root agreement.
The successor keeps the exact active/caller result indices, evolved witness
and runtime, bound environment, and allocation-budget subtraction. The same
positive target path and frame equations come from the existing producer;
only its root metadata is reindexed. No global relation or admission changes. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_directLetAtRoot_of_step
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ReuseBudgetedDirectSupported context facts decl)
    (budget : directLetAllocationCost decl ≤ remainingBytes)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextRuntime sourceValue nextStore resumedLocals nextWitness
        nextFacts nextTargetCode targetCount,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult nextFacts
          (remainingBytes - directLetAllocationCost decl) nextRuntime
          (bind sourceEnv decl.fvarId sourceValue) continuation nextStore
          resumedLocals nextTargetCode nextWitness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧ targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextRuntime, sourceValue, nextStore, resumedLocals,
      nextWitness, nextFacts, nextTargetCode, targetCount, targetPath,
      targetPositive, nextRelated, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_directLetWithFrames_of_step supported budget sourceStep
  exact ⟨targetAfter, nextRuntime, sourceValue, nextStore, resumedLocals,
    nextWitness, nextFacts, nextTargetCode, targetCount, targetPath, targetPositive,
    nextRelated, rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation, sourceFramesEq, targetFramesEq⟩

/-- Regression: recover the exact active/root equality from the *successor*
of the direct let when there is no caller. This exercises the retained root
index and source-frame equation, with no result-kind equality premise. The
existing heterogeneous-spine and same-i32-lane negative tests below remain
independent of this empty-continuation specialization. -/
example
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ReuseBudgetedDirectSupported context facts decl)
    (budget : directLetAllocationCost decl ≤ remainingBytes)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) : functionResult = rootResult := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nextRooted, sourceFramesEq, _⟩ :=
    related.advance_directLetAtRoot_of_step rooted supported budget sourceStep
  exact nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)

/-- An erased default-only case preserves the exact root index while taking
zero target steps. The validated successor retains runtime, witness, locals,
budget and active/caller result indices. Reindex only the source frames; the
target is unchanged. The existing strict source-rank decrease is retained. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_defaultOnlyCaseAtRoot_of_step
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {cases : Lean.Compiler.LCNF.Cases .impure}
    {selected : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : DefaultOnlyCaseSupported sourceRuntime sourceEnv cases selected)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0 target
        target ∧
      ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
        sourceModule sourceFunction targetModule hosts spec externals labels
        entryRuntime entryStore entryWitness functionResult callerExpectedResult
        facts remainingBytes sourceRuntime sourceEnv selected targetStore
        targetLocals targetCode witness sourceAfter target,
      ConcreteStructuredValidationAgreesAtRoot rootResult
        nextRelated.agrees nextRelated.frames.validation ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source ∧
      sourceAfter.frames = source.frames := by
  obtain ⟨path, nextRelated, rank, sourceFramesEq⟩ :=
    related.advance_defaultOnlyCaseWithFrames_of_step supported sourceStep
  exact ⟨path, nextRelated, rooted.reindex sourceFramesEq rfl
    nextRelated.agrees nextRelated.frames.validation, rank, sourceFramesEq⟩

/-- Regression: the rooted successor supplies exact active/root precision
with no caller, alongside the zero-step target path and strict rank decrease.
No root/active-kind equality premise is assumed. -/
example
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {cases : Lean.Compiler.LCNF.Cases .impure}
    {selected : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : DefaultOnlyCaseSupported sourceRuntime sourceEnv cases selected)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0 target target ∧
      compilerStructuredControlRank sourceAfter < compilerStructuredControlRank source ∧
      functionResult = rootResult := by
  obtain ⟨path, _, nextRooted, rank, sourceFramesEq⟩ :=
    related.advance_defaultOnlyCaseAtRoot_of_step rooted supported sourceStep
  exact ⟨path, rank, nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

section RootedTestedCases

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {cases : Lean.Compiler.LCNF.Cases .impure}
    {admittedSelected : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Preserve root identity through object case tests. Keep the exact 5-step
cost per test, selected branch, target-only labels and existing zero-rank
condition; do not equate source callers with target case labels. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_objectCasesAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ObjectConstructorCasesSupported context sourceRuntime
      sourceEnv cases admittedSelected)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ testCount targetAfter selected selectedTarget,
      ∃ targetSuffix : Wasm.Program,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (5 * testCount) target targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals
          (List.replicate testCount none ++ labels)
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
          selected targetStore
          { targetLocals with values := targetLocals.values } selectedTarget
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames =
          structuredWasmCaseLabels (targetLocals.values.drop 0) targetSuffix
            testCount ++ target.frames ∧
        (5 * testCount = 0 →
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) := by
  obtain ⟨testCount, targetAfter, selected, selectedTarget, targetSuffix, path,
      nextRelated, selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩ :=
    related.advance_objectCasesWithFrames_of_step supported sourceStep
  have pushed := rooted.case (belowStack := targetLocals.values.drop 0)
    (targetRest := targetSuffix) (testCount := testCount)
  exact ⟨testCount, targetAfter, selected, selectedTarget, targetSuffix, path,
    nextRelated, pushed.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩

/-- Regression over the actual object producer: an empty source caller
stack still determines the root, even with target-only labels. Exercise both
the zero-test rank result and the nonempty nested/outer-label frame shape. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ObjectConstructorCasesSupported context sourceRuntime
      sourceEnv cases admittedSelected)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ testCount targetAfter selected, ∃ targetSuffix : Wasm.Program,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (5 * testCount) target targetAfter ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        sourceAfter.frames = source.frames ∧
        functionResult = rootResult ∧
        (testCount = 0 →
          targetAfter = target ∧
          targetAfter.frames = target.frames ∧
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) ∧
        (∀ count, testCount = count + 1 →
          targetAfter.frames =
            List.replicate count (.label 0 (targetLocals.values.drop 0) []) ++
              .label 0 (targetLocals.values.drop 0) targetSuffix :: target.frames) := by
  obtain ⟨testCount, targetAfter, selected, _, targetSuffix, path,
      _, nextRooted, selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩ :=
    related.advance_objectCasesAtRoot_of_step rooted supported sourceStep
  refine ⟨testCount, targetAfter, selected, targetSuffix, path, selectedResult,
    sourceFramesEq, nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty),
    ?_, ?_⟩
  · intro zero
    have emptyPath : FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
        0 target targetAfter := by simpa [zero] using path
    refine ⟨emptyPath.eq_of_zero.symm, ?_, zeroRank (by simp [zero])⟩
    simpa [zero, structuredWasmCaseLabels] using targetFramesEq
  · intro count nonzero
    simpa [nonzero, structuredWasmCaseLabels, List.append_assoc] using targetFramesEq

/-- Preserve root identity through UInt8 case tests. Keep the exact 4-step
cost per test, selected branch, target-only labels and existing zero-rank
condition; do not equate source callers with target case labels. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_scalarUInt8CasesAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ScalarUInt8CasesSupported context sourceRuntime sourceEnv cases
      admittedSelected)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ testCount targetAfter selected selectedTarget,
      ∃ targetSuffix : Wasm.Program,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (4 * testCount) target targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals
          (List.replicate testCount none ++ labels)
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
          selected targetStore
          { targetLocals with values := targetLocals.values } selectedTarget
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames =
          structuredWasmCaseLabels (targetLocals.values.drop 0) targetSuffix
            testCount ++ target.frames ∧
        (4 * testCount = 0 →
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) := by
  obtain ⟨testCount, targetAfter, selected, selectedTarget, targetSuffix, path,
      nextRelated, selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩ :=
    related.advance_scalarUInt8CasesWithFrames_of_step supported sourceStep
  have pushed := rooted.case (belowStack := targetLocals.values.drop 0)
    (targetRest := targetSuffix) (testCount := testCount)
  exact ⟨testCount, targetAfter, selected, selectedTarget, targetSuffix, path,
    nextRelated, pushed.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩

/-- Regression over the actual UInt8 producer: an empty source caller
stack still determines the root, even with target-only labels. Exercise both
the zero-test rank result and the nonempty nested/outer-label frame shape. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ScalarUInt8CasesSupported context sourceRuntime sourceEnv cases
      admittedSelected)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ testCount targetAfter selected, ∃ targetSuffix : Wasm.Program,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (4 * testCount) target targetAfter ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        sourceAfter.frames = source.frames ∧
        functionResult = rootResult ∧
        (testCount = 0 →
          targetAfter = target ∧
          targetAfter.frames = target.frames ∧
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) ∧
        (∀ count, testCount = count + 1 →
          targetAfter.frames =
            List.replicate count (.label 0 (targetLocals.values.drop 0) []) ++
              .label 0 (targetLocals.values.drop 0) targetSuffix :: target.frames) := by
  obtain ⟨testCount, targetAfter, selected, _, targetSuffix, path,
      _, nextRooted, selectedResult, sourceFramesEq, targetFramesEq, zeroRank⟩ :=
    related.advance_scalarUInt8CasesAtRoot_of_step rooted supported sourceStep
  refine ⟨testCount, targetAfter, selected, targetSuffix, path, selectedResult,
    sourceFramesEq, nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty),
    ?_, ?_⟩
  · intro zero
    have emptyPath : FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
        0 target targetAfter := by simpa [zero] using path
    refine ⟨emptyPath.eq_of_zero.symm, ?_, zeroRank (by simp [zero])⟩
    simpa [zero, structuredWasmCaseLabels] using targetFramesEq
  · intro count nonzero
    simpa [nonzero, structuredWasmCaseLabels, List.append_assoc] using targetFramesEq

/-- Production validation selects the default-only, object or UInt8 protocol;
the successful source step supplies its dynamic branch. Compose the accepted
rooted rules without a caller-supplied classifier, branch or target path.

Like `advance_cases_of_validated_step`, this uniform interface existentially
hides the target-step count and successor labels. The specialized producers
retain their exact zero/5*n/4*n costs. The named successor also retains the
compiler-internal root index, source branch and unchanged source frames. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_casesAtRoot_of_validated_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetSteps targetAfter selected selectedTarget nextLabels,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetSteps target targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals
          nextLabels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
          selected targetStore
          { targetLocals with values := targetLocals.values } selectedTarget
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        sourceAfter.frames = source.frames ∧
        (targetSteps = 0 →
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) := by
  obtain ⟨selected, sourceResult, _sourceAfterEq⟩ :=
    related.core.core.focus.caseResult_of_step sourceStep
  rcases related.productionCasesSupported_of_validation sourceResult with
      defaultOnly | objectCases | scalarCases
  · obtain ⟨targetPath, nextRelated, nextRooted, rank, sourceFramesEq⟩ :=
      related.advance_defaultOnlyCaseAtRoot_of_step rooted defaultOnly sourceStep
    exact ⟨0, target, selected, targetCode, labels, targetPath,
      nextRelated, nextRooted, sourceResult, sourceFramesEq, fun _ => rank⟩
  · obtain ⟨testCount, targetAfter, selected, selectedTarget, _, targetPath,
        nextRelated, nextRooted, selectedResult, sourceFramesEq, _, zeroRank⟩ :=
      related.advance_objectCasesAtRoot_of_step rooted objectCases sourceStep
    exact ⟨5 * testCount, targetAfter, selected, selectedTarget,
      List.replicate testCount none ++ labels, targetPath, nextRelated,
      nextRooted, selectedResult, sourceFramesEq, zeroRank⟩
  · obtain ⟨testCount, targetAfter, selected, selectedTarget, _, targetPath,
        nextRelated, nextRooted, selectedResult, sourceFramesEq, _, zeroRank⟩ :=
      related.advance_scalarUInt8CasesAtRoot_of_step rooted scalarCases sourceStep
    exact ⟨4 * testCount, targetAfter, selected, selectedTarget,
      List.replicate testCount none ++ labels, targetPath, nextRelated,
      nextRooted, selectedResult, sourceFramesEq, zeroRank⟩

/-- Regression through the actual validation-derived dispatcher: the successor
retains exact root precision with no source caller, regardless of which family
validation selected. No case-admission or selected-branch premise is supplied.
Zero target steps still imply an unchanged target and strict source progress. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.cases cases) targetStore targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetSteps targetAfter selected,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetSteps target targetAfter ∧
        SourceCaseResult sourceRuntime sourceEnv cases selected ∧
        functionResult = rootResult ∧
        (targetSteps = 0 →
          targetAfter = target ∧
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source) := by
  obtain ⟨targetSteps, targetAfter, selected, _, _, path,
      _, nextRooted, selectedResult, sourceFramesEq, zeroRank⟩ :=
    related.advance_casesAtRoot_of_validated_step rooted sourceStep
  refine ⟨targetSteps, targetAfter, selected, path, selectedResult,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty), ?_⟩
  intro zero
  have emptyPath : FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
      0 target targetAfter := by simpa [zero] using path
  exact ⟨emptyPath.eq_of_zero.symm, zeroRank zero⟩

end RootedTestedCases

section RootedReferenceCounts

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime nextRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {objectId : Lean.FVarId} {amount : Nat} {check : Bool}
    {objectFields? : Option Nat}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}

/-- Persistent increment derives its own admission and retains the root on
its named successor. The target, runtime, witness and budget stay unchanged;
the target takes zero steps while the source rank strictly decreases. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_incPersistentAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check true continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ConcreteStructuredCodeStepAdmission context sourceModule externals
        functionResult facts sourceRuntime sourceEnv 0
        (.inc objectId amount check true continuation) ∧
      FinitePath (StructuredWasmStep module hostEnv) 0 target target ∧
      sourceAfter.frames = source.frames ∧
      ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
        functionCode sourceModule sourceFunction targetModule hosts spec externals
        labels entryRuntime entryStore entryWitness functionResult
        callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
        continuation targetStore targetLocals targetCode witness sourceAfter target,
      ConcreteStructuredValidationAgreesAtRoot rootResult
        nextRelated.agrees nextRelated.frames.validation ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source := by
  obtain ⟨admitted, path, framesEq, nextRelated, rank⟩ :=
    related.advance_incPersistent_of_step
      (module := module) (hostEnv := hostEnv) sourceStep
  exact ⟨admitted, path, framesEq, nextRelated,
    rooted.reindex framesEq rfl nextRelated.agrees nextRelated.frames.validation,
    rank⟩

/-- The actual persistent increment producer derives admission, takes zero
target steps and recovers exact root precision from its successor. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check true continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ConcreteStructuredCodeStepAdmission context sourceModule externals
        functionResult facts sourceRuntime sourceEnv 0
        (.inc objectId amount check true continuation) ∧
      FinitePath (StructuredWasmStep module hostEnv) 0 target target ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source ∧
      functionResult = rootResult := by
  obtain ⟨admitted, path, framesEq, _, nextRooted, rank⟩ :=
    related.advance_incPersistentAtRoot_of_step
      (module := module) (hostEnv := hostEnv) rooted sourceStep
  exact ⟨admitted, path, rank,
    nextRooted.functionResult_eq_of_empty (framesEq.trans empty)⟩

/-- Persistent decrement retains the same zero-cost, admission-producing
transition and exact root index, without a persistent-admission premise. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_decPersistentAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check true objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ConcreteStructuredCodeStepAdmission context sourceModule externals
        functionResult facts sourceRuntime sourceEnv 0
        (.dec objectId amount check true objectFields? continuation) ∧
      FinitePath (StructuredWasmStep module hostEnv) 0 target target ∧
      sourceAfter.frames = source.frames ∧
      ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
        functionCode sourceModule sourceFunction targetModule hosts spec externals
        labels entryRuntime entryStore entryWitness functionResult
        callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
        continuation targetStore targetLocals targetCode witness sourceAfter target,
      ConcreteStructuredValidationAgreesAtRoot rootResult
        nextRelated.agrees nextRelated.frames.validation ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source := by
  obtain ⟨admitted, path, framesEq, nextRelated, rank⟩ :=
    related.advance_decPersistent_of_step
      (module := module) (hostEnv := hostEnv) sourceStep
  exact ⟨admitted, path, framesEq, nextRelated,
    rooted.reindex framesEq rfl nextRelated.agrees nextRelated.frames.validation,
    rank⟩

/-- The actual persistent decrement producer derives admission, takes zero
target steps and recovers exact root precision from its successor. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check true objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ConcreteStructuredCodeStepAdmission context sourceModule externals
        functionResult facts sourceRuntime sourceEnv 0
        (.dec objectId amount check true objectFields? continuation) ∧
      FinitePath (StructuredWasmStep module hostEnv) 0 target target ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source ∧
      functionResult = rootResult := by
  obtain ⟨admitted, path, framesEq, _, nextRooted, rank⟩ :=
    related.advance_decPersistentAtRoot_of_step
      (module := module) (hostEnv := hostEnv) rooted sourceStep
  exact ⟨admitted, path, rank,
    nextRooted.functionResult_eq_of_empty (framesEq.trans empty)⟩

/-- Ordinary increment retains the root across the existing exact two-step
path. Keep its effect predicate, runtime/store evolution, witness and budget;
only transport compiler-internal metadata through the exposed frame equations. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryIncrementAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check false continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : OrdinaryIncrementEffectSupported context sourceRuntime
      sourceEnv (.inc objectId amount check false continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryIncrementWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Unlike persistent operations, the actual ordinary increment
producer retains an exact two-step path while recovering successor root precision.
Its existing effect predicate and runtime evolution are not weakened. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check false continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : OrdinaryIncrementEffectSupported context sourceRuntime
      sourceEnv (.inc objectId amount check false continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryIncrementAtRoot_of_step rooted supported sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Ordinary decrement uses the same rooted reindexing over its existing
recursive-decrement contract and two-step path. This adds no release,
allocation or ownership theorem, and does not weaken its effect predicate. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryDecrementAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check false objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : OrdinaryDecrementEffectSupported context sourceRuntime
      sourceEnv (.dec objectId amount check false objectFields? continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDecrementWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Unlike persistent operations, the actual ordinary decrement
producer retains an exact two-step path while recovering successor root precision.
Its existing effect predicate and runtime evolution are not weakened. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check false objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : OrdinaryDecrementEffectSupported context sourceRuntime
      sourceEnv (.dec objectId amount check false objectFields? continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDecrementAtRoot_of_step rooted supported sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Explicit delete transports the same root through the existing two-step
rule, including erased physical zero, without changing its effect contract. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryDeleteAtRoot_of_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.del objectId continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : OrdinaryDeleteEffectSupported context sourceRuntime
      sourceEnv (.del objectId continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDeleteWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Compiler-validated increment derives its local/effect facts and retains
root identity on the named successor. The only extra execution premise is the
unchanged finite-wasm32 reference-count headroom condition. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryIncrementAtRoot_of_validated_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check false continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (fits : ∀ (sourceObject : Value) (location : Location) (cell : HeapCell),
      lookupValue sourceEnv objectId = .ok sourceObject →
        sourceObject = .object (.heap location) →
          findCell? sourceRuntime.heap location = some cell →
            cell.rc + amount ≤ stickyRefCountThreshold)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ nextRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨objectKind, objectCompiled, objectRefines⟩ :=
    validated.incOrdinary_compiler agrees
  obtain ⟨sourceObject, nextRuntime, objectLookup, updated⟩ :=
    related.core.core.focus.incOrdinary_source_of_step sourceStep
  let supported : OrdinaryIncrementEffectSupported context sourceRuntime
      sourceEnv (.inc objectId amount check false continuation) continuation
      nextRuntime :=
    .inc sourceRuntime nextRuntime sourceEnv objectId amount check continuation
      objectKind sourceObject objectCompiled objectRefines objectLookup updated
      (fun location cell sourceObjectEq found =>
        fits sourceObject location cell objectLookup sourceObjectEq found)
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryIncrementAtRoot_of_step rooted supported sourceStep
  exact ⟨nextRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The validation-derived increment producer needs no caller-supplied
effect facts. Root precision is recovered from its actual successor, retaining
the exact two-step path and both frame equations. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.inc objectId amount check false continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (fits : ∀ (sourceObject : Value) (location : Location) (cell : HeapCell),
      lookupValue sourceEnv objectId = .ok sourceObject →
        sourceObject = .object (.heap location) →
          findCell? sourceRuntime.heap location = some cell →
            cell.rc + amount ≤ stickyRefCountThreshold)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryIncrementAtRoot_of_validated_step rooted fits sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Compiler-validated decrement derives all current-node effect facts from
validation and the successful source step, with no additional caller premise. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryDecrementAtRoot_of_validated_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check false objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ nextRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨objectKind, objectCompiled, objectRefines⟩ :=
    validated.decOrdinary_compiler agrees
  obtain ⟨sourceObject, nextRuntime, objectLookup, updated⟩ :=
    related.core.core.focus.decOrdinary_source_of_step sourceStep
  let supported : OrdinaryDecrementEffectSupported context sourceRuntime
      sourceEnv
      (.dec objectId amount check false objectFields? continuation)
      continuation nextRuntime :=
    .dec sourceRuntime nextRuntime sourceEnv objectId amount check objectFields?
      continuation objectKind sourceObject objectCompiled objectRefines
      objectLookup updated
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDecrementAtRoot_of_step rooted supported sourceStep
  exact ⟨nextRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The validation-derived decrement producer needs no caller-supplied
effect facts. Root precision is recovered from its actual successor, retaining
the exact two-step path and both frame equations. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.dec objectId amount check false objectFields? continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDecrementAtRoot_of_validated_step rooted sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Compiler-validated explicit deletion retains root identity on its named
successor. Physical-zero deletion is covered by the same existing rule; no new
effect, admission or nonzero premise is introduced. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_ordinaryDeleteAtRoot_of_validated_step
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.del objectId continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ nextRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec externals
          labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  have objectCompiled := validated.del_compiler agrees
  obtain ⟨sourceObject, nextRuntime, objectLookup, updated⟩ :=
    related.core.core.focus.del_source_of_step sourceStep
  let supported : OrdinaryDeleteEffectSupported context sourceRuntime sourceEnv
      (.del objectId continuation) continuation nextRuntime :=
    .del sourceRuntime nextRuntime sourceEnv objectId continuation .object
      sourceObject objectCompiled objectLookup updated
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDeleteAtRoot_of_step rooted supported sourceStep
  exact ⟨nextRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The validation-derived delete producer needs no caller-supplied
effect facts. Root precision is recovered from its actual successor, retaining
the exact two-step path and both frame equations. -/
example
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.del objectId continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_ordinaryDeleteAtRoot_of_validated_step rooted sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

end RootedReferenceCounts

section RootedConstructorTags

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime nextRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Constructor-tag mutation retains the same root on its actual named
successor through the existing two-step effect rule and frame reindexing. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_constructorTagAtRoot_of_step
    {objectId : Lean.FVarId} {tag : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.setTag objectId tag continuation) targetStore targetLocals targetCode
      witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ConstructorTagEffectSupported context sourceRuntime sourceEnv
      (.setTag objectId tag continuation) continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_constructorTagWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Constructor-tag mutation derives width/local facts from production
validation and heap-shape/effect facts from the successful source step. No
caller effect or admission premise is needed to retain the original root. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_constructorTagAtRoot_of_validated_step
    {objectId : Lean.FVarId} {tag : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.setTag objectId tag continuation) targetStore targetLocals targetCode
      witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ resultRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes resultRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨tagFits, objectCompiled⟩ := validated.setTag_compiler agrees
  obtain ⟨location, cell, semantic, resultRuntime, objectLookup, updated,
      found, live, objectEq⟩ :=
    related.core.core.focus.setTag_source_of_step sourceStep
  let supported : ConstructorTagEffectSupported context sourceRuntime sourceEnv
      (.setTag objectId tag continuation) continuation resultRuntime :=
    .setTag sourceRuntime resultRuntime sourceEnv objectId tag continuation
      location cell semantic objectCompiled objectLookup updated found live
      objectEq tagFits
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_constructorTagAtRoot_of_step rooted supported sourceStep
  exact ⟨resultRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The actual validation-derived tag producer recovers root precision from
its successor without caller-supplied effect facts or result-kind equality.
Its exact two-step path and both frame equations remain visible. -/
example
    {objectId : Lean.FVarId} {tag : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.setTag objectId tag continuation) targetStore targetLocals targetCode
      witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 2 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_constructorTagAtRoot_of_validated_step rooted sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

end RootedConstructorTags

section RootedScalarFields

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime nextRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- `USize` field mutation retains the original root through its existing
three-step effect proof and the unchanged source/target frame equations. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_usizeFieldAtRoot_of_step
    {objectId fieldId : Lean.FVarId} {index : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.uset objectId index fieldId continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : USizeFieldEffectSupported context sourceRuntime sourceEnv
      (.uset objectId index fieldId continuation) continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_usizeFieldWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- `USize` field mutation reconstructs compiler and dynamic facts from
validation and successful source execution. No extra caller effect, admission
or source-layout premise is needed for root transport. -/
theorem
    ConcreteStructuredValidatedCodeOutcome.advance_usizeFieldAtRoot_of_validated_step
    {objectId fieldId : Lean.FVarId} {index : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.uset objectId index fieldId continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ resultRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes resultRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨objectCompiled, fieldCompiled⟩ := validated.uset_compiler agrees
  obtain ⟨location, cell, semantic, field, resultRuntime, objectLookup,
      fieldLookup, updated, found, live, objectEq, slotStart, slotEnd⟩ :=
    related.core.core.focus.uset_source_of_step sourceStep
  let supported : USizeFieldEffectSupported context sourceRuntime sourceEnv
      (.uset objectId index fieldId continuation) continuation resultRuntime :=
    .uset sourceRuntime resultRuntime sourceEnv objectId fieldId index
      continuation location cell semantic field objectCompiled fieldCompiled
      objectLookup fieldLookup updated found live objectEq slotStart slotEnd
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_usizeFieldAtRoot_of_step rooted supported sourceStep
  exact ⟨resultRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The actual validated USize producer recovers precision from its
successor with only its existing premises. No caller effect facts or
result-kind equality are supplied; the exact three-step path is retained. -/
example
    {objectId fieldId : Lean.FVarId} {index : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.uset objectId index fieldId continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_usizeFieldAtRoot_of_validated_step rooted sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Packed-scalar mutation retains the original root through the existing
layout-checked three-step effect proof. Its effect contract is unchanged. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_scalarFieldAtRoot_of_step
    {objectId fieldId : Lean.FVarId} {slotIndex byteOffset : Nat}
    {type : Lean.Expr}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.sset objectId slotIndex byteOffset fieldId type continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ScalarFieldEffectSupported context sourceRuntime sourceEnv
      (.sset objectId slotIndex byteOffset fieldId type continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_scalarFieldWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Packed-scalar mutation derives compiler/dynamic facts and retains the
root, keeping exactly the existing source descriptor-layout `fieldTyped`
premise. That invariant is not derived from validation or source execution. -/
theorem
    ConcreteStructuredValidatedCodeOutcome.advance_scalarFieldAtRoot_of_validated_step
    {objectId fieldId : Lean.FVarId} {slotIndex byteOffset : Nat}
    {type : Lean.Expr}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.sset objectId slotIndex byteOffset fieldId type continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (fieldTyped : ConcreteScalarFieldMutationTyped context sourceRuntime
      sourceEnv objectId fieldId slotIndex byteOffset)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ resultRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes resultRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨fieldKind, objectCompiled, fieldCompiled, _annotationFound,
      _scalarSupported⟩ := validated.sset_compiler agrees
  obtain ⟨location, cell, semantic, field, resultRuntime, objectLookup,
      fieldLookup, updated, found, live, objectEq⟩ :=
    related.core.core.focus.sset_source_of_step sourceStep
  let supported : ScalarFieldEffectSupported context sourceRuntime sourceEnv
      (.sset objectId slotIndex byteOffset fieldId type continuation)
      continuation resultRuntime :=
    .sset sourceRuntime resultRuntime sourceEnv objectId fieldId slotIndex
      byteOffset type continuation location cell semantic field fieldKind
      objectCompiled fieldCompiled objectLookup fieldLookup updated found live
      objectEq (fun objectRelated descriptorFound =>
        fieldTyped fieldCompiled objectLookup found live objectEq objectRelated
          descriptorFound)
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_scalarFieldAtRoot_of_step rooted supported sourceStep
  exact ⟨resultRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The actual validated packed-scalar producer recovers precision from its
successor with only its existing premises. No caller effect facts or
result-kind equality are supplied; the exact three-step path is retained. -/
example
    {objectId fieldId : Lean.FVarId} {slotIndex byteOffset : Nat}
    {type : Lean.Expr}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.sset objectId slotIndex byteOffset fieldId type continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (fieldTyped : ConcreteScalarFieldMutationTyped context sourceRuntime
      sourceEnv objectId fieldId slotIndex byteOffset)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_scalarFieldAtRoot_of_validated_step rooted fieldTyped sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

end RootedScalarFields

section RootedActiveObjectFields

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime nextRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Active-witness FVar field mutation retains the original root on
the actual named successor, preserving the existing three-step effect rule. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_objectFieldFVarAtRoot_of_step
    {objectId fieldId : Lean.FVarId} {index : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index (.fvar fieldId) continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ObjectFieldFVarEffectSupportedAt context witness sourceRuntime
      sourceEnv (.oset objectId index (.fvar fieldId) continuation) continuation
      nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldFVarAtWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Source schema typing and agreement with the active witness retain the
root across the FVar field write. The schema bridge and its premises are
unchanged; no arbitrary-witness or caller admission condition is introduced. -/
theorem
    ConcreteStructuredValidatedCodeOutcome.advance_objectFieldFVarAtRoot_of_schema_step
    {objectId fieldId : Lean.FVarId} {index : Nat}
    {schema : ConstructorSchema}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index (.fvar fieldId) continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (schemaAgrees : schema.WitnessAgrees witness)
    (fieldTyped : schema.ObjectFieldFVarTyped context sourceEnv objectId
      fieldId index)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ resultRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes resultRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  obtain ⟨fieldKind, objectCompiled, fieldCompiled, fieldObjectKind⟩ :=
    validated.oset_fvar_compiler agrees
  obtain ⟨location, cell, semantic, field, resultRuntime, objectLookup,
      fieldLookup, updated, found, live, objectEq, indexValid⟩ :=
    related.core.core.focus.oset_fvar_source_of_step sourceStep
  have activeAligned :
      ConcreteObjectFieldKindAlignedAt witness location index fieldKind :=
    ConcreteObjectFieldKindAlignedAt.of_schema schemaAgrees
      (fieldTyped fieldCompiled objectLookup)
  let supported : ObjectFieldFVarEffectSupportedAt context witness
      sourceRuntime sourceEnv
      (.oset objectId index (.fvar fieldId) continuation) continuation
      resultRuntime :=
    .oset sourceRuntime resultRuntime sourceEnv objectId fieldId index
      continuation location cell semantic field fieldKind objectCompiled
      fieldCompiled fieldObjectKind objectLookup fieldLookup updated found live
      objectEq indexValid activeAligned
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldFVarAtRoot_of_step rooted supported sourceStep
  exact ⟨resultRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The actual FVar schema producer recovers root precision from its
successor with exactly the existing schema premises. No effect facts or
result-kind equality are supplied; the three-step path remains explicit. -/
example
    {objectId fieldId : Lean.FVarId} {index : Nat}
    {schema : ConstructorSchema}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index (.fvar fieldId) continuation) targetStore
      targetLocals targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (schemaAgrees : schema.WitnessAgrees witness)
    (fieldTyped : schema.ObjectFieldFVarTyped context sourceEnv objectId
      fieldId index)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldFVarAtRoot_of_schema_step rooted schemaAgrees fieldTyped sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

/-- Active-witness erased field mutation retains the original root on
the actual named successor, preserving the existing three-step effect rule. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_objectFieldErasedAtRoot_of_step
    {objectId : Lean.FVarId} {index : Nat}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index .erased continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : ObjectFieldErasedEffectSupportedAt context witness
      sourceRuntime sourceEnv (.oset objectId index .erased continuation)
      continuation nextRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes nextRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldErasedAtWithFrames_of_step supported sourceStep
  exact ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
    rooted.reindex sourceFramesEq targetFramesEq
      nextRelated.agrees nextRelated.frames.validation,
    sourceFramesEq, targetFramesEq⟩

/-- Source schema typing and agreement with the active witness retain the
root across the erased field write. The schema bridge and its premises are
unchanged; no arbitrary-witness or caller admission condition is introduced. -/
theorem
    ConcreteStructuredValidatedCodeOutcome.advance_objectFieldErasedAtRoot_of_schema_step
    {objectId : Lean.FVarId} {index : Nat} {schema : ConstructorSchema}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index .erased continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (schemaAgrees : schema.WitnessAgrees witness)
    (fieldTyped : schema.ObjectFieldKindAt sourceEnv objectId index .erased)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ resultRuntime targetAfter nextStore nextTargetCode,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        ∃ nextRelated : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes resultRuntime sourceEnv
          continuation nextStore targetLocals nextTargetCode witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextRelated.agrees nextRelated.frames.validation ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames := by
  obtain ⟨_joins, _locals, _validatorFacts, _sharing, validated, agrees, localAlignment⟩ :=
    related.core.validation
  have objectCompiled := validated.oset_erased_compiler agrees
  obtain ⟨location, cell, semantic, resultRuntime, objectLookup, updated,
      found, live, objectEq, indexValid⟩ :=
    related.core.core.focus.oset_erased_source_of_step sourceStep
  have activeAligned :
      ConcreteObjectFieldKindAlignedAt witness location index .erased :=
    ConcreteObjectFieldKindAlignedAt.of_schema schemaAgrees
      (fieldTyped objectLookup)
  let supported : ObjectFieldErasedEffectSupportedAt context witness
      sourceRuntime sourceEnv (.oset objectId index .erased continuation)
      continuation resultRuntime :=
    .oset sourceRuntime resultRuntime sourceEnv objectId index continuation
      location cell semantic objectCompiled objectLookup updated found live
      objectEq indexValid activeAligned
  obtain ⟨targetAfter, nextStore, nextTargetCode, path, nextRelated,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldErasedAtRoot_of_step rooted supported sourceStep
  exact ⟨resultRuntime, targetAfter, nextStore, nextTargetCode, path, nextRelated,
    nextRooted, sourceFramesEq, targetFramesEq⟩

/-- The actual erased schema producer recovers root precision from its
successor with exactly the existing schema premises. No effect facts or
result-kind equality are supplied; the three-step path remains explicit. -/
example
    {objectId : Lean.FVarId} {index : Nat} {schema : ConstructorSchema}
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.oset objectId index .erased continuation) targetStore targetLocals
      targetCode witness source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (schemaAgrees : schema.WitnessAgrees witness)
    (fieldTyped : schema.ObjectFieldKindAt sourceEnv objectId index .erased)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3 target
          targetAfter ∧
        sourceAfter.frames = source.frames ∧
        targetAfter.frames = target.frames ∧
        functionResult = rootResult := by
  obtain ⟨_, targetAfter, _, _, path, _, nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_objectFieldErasedAtRoot_of_schema_step rooted schemaAgrees fieldTyped sourceStep
  exact ⟨targetAfter, path, sourceFramesEq, targetFramesEq,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty)⟩

end RootedActiveObjectFields

section RootedDirectCallStaging

variable
    {program : Fir.LeanIR.ImpureProgram}
    {callerContext : Fir.Wasm.Context}
    {callerCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {callerFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program callerContext callerCode
      sourceModule callerFunction targetModule hosts}
    {externals : ExternalImpl}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {callerEnv : Env}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Named direct-call staging retains the caller's root on the actual ready
outcome. No callee entry or caller push occurs here. The exact production row,
argument-prefix path and strict source-rank decrease come from the unchanged
staging producer; its saved caller stack is reindexed without a new premise. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_directCall_stageAtRoot_of_step
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program callerContext
      callerCode sourceModule callerFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (site : DirectInternalCallSite callerContext decl callerEnv)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ calleeContext calleeFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration callerContext.program
        site.sourceDeclaration calleeContext site.calleeCode sourceModule
        calleeFunction targetModule,
      ∃ (physicalArgs : List Wasm.Value) (resultIndex : Nat)
          (targetArguments targetRest : Wasm.Program)
          (targetAfter : StructuredWasmState Host),
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
            targetArguments.length target targetAfter ∧
          ∃ ready : ConcreteStructuredValidatedDirectCallReadyOutcome program
            callerContext calleeContext callerCode sourceModule callerFunction
            calleeFunction targetModule hosts spec site row externals labels
            entryRuntime entryStore entryWitness functionResult
            callerExpectedResult facts remainingBytes sourceRuntime continuation
            source.joins source.frames targetStore targetLocals
            targetLocals.values targetRest target.frames witness physicalArgs
            resultIndex sourceAfter targetAfter,
          ConcreteStructuredValidationAgreesAtRoot rootResult
            ready.agrees ready.frames.validation ∧
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source := by
  obtain ⟨calleeContext, calleeFunction, row, physicalArgs, resultIndex,
      targetArguments, targetRest, targetAfter, path, ready, rank⟩ :=
    related.advance_directCall_stage_of_step activeResult site sourceStep
  exact ⟨calleeContext, calleeFunction, row, physicalArgs, resultIndex,
    targetArguments, targetRest, targetAfter, path, ready,
    rooted.reindex rfl rfl ready.agrees ready.frames.validation, rank⟩

/-- The actual staging producer recovers the caller/root ABI from its saved
empty caller stack, not from the selected callee's result. It retains the exact
prefix path and strict rank decrease, even when the prefix is empty. -/
example
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program callerContext
      callerCode sourceModule callerFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (site : DirectInternalCallSite callerContext decl callerEnv)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ (targetArguments : Wasm.Program) (targetAfter : StructuredWasmState Host),
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetArguments.length target targetAfter ∧
        functionResult = rootResult ∧
        compilerStructuredControlRank sourceAfter <
          compilerStructuredControlRank source ∧
        (targetArguments = [] → targetAfter = target) := by
  obtain ⟨_, _, _, _, _, targetArguments, _, targetAfter, path, _ready,
      nextRooted, rank⟩ :=
    related.advance_directCall_stageAtRoot_of_step activeResult rooted site sourceStep
  refine ⟨targetArguments, targetAfter, path,
    nextRooted.functionResult_eq_of_empty empty, rank, ?_⟩
  intro zero
  have emptyPath : FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
      0 target targetAfter := by simpa [zero] using path
  exact emptyPath.eq_of_zero.symm

end RootedDirectCallStaging

section RootedSaturatedCallStaging

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {callerCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context callerCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {callerEnv : Env}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Saturated closure staging preserves the caller/root ABI on the actual
ready outcome before closure consumption or callee entry. The original site,
resolution and post-decrement retain-capacity premise are unchanged. -/
theorem
    ConcreteStructuredValidatedCodeOutcome.advance_saturatedCall_stageAtRoot_of_step
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      callerCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (site : SaturatedClosureCallSite context decl callerEnv)
    (resolution : SaturatedClosureCallResolution context sourceRuntime site)
    (sharedCapacity : ∀ parentRuntime,
      setCell sourceRuntime resolution.location
          { resolution.cell with rc := resolution.cell.rc - 1 } =
            .ok parentRuntime →
        ClosureRetainCapacity parentRuntime resolution.captures.toList)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ calleeContext calleeFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration context.program
        resolution.target calleeContext resolution.calleeCode sourceModule
        calleeFunction targetModule,
      ∃ (targetValue targetRest : Wasm.Program) (resultIndex : Nat),
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0
            target target ∧
          ∃ ready : ConcreteStructuredValidatedSaturatedCallReadyOutcome program context
            calleeContext callerCode sourceModule sourceFunction calleeFunction
            targetModule hosts spec site resolution row externals labels
            entryRuntime entryStore entryWitness functionResult
            callerExpectedResult facts remainingBytes continuation source.joins
            source.frames targetStore targetLocals targetValue targetRest
            target.frames witness resultIndex sourceAfter target,
          ConcreteStructuredValidationAgreesAtRoot rootResult
            ready.agrees ready.frames.validation ∧
          compilerStructuredControlRank sourceAfter <
            compilerStructuredControlRank source := by
  obtain ⟨calleeContext, calleeFunction, row, targetValue, targetRest,
      resultIndex, targetPath, ready, rank⟩ :=
    related.advance_saturatedCall_stage_of_step activeResult site resolution
      sharedCapacity sourceStep
  exact ⟨calleeContext, calleeFunction, row, targetValue, targetRest,
    resultIndex, targetPath, ready,
    rooted.reindex rfl rfl ready.agrees ready.frames.validation, rank⟩

/-- The actual saturated staging producer retains the original post-decrement
retain-capacity premise. Its saved empty caller stack recovers root
precision while preserving zero target steps and strict source progress. -/
example
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      callerCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (site : SaturatedClosureCallSite context decl callerEnv)
    (resolution : SaturatedClosureCallResolution context sourceRuntime site)
    (sharedCapacity : ∀ parentRuntime,
      setCell sourceRuntime resolution.location
          { resolution.cell with rc := resolution.cell.rc - 1 } =
            .ok parentRuntime →
        ClosureRetainCapacity parentRuntime resolution.captures.toList)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0
        target target ∧
      functionResult = rootResult ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source := by
  obtain ⟨_, _, _, _, _, _, targetPath, _ready, nextRooted, rank⟩ :=
    related.advance_saturatedCall_stageAtRoot_of_step activeResult rooted site
      resolution sharedCapacity sourceStep
  exact ⟨targetPath, nextRooted.functionResult_eq_of_empty empty, rank⟩

end RootedSaturatedCallStaging

section RootedLazyCallStaging

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {callerEnv : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {declaration : Lean.Name}
    {sourceDeclaration : Lean.Compiler.LCNF.Decl .impure}
    {resultKind : AbiKind}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Lazy staging preserves the caller/root ABI on the actual ready outcome
for either existing hit/miss admission. The caller supplies exactly the old
admission; root transport neither derives it nor broadens supported results. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_lazy_stageAtRoot_of_step
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (call : LazyCacheCallSupported context decl declaration sourceDeclaration
      resultKind)
    (generated : LazyCacheGeneratedEnvironment context sourceModule)
    (path : ConcreteStructuredLazyReadyAdmission context sourceModule call
      generated sourceRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ cacheIndex declarationId cacheSetId resultIndex targetRest,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0
          target target ∧
        ∃ ready : ConcreteStructuredValidatedLazyCallReadyOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec call
          generated externals labels entryRuntime entryStore entryWitness
          functionResult callerExpectedResult facts remainingBytes sourceRuntime
          callerEnv continuation source.joins source.frames targetStore
          targetLocals targetRest target.frames witness cacheIndex declarationId
          cacheSetId resultIndex sourceAfter target,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          ready.agrees ready.frames.validation ∧
        compilerStructuredControlRank sourceAfter <
          compilerStructuredControlRank source := by
  obtain ⟨cacheIndex, declarationId, cacheSetId, resultIndex, targetRest,
      targetPath, ready, rank⟩ :=
    related.advance_lazy_stage_of_step activeResult call generated path sourceStep
  exact ⟨cacheIndex, declarationId, cacheSetId, resultIndex, targetRest,
    targetPath, ready,
    rooted.reindex rfl rfl ready.agrees ready.frames.validation, rank⟩

/-- The actual lazy staging producer handles either existing admission path;
no hit-only premise is imposed. Its saved empty caller stack recovers root
precision while preserving zero target steps and strict source progress. -/
example
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (call : LazyCacheCallSupported context decl declaration sourceDeclaration
      resultKind)
    (generated : LazyCacheGeneratedEnvironment context sourceModule)
    (path : ConcreteStructuredLazyReadyAdmission context sourceModule call
      generated sourceRuntime)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 0
        target target ∧
      functionResult = rootResult ∧
      compilerStructuredControlRank sourceAfter <
        compilerStructuredControlRank source := by
  obtain ⟨_, _, _, _, _, targetPath, _ready, nextRooted, rank⟩ :=
    related.advance_lazy_stageAtRoot_of_step activeResult rooted call generated
      path sourceStep
  exact ⟨targetPath, nextRooted.functionResult_eq_of_empty empty, rank⟩

end RootedLazyCallStaging

section RootedPureExternalStaging

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime nextRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes stepCost : Nat}
    {sourceEnv : Env}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {sourceValue : Value}
    {targetLocals : Wasm.Locals}
    {targetCode : Wasm.Program}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Pure-external staging retains the caller/root ABI on the actual ready
outcome before the host call or destination bind. Supported-call and allocation
budget premises remain unchanged, as do the selected host ABI and exact prefix
path. Root transport uses the saved caller indices, not a new ABI equality. -/
theorem ConcreteStructuredValidatedCodeOutcome.advance_pureExternal_stageAtRoot
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : PureExternalSupported context externals sourceRuntime sourceEnv
      decl continuation nextRuntime sourceValue stepCost)
    (budget : stepCost ≤ remainingBytes)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ (site : PureExternalCallShape context externals sourceRuntime sourceEnv
        decl nextRuntime sourceValue stepCost)
      (physicalArgs : List Wasm.Value) (operation : ExternalOperation)
      (resolvedResultKind : AbiKind) (targetImport : Wasm.ImportDecl)
      (callIndex resultIndex : Nat) (targetArguments targetRest : Wasm.Program)
      (targetAfter : StructuredWasmState Host),
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetArguments.length target targetAfter ∧
        ∃ ready : ConcreteStructuredValidatedExternalCallReadyOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec
          externals site operation resolvedResultKind targetImport labels
          continuation source.joins source.frames entryRuntime entryStore
          entryWitness functionResult callerExpectedResult facts remainingBytes
          targetStore targetLocals targetLocals.values targetRest target.frames
          witness physicalArgs callIndex resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          ready.agrees ready.frames.validation ∧
        compilerStructuredControlRank sourceAfter <
          compilerStructuredControlRank source := by
  obtain ⟨site, physicalArgs, operation, resolvedResultKind, targetImport,
      callIndex, resultIndex, targetArguments, targetRest, targetAfter,
      targetPath, ready, rank⟩ :=
    related.advance_pureExternal_stage activeResult supported budget sourceStep
  exact ⟨site, physicalArgs, operation, resolvedResultKind, targetImport,
    callIndex, resultIndex, targetArguments, targetRest, targetAfter,
    targetPath, ready,
    rooted.reindex rfl rfl ready.agrees ready.frames.validation, rank⟩

/-- The actual pure-external staging producer recovers the caller/root ABI
from its saved empty caller stack, without equating it with the host result
ABI. Its exact prefix path and strict rank persist even for an empty prefix. -/
example
    (activeResult : spec.sourceResultKind = functionResult)
    (related : ConcreteStructuredValidatedCodeOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      (.let decl continuation) targetStore targetLocals targetCode witness source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (supported : PureExternalSupported context externals sourceRuntime sourceEnv
      decl continuation nextRuntime sourceValue stepCost)
    (budget : stepCost ≤ remainingBytes)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : source.frames = []) :
    ∃ (targetArguments : Wasm.Program) (targetAfter : StructuredWasmState Host),
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetArguments.length target targetAfter ∧
        functionResult = rootResult ∧
        compilerStructuredControlRank sourceAfter <
          compilerStructuredControlRank source ∧
        (targetArguments = [] → targetAfter = target) := by
  obtain ⟨_, _, _, _, _, _, _, targetArguments, _, targetAfter,
      targetPath, _ready, nextRooted, rank⟩ :=
    related.advance_pureExternal_stageAtRoot activeResult rooted supported budget sourceStep
  refine ⟨targetArguments, targetAfter, targetPath,
    nextRooted.functionResult_eq_of_empty empty, rank, ?_⟩
  intro zero
  have emptyPath : FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
      0 target targetAfter := by simpa [zero] using targetPath
  exact emptyPath.eq_of_zero.symm

end RootedPureExternalStaging

section RootedExternalHostStep

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceValue : Value}
    {stepCost : Nat}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {site : PureExternalCallShape context externals sourceRuntime sourceEnv decl
      nextRuntime sourceValue stepCost}
    {operation : ExternalOperation}
    {resolvedResultKind : AbiKind}
    {targetImport : Wasm.ImportDecl}
    {labels : LabelContext}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {entryRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {callerLocals : Wasm.Locals}
    {callerRemainder : List Wasm.Value}
    {targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {physicalArgs : List Wasm.Value}
    {callIndex resultIndex : Nat}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Retain the caller/root ABI on the actual named bind outcome of the existing
resolved host step, before destination binding. The core-chosen store, extended
witness, physical result and exact budget subtraction are unchanged. Root
transport uses only the saved caller indices, not the host result ABI. -/
theorem ConcreteStructuredValidatedExternalCallReadyOutcome.advance_bindAtRoot_of_step
    (related : ConcreteStructuredValidatedExternalCallReadyOutcome program
      context functionCode sourceModule sourceFunction targetModule hosts spec
      externals site operation resolvedResultKind targetImport labels
      continuation callerJoins sourceFrames entryRuntime entryStore
      entryWitness functionResult callerExpectedResult facts remainingBytes
      targetStore callerLocals callerRemainder targetRest targetFrames witness
      physicalArgs callIndex resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ nextStore nextWitness physicalResult targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1
          target targetAfter ∧
        witness.Extends nextWitness ∧
        ∃ bindRelated : ConcreteStructuredValidatedExternalBindOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec
          externals labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts (remainingBytes - stepCost) nextRuntime
          sourceEnv sourceValue decl.fvarId continuation callerJoins sourceFrames
          nextStore callerLocals callerRemainder targetRest targetFrames
          nextWitness site.resultKind physicalResult resultIndex sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          bindRelated.agrees bindRelated.frames.validation := by
  obtain ⟨nextStore, nextWitness, physicalResult, targetAfter, targetPath,
      witnessExtension, bindRelated⟩ :=
    related.advance_bind_of_step sourceStep
  exact ⟨nextStore, nextWitness, physicalResult, targetAfter, targetPath,
    witnessExtension, bindRelated,
    rooted.reindex rfl rfl bindRelated.agrees bindRelated.frames.validation⟩

/-- Recover caller/root precision from the actual host successor's saved empty
caller stack. The one-step path and witness extension persist; neither the
physical host result nor its ABI is identified with the caller/root ABI. -/
example
    (related : ConcreteStructuredValidatedExternalCallReadyOutcome program
      context functionCode sourceModule sourceFunction targetModule hosts spec
      externals site operation resolvedResultKind targetImport labels
      continuation callerJoins sourceFrames entryRuntime entryStore
      entryWitness functionResult callerExpectedResult facts remainingBytes
      targetStore callerLocals callerRemainder targetRest targetFrames witness
      physicalArgs callIndex resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = []) :
    ∃ nextWitness targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1
          target targetAfter ∧
        witness.Extends nextWitness ∧
        functionResult = rootResult := by
  obtain ⟨_nextStore, nextWitness, _physicalResult, targetAfter, targetPath,
      witnessExtension, _bindRelated, nextRooted⟩ :=
    related.advance_bindAtRoot_of_step rooted sourceStep
  exact ⟨nextWitness, targetAfter, targetPath, witnessExtension,
    nextRooted.functionResult_eq_of_empty empty⟩

end RootedExternalHostStep

section RootedExternalDestinationBind

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {callerEnv : Env}
    {sourceValue : Value}
    {result : Lean.FVarId}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {callerLocals : Wasm.Locals}
    {callerRemainder : List Wasm.Value}
    {targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {kind : AbiKind}
    {physical : Wasm.Value}
    {resultIndex : Nat}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Retain the caller/root ABI on the actual active-code successor of destination
binding. Only the destination reuse fact is erased; the core-chosen locals and
exact unchanged-frame equations are retained. Root transport spends no further
budget, extends no witness and adds no bound/caller result-kind equality. -/
theorem ConcreteStructuredValidatedExternalBindOutcome.advance_codeAtRoot_of_step
    (related : ConcreteStructuredValidatedExternalBindOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      sourceValue result continuation callerJoins sourceFrames targetStore
      callerLocals callerRemainder targetRest targetFrames witness kind physical
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter resumedLocals,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1
          target targetAfter ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult (eraseReuseCapacityFact facts result)
          remainingBytes sourceRuntime (bind callerEnv result sourceValue)
          continuation targetStore resumedLocals targetRest witness sourceAfter
          targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        sourceAfter.frames = sourceFrames ∧ targetAfter.frames = targetFrames := by
  obtain ⟨targetAfter, resumedLocals, targetPath, nextActive,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_code_of_step sourceStep
  exact ⟨targetAfter, resumedLocals, targetPath, nextActive,
    rooted.reindex sourceFramesEq targetFramesEq
      nextActive.agrees nextActive.frames.validation, sourceFramesEq, targetFramesEq⟩

/-- Recover caller/root precision from the actual active successor of the bind,
using its saved-frame equation and an empty caller stack. The exact one-step
path and both frame equations remain visible; no bound/root ABI equality is
supplied. -/
example
    (related : ConcreteStructuredValidatedExternalBindOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec
      externals labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime callerEnv
      sourceValue result continuation callerJoins sourceFrames targetStore
      callerLocals callerRemainder targetRest targetFrames witness kind physical
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1
          target targetAfter ∧
        functionResult = rootResult ∧
        sourceAfter.frames = sourceFrames ∧ targetAfter.frames = targetFrames := by
  obtain ⟨targetAfter, _resumedLocals, targetPath, _nextActive,
      nextRooted, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_codeAtRoot_of_step rooted sourceStep
  exact ⟨targetAfter, targetPath,
    nextRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty),
    sourceFramesEq, targetFramesEq⟩

end RootedExternalDestinationBind

section RootedLazyCacheHit

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {declaration : Lean.Name}
    {sourceDeclaration : Lean.Compiler.LCNF.Decl .impure}
    {resultKind : AbiKind}
    {call : LazyCacheCallSupported context decl declaration sourceDeclaration
      resultKind}
    {generated : LazyCacheGeneratedEnvironment context sourceModule}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {callerEnv : Env}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {callerLocals : Wasm.Locals}
    {targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {cacheIndex declarationId cacheSetId resultIndex : Nat}
    {sourceValue : Value}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Retain the caller/root ABI on the actual named bind outcome of a populated
lazy-cache read. Reuse the existing four-step hit proof without a helper.
The lookup premise, selected cached result and complete saved caller payload
stay exact; the hit does not enter an initializer or write the cache. -/
theorem ConcreteStructuredValidatedLazyCallReadyOutcome.advance_hitAtRoot_of_step
    (related : ConcreteStructuredValidatedLazyCallReadyOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec call
      generated externals labels entryRuntime entryStore entryWitness
      functionResult callerExpectedResult facts remainingBytes sourceRuntime
      callerEnv continuation callerJoins sourceFrames targetStore callerLocals
      targetRest targetFrames witness cacheIndex declarationId cacheSetId
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (semanticFound :
      findGlobal? sourceRuntime.globals declaration = some sourceValue)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ physical targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 4
          target targetAfter ∧
        ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program context
          functionCode sourceModule sourceFunction targetModule hosts spec
          externals labels entryRuntime entryStore entryWitness functionResult
          callerExpectedResult facts remainingBytes sourceRuntime callerEnv
          sourceValue decl.fvarId continuation callerJoins sourceFrames
          targetStore callerLocals callerLocals.values targetRest targetFrames
          witness resultKind physical resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextBind.agrees nextBind.frames.validation := by
  obtain ⟨physical, targetAfter, targetPath, nextBind⟩ :=
    related.advance_hit_of_step semanticFound sourceStep
  exact ⟨physical, targetAfter, targetPath, nextBind,
    rooted.reindex rfl rfl nextBind.agrees nextBind.frames.validation⟩

/-- The actual cache-hit producer recovers caller/root precision from its saved
empty caller stack, retaining all four target steps. It does not identify the
cached result ABI with the caller/root ABI. -/
example
    (related : ConcreteStructuredValidatedLazyCallReadyOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec call
      generated externals labels entryRuntime entryStore entryWitness
      functionResult callerExpectedResult facts remainingBytes sourceRuntime
      callerEnv continuation callerJoins sourceFrames targetStore callerLocals
      targetRest targetFrames witness cacheIndex declarationId cacheSetId
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (semanticFound :
      findGlobal? sourceRuntime.globals declaration = some sourceValue)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = []) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 4
          target targetAfter ∧
        functionResult = rootResult := by
  obtain ⟨_physical, targetAfter, targetPath, _nextBind, nextRooted⟩ :=
    related.advance_hitAtRoot_of_step rooted semanticFound sourceStep
  exact ⟨targetAfter, targetPath, nextRooted.functionResult_eq_of_empty empty⟩

/-- Focused composition regression: the actual rooted hit followed by the
accepted destination-bind producer gives exactly five target steps. Recover
precision from the produced active state, retaining its checked root, both
frame equations and destination-only reuse-fact erasure. No miss, publication
or global dispatcher is involved. -/
example
    {sourceFinal : MachineState}
    (related : ConcreteStructuredValidatedLazyCallReadyOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec call
      generated externals labels entryRuntime entryStore entryWitness
      functionResult callerExpectedResult facts remainingBytes sourceRuntime
      callerEnv continuation callerJoins sourceFrames targetStore callerLocals
      targetRest targetFrames witness cacheIndex declarationId cacheSetId
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (semanticFound :
      findGlobal? sourceRuntime.globals declaration = some sourceValue)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (bindStep : executeStep externals sourceAfter = .next sourceFinal)
    (empty : sourceFrames = []) :
    ∃ targetFinal resumedLocals,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 5
          target targetFinal ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program context functionCode
          sourceModule sourceFunction targetModule hosts spec externals labels
          entryRuntime entryStore entryWitness functionResult
          callerExpectedResult (eraseReuseCapacityFact facts decl.fvarId)
          remainingBytes sourceRuntime (bind callerEnv decl.fvarId sourceValue)
          continuation targetStore resumedLocals targetRest witness sourceFinal
          targetFinal,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        functionResult = rootResult ∧
        sourceFinal.frames = sourceFrames ∧ targetFinal.frames = targetFrames := by
  obtain ⟨_physical, _targetAfter, hitPath, nextBind, bindRooted⟩ :=
    related.advance_hitAtRoot_of_step rooted semanticFound sourceStep
  obtain ⟨targetFinal, resumedLocals, bindPath, nextActive, activeRooted,
      sourceFramesEq, targetFramesEq⟩ :=
    nextBind.advance_codeAtRoot_of_step bindRooted bindStep
  exact ⟨targetFinal, resumedLocals, hitPath.trans bindPath, nextActive,
    activeRooted, activeRooted.functionResult_eq_of_empty (sourceFramesEq.trans empty),
    sourceFramesEq, targetFramesEq⟩

end RootedLazyCacheHit

section RootedDirectCallEntry

variable
    {program : Fir.LeanIR.ImpureProgram}
    {callerContext calleeContext : Fir.Wasm.Context}
    {callerCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {callerFunction calleeFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program callerContext callerCode
      sourceModule callerFunction targetModule hosts}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {callerEnv : Env}
    {site : DirectInternalCallSite callerContext decl callerEnv}
    {row : ConcreteGeneratedInternalDeclaration callerContext.program
      site.sourceDeclaration calleeContext site.calleeCode sourceModule
      calleeFunction targetModule}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {callerLocals : Wasm.Locals}
    {callerRemainder : List Wasm.Value}
    {targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {physicalArgs : List Wasm.Value}
    {resultIndex : Nat}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Preserve the original root through the production named direct entry.
The checked caller spine comes from the input root evidence; the existing
direct constructor pushes that very spine and reindexes it onto the actual
named callee. The active callee ABI may differ from the root. No extra caller
scope, resource, ABI-classification or admission premise is introduced. -/
theorem ConcreteStructuredValidatedDirectCallReadyOutcome.advance_enterAtRoot_of_step
    (related : ConcreteStructuredValidatedDirectCallReadyOutcome program
      callerContext calleeContext callerCode sourceModule callerFunction
      calleeFunction targetModule hosts spec site row externals labels
      entryRuntime entryStore entryWitness functionResult callerExpectedResult
      facts remainingBytes sourceRuntime continuation callerJoins sourceFrames
      targetStore callerLocals callerRemainder targetRest targetFrames witness
      physicalArgs resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1 target
          targetAfter ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext site.calleeCode
          sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = site.calleeResultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext
          site.calleeCode sourceModule calleeFunction targetModule hosts
          calleeSpec externals [] sourceRuntime targetStore witness
          site.calleeResultKind (some site.calleeResultKind) [] remainingBytes
          sourceRuntime site.calleeEnv site.calleeCode targetStore
          (row.targetFunction.toLocals physicalArgs) row.targetFunction.body
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        ∃ callerSpine,
        ConcreteStructuredValidatedStackAgreement callerSpine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement
          ((functionResult, callerExpectedResult) :: callerSpine)
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          .bind decl.fvarId continuation callerEnv callerJoins :: sourceFrames ∧
        targetAfter.frames =
          .call 1 callerRemainder
            { callerLocals with values := physicalArgs.reverse ++ callerRemainder }
            (.localSet resultIndex :: targetRest) :: targetFrames := by
  obtain ⟨callerSpine, callerChecked, callerRoot⟩ := rooted
  have pushedRoot :
      concreteStructuredRootResultKind site.calleeResultKind
          ((functionResult, callerExpectedResult) :: callerSpine) = rootResult :=
    (concreteStructuredRootResultKind_push site.calleeResultKind functionResult
      callerExpectedResult callerSpine).trans callerRoot
  obtain ⟨targetAfter, targetPath, calleeSpec, calleeResultAt, nextOutcome,
      nextChecked, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_enterWithSpine_of_step callerChecked sourceStep
  exact ⟨targetAfter, targetPath, calleeSpec, calleeResultAt, nextOutcome,
    ⟨_, nextChecked, pushedRoot⟩, callerSpine, callerChecked, nextChecked,
    sourceFramesEq, targetFramesEq⟩

/-- Actual-producer regression for heterogeneous caller/callee result kinds.
The empty-stack equality is used only for the original caller, before entry.
The produced callee has a singleton checked caller spine and retains the
original root, while its own active result kind differs from that root. -/
example
    (related : ConcreteStructuredValidatedDirectCallReadyOutcome program
      callerContext calleeContext callerCode sourceModule callerFunction
      calleeFunction targetModule hosts spec site row externals labels
      entryRuntime entryStore entryWitness functionResult callerExpectedResult
      facts remainingBytes sourceRuntime continuation callerJoins sourceFrames
      targetStore callerLocals callerRemainder targetRest targetFrames witness
      physicalArgs resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = [])
    (different : site.calleeResultKind ≠ functionResult) :
    ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1 target
          targetAfter ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext site.calleeCode
          sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = site.calleeResultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext
          site.calleeCode sourceModule calleeFunction targetModule hosts
          calleeSpec externals [] sourceRuntime targetStore witness
          site.calleeResultKind (some site.calleeResultKind) [] remainingBytes
          sourceRuntime site.calleeEnv site.calleeCode targetStore
          (row.targetFunction.toLocals physicalArgs) row.targetFunction.body
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        functionResult = rootResult ∧
        site.calleeResultKind ≠ rootResult ∧
        ConcreteStructuredValidatedStackAgreement
          [(functionResult, callerExpectedResult)]
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          [.bind decl.fvarId continuation callerEnv callerJoins] ∧
        targetAfter.frames =
          .call 1 callerRemainder
            { callerLocals with values := physicalArgs.reverse ++ callerRemainder }
            (.localSet resultIndex :: targetRest) :: targetFrames := by
  have callerRoot : functionResult = rootResult :=
    rooted.functionResult_eq_of_empty empty
  obtain ⟨targetAfter, targetPath, calleeSpec, calleeResultAt, nextOutcome,
      nextRooted, callerSpine, callerChecked, nextChecked,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_enterAtRoot_of_step rooted sourceStep
  have callerNil := callerChecked.spine_eq_nil_of_empty empty
  subst callerSpine
  refine ⟨targetAfter, targetPath, calleeSpec, calleeResultAt, nextOutcome,
    nextRooted, callerRoot, ?_, nextChecked, ?_, targetFramesEq⟩
  · simpa only [← callerRoot] using different
  · simpa only [empty] using sourceFramesEq

end RootedDirectCallEntry

section RootedSaturatedCallEntry

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context calleeContext : Fir.Wasm.Context}
    {callerCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction calleeFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context callerCode sourceModule
      sourceFunction targetModule hosts}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {callerEnv : Env}
    {site : SaturatedClosureCallSite context decl callerEnv}
    {sourceRuntime : RuntimeState}
    {resolution : SaturatedClosureCallResolution context sourceRuntime site}
    {row : ConcreteGeneratedInternalDeclaration context.program
      resolution.target calleeContext resolution.calleeCode sourceModule
      calleeFunction targetModule}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {callerLocals : Wasm.Locals}
    {targetValue targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {resultIndex : Nat}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Preserve the original root through the production named saturated entry.
The existing checked saturated push carries the same caller spine onto the
actual callee through its matcher/call frame equations. Active callee result,
immediate expected result and original root remain distinct indices; the
existing refinement and closure-consumption contracts are unchanged. -/
theorem ConcreteStructuredValidatedSaturatedCallReadyOutcome.advance_enterAtRoot_of_step
    (related : ConcreteStructuredValidatedSaturatedCallReadyOutcome program
      context calleeContext callerCode sourceModule sourceFunction
      calleeFunction targetModule hosts spec site resolution row externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes continuation callerJoins
      sourceFrames targetStore callerLocals targetValue targetRest targetFrames
      witness resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetAfter nextStore physicalArgs matcherCount argumentCount callRuntime,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (3 * (matcherCount + 1) + argumentCount + 1) target targetAfter ∧
        0 < 3 * (matcherCount + 1) + argumentCount + 1 ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext
          resolution.calleeCode sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = resolution.targetResultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext
          resolution.calleeCode sourceModule calleeFunction targetModule hosts
          calleeSpec externals [] callRuntime nextStore witness
          resolution.targetResultKind (some site.resultKind) [] remainingBytes
          callRuntime resolution.calleeEnv resolution.calleeCode nextStore
          (row.targetFunction.toLocals physicalArgs) row.targetFunction.body
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        ∃ callerSpine,
        ConcreteStructuredValidatedStackAgreement callerSpine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement
          ((functionResult, callerExpectedResult) :: callerSpine)
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          .bind decl.fvarId continuation callerEnv callerJoins :: sourceFrames ∧
        targetAfter.frames =
          .call 1 callerLocals.values
            { callerLocals with values := physicalArgs.reverse ++ callerLocals.values }
            [.localSet resultIndex] ::
          (List.replicate matcherCount (.label 0 callerLocals.values []) ++
            .label 0 callerLocals.values
              ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
              targetFrames) := by
  obtain ⟨callerSpine, callerChecked, callerRoot⟩ := rooted
  have pushedRoot :
      concreteStructuredRootResultKind resolution.targetResultKind
          ((functionResult, callerExpectedResult) :: callerSpine) = rootResult :=
    (concreteStructuredRootResultKind_push resolution.targetResultKind
      functionResult callerExpectedResult callerSpine).trans callerRoot
  obtain ⟨targetAfter, nextStore, physicalArgs, matcherCount, argumentCount,
      callRuntime, targetPath, positive, calleeSpec, calleeResultAt, nextOutcome,
      nextChecked, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_enterWithSpine_of_step callerChecked sourceStep
  exact ⟨targetAfter, nextStore, physicalArgs, matcherCount, argumentCount,
    callRuntime, targetPath, positive, calleeSpec, calleeResultAt, nextOutcome,
    ⟨_, nextChecked, pushedRoot⟩, callerSpine, callerChecked, nextChecked,
    sourceFramesEq, targetFramesEq⟩

/-- Actual-producer regression: the empty saved caller stack identifies the
original root only before entry. The named callee keeps that root on its
checked singleton caller spine, while its active result differs and its
immediate expected result remains `some site.resultKind`. -/
example
    (related : ConcreteStructuredValidatedSaturatedCallReadyOutcome program
      context calleeContext callerCode sourceModule sourceFunction
      calleeFunction targetModule hosts spec site resolution row externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes continuation callerJoins
      sourceFrames targetStore callerLocals targetValue targetRest targetFrames
      witness resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = [])
    (different : resolution.targetResultKind ≠ functionResult) :
    ∃ targetAfter nextStore physicalArgs matcherCount argumentCount callRuntime,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (3 * (matcherCount + 1) + argumentCount + 1) target targetAfter ∧
        0 < 3 * (matcherCount + 1) + argumentCount + 1 ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext
          resolution.calleeCode sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = resolution.targetResultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext
          resolution.calleeCode sourceModule calleeFunction targetModule hosts
          calleeSpec externals [] callRuntime nextStore witness
          resolution.targetResultKind (some site.resultKind) [] remainingBytes
          callRuntime resolution.calleeEnv resolution.calleeCode nextStore
          (row.targetFunction.toLocals physicalArgs) row.targetFunction.body
          witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        functionResult = rootResult ∧
        resolution.targetResultKind ≠ rootResult ∧
        ConcreteStructuredValidatedStackAgreement
          [(functionResult, callerExpectedResult)]
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          [.bind decl.fvarId continuation callerEnv callerJoins] ∧
        targetAfter.frames =
          .call 1 callerLocals.values
            { callerLocals with values := physicalArgs.reverse ++ callerLocals.values }
            [.localSet resultIndex] ::
          (List.replicate matcherCount (.label 0 callerLocals.values []) ++
            .label 0 callerLocals.values
              ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
              targetFrames) := by
  have callerRoot : functionResult = rootResult :=
    rooted.functionResult_eq_of_empty empty
  obtain ⟨targetAfter, nextStore, physicalArgs, matcherCount, argumentCount,
      callRuntime, targetPath, positive, calleeSpec, calleeResultAt, nextOutcome,
      nextRooted, callerSpine, callerChecked, nextChecked,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_enterAtRoot_of_step rooted sourceStep
  have callerNil := callerChecked.spine_eq_nil_of_empty empty
  subst callerSpine
  refine ⟨targetAfter, nextStore, physicalArgs, matcherCount, argumentCount,
    callRuntime, targetPath, positive, calleeSpec, calleeResultAt, nextOutcome,
    nextRooted, callerRoot, ?_, nextChecked, ?_, targetFramesEq⟩
  · simpa only [← callerRoot] using different
  · simpa only [empty] using sourceFramesEq

end RootedSaturatedCallEntry

section RootedLazyMissEntry

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {decl : Lean.Compiler.LCNF.LetDecl .impure}
    {declaration : Lean.Name}
    {sourceDeclaration : Lean.Compiler.LCNF.Decl .impure}
    {resultKind : AbiKind}
    {call : LazyCacheCallSupported context decl declaration sourceDeclaration
      resultKind}
    {generated : LazyCacheGeneratedEnvironment context sourceModule}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {callerEnv : Env}
    {continuation : Lean.Compiler.LCNF.Code .impure}
    {callerJoins : JoinEnv}
    {sourceFrames : List Frame}
    {callerLocals : Wasm.Locals}
    {targetRest : Wasm.Program}
    {targetFrames : List StructuredWasmFrame}
    {cacheIndex declarationId cacheSetId resultIndex : Nat}
    {calleeCode : Lean.Compiler.LCNF.Code .impure}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Preserve the original root through the production named lazy initializer
entry. The same checked caller spine survives the existing lazy push and its
actual cache/bind and call/label frame equations. This retains the suspended
publication protocol; it does not execute publication or return/pop. All
non-heap miss, cache lookup and resource premises remain unchanged. -/
theorem ConcreteStructuredValidatedLazyCallReadyOutcome.advance_missAtRoot_of_step
    (related : ConcreteStructuredValidatedLazyCallReadyOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec call
      generated externals labels entryRuntime entryStore entryWitness
      functionResult callerExpectedResult facts remainingBytes sourceRuntime
      callerEnv continuation callerJoins sourceFrames targetStore callerLocals
      targetRest targetFrames witness cacheIndex declarationId cacheSetId
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (internal : LazyCacheInternalMissSupported context decl declaration
      sourceDeclaration resultKind calleeCode)
    (resultClassified :
      Fir.Wasm.abiKind? sourceDeclaration.type = .ok (some resultKind))
    (notObject : resultKind ≠ .object)
    (notTObject : resultKind ≠ .tobject)
    (semanticEmpty :
      findGlobal? sourceRuntime.globals declaration = none)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ calleeContext calleeFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration program sourceDeclaration
          calleeContext calleeCode sourceModule calleeFunction targetModule,
      ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3
          target targetAfter ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext calleeCode
          sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = resultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext calleeCode
          sourceModule calleeFunction targetModule hosts calleeSpec externals []
          sourceRuntime targetStore witness resultKind (some resultKind) []
          remainingBytes sourceRuntime [] calleeCode targetStore
          (row.targetFunction.toLocals []) row.targetFunction.body witness
          sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        ∃ callerSpine,
        ConcreteStructuredValidatedStackAgreement callerSpine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement
          ((functionResult, callerExpectedResult) :: callerSpine)
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          .cache declaration ::
            .bind decl.fvarId continuation callerEnv callerJoins :: sourceFrames ∧
        targetAfter.frames =
          .call 1 callerLocals.values callerLocals [
            .call cacheSetId,
            .globalSet (2 * cacheIndex + 1),
            .const 1,
            .globalSet (2 * cacheIndex)] ::
          .label 0 callerLocals.values
            ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++ targetRest) ::
            targetFrames := by
  obtain ⟨callerSpine, callerChecked, callerRoot⟩ := rooted
  have pushedRoot :
      concreteStructuredRootResultKind resultKind
          ((functionResult, callerExpectedResult) :: callerSpine) = rootResult :=
    (concreteStructuredRootResultKind_push resultKind functionResult
      callerExpectedResult callerSpine).trans callerRoot
  obtain ⟨calleeContext, calleeFunction, row, targetAfter, targetPath,
      calleeSpec, calleeResultAt, nextOutcome, nextChecked,
      sourceFramesEq, targetFramesEq⟩ :=
    related.advance_missWithSpine_of_step callerChecked internal resultClassified
      notObject notTObject semanticEmpty sourceStep
  exact ⟨calleeContext, calleeFunction, row, targetAfter, targetPath,
    calleeSpec, calleeResultAt, nextOutcome, ⟨_, nextChecked, pushedRoot⟩,
    callerSpine, callerChecked, nextChecked, sourceFramesEq, targetFramesEq⟩

/-- Actual-producer regression: a lazy push has two source frame constructors
but only one checked caller ABI entry. Empty saved caller frames identify the
original root before entry; the initializer keeps it even when its active and
immediate expected result kind differs from the original caller. -/
example
    (related : ConcreteStructuredValidatedLazyCallReadyOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec call
      generated externals labels entryRuntime entryStore entryWitness
      functionResult callerExpectedResult facts remainingBytes sourceRuntime
      callerEnv continuation callerJoins sourceFrames targetStore callerLocals
      targetRest targetFrames witness cacheIndex declarationId cacheSetId
      resultIndex source target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (internal : LazyCacheInternalMissSupported context decl declaration
      sourceDeclaration resultKind calleeCode)
    (resultClassified :
      Fir.Wasm.abiKind? sourceDeclaration.type = .ok (some resultKind))
    (notObject : resultKind ≠ .object)
    (notTObject : resultKind ≠ .tobject)
    (semanticEmpty :
      findGlobal? sourceRuntime.globals declaration = none)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (empty : sourceFrames = [])
    (different : resultKind ≠ functionResult) :
    ∃ calleeContext calleeFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration program sourceDeclaration
          calleeContext calleeCode sourceModule calleeFunction targetModule,
      ∃ targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 3
          target targetAfter ∧
        ∃ calleeSpec : ConcreteSupportedFunction program calleeContext calleeCode
          sourceModule calleeFunction targetModule hosts,
        calleeSpec.sourceResultKind = resultKind ∧
        ∃ nextOutcome : ConcreteStructuredValidatedCodeOutcome program calleeContext calleeCode
          sourceModule calleeFunction targetModule hosts calleeSpec externals []
          sourceRuntime targetStore witness resultKind (some resultKind) []
          remainingBytes sourceRuntime [] calleeCode targetStore
          (row.targetFunction.toLocals []) row.targetFunction.body witness
          sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextOutcome.agrees nextOutcome.frames.validation ∧
        functionResult = rootResult ∧
        resultKind ≠ rootResult ∧
        ConcreteStructuredValidatedStackAgreement
          [(functionResult, callerExpectedResult)]
          nextOutcome.agrees nextOutcome.frames.validation ∧
        sourceAfter.frames =
          [.cache declaration, .bind decl.fvarId continuation callerEnv callerJoins] ∧
        targetAfter.frames =
          .call 1 callerLocals.values callerLocals [
            .call cacheSetId,
            .globalSet (2 * cacheIndex + 1),
            .const 1,
            .globalSet (2 * cacheIndex)] ::
          .label 0 callerLocals.values
            ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++ targetRest) ::
            targetFrames := by
  have callerRoot : functionResult = rootResult :=
    rooted.functionResult_eq_of_empty empty
  obtain ⟨calleeContext, calleeFunction, row, targetAfter, targetPath,
      calleeSpec, calleeResultAt, nextOutcome, nextRooted,
      callerSpine, callerChecked, nextChecked, sourceFramesEq, targetFramesEq⟩ :=
    related.advance_missAtRoot_of_step rooted internal resultClassified
      notObject notTObject semanticEmpty sourceStep
  have callerNil := callerChecked.spine_eq_nil_of_empty empty
  subst callerSpine
  refine ⟨calleeContext, calleeFunction, row, targetAfter, targetPath,
    calleeSpec, calleeResultAt, nextOutcome, nextRooted, callerRoot,
    ?_, nextChecked, ?_, targetFramesEq⟩
  · simpa only [← callerRoot] using different
  · simpa only [empty] using sourceFramesEq

end RootedLazyMissEntry

section RootedBindCallerPop

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult actualKind rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {sourceValue : Value}
    {targetLocals : Wasm.Locals}
    {physical : Wasm.Value}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Restore the original root through the existing checked bind-caller pop.
The producer supplies its actual caller, checked popped tail, exact frame
protocol and direct/saturated/case accounting. Only internal input root evidence
is added; the returned physical kind and all resource/refinement contracts are
unchanged. -/
theorem ConcreteStructuredValidatedReturnedOutcome.advance_bindCallerAtRoot_of_step
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (bindCaller : ConcreteStructuredBindCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv result continuation callerJoins
          sourceTail targetRest targetTail resumedLocals savedCallerLocals
          callerRemainder resultIndex,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ matcherCount : Option Nat,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        callerSpec.sourceResultKind = callerResult ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program callerContext
          callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult
          (eraseReuseCapacityFact callerFacts result) remainingBytes sourceRuntime
          (bind callerEnv result sourceValue) continuation targetStore resumedLocals
          targetRest witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextActive.agrees nextActive.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames = sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (match matcherCount with
          | none =>
            .call 1 callerRemainder savedCallerLocals
              (.localSet resultIndex :: targetRest) :: targetTail
          | some count =>
            .call 1 callerRemainder savedCallerLocals [.localSet resultIndex] ::
              (List.replicate count (.label 0 callerRemainder []) ++
                .label 0 callerRemainder
                  ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
                  targetTail)) ∧
        targetCount = caseFrames.length +
          (match matcherCount with | none => 2 | some count => count + 5) := by
  obtain ⟨spine, aligned, originalRoot⟩ := rooted
  obtain ⟨targetCount, targetAfter, targetPath, positive,
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
      targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
      caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
      nextChecked, spineEq, callerSourceFramesEq, sourceFramesAfter,
      targetFramesAfter, callerTargetFramesEq, countEq⟩ :=
    related.advance_bindCallerWithSpine_of_step aligned bindCaller sourceStep
  have restoredRoot :
      concreteStructuredRootResultKind callerResult tailSpine = rootResult := by
    rw [spineEq, concreteStructuredRootResultKind_push] at originalRoot
    exact originalRoot
  exact ⟨targetCount, targetAfter, targetPath, positive,
    callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
    callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
    callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
    targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
    caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
    ⟨tailSpine, nextChecked, restoredRoot⟩, spine, aligned, nextChecked, spineEq,
    callerSourceFramesEq, sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq⟩

/-- Actual-producer regression: the restored caller becomes the original root
at an empty saved tail, even when the callee's selected result differs. The
producer-selected mode exposes both direct and saturated exact costs; no mode,
returned-kind equality or execution certificate is supplied by the client. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (bindCaller : ConcreteStructuredBindCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (emptyTail : source.frames.tail = [])
    (different : functionResult ≠ rootResult) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv result continuation callerJoins
          sourceTail targetRest targetTail resumedLocals savedCallerLocals
          callerRemainder resultIndex,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ matcherCount : Option Nat,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        callerSpec.sourceResultKind = callerResult ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program callerContext
          callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult
          (eraseReuseCapacityFact callerFacts result) remainingBytes sourceRuntime
          (bind callerEnv result sourceValue) continuation targetStore resumedLocals
          targetRest witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextActive.agrees nextActive.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames = sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (match matcherCount with
          | none =>
            .call 1 callerRemainder savedCallerLocals
              (.localSet resultIndex :: targetRest) :: targetTail
          | some count =>
            .call 1 callerRemainder savedCallerLocals [.localSet resultIndex] ::
              (List.replicate count (.label 0 callerRemainder []) ++
                .label 0 callerRemainder
                  ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
                  targetTail)) ∧
        targetCount = caseFrames.length +
          (match matcherCount with | none => 2 | some count => count + 5) ∧
        callerResult = rootResult ∧
        functionResult ≠ callerResult ∧
        tailSpine = [] ∧
        ((matcherCount = none ∧
          FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
            (caseFrames.length + 2) target targetAfter) ∨
        ∃ count, matcherCount = some count ∧
          FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
            (caseFrames.length + (count + 5)) target targetAfter) := by
  obtain ⟨targetCount, targetAfter, targetPath, positive,
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
      targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
      caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
      nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
      sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq⟩ :=
    related.advance_bindCallerAtRoot_of_step rooted bindCaller sourceStep
  have tailEmpty : sourceTail = [] := by
    simpa only [callerSourceFramesEq, List.tail_cons] using emptyTail
  have sourceEmpty : sourceAfter.frames = [] := sourceFramesAfter.trans tailEmpty
  have restoredRoot : callerResult = rootResult :=
    nextRooted.functionResult_eq_of_empty sourceEmpty
  have spineEmpty := nextChecked.spine_eq_nil_of_empty sourceEmpty
  refine ⟨targetCount, targetAfter, targetPath, positive,
    callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
    callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
    callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
    targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
    caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
    nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
    sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq, restoredRoot, ?_, spineEmpty, ?_⟩
  · simpa only [restoredRoot] using different
  · cases mode : matcherCount with
    | none =>
        exact Or.inl ⟨rfl, by simpa only [countEq, mode] using targetPath⟩
    | some count =>
        exact Or.inr ⟨count, rfl, by simpa only [countEq, mode] using targetPath⟩

/-- Actual-producer regression: additional target-only case labels preserve
the same input ABI spine/root and add exactly their count to the produced pop
path. The prefix uses the existing case-unwind theorem, not duplicated Wasm
semantics; the restored caller and popped tail are the actual producer's. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (bindCaller : ConcreteStructuredBindCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (belowStack : List Wasm.Value) (caseRest : Wasm.Program) (testCount : Nat) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (testCount + targetCount)
          { store := targetStore
            control := .returning (physical :: targetLocals.values)
            frames := structuredWasmCaseLabels belowStack caseRest testCount ++ target.frames }
          targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv result continuation callerJoins
          sourceTail targetRest targetTail resumedLocals savedCallerLocals
          callerRemainder resultIndex,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ matcherCount : Option Nat,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        callerSpec.sourceResultKind = callerResult ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program callerContext
          callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult
          (eraseReuseCapacityFact callerFacts result) remainingBytes sourceRuntime
          (bind callerEnv result sourceValue) continuation targetStore resumedLocals
          targetRest witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextActive.agrees nextActive.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames = sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (match matcherCount with
          | none =>
            .call 1 callerRemainder savedCallerLocals
              (.localSet resultIndex :: targetRest) :: targetTail
          | some count =>
            .call 1 callerRemainder savedCallerLocals [.localSet resultIndex] ::
              (List.replicate count (.label 0 callerRemainder []) ++
                .label 0 callerRemainder
                  ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
                  targetTail)) ∧
        targetCount = caseFrames.length +
          (match matcherCount with | none => 2 | some count => count + 5) ∧
        ConcreteStructuredValidatedStackAgreement spine
          (ConcreteStructuredSupportedFrameStack.Agrees.case
            (belowStack := belowStack) (targetRest := caseRest)
            (testCount := testCount) related.frames.supported
            related.resources.suspended related.agrees) related.frames.validation ∧
        ConcreteStructuredValidationAgreesAtRoot rootResult
          (ConcreteStructuredSupportedFrameStack.Agrees.case
            (belowStack := belowStack) (targetRest := caseRest)
            (testCount := testCount) related.frames.supported
            related.resources.suspended related.agrees) related.frames.validation := by
  obtain ⟨targetCount, targetAfter, targetPath, positive,
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
      targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
      caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
      nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
      sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq⟩ :=
    related.advance_bindCallerAtRoot_of_step rooted bindCaller sourceStep
  have targetEta :
      ({ store := targetStore
         control := .returning (physical :: targetLocals.values)
         frames := target.frames } : StructuredWasmState Host) = target := by
    rcases target with ⟨actualStore, actualControl, actualFrames⟩
    have storeEq := related.yielded.targetStoreEq
    change actualStore = targetStore at storeEq
    subst actualStore
    have controlEq := related.yielded.targetControlEq
    change actualControl = .returning (physical :: targetLocals.values) at controlEq
    subst actualControl
    rfl
  have unwind := structuredWasmReturnCaseLabelsFinitePath
    (module := targetModule.wasmModule) (hostEnv := hosts.env)
    (store := targetStore) (values := physical :: targetLocals.values)
    (belowStack := belowStack) (rest := caseRest) (frames := target.frames) testCount
  rw [targetEta] at unwind
  exact ⟨targetCount, targetAfter, unwind.trans targetPath, positive,
    callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
    callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
    callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
    targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
    caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
    nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
    sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq, .case aligned, rooted.case⟩

end RootedBindCallerPop

section RootedLazyPublication

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult actualKind rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {sourceValue : Value}
    {targetLocals : Wasm.Locals}
    {physical : Wasm.Value}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Retain the original root on the actual published bind, using the same
checked input spine and its actual popped tail. Cache publication updates
runtime/store in the existing order; destination binding remains separate. -/
theorem ConcreteStructuredValidatedReturnedOutcome.advance_lazyCacheAtRoot_of_step
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (lazyCaller : ConcreteStructuredLazyCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv callerLocals declaration result
          continuation callerJoins sourceTail targetRest targetTail kind
          cacheIndex cacheSetId resultIndex runtimeAfter nextStore,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program
          callerContext callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult callerFacts remainingBytes
          (sourceRuntime.setGlobal declaration sourceValue) callerEnv sourceValue
          result continuation callerJoins sourceTail nextStore callerLocals
          callerLocals.values targetRest targetTail witness kind physical
          resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextBind.agrees nextBind.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextBind.agrees nextBind.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames = .cache declaration ::
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (.call 1 callerLocals.values callerLocals [
              .call cacheSetId, .globalSet (2 * cacheIndex + 1),
              .const 1, .globalSet (2 * cacheIndex)] ::
            .label 0 callerLocals.values
              ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++
                targetRest) :: targetTail) ∧
        sourceAfter.runtime = sourceRuntime.setGlobal declaration sourceValue ∧
        cacheSetStep declaration kind targetStore [physical] =
          .Return [physical] (replaceRuntime targetStore runtimeAfter) ∧
        nextStore = writeWasmGlobal
          (writeWasmGlobal (replaceRuntime targetStore runtimeAfter)
            (2 * cacheIndex + 1) physical) (2 * cacheIndex) (.i32 1) ∧
        targetCount = caseFrames.length + 7 := by
  obtain ⟨spine, aligned, originalRoot⟩ := rooted
  obtain ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind, nextChecked, spineEq,
          callerSourceFramesEq, sourceFramesAfter, targetFramesAfter,
          callerTargetFramesEq, sourceRuntimeAfter, operationEq, nextStoreEq,
          countEq⟩ :=
    related.advance_lazyCacheWithSpine_of_step aligned lazyCaller sourceStep
  have restoredRoot :
      concreteStructuredRootResultKind callerResult tailSpine = rootResult := by
    rw [spineEq, concreteStructuredRootResultKind_push] at originalRoot
    exact originalRoot
  exact ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind,
    ⟨tailSpine, nextChecked, restoredRoot⟩, spine, aligned,
          nextChecked, spineEq, callerSourceFramesEq, sourceFramesAfter,
          targetFramesAfter, callerTargetFramesEq, sourceRuntimeAfter, operationEq,
          nextStoreEq, countEq⟩

/-- Actual-producer regression: publication restores a heterogeneous caller's
root at an empty saved tail, retaining the bind frame and exact seven-step base
path. Additional target-only case labels retain that very spine/root and add
only their count, via the accepted unwind theorem. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (lazyCaller : ConcreteStructuredLazyCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (emptyTail : source.frames.tail.tail = [])
    (different : functionResult ≠ rootResult)
    (belowStack : List Wasm.Value) (caseRest : Wasm.Program) (testCount : Nat) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv callerLocals declaration result
          continuation callerJoins sourceTail targetRest targetTail kind
          cacheIndex cacheSetId resultIndex runtimeAfter nextStore,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program
          callerContext callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult callerFacts remainingBytes
          (sourceRuntime.setGlobal declaration sourceValue) callerEnv sourceValue
          result continuation callerJoins sourceTail nextStore callerLocals
          callerLocals.values targetRest targetTail witness kind physical
          resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextBind.agrees nextBind.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextBind.agrees nextBind.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames = .cache declaration ::
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (.call 1 callerLocals.values callerLocals [
              .call cacheSetId, .globalSet (2 * cacheIndex + 1),
              .const 1, .globalSet (2 * cacheIndex)] ::
            .label 0 callerLocals.values
              ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++
                targetRest) :: targetTail) ∧
        sourceAfter.runtime = sourceRuntime.setGlobal declaration sourceValue ∧
        cacheSetStep declaration kind targetStore [physical] =
          .Return [physical] (replaceRuntime targetStore runtimeAfter) ∧
        nextStore = writeWasmGlobal
          (writeWasmGlobal (replaceRuntime targetStore runtimeAfter)
            (2 * cacheIndex + 1) physical) (2 * cacheIndex) (.i32 1) ∧
        targetCount = caseFrames.length + 7 ∧
        callerResult = rootResult ∧
        functionResult ≠ callerResult ∧
        tailSpine = [] ∧
        (caseFrames = [] →
          FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 7
            target targetAfter) ∧
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (testCount + (caseFrames.length + 7))
          { store := targetStore
            control := .returning (physical :: targetLocals.values)
            frames := structuredWasmCaseLabels belowStack caseRest testCount ++
              target.frames } targetAfter ∧
        ConcreteStructuredValidatedStackAgreement spine
          (ConcreteStructuredSupportedFrameStack.Agrees.case
            (belowStack := belowStack) (targetRest := caseRest)
            (testCount := testCount) related.frames.supported
            related.resources.suspended related.agrees) related.frames.validation ∧
        ConcreteStructuredValidationAgreesAtRoot rootResult
          (ConcreteStructuredSupportedFrameStack.Agrees.case
            (belowStack := belowStack) (targetRest := caseRest)
            (testCount := testCount) related.frames.supported
            related.resources.suspended related.agrees) related.frames.validation := by
  obtain ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind, nextRooted, spine, aligned, nextChecked,
          spineEq, callerSourceFramesEq, sourceFramesAfter, targetFramesAfter,
          callerTargetFramesEq, sourceRuntimeAfter, operationEq, nextStoreEq,
          countEq⟩ :=
    related.advance_lazyCacheAtRoot_of_step rooted lazyCaller sourceStep
  have tailEmpty : sourceTail = [] := by
    simpa only [callerSourceFramesEq, List.tail_cons] using emptyTail
  have restoredRoot : callerResult = rootResult :=
    nextRooted.functionResult_eq_of_empty tailEmpty
  have spineEmpty := nextChecked.spine_eq_nil_of_empty tailEmpty
  have targetEta :
      ({ store := targetStore
         control := .returning (physical :: targetLocals.values)
         frames := target.frames } : StructuredWasmState Host) = target := by
    rcases target with ⟨actualStore, actualControl, actualFrames⟩
    have storeEq := related.yielded.targetStoreEq
    change actualStore = targetStore at storeEq
    subst actualStore
    have controlEq := related.yielded.targetControlEq
    change actualControl = .returning (physical :: targetLocals.values) at controlEq
    subst actualControl
    rfl
  have unwind := structuredWasmReturnCaseLabelsFinitePath
    (module := targetModule.wasmModule) (hostEnv := hosts.env)
    (store := targetStore) (values := physical :: targetLocals.values)
    (belowStack := belowStack) (rest := caseRest) (frames := target.frames) testCount
  rw [targetEta] at unwind
  refine ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind, nextRooted, spine, aligned, nextChecked,
          spineEq, callerSourceFramesEq, sourceFramesAfter, targetFramesAfter,
          callerTargetFramesEq, sourceRuntimeAfter, operationEq, nextStoreEq,
          countEq, restoredRoot, ?_, spineEmpty, ?_, ?_,
    .case aligned, rooted.case⟩
  · simpa only [restoredRoot] using different
  · intro noCases
    simpa only [countEq, noCases, List.length_nil, Nat.zero_add] using targetPath
  · simpa only [countEq] using unwind.trans targetPath

/-- Actual publication followed by the already accepted rooted destination
bind: seven plus one steps, with the accumulated case-prefix cost. Both named
outcomes retain the root; publication changes runtime/store, and only binding
erases the destination reuse fact and removes the saved source bind frame. -/
example
    {sourceFinal : MachineState}
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (lazyCaller : ConcreteStructuredLazyCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter)
    (bindStep : executeStep externals sourceAfter = .next sourceFinal) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv callerLocals declaration result
          continuation callerJoins sourceTail targetRest targetTail kind
          cacheIndex cacheSetId resultIndex runtimeAfter nextStore,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ tailSpine,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program
          callerContext callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult callerFacts remainingBytes
          (sourceRuntime.setGlobal declaration sourceValue) callerEnv sourceValue
          result continuation callerJoins sourceTail nextStore callerLocals
          callerLocals.values targetRest targetTail witness kind physical
          resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextBind.agrees nextBind.frames.validation ∧
        ∃ spine,
        ConcreteStructuredValidatedStackAgreement spine
          related.agrees related.frames.validation ∧
        ConcreteStructuredValidatedStackAgreement tailSpine
          nextBind.agrees nextBind.frames.validation ∧
        spine = (callerResult, tailResult) :: tailSpine ∧
        source.frames = .cache declaration ::
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        sourceAfter.frames =
          .bind result continuation callerEnv callerJoins :: sourceTail ∧
        targetAfter.frames = targetTail ∧
        target.frames = caseFrames ++
          (.call 1 callerLocals.values callerLocals [
              .call cacheSetId, .globalSet (2 * cacheIndex + 1),
              .const 1, .globalSet (2 * cacheIndex)] ::
            .label 0 callerLocals.values
              ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++
                targetRest) :: targetTail) ∧
        sourceAfter.runtime = sourceRuntime.setGlobal declaration sourceValue ∧
        cacheSetStep declaration kind targetStore [physical] =
          .Return [physical] (replaceRuntime targetStore runtimeAfter) ∧
        nextStore = writeWasmGlobal
          (writeWasmGlobal (replaceRuntime targetStore runtimeAfter)
            (2 * cacheIndex + 1) physical) (2 * cacheIndex) (.i32 1) ∧
        targetCount = caseFrames.length + 7 ∧
        ∃ targetFinal resumedLocals,
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          (caseFrames.length + 8) target targetFinal ∧
        FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 1
          targetAfter targetFinal ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program
          callerContext callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult
          (eraseReuseCapacityFact callerFacts result) remainingBytes
          (sourceRuntime.setGlobal declaration sourceValue)
          (bind callerEnv result sourceValue) continuation nextStore resumedLocals
          targetRest witness sourceFinal targetFinal,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        sourceFinal.frames = sourceTail ∧
        targetFinal.frames = targetTail ∧
        (caseFrames = [] →
          FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env) 8
            target targetFinal) := by
  obtain ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind, nextRooted, spine, aligned, nextChecked,
          spineEq, callerSourceFramesEq, sourceFramesAfter, targetFramesAfter,
          callerTargetFramesEq, sourceRuntimeAfter, operationEq, nextStoreEq,
          countEq⟩ :=
    related.advance_lazyCacheAtRoot_of_step rooted lazyCaller sourceStep
  obtain ⟨targetFinal, resumedLocals, bindPath, nextActive, activeRooted,
      sourceFinalFrames, targetFinalFrames⟩ :=
    nextBind.advance_codeAtRoot_of_step nextRooted bindStep
  have composed :
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
        (caseFrames.length + 8) target targetFinal := by
    simpa only [countEq, Nat.add_assoc] using targetPath.trans bindPath
  refine ⟨targetCount, targetAfter, targetPath, positive,
          callerContext, callerCode, callerFunction, callerLabels,
          callerEntryRuntime, callerEntryStore, callerEntryWitness, callerResult,
          tailResult, callerFacts, callerEnv, callerLocals, declaration, result,
          continuation, callerJoins, sourceTail, targetRest, targetTail, kind,
          cacheIndex, cacheSetId, resultIndex, runtimeAfter, nextStore, caseFrames,
          tailSpine, callerSpec, nextBind, nextRooted, spine, aligned, nextChecked,
          spineEq, callerSourceFramesEq, sourceFramesAfter, targetFramesAfter,
          callerTargetFramesEq, sourceRuntimeAfter, operationEq, nextStoreEq,
          countEq, targetFinal, resumedLocals, composed,
    bindPath, nextActive, activeRooted, sourceFinalFrames, targetFinalFrames, ?_⟩
  intro noCases
  simpa only [noCases, List.length_nil, Nat.zero_add] using composed

end RootedLazyPublication

section RootedReturnedDispatch

variable
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {functionCode : Lean.Compiler.LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {targetModule : AdaptedModule}
    {hosts : ResolvedHosts}
    {spec : ConcreteSupportedFunction program context functionCode sourceModule
      sourceFunction targetModule hosts}
    {externals : ExternalImpl}
    {labels : LabelContext}
    {entryRuntime sourceRuntime : RuntimeState}
    {entryStore targetStore : Wasm.Store Host}
    {entryWitness witness : RefinementWitness}
    {functionResult actualKind rootResult : AbiKind}
    {callerExpectedResult : Option AbiKind}
    {facts : ReuseCapacityFacts}
    {remainingBytes : Nat}
    {sourceEnv : Env}
    {sourceValue : Value}
    {targetLocals : Wasm.Locals}
    {physical : Wasm.Value}
    {source sourceAfter : MachineState}
    {target : StructuredWasmState Host}

/-- Exact named already-bound caller payload of the accepted rooted
bind-pop producer. The checked input spine, popped tail and
all frame/cost equations remain attached to this actual successor. -/
def ConcreteStructuredValidatedReturnedOutcome.BindSuccessorAtRoot
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rootResult : AbiKind) (sourceAfter : MachineState)
    (targetCount : Nat) (targetAfter : StructuredWasmState Host) : Prop :=
  ∃ callerContext callerCode callerFunction callerLabels
    callerEntryRuntime callerEntryStore callerEntryWitness callerResult
    tailResult callerFacts callerEnv result continuation callerJoins
    sourceTail targetRest targetTail resumedLocals savedCallerLocals
    callerRemainder resultIndex,
  ∃ caseFrames : List StructuredWasmFrame,
  ∃ matcherCount : Option Nat,
  ∃ tailSpine,
  ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
    sourceModule callerFunction targetModule hosts,
  callerSpec.sourceResultKind = callerResult ∧
  ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program callerContext
    callerCode sourceModule callerFunction targetModule hosts
    callerSpec externals callerLabels callerEntryRuntime callerEntryStore
    callerEntryWitness callerResult tailResult
    (eraseReuseCapacityFact callerFacts result) remainingBytes sourceRuntime
    (bind callerEnv result sourceValue) continuation targetStore resumedLocals
    targetRest witness sourceAfter targetAfter,
  ConcreteStructuredValidationAgreesAtRoot rootResult
    nextActive.agrees nextActive.frames.validation ∧
  ∃ spine,
  ConcreteStructuredValidatedStackAgreement spine
    related.agrees related.frames.validation ∧
  ConcreteStructuredValidatedStackAgreement tailSpine
    nextActive.agrees nextActive.frames.validation ∧
  spine = (callerResult, tailResult) :: tailSpine ∧
  source.frames =
    .bind result continuation callerEnv callerJoins :: sourceTail ∧
  sourceAfter.frames = sourceTail ∧
  targetAfter.frames = targetTail ∧
  target.frames = caseFrames ++
    (match matcherCount with
    | none =>
      .call 1 callerRemainder savedCallerLocals
        (.localSet resultIndex :: targetRest) :: targetTail
    | some count =>
      .call 1 callerRemainder savedCallerLocals [.localSet resultIndex] ::
        (List.replicate count (.label 0 callerRemainder []) ++
          .label 0 callerRemainder
            ([.localGet resultIndex, .localSet resultIndex] ++ targetRest) ::
            targetTail)) ∧
  targetCount = caseFrames.length +
    (match matcherCount with | none => 2 | some count => count + 5)

/-- Exact named published, still-unbound caller payload of the accepted rooted
lazy-cache publication producer. The checked input spine, popped tail and
all frame/cost equations remain attached to this actual successor. -/
def ConcreteStructuredValidatedReturnedOutcome.LazySuccessorAtRoot
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rootResult : AbiKind) (sourceAfter : MachineState)
    (targetCount : Nat) (targetAfter : StructuredWasmState Host) : Prop :=
  ∃ callerContext callerCode callerFunction callerLabels
    callerEntryRuntime callerEntryStore callerEntryWitness callerResult
    tailResult callerFacts callerEnv callerLocals declaration result
    continuation callerJoins sourceTail targetRest targetTail kind
    cacheIndex cacheSetId resultIndex runtimeAfter nextStore,
  ∃ caseFrames : List StructuredWasmFrame,
  ∃ tailSpine,
  ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
    sourceModule callerFunction targetModule hosts,
  ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program
    callerContext callerCode sourceModule callerFunction targetModule hosts
    callerSpec externals callerLabels callerEntryRuntime callerEntryStore
    callerEntryWitness callerResult tailResult callerFacts remainingBytes
    (sourceRuntime.setGlobal declaration sourceValue) callerEnv sourceValue
    result continuation callerJoins sourceTail nextStore callerLocals
    callerLocals.values targetRest targetTail witness kind physical
    resultIndex sourceAfter targetAfter,
  ConcreteStructuredValidationAgreesAtRoot rootResult
    nextBind.agrees nextBind.frames.validation ∧
  ∃ spine,
  ConcreteStructuredValidatedStackAgreement spine
    related.agrees related.frames.validation ∧
  ConcreteStructuredValidatedStackAgreement tailSpine
    nextBind.agrees nextBind.frames.validation ∧
  spine = (callerResult, tailResult) :: tailSpine ∧
  source.frames = .cache declaration ::
    .bind result continuation callerEnv callerJoins :: sourceTail ∧
  sourceAfter.frames =
    .bind result continuation callerEnv callerJoins :: sourceTail ∧
  targetAfter.frames = targetTail ∧
  target.frames = caseFrames ++
    (.call 1 callerLocals.values callerLocals [
        .call cacheSetId, .globalSet (2 * cacheIndex + 1),
        .const 1, .globalSet (2 * cacheIndex)] ::
      .label 0 callerLocals.values
        ([.globalGet (2 * cacheIndex + 1), .localSet resultIndex] ++
          targetRest) :: targetTail) ∧
  sourceAfter.runtime = sourceRuntime.setGlobal declaration sourceValue ∧
  cacheSetStep declaration kind targetStore [physical] =
    .Return [physical] (replaceRuntime targetStore runtimeAfter) ∧
  nextStore = writeWasmGlobal
    (writeWasmGlobal (replaceRuntime targetStore runtimeAfter)
      (2 * cacheIndex + 1) physical) (2 * cacheIndex) (.i32 1) ∧
  targetCount = caseFrames.length + 7

/-- Only the two named successors of returned-state dispatch. This does not
extend or replace the shared global relation, and erasure is explicit. -/
def ConcreteStructuredValidatedReturnedOutcome.SuccessorAtRoot
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rootResult : AbiKind) (sourceAfter : MachineState)
    (targetCount : Nat) (targetAfter : StructuredWasmState Host) : Prop :=
  related.BindSuccessorAtRoot rootResult sourceAfter targetCount targetAfter ∨
    related.LazySuccessorAtRoot rootResult sourceAfter targetCount targetAfter

variable
    {related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target}
    {targetCount : Nat} {targetAfter : StructuredWasmState Host}

/-- Forget root/branch metadata only after retaining the actual named outcome. -/
theorem ConcreteStructuredValidatedReturnedOutcome.BindSuccessorAtRoot.toCodeGlobal
    (next : related.BindSuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter) :
    ConcreteStructuredValidatedCodeGlobalOutcomeAt program sourceModule
      targetModule hosts externals witness sourceAfter targetAfter := by
  rcases next with ⟨
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      callerResultAt, nextActive, _, _, _, _, _, _, _, _, _, _⟩
  exact .code callerResultAt nextActive

/-- The branch's exact frame equation determines its source head. -/
theorem ConcreteStructuredValidatedReturnedOutcome.BindSuccessorAtRoot.bindCallerAtHead
    (next : related.BindSuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter) :
    ConcreteStructuredBindCallerAtHead source.frames := by
  rcases next with ⟨
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, callerSourceFramesEq, _, _, _, _⟩
  exact ⟨_, _, _, _, _, callerSourceFramesEq⟩

/-- Forget root/branch metadata only after retaining the actual named outcome. -/
theorem ConcreteStructuredValidatedReturnedOutcome.LazySuccessorAtRoot.toCodeGlobal
    (next : related.LazySuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter) :
    ConcreteStructuredValidatedCodeGlobalOutcomeAt program sourceModule
      targetModule hosts externals witness sourceAfter targetAfter := by
  rcases next with ⟨
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, nextBind, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact .externalBind nextBind

/-- The branch's exact frame equation determines its source head. -/
theorem ConcreteStructuredValidatedReturnedOutcome.LazySuccessorAtRoot.lazyCallerAtHead
    (next : related.LazySuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter) :
    ConcreteStructuredLazyCallerAtHead source.frames := by
  rcases next with ⟨
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, callerSourceFramesEq, _, _, _, _, _, _, _⟩
  exact ⟨_, _, _, _, _, _, callerSourceFramesEq⟩

/-- Both branches erase to the unchanged witness-indexed global relation. -/
theorem ConcreteStructuredValidatedReturnedOutcome.SuccessorAtRoot.toCodeGlobal
    (next : related.SuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter) :
    ConcreteStructuredValidatedCodeGlobalOutcomeAt program sourceModule
      targetModule hosts externals witness sourceAfter targetAfter := by
  rcases next with next | next
  · exact next.toCodeGlobal
  · exact next.toCodeGlobal

/-- Recover the full ordinary-pop payload from a bind-headed dispatch result. -/
theorem ConcreteStructuredValidatedReturnedOutcome.SuccessorAtRoot.bind_of_head
    (next : related.SuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter)
    (bindCaller : ConcreteStructuredBindCallerAtHead source.frames) :
    related.BindSuccessorAtRoot rootResult sourceAfter targetCount targetAfter := by
  rcases next with next | next
  · exact next
  · obtain ⟨_, _, _, _, _, _, cacheEq⟩ := next.lazyCallerAtHead
    obtain ⟨_, _, _, _, _, bindEq⟩ := bindCaller
    rw [cacheEq] at bindEq
    cases bindEq

/-- Recover publication, without performing destination bind, from a lazy head. -/
theorem ConcreteStructuredValidatedReturnedOutcome.SuccessorAtRoot.lazy_of_head
    (next : related.SuccessorAtRoot rootResult sourceAfter targetCount
      targetAfter)
    (lazyCaller : ConcreteStructuredLazyCallerAtHead source.frames) :
    related.LazySuccessorAtRoot rootResult sourceAfter targetCount targetAfter := by
  rcases next with next | next
  · obtain ⟨_, _, _, _, _, bindEq⟩ := next.bindCallerAtHead
    obtain ⟨_, _, _, _, _, _, cacheEq⟩ := lazyCaller
    rw [cacheEq] at bindEq
    cases bindEq
  · exact next

/-- A yielded state with no caller has no successful source successor. -/
theorem ConcreteStructuredValidatedReturnedOutcome.frames_ne_nil_of_step
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    source.frames ≠ [] := by
  intro sourceFramesEq
  rcases source with
    ⟨sourceProgram, sourceControl, stateEnv, stateJoins, stateFrames, runtime⟩
  have controlEq := related.yielded.sourceControlEq
  change sourceControl = .yielded sourceValue at controlEq
  subst sourceControl
  change stateFrames = [] at sourceFramesEq
  subst stateFrames
  simp [executeStep, coreStep] at sourceStep

/-- Constructor-complete returned dispatch retaining the original root on its
actual named successor. Production stack validation supplies the classification;
all transition paths, checked spines and exact costs are reused unchanged. -/
theorem ConcreteStructuredValidatedReturnedOutcome.advance_atRoot_of_step
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        related.SuccessorAtRoot rootResult sourceAfter targetCount targetAfter := by
  generalize sourceFramesEq : source.frames = sourceFrames
  have validationAt :
      ConcreteStructuredSuspendedValidation program functionResult
        callerExpectedResult sourceFrames := by
    rw [← sourceFramesEq]
    exact related.frames.validation
  cases validationAt with
  | nil =>
      exact False.elim (related.frames_ne_nil_of_step sourceStep sourceFramesEq)
  | bind continuationValidation tail =>
      obtain ⟨count, after, path, positive, next⟩ :=
        related.advance_bindCallerAtRoot_of_step rooted
          (bindCaller := ⟨_, _, _, _, _, sourceFramesEq⟩) sourceStep
      exact ⟨count, after, path, positive, Or.inl next⟩
  | lazy continuationValidation tail =>
      obtain ⟨count, after, path, positive, next⟩ :=
        related.advance_lazyCacheAtRoot_of_step rooted
          (lazyCaller := ⟨_, _, _, _, _, _, sourceFramesEq⟩) sourceStep
      exact ⟨count, after, path, positive, Or.inr next⟩

/-- Actual-dispatch regression: a bind head selects the already-bound caller
branch and exposes its named successor, root and exact direct/saturated/case
accounting. Classification is not a premise of the dispatcher. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (bindCaller : ConcreteStructuredBindCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv result continuation targetRest resumedLocals,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ matcherCount : Option Nat,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        callerSpec.sourceResultKind = callerResult ∧
        ∃ nextActive : ConcreteStructuredValidatedCodeOutcome program callerContext
          callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult
          (eraseReuseCapacityFact callerFacts result) remainingBytes sourceRuntime
          (bind callerEnv result sourceValue) continuation targetStore resumedLocals
          targetRest witness sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextActive.agrees nextActive.frames.validation ∧
        targetCount = caseFrames.length +
          (match matcherCount with | none => 2 | some count => count + 5) := by
  obtain ⟨targetCount, targetAfter, targetPath, positive, next⟩ :=
    related.advance_atRoot_of_step rooted sourceStep
  obtain ⟨
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, result, continuation, callerJoins, sourceTail, targetRest,
      targetTail, resumedLocals, savedCallerLocals, callerRemainder, resultIndex,
      caseFrames, matcherCount, tailSpine, callerSpec, callerResultAt, nextActive,
      nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
      sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, countEq⟩ := next.bind_of_head bindCaller
  exact ⟨targetCount, targetAfter, targetPath, positive,
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, result, continuation, targetRest, resumedLocals, caseFrames,
      matcherCount, callerSpec, callerResultAt, nextActive, nextRooted, countEq⟩

/-- Actual-dispatch regression: a cache/bind head selects the still-unbound publication
branch and exposes its named successor, root and exact publication/case
accounting. Classification is not a premise of the dispatcher. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (lazyCaller : ConcreteStructuredLazyCallerAtHead source.frames)
    (sourceStep : executeStep externals source = .next sourceAfter) :
    ∃ targetCount targetAfter,
      FinitePath (StructuredWasmStep targetModule.wasmModule hosts.env)
          targetCount target targetAfter ∧
        0 < targetCount ∧
        ∃ callerContext callerCode callerFunction callerLabels
          callerEntryRuntime callerEntryStore callerEntryWitness callerResult
          tailResult callerFacts callerEnv callerLocals declaration result continuation
          callerJoins sourceTail targetRest targetTail kind cacheIndex
          resultIndex runtimeAfter nextStore,
        ∃ caseFrames : List StructuredWasmFrame,
        ∃ callerSpec : ConcreteSupportedFunction program callerContext callerCode
          sourceModule callerFunction targetModule hosts,
        ∃ nextBind : ConcreteStructuredValidatedExternalBindOutcome program
          callerContext callerCode sourceModule callerFunction targetModule hosts
          callerSpec externals callerLabels callerEntryRuntime callerEntryStore
          callerEntryWitness callerResult tailResult callerFacts remainingBytes
          (sourceRuntime.setGlobal declaration sourceValue) callerEnv sourceValue
          result continuation callerJoins sourceTail nextStore callerLocals
          callerLocals.values targetRest targetTail witness kind physical
          resultIndex sourceAfter targetAfter,
        ConcreteStructuredValidationAgreesAtRoot rootResult
          nextBind.agrees nextBind.frames.validation ∧
        sourceAfter.runtime = sourceRuntime.setGlobal declaration sourceValue ∧
        cacheSetStep declaration kind targetStore [physical] =
          .Return [physical] (replaceRuntime targetStore runtimeAfter) ∧
        nextStore = writeWasmGlobal
          (writeWasmGlobal (replaceRuntime targetStore runtimeAfter)
            (2 * cacheIndex + 1) physical) (2 * cacheIndex) (.i32 1) ∧
        targetCount = caseFrames.length + 7 := by
  obtain ⟨targetCount, targetAfter, targetPath, positive, next⟩ :=
    related.advance_atRoot_of_step rooted sourceStep
  obtain ⟨
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, callerLocals, declaration, result, continuation, callerJoins,
      sourceTail, targetRest, targetTail, kind, cacheIndex, cacheSetId, resultIndex,
      runtimeAfter, nextStore, caseFrames, tailSpine, callerSpec, nextBind,
      nextRooted, spine, aligned, nextChecked, spineEq, callerSourceFramesEq,
      sourceFramesAfter, targetFramesAfter, callerTargetFramesEq, sourceRuntimeAfter,
      operationEq, nextStoreEq, countEq⟩ := next.lazy_of_head lazyCaller
  exact ⟨targetCount, targetAfter, targetPath, positive,
      callerContext, callerCode, callerFunction, callerLabels, callerEntryRuntime,
      callerEntryStore, callerEntryWitness, callerResult, tailResult, callerFacts,
      callerEnv, callerLocals, declaration, result, continuation, callerJoins,
      sourceTail, targetRest, targetTail, kind, cacheIndex, resultIndex,
      runtimeAfter, nextStore, caseFrames, callerSpec, nextBind, nextRooted,
      sourceRuntimeAfter, operationEq, nextStoreEq, countEq⟩

/-- Actual-dispatch negative regression: neither named successor can come from
an empty source stack, even without any equality on the returned ABI kind. -/
example
    (related : ConcreteStructuredValidatedReturnedOutcome program context
      functionCode sourceModule sourceFunction targetModule hosts spec externals
      labels entryRuntime entryStore entryWitness functionResult
      callerExpectedResult facts remainingBytes sourceRuntime sourceEnv
      sourceValue targetStore targetLocals witness actualKind physical source
      target)
    (rooted : ConcreteStructuredValidationAgreesAtRoot rootResult
      related.agrees related.frames.validation)
    (empty : source.frames = []) :
    executeStep externals source ≠ .next sourceAfter := by
  intro sourceStep
  obtain ⟨_, _, _, _, next⟩ :=
    related.advance_atRoot_of_step rooted sourceStep
  rcases next with next | next
  · obtain ⟨_, _, _, _, _, headEq⟩ := next.bindCallerAtHead
    rw [empty] at headEq
    cases headEq
  · obtain ⟨_, _, _, _, _, _, headEq⟩ := next.lazyCallerAtHead
    rw [empty] at headEq
    cases headEq

end RootedReturnedDispatch

/-- Heterogeneous nested calls retain the original result, not the deepest
callee's kind or the immediate consumer's kind. -/
example : concreteStructuredRootResultKind .uint8
    [(.object, some .tobject), (.uint64, none)] = .uint64 := rfl

/-- Root precision is meaningful: a different selected result is rejected even
when both root kinds use the same physical i32 lane. -/
example : concreteStructuredRootResultKind .uint8
    [(.uint64, some .tobject), (.object, none)] ≠ .tobject := by
  intro impossible
  cases impossible

end FirTalos.Concrete
