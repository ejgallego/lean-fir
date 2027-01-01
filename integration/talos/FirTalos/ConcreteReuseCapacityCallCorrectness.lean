module

public import FirTalos.ConcreteReuseCapacityProgramCorrectness
public import FirTalos.ConcreteClosureDispatch
public import FirTalos.ConcreteCompilerCorrectness

@[expose] public section

namespace FirTalos.Concrete

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open FirTalos.Correctness

/--
Successful declaration execution with the two frame facts required by an
arbitrary caller's retained-capacity map.

`SuccessfulDeclaration` already owns source evaluation, target termination,
the final runtime relation, and the returned physical value. This wrapper adds
only the proof-only representation and heap transports from entry to exit.
-/
structure CapacityPreservingSuccessfulDeclaration
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (sourceExternals : ExternalImpl)
    (sourceRuntime resultRuntime : RuntimeState)
    (sourceEnv : Env)
    (sourceCode : LCNF.Code .impure)
    (targetFunction : Wasm.Function)
    (functionIndex : Nat)
    (initial afterCall : Wasm.Store Host)
    (initialWitness resultWitness : RefinementWitness)
    (parameters : List Wasm.Value)
    (resultKind : AbiKind)
    (resultValue : Value)
    (physical : Wasm.Value) : Prop where
  successful :
    SuccessfulDeclaration context sourceModule sourceFunction module hostEnv
      sourceExternals sourceRuntime resultRuntime sourceEnv sourceCode
      targetFunction functionIndex initial afterCall initialWitness
      resultWitness parameters resultKind resultValue physical
  witnessTransport : WitnessTransport initialWitness resultWitness
  capacityTransport :
    HeaderCapacityTransport initial.host.runtime.heap
      afterCall.host.runtime.heap initialWitness

/--
Hereditary callee theorem at the exact boundary required by the structural
facts-indexed caller proof.

The existing capacity-preserving declaration owns source/target execution,
the returned value, witness growth, and old-header transport. This stronger
package additionally states the source ordinary-token transport, immutable
host-table preservation, and a response-cost-indexed address-space budget.
All fields are uniform properties of the callee execution; callers do not
supply an execution certificate.
-/
structure BudgetedCapacityPreservingSuccessfulDeclaration
    (context : Fir.Wasm.Context)
    (sourceModule : Fir.Wasm.Module)
    (sourceFunction : Fir.Wasm.Function)
    (module : Wasm.Module)
    (hostEnv : Wasm.HostEnv Host)
    (sourceExternals : ExternalImpl)
    (sourceRuntime resultRuntime : RuntimeState)
    (sourceEnv : Env)
    (sourceCode : LCNF.Code .impure)
    (targetFunction : Wasm.Function)
    (functionIndex : Nat)
    (initial afterCall : Wasm.Store Host)
    (initialWitness resultWitness : RefinementWitness)
    (parameters : List Wasm.Value)
    (resultKind : AbiKind)
    (resultValue : Value)
    (physical : Wasm.Value)
    (stepCost : Nat) : Prop
    extends ClosureTablesTransport initial afterCall initialWitness
      resultWitness where
  capacityPreserving :
    CapacityPreservingSuccessfulDeclaration context sourceModule sourceFunction
      module hostEnv sourceExternals sourceRuntime resultRuntime sourceEnv
      sourceCode targetFunction functionIndex initial afterCall initialWitness
      resultWitness parameters resultKind resultValue physical
  closureAllocationsPersistent :
    ClosureAllocationsPersistent initialWitness resultWitness
  ordinaryTransport :
    OrdinaryPersistenceTransport sourceRuntime resultRuntime
  externalsPreserved :
    afterCall.host.externals = initial.host.externals
  residualBudget :
    ∀ {remainingBytes : Nat},
      stepCost ≤ remainingBytes →
        initial.host.runtime.heap.AddressSpaceBudget remainingBytes →
          afterCall.host.runtime.heap.AddressSpaceBudget
            (remainingBytes - stepCost)

/--
Reinterpret a budgeted declaration result at any ABI kind refined by its
actual physical representation. Execution and all frame transports are
unchanged; only the returned value relation is weakened along
`AbiKind.refines`.
-/
theorem BudgetedCapacityPreservingSuccessfulDeclaration.ofRefines
    {context : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host}
    {sourceExternals : ExternalImpl}
    {sourceRuntime resultRuntime : RuntimeState}
    {sourceEnv : Env}
    {sourceCode : LCNF.Code .impure}
    {targetFunction : Wasm.Function}
    {functionIndex : Nat}
    {initial afterCall : Wasm.Store Host}
    {initialWitness resultWitness : RefinementWitness}
    {parameters : List Wasm.Value}
    {actualKind expectedKind : AbiKind}
    {resultValue : Value}
    {physical : Wasm.Value}
    {stepCost : Nat}
    (declaration :
      BudgetedCapacityPreservingSuccessfulDeclaration context sourceModule
        sourceFunction module hostEnv sourceExternals sourceRuntime
        resultRuntime sourceEnv sourceCode targetFunction functionIndex initial
        afterCall initialWitness resultWitness parameters actualKind resultValue
        physical stepCost)
    (refines : actualKind.refines expectedKind = true) :
    BudgetedCapacityPreservingSuccessfulDeclaration context sourceModule
      sourceFunction module hostEnv sourceExternals sourceRuntime resultRuntime
      sourceEnv sourceCode targetFunction functionIndex initial afterCall
      initialWitness resultWitness parameters expectedKind resultValue physical
      stepCost := by
  exact {
    declaration with
    capacityPreserving := {
      declaration.capacityPreserving with
      successful := {
        declaration.capacityPreserving.successful with
        valueRelated :=
          declaration.capacityPreserving.successful.valueRelated.ofRefines
            refines } } }

/-- Repeating the same checked local write is an identity. Closure dispatch
stores the selected result inside the candidate body and then reloads it for
the enclosing `let`, whose ordinary lowering stores it once more. -/
theorem localsSet?_idempotent
    {before after : Wasm.Locals} {index : Nat} {value : Wasm.Value}
    (updated : before.set? index value = some after) :
    after.set? index value = some after := by
  unfold Wasm.Locals.set? at updated ⊢
  split at updated
  · rename_i inParams
    cases updated
    simp [inParams, List.set_set]
  · rename_i notInParams
    split at updated
    · rename_i inLocals
      cases updated
      simp [notInParams, inLocals, List.set_set]
    · simp_all

/-- A selected closure candidate may sit below any number of preceding
nonmatching candidate branches. Normal fallthrough through those empty
resumption layers reaches the same surrounding suffix. -/
theorem closureDispatchSelectedPost_fallthrough
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {store : Wasm.Store Host} {locals : Wasm.Locals}
    {tail : List Wasm.Value} {rest : Wasm.Program}
    {Q : Wasm.Assertion Host}
    (depth : Nat)
    (continued :
      Wasm.wp module rest Q store { locals with values := tail } hostEnv) :
    closureDispatchSelectedPost module hostEnv tail depth rest Q
      (.Fallthrough store { locals with values := tail }) := by
  induction depth generalizing rest Q with
  | zero =>
      simpa [closureDispatchSelectedPost, closureDispatchResumePost] using
        continued
  | succ depth ih =>
      change closureDispatchSelectedPost module hostEnv tail depth []
        (closureDispatchResumePost module hostEnv rest Q tail)
        (.Fallthrough store { locals with values := tail })
      apply ih
      simpa [closureDispatchResumePost] using continued

/-- The dispatch-local reload and enclosing `let` store are observationally
one local write: the second write is checked and idempotent. -/
theorem wp_closureDispatchResult
    {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {store : Wasm.Store Host} {before after : Wasm.Locals}
    {resultIndex : Nat} {physical : Wasm.Value}
    {tail : List Wasm.Value} {rest : Wasm.Program}
    {Q : Wasm.Assertion Host}
    (targetSet : before.set? resultIndex physical = some after)
    (continued :
      Wasm.wp module rest Q store { after with values := tail } hostEnv) :
    Wasm.wp module
      (.localGet resultIndex :: .localSet resultIndex :: rest)
      Q store { after with values := tail } hostEnv := by
  have resultRead := (localUpdate_of_set? targetSet).1
  have resultReadWithStack :
      ({ after with values := tail } : Wasm.Locals).get resultIndex =
        some physical := by
    simpa [Wasm.Locals.get] using resultRead
  apply (Wasm.wp_localGet_cons).2
  rw [resultReadWithStack]
  exact wp_localSet_of_set (locals := after) (updated := after)
    (localsSet?_idempotent targetSet) continued

/--
First concrete interprocedural capacity theorem: a direct generated
declaration call preserves the caller's validator facts.

The argument assembly and exact declaration certificate reconstruct the
ordinary `CallLetStepSimulates` theorem. The capacity wrapper then supplies
the checked caller-local write plus the two frame transports required by
`ReuseCapacityCallLetStepSimulates.ofErase`.
-/
theorem ReuseCapacityCallLetStepSimulates.ofDirectDeclaration
    {facts : ReuseCapacityFacts}
    {context : Fir.Wasm.Context}
    {calleeContext : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {callerFunction calleeFunction : Fir.Wasm.Function}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host} {sourceExternals : ExternalImpl}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {argumentTarget : Wasm.Program}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv calleeEnv : Env}
    {calleeCode : LCNF.Code .impure}
    {sourceValue : Value}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {initial afterCall : Wasm.Store Host}
    {locals updated : Wasm.Locals}
    {resultIndex : Nat}
    {initialWitness resultWitness : RefinementWitness}
    {physicalArgs : List Wasm.Value}
    {resultKind : AbiKind} {physical : Wasm.Value}
    (sourceStep :
      SourceCallLetResult context sourceExternals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue)
    (initialRelated :
      ReuseCapacityStateRelated facts callerFunction sourceRuntime sourceEnv
        initial locals initialWitness)
    (resultFound :
      findFVar? (functionBindings callerFunction) decl.fvarId =
        some resultIndex)
    (resultKindAt :
      (functionBindings callerFunction)[resultIndex]?.map Prod.snd =
        some resultKind)
    (assembled :
      ClosureArgumentAssembly module hostEnv argumentTarget physicalArgs
        initial locals)
    (callee :
      CapacityPreservingSuccessfulDeclaration calleeContext sourceModule
        calleeFunction module hostEnv sourceExternals sourceRuntime nextRuntime
        calleeEnv calleeCode targetFunction functionIndex initial afterCall
        initialWitness resultWitness physicalArgs.reverse resultKind sourceValue
        physical)
    (targetSet :
      locals.set? resultIndex physical = some updated) :
    ReuseCapacityCallLetStepSimulates facts
      (eraseReuseCapacityFact facts decl.fvarId) context callerFunction module
      hostEnv sourceExternals decl continuation
      (argumentTarget ++ [.call functionIndex]) sourceRuntime nextRuntime
      sourceEnv sourceValue initial afterCall locals updated resultIndex
      initialWitness resultWitness := by
  refine ReuseCapacityCallLetStepSimulates.ofErase initialRelated ?_
    resultFound (localUpdate_of_set? targetSet) callee.witnessTransport
    callee.capacityTransport
  refine ⟨sourceStep, initialRelated.stateRelated, ?_, ?_⟩
  · exact initialRelated.stateRelated.bindAfterTransport
      callee.witnessTransport callee.successful.runtimeRelated
      callee.successful.failureClear resultFound resultKindAt
      callee.successful.valueRelated targetSet
  · intro rest Q tail continued
    simpa [List.append_assoc] using
      wp_directCallBody_of_assembly assembled
        (callee.successful.terminatesWithExact tail) targetSet continued

/--
One direct declaration call reconstructs the canonical caller frame at its
exact callee post-store and representation witness.

The older existential adapter remains as a convenient runtime-law view. This
endpoint-exact form is the compositional boundary needed by cache-aware and
fixed-entry proofs, which must thread the callee's own evolved state rather
than an opaque existentially equivalent successor.
-/
theorem
    ConcreteReuseCapacityPureExternalOwnershipFrame.ofDirectDeclarationCallExact
    {facts : ReuseCapacityFacts}
    {context : Fir.Wasm.Context}
    {calleeContext : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {callerFunction calleeFunction : Fir.Wasm.Function}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host} {sourceExternals : ExternalImpl}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {argumentTarget : Wasm.Program}
    {sourceRuntime nextRuntime : RuntimeState}
    {sourceEnv calleeEnv : Env}
    {calleeCode : LCNF.Code .impure}
    {sourceValue : Value}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {initial afterCall : Wasm.Store Host}
    {locals updated : Wasm.Locals}
    {resultIndex remainingBytes stepCost : Nat}
    {initialWitness resultWitness : RefinementWitness}
    {physicalArgs : List Wasm.Value}
    {resultKind : AbiKind} {physical : Wasm.Value}
    (invariant :
      ConcreteReuseCapacityPureExternalOwnershipFrame callerFunction
        sourceExternals facts remainingBytes sourceRuntime sourceEnv initial
        locals initialWitness)
    (stepFits : stepCost ≤ remainingBytes)
    (sourceStep :
      SourceCallLetResult context sourceExternals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue)
    (resultFound :
      findFVar? (functionBindings callerFunction) decl.fvarId =
        some resultIndex)
    (resultKindAt :
      (functionBindings callerFunction)[resultIndex]?.map Prod.snd =
        some resultKind)
    (assembled :
      ClosureArgumentAssembly module hostEnv argumentTarget physicalArgs
        initial locals)
    (callee :
      BudgetedCapacityPreservingSuccessfulDeclaration calleeContext sourceModule
        calleeFunction module hostEnv sourceExternals sourceRuntime nextRuntime
        calleeEnv calleeCode targetFunction functionIndex initial afterCall
        initialWitness resultWitness physicalArgs.reverse resultKind sourceValue
        physical stepCost)
    (targetSet :
      locals.set? resultIndex physical = some updated)
    (transfer :
      reuseCapacityLetFacts? facts decl =
        some (eraseReuseCapacityFact facts decl.fvarId)) :
    CallLetStepSimulates context callerFunction module hostEnv sourceExternals
          decl continuation (argumentTarget ++ [.call functionIndex])
          sourceRuntime nextRuntime sourceEnv sourceValue initial afterCall
          locals updated resultIndex initialWitness resultWitness ∧
      afterCall.host.externals = initial.host.externals ∧
        afterCall.host.closureDescriptors =
            initial.host.closureDescriptors ∧
          resultWitness.closureDescriptors =
              initialWitness.closureDescriptors ∧
            reuseCapacityLetFacts? facts decl =
                some (eraseReuseCapacityFact facts decl.fvarId) ∧
              ConcreteReuseCapacityPureExternalOwnershipFrame callerFunction
                sourceExternals (eraseReuseCapacityFact facts decl.fvarId)
                (remainingBytes - stepCost) nextRuntime
                (bind sourceEnv decl.fvarId sourceValue) afterCall updated
                resultWitness := by
  rcases invariant with
    ⟨⟨⟨initialRelated, ordinaryTokens, frameAligned, budget⟩,
      integerImplementation, naturalImplementation, scalarImplementation⟩,
      descriptorAgreement⟩
  have capacityStep :
      ReuseCapacityCallLetStepSimulates facts
        (eraseReuseCapacityFact facts decl.fvarId) context callerFunction module
        hostEnv sourceExternals decl continuation
        (argumentTarget ++ [.call functionIndex]) sourceRuntime nextRuntime
        sourceEnv sourceValue initial afterCall locals updated resultIndex
        initialWitness resultWitness :=
    ReuseCapacityCallLetStepSimulates.ofDirectDeclaration sourceStep
      initialRelated resultFound resultKindAt assembled
      callee.capacityPreserving targetSet
  have nextOrdinary :
      ReuseTokenOrdinaryRel (eraseReuseCapacityFact facts decl.fvarId)
        nextRuntime (bind sourceEnv decl.fvarId sourceValue) := by
    simpa using ordinaryTokens.eraseBind callee.ordinaryTransport
  have lengths := FirTalos.Correctness.locals_lengths_of_set? targetSet
  have nextFrameAligned :
      ConcreteLocalFrameAligned callerFunction nextRuntime
        (bind sourceEnv decl.fvarId sourceValue) afterCall updated
        resultWitness :=
    ⟨lengths.1.trans frameAligned.1, lengths.2.trans frameAligned.2⟩
  have nextBudget :
      afterCall.host.runtime.heap.AddressSpaceBudget
        (remainingBytes - stepCost) :=
    callee.residualBudget stepFits budget
  have nextDescriptorAgreement :
      afterCall.host.closureDescriptors =
        resultWitness.closureDescriptors :=
    callee.hostDescriptorsPreserved.trans
      (descriptorAgreement.trans callee.witnessDescriptorsPreserved.symm)
  exact ⟨capacityStep.ordinary, callee.externalsPreserved,
    callee.hostDescriptorsPreserved, callee.witnessDescriptorsPreserved,
    transfer,
    ⟨⟨⟨capacityStep.nextRelated, nextOrdinary, nextFrameAligned, nextBudget⟩,
      by rw [callee.externalsPreserved]; exact integerImplementation,
      by rw [callee.externalsPreserved]; exact naturalImplementation,
      by rw [callee.externalsPreserved]; exact scalarImplementation⟩,
      nextDescriptorAgreement⟩⟩

/-- Ownership-aware saturated closure composition.

Unlike the compatibility theorem above, the selected matcher may consume the
source closure. Its concrete successor store therefore becomes the entry store
for capture projection and the generated declaration call. The outer source
step still describes the complete source call, so no target execution trace or
unchanged-store shortcut is required. -/
theorem ReuseCapacityCallLetStepSimulates.ofSaturatedClosureDeclarationConsumed
    {fallback : Wasm.Program}
    {facts : ReuseCapacityFacts}
    {context : Fir.Wasm.Context}
    {calleeContext : Fir.Wasm.Context}
    {sourceModule : Fir.Wasm.Module}
    {callerFunction calleeFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {hostEnv : Wasm.HostEnv Host} {spec : Wasm.HostSpec Host}
    {sourceExternals : ExternalImpl}
    {decl : LCNF.LetDecl .impure} {continuation : LCNF.Code .impure}
    {sourceRuntime callRuntime nextRuntime : RuntimeState}
    {sourceEnv calleeEnv : Env}
    {calleeCode : LCNF.Code .impure}
    {sourceValue : Value}
    {targetFunction : Wasm.Function} {functionIndex : Nat}
    {initial afterCall : Wasm.Store Host}
    {locals updated : Wasm.Locals}
    {resultIndex closureIndex : Nat}
    {closureId : FVarId} {address : Word32}
    {initialWitness resultWitness : RefinementWitness}
    {argumentTarget : Wasm.Program}
    {physicalArgs : List Wasm.Value}
    {resultKind : AbiKind} {physical : Wasm.Value}
    (before : List
      (ClosureCandidateCase sourceModule callerFunction labels module spec
        initial closureId closureIndex address))
    (selected :
      ClosureCandidateCase sourceModule callerFunction labels module spec
        initial closureId closureIndex address)
    (suffix : List
      (ClosureCandidateCase sourceModule callerFunction labels module spec
        initial closureId closureIndex address))
    (sourceStep :
      SourceCallLetResult context sourceExternals sourceRuntime sourceEnv decl
        continuation nextRuntime sourceValue)
    (initialRelated :
      ReuseCapacityStateRelated facts callerFunction sourceRuntime sourceEnv
        initial locals initialWitness)
    (resultFound :
      findFVar? (functionBindings callerFunction) decl.fvarId =
        some resultIndex)
    (resultKindAt :
      (functionBindings callerFunction)[resultIndex]?.map Prod.snd =
        some resultKind)
    (hClosure :
      locals.get closureIndex =
        some (.i32 (UInt32.ofNat address.value)))
    (hSat : hostEnv.Satisfies module spec)
    (beforeNonmatching :
      ∀ candidate, candidate ∈ before →
        candidate.matched = (0 : UInt32))
    (selectedMatches : (selected.matched != 0) = true)
    (matcherCapacity :
      HeaderCapacityTransport initial.host.runtime.heap
        selected.nextStore.host.runtime.heap initialWitness)
    (assembled :
      ClosureArgumentAssembly module hostEnv argumentTarget physicalArgs
        selected.nextStore locals)
    (selectedBodyEq :
      selected.targetBody =
        argumentTarget ++ [.call functionIndex, .localSet resultIndex])
    (callee :
      CapacityPreservingSuccessfulDeclaration calleeContext sourceModule
        calleeFunction module hostEnv sourceExternals callRuntime nextRuntime
        calleeEnv calleeCode targetFunction functionIndex selected.nextStore
        afterCall initialWitness resultWitness physicalArgs.reverse resultKind
        sourceValue physical)
    (targetSet :
      locals.set? resultIndex physical = some updated) :
    ReuseCapacityCallLetStepSimulates facts
      (eraseReuseCapacityFact facts decl.fvarId) context callerFunction module
      hostEnv sourceExternals decl continuation
      (resolvedClosureCandidateChain fallback (before ++ selected :: suffix) ++
        [.localGet resultIndex])
      sourceRuntime nextRuntime sourceEnv sourceValue initial afterCall locals
      updated resultIndex initialWitness resultWitness := by
  refine ReuseCapacityCallLetStepSimulates.ofErase initialRelated ?_
    resultFound (localUpdate_of_set? targetSet) callee.witnessTransport
    (HeaderCapacityTransport.transAcross matcherCapacity
      (WitnessTransport.refl initialWitness) callee.capacityTransport)
  refine ⟨sourceStep, initialRelated.stateRelated, ?_, ?_⟩
  · exact initialRelated.stateRelated.bindAfterTransport
      callee.witnessTransport callee.successful.runtimeRelated
      callee.successful.failureClear resultFound resultKindAt
      callee.successful.valueRelated targetSet
  · intro rest Q tail continued
    have selectedBody :
        Wasm.wp module selected.targetBody
          (closureDispatchSelectedPost module hostEnv tail before.length
            (.localGet resultIndex :: .localSet resultIndex :: rest) Q)
          selected.nextStore { locals with values := tail } hostEnv := by
      rw [selectedBodyEq]
      apply wp_directCallBody_of_assembly assembled
        (callee.successful.terminatesWithExact tail) targetSet
      apply (Wasm.wp_nil).2
      apply closureDispatchSelectedPost_fallthrough before.length
      exact wp_closureDispatchResult targetSet continued
    simpa [List.append_assoc] using
      wp_compileClosureDispatch_of_selected before selected suffix
        (.localSet resultIndex :: rest) Q hClosure hSat
        initialRelated.stateRelated.clearFailure beforeNonmatching
        selectedMatches selectedBody

end FirTalos.Concrete
