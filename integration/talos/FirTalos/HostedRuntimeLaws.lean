import FirTalos.HostedTrace
import FirTalos.ClosureReuseLaws

/-! # Observation laws for the concrete runtime host table

Each resolved runtime host may mutate heap or cache state, but a successful
return must preserve the external trace and keep the observation world fixed
when it emits no event. -/

namespace FirTalos.HostedRuntimeLaws

open Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Simulation
open FirTalos.Concrete FirTalos.GenericTargetMachine FirTalos.HostedTrace
  FirTalos.Correctness

theorem clearFailure_observes (store : Wasm.Store Host) :
    StoreObservationLaw store (clearFailure store) := by
  exact StoreObservationLaw.of_same rfl rfl

theorem replaceHeap_observes (store : Wasm.Store Host) (heap : MemoryState) :
    StoreObservationLaw store (replaceHeap store heap) := by
  exact StoreObservationLaw.of_same rfl rfl

theorem replaceRuntime_observes
    (store : Wasm.Store Host) (runtime : ConcreteRuntimeState)
    (traceEq : runtime.trace = store.host.runtime.trace)
    (worldEq : runtime.world = store.host.runtime.world) :
    StoreObservationLaw store (replaceRuntime store runtime) := by
  refine StoreObservationLaw.of_same (before := store)
    (after := replaceRuntime store runtime) ?_ ?_
  · simpa [replaceRuntime, clearFailure] using traceEq
  · simpa [replaceRuntime, clearFailure] using worldEq

theorem writeGlobal_observes
    {state after : ConcreteRuntimeState} {name : Lean.Name} {kind : AbiKind}
    {lane : LaneValue} {descriptors : ClosureDescriptorTable}
    (operation : state.writeGlobal name kind lane descriptors = .ok after) :
    after.trace = state.trace ∧ after.world = state.world := by
  unfold ConcreteRuntimeState.writeGlobal at operation
  cases heapOperation : persistGlobalValue state.heap kind lane descriptors with
  | error failure =>
      rw [heapOperation] at operation
      contradiction
  | ok heap =>
      rw [heapOperation] at operation
      simp only [Bind.bind, Except.bind] at operation
      cases globalsOperation : state.globals.write name kind lane with
      | error failure =>
          rw [globalsOperation] at operation
          contradiction
      | ok globals =>
          rw [globalsOperation] at operation
          have afterEq : { state with heap, globals } = after :=
            Except.ok.inj operation
          subst after
          exact ⟨rfl, rfl⟩

theorem cacheSetFn_return_law (declaration : Lean.Name) (kind : AbiKind) :
    HostReturnLaw (cacheSetFn declaration kind) := by
  intro before args values after returned
  cases args with
  | nil =>
      simp [cacheSetFn, cacheSetStep, trap] at returned
  | cons physical rest =>
      cases rest with
      | nil =>
          unfold cacheSetFn cacheSetStep at returned
          dsimp only at returned
          cases decoded : decodePhysicalLane kind physical with
          | error failure => simp [decoded, trap] at returned
          | ok lane =>
              cases published :
                  (clearFailure before).host.runtime.writeGlobal declaration kind lane
                    (clearFailure before).host.closureDescriptors with
              | error failure => simp [decoded, published, trap] at returned
              | ok runtime =>
                  simp [decoded, published] at returned
                  cases returned
                  subst after
                  obtain ⟨traceEq, worldEq⟩ := writeGlobal_observes published
                  exact StoreObservationLaw.of_same
                    (by simpa [replaceRuntime, clearFailure] using traceEq)
                    (by simpa [replaceRuntime, clearFailure] using worldEq)
      | cons _ _ =>
          simp [cacheSetFn, cacheSetStep, trap] at returned

theorem partialApplyFn_return_law
    (function : Lean.Name) (arity fixed : Nat) (fieldKinds : Array AbiKind)
    (resultKind : AbiKind) :
    HostReturnLaw (partialApplyFn function arity fixed fieldKinds resultKind) := by
  intro before args values after returned
  unfold partialApplyFn partialApplyStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem closureMatchesFn_return_law (function : Lean.Name) (arity fixed : Nat) :
    HostReturnLaw (closureMatchesFn function arity fixed) := by
  intro before args values after returned
  unfold closureMatchesFn closureMatchesStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals exact StoreObservationLaw.of_same rfl rfl

theorem closureProjFn_return_law
    (function : Lean.Name) (arity fixed index : Nat) (resultKind : AbiKind) :
    HostReturnLaw (closureProjFn function arity fixed index resultKind) := by
  intro before args values after returned
  unfold closureProjFn closureProjStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem resetFn_return_law (count : Nat) :
    HostReturnLaw (resetFn count) := by
  intro before args values after returned
  unfold resetFn resetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem reuseFn_return_law
    (info : Lean.Compiler.LCNF.CtorInfo) (updateHeader : Bool)
    (fieldKinds : Array AbiKind) (resultKind : AbiKind) :
    HostReturnLaw (reuseFn info updateHeader fieldKinds resultKind) := by
  intro before args values after returned
  unfold reuseFn reuseStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem boxFn_return_law (kind : BoxedScalarKind) (resultKind : AbiKind) :
    HostReturnLaw (boxFn kind resultKind) := by
  intro before args values after returned
  unfold boxFn boxStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem objectSetFn_return_law (index : Nat) (fieldKind : AbiKind) :
    HostReturnLaw (objectSetFn index fieldKind) := by
  intro before args values after returned
  unfold objectSetFn objectSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem usizeSetFn_return_law (index : Nat) :
    HostReturnLaw (usizeSetFn index) := by
  intro before args values after returned
  unfold usizeSetFn usizeSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem scalarSetFn_return_law (width offset : Nat) (kind : AbiKind) :
    HostReturnLaw (scalarSetFn width offset kind) := by
  intro before args values after returned
  unfold scalarSetFn scalarSetStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  all_goals exact StoreObservationLaw.of_same rfl rfl

theorem setTagFn_return_law (tag : Nat) :
    HostReturnLaw (setTagFn tag) := by
  intro before args values after returned
  unfold setTagFn setTagStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem incrementFn_return_law (amount : Nat) (check : Bool) :
    HostReturnLaw (incrementFn amount check) := by
  intro before args values after returned
  unfold incrementFn incrementStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem decrementFn_return_law
    (amount : Nat) (check : Bool) (objectFields? : Option Nat) :
    HostReturnLaw (decrementFn amount check objectFields?) := by
  intro before args values after returned
  unfold decrementFn decrementStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

theorem deleteFn_return_law : HostReturnLaw deleteFn := by
  intro before args values after returned
  unfold deleteFn deleteStep at returned
  dsimp only at returned
  repeat' split at returned
  all_goals cases returned
  exact StoreObservationLaw.of_same rfl rfl

/-- Every executable selected by the concrete runtime resolver preserves
external observations on successful return, including the cache and closure
operations outside the smaller local-control domain. -/
theorem selectedScalarProjFunction
    {width offset : Nat} {kind : AbiKind} {function : Wasm.HostFn Host}
    (supported : kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨
      kind = .uint64 ∨ kind = .float32 ∨ kind = .float)
    (selected : FirTalos.Concrete.hostFn? (.scalarProj width offset kind) =
      some function) :
    function = scalarProjFn width offset kind := by
  have selectedConcrete := FirTalos.Concrete.hostFn?_scalarProj_of_packedScalar
    (slotIndex := width) (byteOffset := offset) supported
  exact (Option.some.inj (selectedConcrete.symm.trans selected)).symm

theorem selectedScalarSetFunction
    {width offset : Nat} {kind : AbiKind} {function : Wasm.HostFn Host}
    (supported : kind = .uint8 ∨ kind = .uint16 ∨ kind = .uint32 ∨
      kind = .uint64 ∨ kind = .float32 ∨ kind = .float)
    (selected : FirTalos.Concrete.hostFn? (.scalarSet width offset kind) =
      some function) :
    function = scalarSetFn width offset kind := by
  have selectedConcrete := FirTalos.Concrete.hostFn?_scalarSet_of_packedScalar
    (slotIndex := width) (byteOffset := offset) supported
  exact (Option.some.inj (selectedConcrete.symm.trans selected)).symm

theorem selectedBoxFunction
    {kind : BoxedScalarKind} {result : AbiKind} {function : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFn? (.box kind.abiKind result) = some function) :
    function = boxFn kind result := by
  have selectedConcrete := FirTalos.Concrete.hostFn?_box_abiKind kind result
  exact (Option.some.inj (selectedConcrete.symm.trans selected)).symm

theorem selectedUnboxFunction
    {kind : BoxedScalarKind} {function : Wasm.HostFn Host}
    (selected : FirTalos.Concrete.hostFn? (.unbox kind.abiKind) = some function) :
    function = unboxFn kind := by
  have selectedConcrete := FirTalos.Concrete.hostFn?_unbox_abiKind kind
  exact (Option.some.inj (selectedConcrete.symm.trans selected)).symm

theorem runtimeHostReturnLaws : RuntimeHostReturnLaws := by
  intro operation function selected
  change FirTalos.Concrete.hostFn? operation = some function at selected
  cases operation with
  | literal value result =>
      exact literalHostReturnLaw selected
  | allocCtor info fields result =>
      exact constructorHostReturnLaw selected
  | objectProj index result =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.objectProj index result) =
          some (objectProjFn index) := rfl
      have functionEq : function = objectProjFn index :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact objectProjFn_return_law index returned
  | usizeProj index =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.usizeProj index) =
          some (usizeProjFn index) := rfl
      have functionEq : function = usizeProjFn index :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact usizeProjFn_return_law index returned
  | scalarProj width offset kind =>
      cases kind with
      | object =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .object) = none := rfl
          rw [noHost] at selected
          cases selected
      | tagged =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .tagged) = none := rfl
          rw [noHost] at selected
          cases selected
      | tobject =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .tobject) = none := rfl
          rw [noHost] at selected
          cases selected
      | erased =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .erased) = none := rfl
          rw [noHost] at selected
          cases selected
      | reuseToken =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .reuseToken) = none := rfl
          rw [noHost] at selected
          cases selected
      | usize =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarProj width offset .usize) = none := rfl
          rw [noHost] at selected
          cases selected
      | uint8 =>
          have functionEq := selectedScalarProjFunction (kind := .uint8) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .uint8 returned
      | uint16 =>
          have functionEq := selectedScalarProjFunction (kind := .uint16) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .uint16 returned
      | uint32 =>
          have functionEq := selectedScalarProjFunction (kind := .uint32) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .uint32 returned
      | uint64 =>
          have functionEq := selectedScalarProjFunction (kind := .uint64) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .uint64 returned
      | float32 =>
          have functionEq := selectedScalarProjFunction (kind := .float32) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .float32 returned
      | float =>
          have functionEq := selectedScalarProjFunction (kind := .float) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarProjFn_return_law width offset .float returned
  | cacheSet declaration kind =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have functionEq : function = cacheSetFn declaration kind := selected'.2.symm
      rw [functionEq]
      intro before args values after returned
      exact cacheSetFn_return_law declaration kind returned
  | partialApply target arity fixed fields result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have functionEq : function = partialApplyFn target arity fixed fields result :=
        selected'.2.symm
      rw [functionEq]
      intro before args values after returned
      exact partialApplyFn_return_law target arity fixed fields result returned
  | closureApply args result =>
      simp [FirTalos.Concrete.hostFn?] at selected
  | closureMatches target arity fixed =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.closureMatches target arity fixed) =
          some (closureMatchesFn target arity fixed) := rfl
      have functionEq : function = closureMatchesFn target arity fixed :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact closureMatchesFn_return_law target arity fixed returned
  | closureProj target arity fixed index result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have functionEq : function = closureProjFn target arity fixed index result :=
        selected'.2.symm
      rw [functionEq]
      intro before args values after returned
      exact closureProjFn_return_law target arity fixed index result returned
  | reset count =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.reset count) =
          some (resetFn count) := rfl
      have functionEq : function = resetFn count :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact resetFn_return_law count returned
  | reuse info updateHeader fields result =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.reuse info updateHeader fields result) =
          some (reuseFn info updateHeader fields result) := rfl
      have functionEq : function = reuseFn info updateHeader fields result :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact reuseFn_return_law info updateHeader fields result returned
  | box scalar result =>
      cases scalar with
      | object =>
          have noHost : FirTalos.Concrete.hostFn? (.box .object result) = none := rfl
          rw [noHost] at selected
          cases selected
      | tagged =>
          have noHost : FirTalos.Concrete.hostFn? (.box .tagged result) = none := rfl
          rw [noHost] at selected
          cases selected
      | tobject =>
          have noHost : FirTalos.Concrete.hostFn? (.box .tobject result) = none := rfl
          rw [noHost] at selected
          cases selected
      | erased =>
          have noHost : FirTalos.Concrete.hostFn? (.box .erased result) = none := rfl
          rw [noHost] at selected
          cases selected
      | reuseToken =>
          have noHost : FirTalos.Concrete.hostFn? (.box .reuseToken result) = none := rfl
          rw [noHost] at selected
          cases selected
      | uint8 =>
          have functionEq := selectedBoxFunction (kind := .uint8) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .uint8 result returned
      | uint16 =>
          have functionEq := selectedBoxFunction (kind := .uint16) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .uint16 result returned
      | uint32 =>
          have functionEq := selectedBoxFunction (kind := .uint32) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .uint32 result returned
      | uint64 =>
          have functionEq := selectedBoxFunction (kind := .uint64) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .uint64 result returned
      | usize =>
          have functionEq := selectedBoxFunction (kind := .usize) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .usize result returned
      | float32 =>
          have functionEq := selectedBoxFunction (kind := .float32) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .float32 result returned
      | float =>
          have functionEq := selectedBoxFunction (kind := .float) selected
          rw [functionEq]
          intro before args values after returned
          exact boxFn_return_law .float result returned
  | unbox scalar =>
      cases scalar with
      | object =>
          have noHost : FirTalos.Concrete.hostFn? (.unbox .object) = none := rfl
          rw [noHost] at selected
          cases selected
      | tagged =>
          have noHost : FirTalos.Concrete.hostFn? (.unbox .tagged) = none := rfl
          rw [noHost] at selected
          cases selected
      | tobject =>
          have noHost : FirTalos.Concrete.hostFn? (.unbox .tobject) = none := rfl
          rw [noHost] at selected
          cases selected
      | erased =>
          have noHost : FirTalos.Concrete.hostFn? (.unbox .erased) = none := rfl
          rw [noHost] at selected
          cases selected
      | reuseToken =>
          have noHost : FirTalos.Concrete.hostFn? (.unbox .reuseToken) = none := rfl
          rw [noHost] at selected
          cases selected
      | uint8 =>
          have functionEq := selectedUnboxFunction (kind := .uint8) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .uint8 returned
      | uint16 =>
          have functionEq := selectedUnboxFunction (kind := .uint16) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .uint16 returned
      | uint32 =>
          have functionEq := selectedUnboxFunction (kind := .uint32) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .uint32 returned
      | uint64 =>
          have functionEq := selectedUnboxFunction (kind := .uint64) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .uint64 returned
      | usize =>
          have functionEq := selectedUnboxFunction (kind := .usize) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .usize returned
      | float32 =>
          have functionEq := selectedUnboxFunction (kind := .float32) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .float32 returned
      | float =>
          have functionEq := selectedUnboxFunction (kind := .float) selected
          rw [functionEq]
          intro before args values after returned
          exact unboxFn_return_law .float returned
  | isShared =>
      have selectedConcrete : FirTalos.Concrete.hostFn? .isShared = some isSharedFn := rfl
      have functionEq : function = isSharedFn :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact isSharedFn_return_law returned
  | objectSet index fieldKind =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.objectSet index fieldKind) =
          some (objectSetFn index fieldKind) := rfl
      have functionEq : function = objectSetFn index fieldKind :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact objectSetFn_return_law index fieldKind returned
  | usizeSet index =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.usizeSet index) =
          some (usizeSetFn index) := rfl
      have functionEq : function = usizeSetFn index :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact usizeSetFn_return_law index returned
  | scalarSet width offset kind =>
      cases kind with
      | object =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .object) = none := rfl
          rw [noHost] at selected
          cases selected
      | tagged =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .tagged) = none := rfl
          rw [noHost] at selected
          cases selected
      | tobject =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .tobject) = none := rfl
          rw [noHost] at selected
          cases selected
      | erased =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .erased) = none := rfl
          rw [noHost] at selected
          cases selected
      | reuseToken =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .reuseToken) = none := rfl
          rw [noHost] at selected
          cases selected
      | usize =>
          have noHost : FirTalos.Concrete.hostFn? (.scalarSet width offset .usize) = none := rfl
          rw [noHost] at selected
          cases selected
      | uint8 =>
          have functionEq := selectedScalarSetFunction (kind := .uint8) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .uint8 returned
      | uint16 =>
          have functionEq := selectedScalarSetFunction (kind := .uint16) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .uint16 returned
      | uint32 =>
          have functionEq := selectedScalarSetFunction (kind := .uint32) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .uint32 returned
      | uint64 =>
          have functionEq := selectedScalarSetFunction (kind := .uint64) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .uint64 returned
      | float32 =>
          have functionEq := selectedScalarSetFunction (kind := .float32) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .float32 returned
      | float =>
          have functionEq := selectedScalarSetFunction (kind := .float) (supported := by simp) selected
          rw [functionEq]
          intro before args values after returned
          exact scalarSetFn_return_law width offset .float returned
  | setTag tag =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.setTag tag) =
          some (setTagFn tag) := rfl
      have functionEq : function = setTagFn tag :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact setTagFn_return_law tag returned
  | inc amount check =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.inc amount check) =
          some (incrementFn amount check) := rfl
      have functionEq : function = incrementFn amount check :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact incrementFn_return_law amount check returned
  | dec amount check objectFields? =>
      have selectedConcrete : FirTalos.Concrete.hostFn? (.dec amount check objectFields?) =
          some (decrementFn amount check objectFields?) := rfl
      have functionEq : function = decrementFn amount check objectFields? :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact decrementFn_return_law amount check objectFields? returned
  | delete =>
      have selectedConcrete : FirTalos.Concrete.hostFn? .delete = some deleteFn := rfl
      have functionEq : function = deleteFn :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact deleteFn_return_law returned
  | getTag =>
      have selectedConcrete : FirTalos.Concrete.hostFn? .getTag = some getTagFn := rfl
      have functionEq : function = getTagFn :=
        (Option.some.inj (selectedConcrete.symm.trans selected)).symm
      rw [functionEq]
      intro before args values after returned
      exact getTagFn_return_law returned

theorem setHeap_observes (store : Wasm.Store Host) (heap : MemoryState) (blocks : ReleasedBlockIndex) :
    StoreObservationLaw store (setHeap store heap blocks) :=
  StoreObservationLaw.of_same rfl rfl

/-- The reusing hosts change the heap and the released blocks only. -/
theorem reuseStep_return_law {operation : RuntimeOp} {invoke : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (selected : reuseStep? operation = some invoke) {before after : Wasm.Store Host} {args values : List Wasm.Value}
    (returned : invoke before args = .Return values after) : StoreObservationLaw before after := by
  unfold reuseStep? at selected
  split at selected
  case h_5 =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    simp only [boxReuse, allocStep] at returned
    repeat' split at returned
    all_goals cases returned
    all_goals exact StoreObservationLaw.of_same rfl rfl
  case h_8 =>
    cases selected
    have same := closureMatchesReuse_return returned
    exact StoreObservationLaw.of_same same.trace same.world
  case h_9 =>
    cases selected
    have same := closureProjReuse_return returned
    exact StoreObservationLaw.of_same same.trace same.world
  all_goals
    cases selected
    try simp only [naturalLiteralReuse, stringLiteralReuse, allocCtorReuse, partialApplyReuse, decrementReuse,
      deleteReuse, allocStep, releaseStep] at returned
    try repeat' split at returned
  all_goals cases returned
  all_goals exact StoreObservationLaw.of_same rfl rfl

theorem runtimeHostReturnLawsIn (reuse : FirTalos.Concrete.Hosting) : RuntimeHostReturnLaws reuse := by
  cases reuse
  · exact runtimeHostReturnLaws
  · rename_i guard
    intro operation function selected before args values after returned
    obtain ⟨f, picked, rfl⟩ : ∃ f, reusingFn? operation = some f ∧ guard.wrap operation f = function := Option.map_eq_some_iff.mp selected
    replace returned := (Hosting.wrap_returns returned).2
    revert before args values after
    simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
    obtain ⟨f, old, same⟩ := picked
    cases step : reuseStep? operation with
    | none => simp only [step] at same; subst same; exact runtimeHostReturnLaws old
    | some invoke =>
      simp only [step] at same
      subst same
      intro before args values after returned
      exact reuseStep_return_law step returned

/-- Every successful concrete resolution satisfies the imported-call
observation premise without a source-operation restriction. -/
theorem resolvedHostReturnLaw
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    ResolvedHostReturnLaw hosts :=
  resolvedHostReturnLaw_of_runtimeReturns resolved (runtimeHostReturnLawsIn reuse)

/-- The shared target-machine trace law composes with the exact resolver for
any source module whose imports are accepted by that resolver. -/
theorem resolvedTargetTraceStepLaw
    {R : Type} {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module} {spell : Lean.Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    TraceStepLaw
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap
        target.wasmModule hosts.env n s)
      hostedTrace hostedWorld := by
  exact targetTraceStepLaw
    (resolvedImportedCallObservationLaw adapted resolved
      (resolvedHostReturnLaw resolved))

/-- Total reactive runs for every resolver-accepted module consume the
unrestricted runtime table theorem above. -/
theorem resolvedHostedTraceRuns_total
    {R : Type} {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module} {spell : Lean.Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent R ExhaustionWitness}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (start : StructuredWasmState Host) :
    ∃ behavior, TraceRuns
      (fun n s => targetStepWithTerminal hostedAtomic
        (fun store => store.host.runtime.trace) terminal classifyTrap
        target.wasmModule hosts.env n s)
      hostedTrace hostedWorld start behavior := by
  exact TraceRuns.total start (resolvedTargetTraceStepLaw adapted resolved)

end FirTalos.HostedRuntimeLaws
