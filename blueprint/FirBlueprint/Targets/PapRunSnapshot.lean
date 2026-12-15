import Fir.Wasm.Concrete.ClosureRuntime
import FirTalos.ConcreteRuntime

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem clearFailure_eq_self_of_failure_none
    {store : Wasm.Store Host} (hFail : store.host.failure? = none) :
    clearFailure store = store := by
  have hHost : { store.host with failure? := none } = store.host := by
    cases h : store.host
    simp only [h] at hFail
    simp only [hFail]
  change { store with host := { store.host with failure? := none } } = store
  rw [hHost]

private theorem closureDescriptorTable_lookup_singleton_tobject
    {id : UInt32} {captureKinds : Array AbiKind}
    (hLookup : ClosureDescriptorTable.lookup? #[#[.tobject]] id = some captureKinds) :
    captureKinds = #[.tobject] := by
  unfold ClosureDescriptorTable.lookup? at hLookup
  cases hIdx : id.toNat with
  | zero =>
      simp only [hIdx] at hLookup
      exact (Option.some.inj hLookup).symm
  | succ n =>
      have hGe : (#[#[.tobject]] : ClosureDescriptorTable).size ≤ n + 1 :=
        Nat.succ_le_succ (Nat.zero_le n)
      rw [hIdx, Array.getElem?_eq_none hGe] at hLookup
      cases hLookup

private theorem readClosureMetadata_captureKinds_of_singleton_tobject
    {state : MemoryState} {dispatch : ClosureDispatchTable}
    {object : Word32} {metadata : ClosureMetadata}
    (hMeta : readClosureMetadata state dispatch #[#[.tobject]] object = .ok metadata) :
    metadata.captureKinds = #[.tobject] := by
  unfold readClosureMetadata at hMeta
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hMeta
  cases hHdr : readClosureHeader state object with
  | error err =>
      simp only [hHdr] at hMeta
      cases hMeta
  | ok header =>
      simp only [hHdr] at hMeta
      cases hFn : dispatch.lookup? header.aux0 with
      | none =>
          simp only [hFn] at hMeta
          cases hMeta
      | some fn =>
          simp only [hFn] at hMeta
          cases hDesc : ClosureDescriptorTable.lookup? #[#[.tobject]] header.aux3 with
          | none =>
              simp only [hDesc] at hMeta
              cases hMeta
          | some captureKinds =>
              simp only [hDesc] at hMeta
              cases hSize : (captureKinds.size == header.aux2.toNat) with
              | false =>
                  simp only [hSize, Bool.false_eq_true, ↓reduceIte] at hMeta
                  cases hMeta
              | true =>
                  simp only [hSize, ↓reduceIte] at hMeta
                  have hEq := Except.ok.inj hMeta
                  subst hEq
                  exact closureDescriptorTable_lookup_singleton_tobject hDesc

private theorem readClosureCaptures_singleton_tobject
    {state : MemoryState} {addr word : Word32}
    (hRead : state.memory.readClosureCapture
      (closureCaptureAddress addr.value 0) .tobject = .ok (.word32 word)) :
    readClosureCaptures state addr 0 [.tobject] = .ok [.word32 word] := by
  simp only [readClosureCaptures, hRead, liftMemory, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

private theorem takeClosureApplication_application_eq
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {object : Word32}
    {metadata : ClosureMetadata} {captures : List LaneValue}
    {application : ClosureApplication}
    (hMeta : readClosureMetadata state dispatch descriptors object = .ok metadata)
    (hCaptures : readClosureCaptures state object 0 metadata.captureKinds.toList = .ok captures)
    (hTake : takeClosureApplication state dispatch descriptors object = .ok (heap, application)) :
    application = {
      object := object
      function := metadata.function
      arity := metadata.arity
      captureKinds := metadata.captureKinds
      captures := captures.toArray } := by
  unfold takeClosureApplication at hTake
  simp only [hMeta, hCaptures, Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hTake
  cases hPers : metadata.header.persistent with
  | true =>
      simp only [hPers, ↓reduceIte] at hTake
      exact (Prod.mk.inj (Except.ok.inj hTake)).2.symm
  | false =>
      simp only [hPers, Bool.false_eq_true, ↓reduceIte] at hTake
      cases hZero : (metadata.header.refCount == 0) with
      | true =>
          simp only [hZero, ↓reduceIte] at hTake
          cases hTake
      | false =>
          simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hTake
          cases hOne : (metadata.header.refCount == 1) with
          | true =>
              simp only [hOne, ↓reduceIte] at hTake
              cases hDel : deleteObject state object with
              | error err =>
                  simp only [hDel] at hTake
                  cases hTake
              | ok st' =>
                  simp only [hDel] at hTake
                  exact (Prod.mk.inj (Except.ok.inj hTake)).2.symm
          | false =>
              simp only [hOne, Bool.false_eq_true, ↓reduceIte] at hTake
              cases hOwned : readClosureOwnedReferences state object 0
                  metadata.captureKinds.toList with
              | error err =>
                  simp only [hOwned] at hTake
                  cases hTake
              | ok owned =>
                  simp only [hOwned] at hTake
                  cases hDec : decrementReferenceOnce state object true descriptors with
                  | error err =>
                      simp only [hDec] at hTake
                      cases hTake
                  | ok st1 =>
                      simp only [hDec] at hTake
                      cases hFold : owned.foldlM (init := st1) (fun state child =>
                          retainClosureCapture state child) with
                      | error err =>
                          simp only [hFold] at hTake
                          cases hTake
                      | ok st2 =>
                          simp only [hFold] at hTake
                          exact (Prod.mk.inj (Except.ok.inj hTake)).2.symm

/-- A successful consuming match against the singleton `#[#[.tobject]]`
descriptor table with a known raw capture lane completely determines the saved
`ClosureApplication` snapshot and clears `failure?`. -/
theorem closureMatchesStep_singleTObject_snapshot
    {function : Lean.Name} {arity : Nat}
    {st final : Wasm.Store Host} {addr word : Word32}
    (hMatch : closureMatchesStep function arity 1 st
      [.i32 (UInt32.ofNat addr.value)] = .Return [.i32 1] final)
    (hDesc : st.host.closureDescriptors = #[#[.tobject]])
    (hRead : st.host.runtime.heap.memory.readClosureCapture
      (closureCaptureAddress addr.value 0) .tobject = .ok (.word32 word)) :
    final.host.closureApplication? = some {
      object := addr
      function := function
      arity := arity
      captureKinds := #[.tobject]
      captures := #[.word32 word] } ∧
    final.host.failure? = none := by
  unfold closureMatchesStep at hMatch
  simp only [clearFailure, Word32.ofUInt32_ofNat_value] at hMatch
  cases hCM : closureMatches st.host.runtime.heap st.host.closureDispatch
      st.host.closureDescriptors addr function arity 1 with
  | error err =>
      simp only [hCM, trap] at hMatch
      cases hMatch
  | ok matched =>
      simp only [hCM] at hMatch
      cases hZero : (matched == 0) with
      | true =>
          simp only [hZero, ↓reduceIte] at hMatch
          have hMatched : matched = 1 := by
            injection hMatch with hVals _
            injection hVals with hHead _
            injection hHead
          subst hMatched
          cases hZero
      | false =>
          simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hMatch
          cases hTake : takeClosureApplication st.host.runtime.heap
              st.host.closureDispatch st.host.closureDescriptors addr with
          | error err =>
              simp only [hTake, trap] at hMatch
              cases hMatch
          | ok taken =>
              rcases taken with ⟨heap, application⟩
              simp only [hTake] at hMatch
              have hMatched : matched = 1 := by
                injection hMatch with hVals _
                injection hVals with hHead _
                injection hHead
              have hFinal :
                  { replaceHeap { st with host := { st.host with failure? := none } } heap with
                    host := {
                      (replaceHeap { st with host := { st.host with failure? := none } } heap).host with
                      closureApplication? := some application } } = final := by
                injection hMatch
              subst hMatched
              unfold closureMatches at hCM
              simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hCM
              cases hMeta : readClosureMetadata st.host.runtime.heap
                  st.host.closureDispatch st.host.closureDescriptors addr with
              | error err =>
                  simp only [hMeta] at hCM
                  cases hCM
              | ok metadata =>
                  simp only [hMeta] at hCM
                  have hPred :
                      (metadata.function == function && metadata.arity == arity &&
                        metadata.fixed == 1) = true := by
                    cases hP : (metadata.function == function && metadata.arity == arity &&
                        metadata.fixed == 1) with
                    | true => rfl
                    | false =>
                        simp only [hP, Bool.false_eq_true, ↓reduceIte] at hCM
                        have h01 : (0 : UInt32) = 1 := Except.ok.inj hCM
                        cases h01
                  have hFn : metadata.function = function := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                    exact hPred.1.1
                  have hArity : metadata.arity = arity := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hPred
                    exact hPred.1.2
                  have hMetaDesc : readClosureMetadata st.host.runtime.heap
                      st.host.closureDispatch #[#[.tobject]] addr = .ok metadata := by
                    simpa only [hDesc] using hMeta
                  have hKinds : metadata.captureKinds = #[.tobject] :=
                    readClosureMetadata_captureKinds_of_singleton_tobject hMetaDesc
                  have hCaptures : readClosureCaptures st.host.runtime.heap addr 0
                      metadata.captureKinds.toList = .ok [.word32 word] := by
                    rw [hKinds]
                    exact readClosureCaptures_singleton_tobject hRead
                  have hApp : application = {
                      object := addr
                      function := function
                      arity := arity
                      captureKinds := #[.tobject]
                      captures := #[.word32 word] } := by
                    have hRaw := takeClosureApplication_application_eq hMeta hCaptures hTake
                    simpa only [hFn, hArity, hKinds] using hRaw
                  rw [← hFinal, hApp]
                  exact ⟨rfl, rfl⟩

/-- Immediately after a successful consuming match under `#[#[.tobject]]`,
`closureProjStep` at capture index `0` returns the exact raw captured word and
leaves `final` unchanged. -/
theorem closureProjStep_singleTObject_of_match
    {function : Lean.Name} {arity : Nat}
    {st final : Wasm.Store Host} {addr word : Word32}
    (hMatch : closureMatchesStep function arity 1 st
      [.i32 (UInt32.ofNat addr.value)] = .Return [.i32 1] final)
    (hDesc : st.host.closureDescriptors = #[#[.tobject]])
    (hRead : st.host.runtime.heap.memory.readClosureCapture
      (closureCaptureAddress addr.value 0) .tobject = .ok (.word32 word)) :
    closureProjStep function arity 1 0 .tobject final
      [.i32 (UInt32.ofNat addr.value)] =
      .Return [.i32 (UInt32.ofNat word.value)] final := by
  obtain ⟨hApp, hFail⟩ := closureMatchesStep_singleTObject_snapshot hMatch hDesc hRead
  have hClear : clearFailure final = final := clearFailure_eq_self_of_failure_none hFail
  unfold closureProjStep
  rw [hClear]
  simp only [hApp, Word32.ofUInt32_ofNat_value]
  have hProj :
      ({ object := addr
         function := function
         arity := arity
         captureKinds := #[.tobject]
         captures := #[.word32 word] } : ClosureApplication).project
        addr function arity 1 0 .tobject = .ok (.word32 word) := by
    unfold ClosureApplication.project
    have hAddrEq : (addr == addr) = true := beq_self_eq_true addr.value
    simp only [hAddrEq, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      Nat.zero_lt_one, AbiKind.refines, Bind.bind, Except.bind,
      Pure.pure, Except.pure, List.size_toArray, List.length_cons, List.length_nil]
    rfl
  rw [hProj]
  rfl


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
