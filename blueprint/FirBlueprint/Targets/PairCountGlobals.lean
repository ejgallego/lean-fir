import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteResolver

/-! Unconditional preservation of host runtime globals, Wasm globals,
installed externals, and the concrete heap cursor across actual successful
runtime calls for `inc n true` and `dec n true none`. -/

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem writeLiveHeader_heapCursor
    {state result : MemoryState} {address : Word32} {header : Header}
    (hWrite : writeLiveHeader state address header = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold writeLiveHeader at hWrite
  cases hMem : header.write state.memory address with
  | error err =>
      simp [hMem, liftMemory, Bind.bind, Except.bind] at hWrite
  | ok memory =>
      simp only [hMem, liftMemory, Bind.bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hWrite
      subst result
      rfl

private theorem foldlM_heapCursor
    {α : Type} {step : MemoryState → α → Except ConcreteError MemoryState}
    (hStep : ∀ before item after,
      step before item = .ok after → after.heapCursor = before.heapCursor)
    {items : List α} {before after : MemoryState}
    (hFold : items.foldlM (init := before) step = .ok after) :
    after.heapCursor = before.heapCursor := by
  induction items generalizing before with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hFold
      subst after
      rfl
  | cons item rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
      cases hFirst : step before item with
      | error err =>
          rw [hFirst] at hFold
          contradiction
      | ok middle =>
          rw [hFirst] at hFold
          exact (ih hFold).trans (hStep before item middle hFirst)

private theorem incrementReference_heapCursor
    {state result : MemoryState} {object : Word32} {amount : Nat} {check : Bool}
    (hInc : incrementReference state object amount check = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold incrementReference at hInc
  cases hClass : object.classify with
  | immediate =>
      simp only [hClass] at hInc
      split at hInc
      · simp only [pure, Except.pure, Except.ok.injEq] at hInc
        subst result
        rfl
      · contradiction
  | heap =>
      simp only [hClass, Bind.bind, Except.bind] at hInc
      cases hRead : state.readLiveHeader object with
      | error err =>
          simp [hRead, liftMemory] at hInc
      | ok header =>
          simp only [hRead, liftMemory] at hInc
          by_cases hPromoted : header.isPromotedTag = true
          · simp only [hPromoted, ↓reduceIte] at hInc
            split at hInc
            · simp only [pure, Except.pure, Except.ok.injEq] at hInc
              subst result
              rfl
            · contradiction
          · simp only [hPromoted, Bool.false_eq_true, ↓reduceIte] at hInc
            by_cases hPersistent : header.persistent = true
            · simp only [hPersistent, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hInc
              subst result
              rfl
            · simp only [hPersistent, Bool.false_eq_true, ↓reduceIte] at hInc
              cases hCount : uint32Field "reference count" (header.refCount.toNat + amount) with
              | error err =>
                  simp [hCount] at hInc
              | ok refCount =>
                  simp only [hCount] at hInc
                  exact writeLiveHeader_heapCursor hInc
  | sentinel =>
      simp [hClass] at hInc
  | invalid =>
      simp [hClass] at hInc

private theorem decrementReferenceOnceFuel_heapCursor
    {fuel : Nat} {state result : MemoryState} {object : Word32}
    {check : Bool} {descriptors : ClosureDescriptorTable}
    (hDec : decrementReferenceOnceFuel fuel state object check descriptors = .ok result) :
    result.heapCursor = state.heapCursor := by
  induction fuel generalizing state result object check descriptors with
  | zero =>
      simp only [decrementReferenceOnceFuel] at hDec
      cases hClass : object.classify with
      | immediate =>
          simp only [hClass] at hDec
          split at hDec
          · simp only [pure, Except.pure, Except.ok.injEq] at hDec
            subst result
            rfl
          · contradiction
      | heap =>
          simp only [hClass, Bind.bind, Except.bind] at hDec
          cases hRead : state.readLiveHeader object with
          | error err =>
              simp [hRead, liftMemory] at hDec
          | ok header =>
              simp only [hRead, liftMemory] at hDec
              by_cases hPromoted : header.isPromotedTag = true
              · simp only [hPromoted, ↓reduceIte] at hDec
                split at hDec
                · simp only [pure, Except.pure, Except.ok.injEq] at hDec
                  subst result
                  rfl
                · contradiction
              · simp [hPromoted] at hDec
      | sentinel =>
          simp only [hClass] at hDec
          split at hDec
          · simp only [pure, Except.pure, Except.ok.injEq] at hDec
            subst result
            rfl
          · contradiction
      | invalid =>
          simp [hClass] at hDec
  | succ fuel ih =>
      simp only [decrementReferenceOnceFuel] at hDec
      cases hClass : object.classify with
      | immediate =>
          simp only [hClass] at hDec
          split at hDec
          · simp only [pure, Except.pure, Except.ok.injEq] at hDec
            subst result
            rfl
          · contradiction
      | heap =>
          simp only [hClass, Bind.bind, Except.bind] at hDec
          cases hRead : state.readLiveHeader object with
          | error err =>
              simp [hRead, liftMemory] at hDec
          | ok header =>
              simp only [hRead, liftMemory] at hDec
              by_cases hPromoted : header.isPromotedTag = true
              · simp only [hPromoted, ↓reduceIte] at hDec
                split at hDec
                · simp only [pure, Except.pure, Except.ok.injEq] at hDec
                  subst result
                  rfl
                · contradiction
              · simp only [hPromoted, Bool.false_eq_true, ↓reduceIte] at hDec
                by_cases hPersistent : header.persistent = true
                · simp only [hPersistent, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hDec
                  subst result
                  rfl
                · simp only [hPersistent, Bool.false_eq_true, ↓reduceIte] at hDec
                  by_cases hZero : (header.refCount == 0) = true
                  · simp [hZero] at hDec
                  · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hDec
                    by_cases hAbove : 1 < header.refCount.toNat
                    · simp only [hAbove, ↓reduceIte] at hDec
                      exact writeLiveHeader_heapCursor hDec
                    · simp only [hAbove, ↓reduceIte] at hDec
                      cases hOwned : readOwnedReferences state object header descriptors with
                      | error err =>
                          rw [hOwned] at hDec
                          contradiction
                      | ok owned =>
                          rw [hOwned] at hDec
                          cases hWrite : writeLiveHeader state object header.forRelease with
                          | error err =>
                              rw [hWrite] at hDec
                              contradiction
                          | ok middle =>
                              rw [hWrite] at hDec
                              exact (foldlM_heapCursor
                                (fun before child after hChild => ih hChild)
                                hDec).trans (writeLiveHeader_heapCursor hWrite)
      | sentinel =>
          simp only [hClass] at hDec
          split at hDec
          · simp only [pure, Except.pure, Except.ok.injEq] at hDec
            subst result
            rfl
          · contradiction
      | invalid =>
          simp [hClass] at hDec

private theorem decrementReferenceOnce_heapCursor
    {state result : MemoryState} {object : Word32}
    {check : Bool} {descriptors : ClosureDescriptorTable}
    (hDec : decrementReferenceOnce state object check descriptors = .ok result) :
    result.heapCursor = state.heapCursor :=
  decrementReferenceOnceFuel_heapCursor hDec

private theorem decrementReference_heapCursor
    {state result : MemoryState} {object : Word32} {amount : Nat}
    {check : Bool} {descriptors : ClosureDescriptorTable}
    (hDec : decrementReference state object amount check descriptors = .ok result) :
    result.heapCursor = state.heapCursor :=
  foldlM_heapCursor
    (fun _ _ _ hStep => decrementReferenceOnce_heapCursor hStep)
    hDec

/-- Any successful concrete runtime call to `incrementFn n true` leaves
`host.runtime.globals`, Wasm globals, `host.externals`, and the concrete heap
cursor unchanged. -/
theorem incCall_preserves_globals_externals_cursor
    {n : Nat} {initial after : Wasm.Store Host} {args results : List Wasm.Value}
    (hCall : (incrementFn n true).invoke initial args = .Return results after) :
    after.host.runtime.globals = initial.host.runtime.globals ∧
    after.globals = initial.globals ∧
    after.host.externals = initial.host.externals ∧
    after.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor := by
  change incrementStep n true initial args = .Return results after at hCall
  unfold incrementStep at hCall
  cases args with
  | nil => simp [trap] at hCall
  | cons v rest =>
      cases rest with
      | cons _ _ => simp [trap] at hCall
      | nil =>
          cases v with
          | i32 bits =>
              dsimp only at hCall
              cases hInc : incrementReference (clearFailure initial).host.runtime.heap
                  (Word32.ofUInt32 bits) n true with
              | error err =>
                  simp [hInc, trap] at hCall
              | ok heap =>
                  simp only [hInc, Wasm.HostResult.Return.injEq] at hCall
                  rcases hCall with ⟨_, hAfter⟩
                  subst after
                  refine ⟨rfl, rfl, rfl, ?_⟩
                  simpa [replaceHeap, clearFailure] using incrementReference_heapCursor hInc
          | _ => simp [trap] at hCall

/-- Any successful concrete runtime call to `decrementFn n true none` leaves
`host.runtime.globals`, Wasm globals, `host.externals`, and the concrete heap
cursor unchanged, including when recursive deletion releases child objects. -/
theorem decCall_preserves_globals_externals_cursor
    {n : Nat} {initial after : Wasm.Store Host} {args results : List Wasm.Value}
    (hCall : (decrementFn n true none).invoke initial args = .Return results after) :
    after.host.runtime.globals = initial.host.runtime.globals ∧
    after.globals = initial.globals ∧
    after.host.externals = initial.host.externals ∧
    after.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor := by
  change decrementStep n true none initial args = .Return results after at hCall
  unfold decrementStep at hCall
  cases args with
  | nil => simp [trap] at hCall
  | cons v rest =>
      cases rest with
      | cons _ _ => simp [trap] at hCall
      | nil =>
          cases v with
          | i32 bits =>
              dsimp only at hCall
              cases hDec : decrementReference (clearFailure initial).host.runtime.heap
                  (Word32.ofUInt32 bits) n true (clearFailure initial).host.closureDescriptors with
              | error err =>
                  simp [hDec, trap] at hCall
              | ok heap =>
                  simp only [hDec, Wasm.HostResult.Return.injEq] at hCall
                  rcases hCall with ⟨_, hAfter⟩
                  subst after
                  refine ⟨rfl, rfl, rfl, ?_⟩
                  simpa [replaceHeap, clearFailure] using decrementReference_heapCursor hDec
          | _ => simp [trap] at hCall

/-- Any successful concrete host call resolved for `inc n true` or
`dec n true none` via `hostFn?` leaves `host.runtime.globals`, Wasm globals,
`host.externals`, and the concrete heap cursor unchanged. -/
theorem countRuntimeHost_preserves_globals_externals_cursor
    {isInc : Bool} {n : Nat} {fn : Wasm.HostFn Host}
    {initial after : Wasm.Store Host} {args results : List Wasm.Value}
    (hFn : hostFn? (if isInc then .inc n true else .dec n true none) = some fn)
    (hCall : fn.invoke initial args = .Return results after) :
    after.host.runtime.globals = initial.host.runtime.globals ∧
    after.globals = initial.globals ∧
    after.host.externals = initial.host.externals ∧
    after.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor := by
  cases isInc with
  | true =>
      have hEq : incrementFn n true = fn := Option.some.inj hFn
      subst fn
      exact incCall_preserves_globals_externals_cursor hCall
  | false =>
      have hEq : decrementFn n true none = fn := Option.some.inj hFn
      subst fn
      exact decCall_preserves_globals_externals_cursor hCall

/-- Any successful call to a resolved runtime import for `inc n true` or
`dec n true none` in `hosts.env.funcs` leaves `host.runtime.globals`, Wasm
globals, `host.externals`, and the concrete heap cursor unchanged. -/
theorem resolvedCountCall_preserves_globals_externals_cursor
    {sm : Fir.Wasm.Module} {hosts : ResolvedHosts} {id : Nat}
    {imp : Fir.Wasm.Import} {isInc : Bool} {n : Nat} {fn : Wasm.HostFn Host}
    {initial after : Wasm.Store Host} {args results : List Wasm.Value}
    (hResolved : resolveHosts sm = .ok hosts)
    (hImp : sm.imports[id]? = some imp)
    (hKey : imp.key = .runtime (if isInc then .inc n true else .dec n true none))
    (hFunc : hosts.env.funcs[id]? = some fn)
    (hCall : fn.invoke initial args = .Return results after) :
    after.host.runtime.globals = initial.host.runtime.globals ∧
    after.globals = initial.globals ∧
    after.host.externals = initial.host.externals ∧
    after.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor := by
  obtain ⟨host, hHost, hFn, _⟩ := resolveHosts_runtime_at hResolved hImp hKey
  have hFuncEq : host.function = fn := by
    have hMap : hosts.env.funcs[id]? = some host.function := by
      simp [ResolvedHosts.env, hHost]
    exact Option.some.inj (hMap.symm.trans hFunc)
  rw [← hFuncEq] at hCall
  exact countRuntimeHost_preserves_globals_externals_cursor hFn hCall

/-- Variant of `resolvedCountCall_preserves_globals_externals_cursor` indexed
directly by `FirTalos.callIndex?`, matching `RcImportTrace.rcImport_trace`. -/
theorem callIndexCountCall_preserves_globals_externals_cursor
    {sm : Fir.Wasm.Module} {hosts : ResolvedHosts} {id : Nat}
    {isInc : Bool} {n : Nat} {fn : Wasm.HostFn Host}
    {initial after : Wasm.Store Host} {args results : List Wasm.Value}
    (hResolved : resolveHosts sm = .ok hosts)
    (hCallIdx : FirTalos.callIndex? sm
      (.runtime (if isInc then .inc n true else .dec n true none)) = some id)
    (hFunc : hosts.env.funcs[id]? = some fn)
    (hCall : fn.invoke initial args = .Return results after) :
    after.host.runtime.globals = initial.host.runtime.globals ∧
    after.globals = initial.globals ∧
    after.host.externals = initial.host.externals ∧
    after.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor := by
  have hFind :
      sm.imports.findIdx? (fun sourceImport =>
        sourceImport.operation? == some (if isInc then .inc n true else .dec n true none)) =
      some id := hCallIdx
  rw [Array.findIdx?_eq_some_iff_getElem] at hFind
  obtain ⟨hLt, hMatch, _⟩ := hFind
  have hKey :
      sm.imports[id].key = .runtime (if isInc then .inc n true else .dec n true none) := by
    cases hImpKey : sm.imports[id].key with
    | external name =>
        simp [Fir.Wasm.Import.operation?, hImpKey] at hMatch
    | runtime op =>
        cases isInc with
        | true =>
            cases op with
            | inc amount check =>
                simp only [Fir.Wasm.Import.operation?, hImpKey, ↓reduceIte] at hMatch
                change (decide (amount = n) && check) = true at hMatch
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hMatch
                rcases hMatch with ⟨rfl, rfl⟩
                rfl
            | _ =>
                simp only [Fir.Wasm.Import.operation?, hImpKey, ↓reduceIte] at hMatch
                contradiction
        | false =>
            cases op with
            | dec amount check fields? =>
                simp only [Fir.Wasm.Import.operation?, hImpKey, Bool.false_eq_true,
                  ↓reduceIte] at hMatch
                change (decide (amount = n) && (check && (fields? == none))) = true at hMatch
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hMatch
                rcases hMatch with ⟨rfl, rfl, rfl⟩
                rfl
            | _ =>
                simp only [Fir.Wasm.Import.operation?, hImpKey, Bool.false_eq_true,
                  ↓reduceIte] at hMatch
                contradiction
  exact resolvedCountCall_preserves_globals_externals_cursor
    hResolved (Array.getElem?_eq_getElem hLt) hKey hFunc hCall

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
