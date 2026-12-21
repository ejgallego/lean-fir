import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.ExceptBind
import Fir.Wasm.Concrete.OwnershipFrameCorrectness
import FirTalos.ConcreteResolver

/-! Unconditional preservation of host runtime globals, Wasm globals,
installed externals, and the concrete heap cursor across actual successful
runtime calls for `inc n true` and `dec n true none`. -/

open Fir.Wasm
open Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Retaining a capture never allocates, even for an unchecked heap operation. -/
theorem incrementReference_heapCursor
    {state result : MemoryState} {object : Word32} {amount : Nat} {check : Bool}
    (hInc : incrementReference state object amount check = .ok result) :
    result.heapCursor = state.heapCursor := by
  unfold incrementReference at hInc
  split at hInc
  · split at hInc
    · cases hInc
      rfl
    · contradiction
  · obtain ⟨header, _, rest⟩ := exceptBindOk hInc
    split at rest
    · split at rest
      · cases rest
        rfl
      · contradiction
    · split at rest
      · cases rest
        rfl
      · obtain ⟨_, _, written⟩ := exceptBindOk rest
        exact writeLiveHeader_preserves_heapCursor written
  · contradiction
  · contradiction

namespace PairProgram.Invocation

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
                  simpa [replaceHeap, clearFailure] using decrementReference_preserves_heapCursor hDec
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

end PairProgram.Invocation
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
