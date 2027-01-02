module

public import FirTalos.Binary.RuntimeHeadroomBound
public import FirTalos.Binary.RuntimeHeadroomMutation
public import FirTalos.Binary.RuntimeHeadroomHeap
public import FirTalos.Binary.RuntimeHeadroomRelease
import all FirTalos.HostedTrace

/-!
# Growth of the actual hosted heap

The list resolver selects the executable function of each runtime import.
Prove growth for that selection, transport it through the call guard and
adapted import table, then cover every nonterminal machine transition.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine FirTalos.Correctness

open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace

def ImportedCallsGrow (m : Wasm.Module) (env : Wasm.HostEnv Host) : Prop :=
  ∀ {id imp before after locals nextLocals},
    m.imports[id]? = some imp →
    Wasm.execOne 1 m before locals (.call id) env = .Fallthrough after nextLocals →
    before.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor

def HostCursorGrow (function : Wasm.HostFn Host) : Prop :=
  ∀ {store after args values}, function.invoke store args = .Return values after →
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor

theorem HostCursorGrow.of_guard_wrap
    {guard : FirTalos.Concrete.CallGuard} {operation : RuntimeOp}
    {function : Wasm.HostFn Host}
    (grows : HostCursorGrow function) :
    HostCursorGrow (guard.wrap operation function) := by
  intro store after args values ran
  dsimp [FirTalos.Concrete.CallGuard.wrap] at ran
  by_cases accepts : guard.test operation store args
  · simp only [accepts] at ran
    exact grows ran
  · simp only [accepts] at ran
    cases ran

theorem growing_of_importedCallsGrow {m : Wasm.Module} {env : Wasm.HostEnv Host}
    (imported : ImportedCallsGrow m env) : Growing m env := by
  intro c trap i s t step
  cases s with
  | mk store control frames =>
    cases control with
    | halted values => cases frames <;> simp [returnMachine, targetStepWithTerminal] at step
    | breaking level locals =>
      cases frames with
      | nil => cases level <;> simp [returnMachine, targetStepWithTerminal] at step
      | cons frame rest =>
        cases frame with
        | label r below body =>
          cases level <;> simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step <;>
            cases step <;> exact le_rfl
        | loop p r below body restProgram =>
          cases level <;> simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step <;>
            cases step <;> exact le_rfl
        | call r remainder caller restProgram => cases level <;> simp [returnMachine, targetStepWithTerminal] at step
    | returning values =>
      cases frames with
      | nil => simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step; cases step; exact le_rfl
      | cons frame rest =>
        cases frame <;> simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step <;>
          cases step <;> exact le_rfl
    | running locals program =>
      cases program with
      | nil =>
        cases frames with
        | nil => simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step; cases step; exact le_rfl
        | cons frame rest =>
          cases frame <;> simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step <;>
            cases step <;> exact le_rfl
      | cons inst rest =>
        cases inst with
        | block p r body pt rt =>
          cases pt with
          | nil => cases rt with
            | nil => simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step; cases step; exact le_rfl
            | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
          | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
        | loop p r body pt rt =>
          cases pt with
          | nil => cases rt with
            | nil => simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step; cases step; exact le_rfl
            | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
          | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
        | iff p r thenBody elseBody pt rt =>
          cases pt with
          | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
          | nil =>
            cases rt with
            | cons _ _ => simp [returnMachine, targetStepWithTerminal] at step
            | nil =>
              cases locals with
              | mk ps ls values =>
                cases values with
                | nil => simp [returnMachine, targetStepWithTerminal] at step
                | cons value values =>
                  cases value with
                  | i32 c =>
                    by_cases hc : c = 0
                    · subst hc
                      simp only [returnMachine, targetStepWithTerminal, ↓reduceIte, Sum.inr.injEq] at step
                      cases step; exact le_rfl
                    · simp only [returnMachine, targetStepWithTerminal, hc, ↓reduceIte, Sum.inr.injEq] at step
                      cases step; exact le_rfl
                  | _ => simp [returnMachine, targetStepWithTerminal] at step
        | br level =>
          simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step
          cases step; exact le_rfl
        | ret =>
          simp only [returnMachine, targetStepWithTerminal, Sum.inr.injEq] at step
          cases step; exact le_rfl
        | call id =>
          simp only [returnMachine, targetStepWithTerminal] at step
          cases found : m.imports[id]? with
          | some imp =>
            cases executed : Wasm.execOne 1 m store locals (.call id) env with
            | Fallthrough nextStore nextLocals =>
              rw [found, executed] at step
              cases step
              exact imported found executed
            | _ => rw [found, executed] at step; cases step
          | none =>
            cases foundFunction : m.funcs[id - m.imports.length]? with
            | none => rw [found, foundFunction] at step; cases step
            | some function =>
              rw [found, foundFunction] at step
              simp only [Sum.inr.injEq] at step
              cases step
              exact le_rfl
        | _ =>
          simp only [returnMachine, targetStepWithTerminal] at step
          split at step
          · rename_i accepted
            cases executed : Wasm.execOne 1 m store locals _ env with
            | Fallthrough nextStore nextLocals =>
              rw [executed] at step
              cases step
              have hostEq := execOne_hostedAtomic_preserves_host accepted executed
              simp [hostEq]
            | _ => rw [executed] at step; cases step
          · cases step

theorem importedCallsGrow_of_resolved_runtime {calls : CallGuard}
    {source : Fir.Wasm.Module} {mid : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok mid)
    (resolved : FirTalos.Concrete.resolveHostsIn
      (.lists calls) source = .ok hosts)
    (runtimeOnly : FirTalos.Linking.RuntimeOnly source)
    (runtimeGrows : ∀ {operation function},
      FirTalos.Concrete.hostFnIn? (.lists calls) operation =
        some function → HostCursorGrow function) :
    ImportedCallsGrow mid.wasmModule hosts.env := by
  intro id imp before after locals nextLocals imported executed
  obtain ⟨_, _, layout⟩ := FirTalos.Correctness.adapt_preserves_module_layout adapted
  have inTarget : id < mid.wasmModule.imports.length :=
    (List.getElem?_eq_some_iff.mp imported).1
  have inSource : id < source.imports.size := by
    rw [layout] at inTarget
    simpa using inTarget
  let sourceImport := source.imports[id]'inSource
  have sourceFound : source.imports[id]? = some sourceImport :=
    Array.getElem?_eq_getElem inSource
  have targetFound : mid.wasmModule.imports[id]? = some (FirTalos.importDecl sourceImport) :=
    FirTalos.Concrete.adaptedImport_at adapted sourceFound
  have impEq : imp = FirTalos.importDecl sourceImport :=
    (Option.some.inj (targetFound.symm.trans imported)).symm
  subst imp
  obtain ⟨operation, runtimeKey⟩ :=
    runtimeOnly sourceImport (Array.mem_of_getElem? sourceFound)
  obtain ⟨host, hostAt, functionSelected, _signature⟩ :=
    FirTalos.Concrete.resolveHostsIn_runtime_at resolved sourceFound runtimeKey
  have selected : hosts.env.funcs[id]? = some host.function := by
    simpa [FirTalos.Concrete.ResolvedHosts.env] using
      congrArg (Option.map FirTalos.Concrete.ResolvedHost.function) hostAt
  have hostGrows : HostCursorGrow host.function :=
    runtimeGrows functionSelected
  have base := by
    simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected] at executed
    cases invocation : host.function.invoke before
        (locals.values.take (FirTalos.importDecl sourceImport).params.length).reverse with
    | Return values final =>
        rw [invocation] at executed
        dsimp only at executed
        cases executed
        exact hostGrows invocation
    | Trap store message => rw [invocation] at executed; cases executed
    | Throw store tag values => rw [invocation] at executed; cases executed
  exact base

/-! ## Reads and cache publication -/

theorem getTagStep_cursor_mono
    {store after : Wasm.Store Host} {args values : List Wasm.Value}
    (operation : getTagStep store args = .Return values after) :
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  cases args with
  | nil => simp [getTagStep, trap] at operation
  | cons arg rest =>
    cases rest with
    | cons next rest => simp [getTagStep, trap] at operation
    | nil =>
      cases arg with
      | i32 bits =>
        cases result : readTag (clearFailure store).host.runtime.heap
            (Word32.ofUInt32 bits) with
        | error failure => simp [getTagStep, result, trap] at operation
        | ok tag =>
          simp only [getTagStep, result] at operation
          cases operation
          rfl
      | _ => simp [getTagStep, trap] at operation

theorem getTagFn_cursor_mono : HostCursorGrow getTagFn := by
  intro store after args values operation
  exact getTagStep_cursor_mono operation

theorem cacheSetFn_cursor_mono (declaration : Name) (kind : AbiKind) :
    HostCursorGrow (cacheSetFn declaration kind) := by
  intro store after args values operation
  cases args with
  | nil => simp [cacheSetFn, cacheSetStep, trap] at operation
  | cons physical rest =>
    cases rest with
    | cons next rest => simp [cacheSetFn, cacheSetStep, trap] at operation
    | nil =>
      change cacheSetStep declaration kind store [physical] = .Return values after at operation
      have exactReturn : cacheSetStep declaration kind store [physical] =
          .Return [physical] after := by
        cases decoded : decodePhysicalLane kind physical with
        | error failure =>
            unfold cacheSetStep at operation
            simp only [decoded, trap] at operation
            cases operation
        | ok lane =>
          cases published : (clearFailure store).host.runtime.writeGlobal declaration kind lane
              (clearFailure store).host.closureDescriptors with
          | error failure =>
              unfold cacheSetStep at operation
              simp only [decoded, published, trap] at operation
              cases operation
          | ok runtime =>
            unfold cacheSetStep at operation
            simp only [decoded, published] at operation
            injection operation with _ afterEq
            subst after
            simp [cacheSetStep, decoded, published]
      have eq := cacheSetStep_preserves_heapCursor exactReturn
      omega

theorem hostCursorGrow_objectProjFn (index : Nat) : HostCursorGrow (objectProjFn index) := by
  intro store after args values ran
  unfold objectProjFn objectProjStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rfl

theorem hostCursorGrow_usizeProjFn (index : Nat) : HostCursorGrow (usizeProjFn index) := by
  intro store after args values ran
  unfold usizeProjFn usizeProjStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rfl

theorem hostCursorGrow_scalarProjFn (width offset : Nat) (kind : AbiKind) :
    HostCursorGrow (scalarProjFn width offset kind) := by
  intro store after args values ran
  unfold scalarProjFn scalarProjStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  all_goals rfl

theorem hostCursorGrow_unboxFn (kind : BoxedScalarKind) :
    HostCursorGrow (unboxFn kind) := by
  intro store after args values ran
  unfold unboxFn unboxStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rfl

theorem hostCursorGrow_isSharedFn : HostCursorGrow isSharedFn := by
  intro store after args values ran
  unfold isSharedFn isSharedStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rfl

theorem hostCursorGrow_closureProjFn (function : Lean.Name) (arity fixed index : Nat)
    (resultKind : AbiKind) :
    HostCursorGrow (closureProjFn function arity fixed index resultKind) := by
  intro store after args values ran
  unfold closureProjFn closureProjStep at ran
  dsimp only at ran
  repeat' split at ran
  all_goals cases ran
  rfl

/-! ## Resolving a runtime import -/

open FirTalos.Concrete (boxedScalarKind?)

private theorem reusingRuntimeHostCursorGrow
    {operation : RuntimeOp} {function : Wasm.HostFn Host}
    (selected : reusingFn? operation = some function) :
    HostCursorGrow function := by
  cases operation <;> simp only [reusingFn?, hostFn?, reuseStep?] at selected
  case literal value result =>
    cases value <;> simp at selected
    · cases selected
      intro _ _ _ _ returned
      exact naturalLiteralReuse_cursor_mono returned
    · cases selected
      intro _ _ _ _ returned
      exact stringLiteralReuse_cursor_mono returned
  case closureApply => cases selected
  case scalarProj width offset kind =>
    split at selected <;> cases selected
    exact hostCursorGrow_scalarProjFn width offset kind
  case cacheSet declaration kind =>
    split at selected <;> cases selected
    exact cacheSetFn_cursor_mono declaration kind
  case partialApply =>
    split at selected <;> cases selected
    intro _ _ _ _ returned
    exact partialApplyReuse_cursor_mono returned
  case closureProj function arity fixed index result =>
    split at selected <;> cases selected
    intro _ _ _ _ returned
    exact closureProjReuse_cursor returned
  case box scalar result =>
    cases kind : boxedScalarKind? scalar <;> simp [kind] at selected
    cases selected
    intro _ _ _ _ returned
    exact boxReuse_cursor_mono returned
  case unbox scalar =>
    cases kind : boxedScalarKind? scalar <;> simp [kind] at selected
    cases selected
    exact hostCursorGrow_unboxFn _
  case scalarSet width offset field =>
    split at selected <;> cases selected
    exact scalarSetFn_cursor_mono width offset field
  all_goals cases selected
  case allocCtor =>
    intro _ _ _ _ returned
    exact allocCtorReuse_cursor_mono returned
  case objectProj => exact hostCursorGrow_objectProjFn _
  case usizeProj => exact hostCursorGrow_usizeProjFn _
  case closureMatches =>
    intro _ _ _ _ returned
    exact closureMatchesReuse_cursor returned
  case reset =>
    intro _ _ _ _ returned
    exact resetStep_cursor_mono returned
  case reuse info updateHeader fields result =>
    intro _ _ _ _ returned
    exact reuseStep_cursor_mono (resultKind := result) returned
  case isShared => exact hostCursorGrow_isSharedFn
  case objectSet => exact objectSetFn_cursor_mono _ _
  case usizeSet => exact usizeSetFn_cursor_mono _
  case setTag => exact setTagFn_cursor_mono _
  case inc => exact incrementFn_cursor_mono _ _
  case dec =>
    intro _ _ _ _ returned
    exact decrementReuse_cursor returned
  case delete =>
    intro _ _ _ _ returned
    exact deleteReuse_cursor returned
  case getTag => exact getTagFn_cursor_mono

/-- Cursor growth for every executable runtime import selected by a
list-host resolver, with any guard. Unsupported runtime identities have no selected host. -/
theorem runtimeHostCursorGrow {calls : CallGuard} {operation : RuntimeOp} {function : Wasm.HostFn Host}
    (selected : hostFnIn? (.lists calls) operation = some function) :
    HostCursorGrow function := by
  cases picked : reusingFn? operation with
  | none => simp [hostFnIn?, picked] at selected
  | some base =>
      simp only [hostFnIn?, picked, Option.map_some, Option.some.injEq] at selected
      subst function
      exact HostCursorGrow.of_guard_wrap (reusingRuntimeHostCursorGrow picked)

/-- The resolver and the runtime-only import restriction suffice on every
successful machine step, independently of the program's execution history. -/
theorem growing_of_runtime {calls : CallGuard}
    {source : Fir.Wasm.Module} {mid : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok mid)
    (resolved : resolveHostsIn (.lists calls) source = .ok hosts)
    (runtimeOnly : RuntimeOnly source) :
    Growing mid.wasmModule hosts.env :=
  growing_of_importedCallsGrow
    (importedCallsGrow_of_resolved_runtime adapted resolved runtimeOnly runtimeHostCursorGrow)

end FirTalos.Linking.Headroom
