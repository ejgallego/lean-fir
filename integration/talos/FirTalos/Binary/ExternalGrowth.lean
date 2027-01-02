module

public import FirTalos.Binary.RuntimeHeadroomGrowth
public import FirTalos.HostedOracleBridge
public import Fir.Compiler.PrimitiveHost
public import Fir.Compiler.PrimitiveTable
import all FirTalos.HostedTrace

/-!
# Cursor growth with a fixed concrete external implementation

The ordinary `Growing` theorem is intentionally unconditional over host
stores. Foreign functions read `store.host.externals`, so external cursor
growth has to be stated relative to the implementation installed at the
start of the run. The headroom caller can recover that equality at every
reachable state with `RuntimeDecrementBridge.marker_empty_in`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine Fir.Compiler.Contract Fir.Compiler.Primitives
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace

/-- A successful request handled by the concrete implementation does not
move the cursor for names in `Ext`. -/
def ExternalCallCursorGrow (Ext : Name → Prop) (externals : ConcreteExternalImpl) : Prop :=
  ∀ {request before response}, Ext request.name →
    externals.call request before = .ok response →
    before.heap.heapCursor ≤ response.heap.heapCursor

/-- The selected host function is cursor-monotone while the store carries the
fixed implementation `externals`. -/
def HostCursorGrowAt (externals : ConcreteExternalImpl)
    (function : Wasm.HostFn Host) : Prop :=
  ∀ {store after args values}, store.host.externals = externals →
    function.invoke store args = .Return values after →
    store.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor

/-- Successful imported calls preserve or advance the cursor on stores whose
foreign implementation is the one fixed for this run. -/
def ImportedCallsGrowAt (m : Wasm.Module) (env : Wasm.HostEnv Host)
    (externals : ConcreteExternalImpl) : Prop :=
  ∀ {id imp before after locals nextLocals},
    m.imports[id]? = some imp →
    before.host.externals = externals →
    Wasm.execOne 1 m before locals (.call id) env = .Fallthrough after nextLocals →
    before.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor

/-- Every successful returnMachine transition is cursor-monotone when its
current store carries `externals`. -/
def GrowingAt (m : Wasm.Module) (env : Wasm.HostEnv Host)
    (externals : ConcreteExternalImpl) : Prop :=
  ∀ {c : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome} {i s t},
    s.store.host.externals = externals →
    returnMachine c trap m env i s = .inr t →
    s.store.host.runtime.heap.heapCursor ≤ t.store.host.runtime.heap.heapCursor

/-- Every source import is either a resident runtime operation or an external
declaration in the supplied family. -/
def SupportedExternalKeys (Ext : Name → Prop) (source : Fir.Wasm.Module) : Prop :=
  ∀ imp ∈ source.imports,
    (∃ operation, imp.key = .runtime operation) ∨
    (∃ name, imp.key = .external name ∧ Ext name)

theorem HostCursorGrowAt.of_externalFn
    {Ext : Name → Prop} {externals : ConcreteExternalImpl}
    (grows : ExternalCallCursorGrow Ext externals)
    (operation : ExternalOperation) (resultKind : AbiKind)
    (name : Ext operation.name) :
    HostCursorGrowAt externals (externalFn operation resultKind) := by
  intro store after args values fixed ran
  change externalStep operation resultKind store args = .Return values after at ran
  unfold externalStep at ran
  cases decoded : decodePhysicalLanes 0 operation.signature.params.toList args with
  | error failure => simp [decoded, trap] at ran
  | ok lanes =>
    let request := concreteExternalRequest operation resultKind lanes.toArray
    have fixedImpl : store.host.externals = externals := fixed
    rw [fixedImpl] at ran
    simp only [ConcreteExternalImpl.invoke] at ran
    cases called : externals.call request store.host.runtime with
    | error failure => simp [decoded, request, called, trap] at ran
    | ok response =>
      cases hType : response.value.valueType == resultKind.valueType with
      | false => simp [decoded, request, called, hType, trap] at ran
      | true =>
        simp [decoded, request, called, hType] at ran
        have cursor := grows name called
        rcases ran with ⟨_, afterEq⟩
        rw [← afterEq]
        simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using cursor

theorem HostCursorGrowAt.of_externalVoidFn
    {Ext : Name → Prop} {externals : ConcreteExternalImpl}
    (grows : ExternalCallCursorGrow Ext externals)
    (operation : ExternalOperation)
    (name : Ext operation.name) :
    HostCursorGrowAt externals (externalVoidFn operation) := by
  intro store after args values fixed ran
  change externalVoidStep operation store args = .Return values after at ran
  unfold externalVoidStep at ran
  cases decoded : decodePhysicalLanes 0 operation.signature.params.toList args with
  | error failure => simp [decoded, trap] at ran
  | ok lanes =>
    let request := concreteExternalRequest operation .erased lanes.toArray
    have fixedImpl : store.host.externals = externals := fixed
    rw [fixedImpl] at ran
    simp only [ConcreteExternalImpl.invoke] at ran
    cases called : externals.call request store.host.runtime with
    | error failure => simp [decoded, request, called, trap] at ran
    | ok response =>
      cases hType : response.value.valueType == AbiKind.erased.valueType with
      | false => simp [decoded, request, called, hType, trap] at ran
      | true =>
        simp [decoded, request, called, hType] at ran
        have cursor := grows name called
        rcases ran with ⟨_, afterEq⟩
        rw [← afterEq]
        simpa [replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using cursor

theorem HostCursorGrowAt.of_global
    {externals : ConcreteExternalImpl} {function : Wasm.HostFn Host}
    (grows : HostCursorGrow function) : HostCursorGrowAt externals function := by
  intro store after args values _ returned
  exact grows returned

private theorem importedCall_cursorGrowAt
    {m : Wasm.Module} {env : Wasm.HostEnv Host} {externals : ConcreteExternalImpl}
    {id : Nat} {imp : Wasm.ImportDecl} {before after : Wasm.Store Host}
    {locals nextLocals : Wasm.Locals} {function : Wasm.HostFn Host}
    (imported : m.imports[id]? = some imp)
    (selected : env.funcs[id]? = some function)
    (fixed : before.host.externals = externals)
    (grows : HostCursorGrowAt externals function)
    (executed : Wasm.execOne 1 m before locals (.call id) env = .Fallthrough after nextLocals) :
    before.host.runtime.heap.heapCursor ≤ after.host.runtime.heap.heapCursor := by
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected] at executed
  cases invocation : function.invoke before (locals.values.take imp.params.length).reverse with
  | Return values final =>
    rw [invocation] at executed
    dsimp only at executed
    cases executed
    exact grows fixed invocation
  | Trap store message => rw [invocation] at executed; cases executed
  | Throw store tag values => rw [invocation] at executed; cases executed

/-- Resolve mixed runtime and scalar-external imports into the fixed external
implementation's one-step cursor premise. Runtime hosts use the established
unconditional runtime lemma; external hosts are constrained by `externals`. -/
theorem importedCallsGrowAt_of_resolved_externalImports {calls : CallGuard}
    {source : Fir.Wasm.Module} {mid : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {Ext : Name → Prop}
    {externals : ConcreteExternalImpl}
    (adapted : FirTalos.adapt source Fir.Wasm.Symbol.spelling = .ok mid)
    (resolved : resolveHostsIn (.lists calls) source = .ok hosts)
    (imports : SupportedExternalKeys Ext source)
    (externalGrows : ExternalCallCursorGrow Ext externals) :
    ImportedCallsGrowAt mid.wasmModule hosts.env externals := by
  intro id imp before after locals nextLocals imported fixed executed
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
  rcases imports sourceImport (Array.mem_of_getElem? sourceFound) with runtime | external
  · obtain ⟨operation, runtimeKey⟩ := runtime
    obtain ⟨host, hostAt, functionSelected, _signature⟩ :=
      FirTalos.Concrete.resolveHostsIn_runtime_at resolved sourceFound runtimeKey
    have selected : hosts.env.funcs[id]? = some host.function := by
      simpa [FirTalos.Concrete.ResolvedHosts.env] using
        congrArg (Option.map FirTalos.Concrete.ResolvedHost.function) hostAt
    exact importedCall_cursorGrowAt imported selected fixed
      (HostCursorGrowAt.of_global (runtimeHostCursorGrow functionSelected)) executed
  · obtain ⟨name, externalKey, inFamily⟩ := external
    obtain ⟨types, resultKind?, host, _types, _results, _params, hostAt, hostFnEq⟩ :=
      FirTalos.Concrete.resolveHostsIn_external_at resolved sourceFound externalKey
    have selected : hosts.env.funcs[id]? = some host.function := by
      simpa [FirTalos.Concrete.ResolvedHosts.env] using
        congrArg (Option.map FirTalos.Concrete.ResolvedHost.function) hostAt
    let operation : ExternalOperation := {
      name := name
      paramTypes := types.params
      resultType := types.result
      signature := sourceImport.signature
      isPanicCore := types.isPanicCore }
    cases resultKind? with
    | none =>
      have functionEq : host.function = externalVoidFn operation := by
        simpa [operation] using hostFnEq
      rw [functionEq] at selected
      exact importedCall_cursorGrowAt imported selected fixed
        (HostCursorGrowAt.of_externalVoidFn externalGrows operation (by simpa [operation] using inFamily))
        executed
    | some resultKind =>
      have functionEq : host.function = externalFn operation resultKind := by
        simpa [operation] using hostFnEq
      rw [functionEq] at selected
      exact importedCall_cursorGrowAt imported selected fixed
        (HostCursorGrowAt.of_externalFn externalGrows operation resultKind (by simpa [operation] using inFamily))
        executed

/-- Convert per-host monotonicity to the exact imported-call premise used by
`GrowingAt`. -/
theorem growingAt_of_importedCallsGrowAt {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {externals : ConcreteExternalImpl}
    (imported : ImportedCallsGrowAt m env externals) : GrowingAt m env externals := by
  intro c trap i s t fixed step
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
              exact imported found fixed executed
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

end FirTalos.Linking.Headroom

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Wasm.Concrete

/-- Exact form of the non-allocating domain used by external headroom: the
scalar table never constructs a heap leaf for a name in `Ext`. -/
def ScalarExternalNoLeaf (Ext : Name → Prop) : Prop :=
  ∀ name, Ext name → ∀ args c, scalarTable name args = some c → ∀ o, c ≠ .leaf o

theorem answer_memory_eq_of_noLeaf {content : Content} {store : MemoryState} {world : Nat}
    (noLeaf : ∀ o, content ≠ .leaf o) {value : ConcreteValue} {after : MemoryState}
    {world' : Nat} {event? : Option Observed}
    (reply : answer store world content = .ok value after world' event?) :
    after = store := by
  cases content with
  | erased => simp [answer] at reply; exact reply.2.1.symm
  | scalar scalar => simp [answer] at reply; exact reply.2.1.symm
  | tagged value small => simp [answer] at reply; exact reply.2.1.symm
  | leaf object => exact False.elim (noLeaf object rfl)

theorem scalarExternalTarget_memory_eq {m : Spec.Module} {Ext : Name → Prop}
    (noLeaf : ScalarExternalNoLeaf Ext)
    {name : Name} {args : Array ConcreteValue} {store after : MemoryState} {world world' : Nat}
    {value : ConcreteValue} {event? : Option Observed}
    (member : Ext name)
    (reply : withPublicHost m scalarTable (fun _ _ _ _ => .refuse "no public host")
      name args store world = .ok value after world' event?) :
    after = store := by
  unfold withPublicHost at reply
  cases hPublic : (m.metaOf name).publicIO with
  | true => simp [hPublic] at reply
  | false =>
    simp only [hPublic] at reply
    unfold leafHost at reply
    cases found : m.program.findDecl? name with
    | none => simp [found] at reply
    | some declaration =>
      simp only [found] at reply
      by_cases owned : allLentAt declaration.params args &&
          (m.metaOf name).resultMode == .owned
      · simp only [owned, ↓reduceIte] at reply
        cases contentArgs : contentsAt store declaration.params args with
        | none => simp [contentArgs] at reply
        | some values =>
          cases tableReply : scalarTable name values with
          | none => simp [contentArgs, tableReply] at reply
          | some content =>
            have notLeaf : ∀ object, content ≠ .leaf object :=
              noLeaf name member values content tableReply
            simp only [contentArgs, tableReply, Option.bind_some] at reply
            by_cases acceptable : answerable content &&
              ((ImpureType.ofExpr? declaration.type).any (hasType content))
            · simp only [acceptable, ↓reduceIte] at reply
              exact answer_memory_eq_of_noLeaf notLeaf reply
            · simp [acceptable] at reply
      · simp [owned] at reply

theorem scalarExternalImpl_cursorGrow {m : Spec.Module} {Ext : Name → Prop}
    (noLeaf : ScalarExternalNoLeaf Ext) :
    FirTalos.Linking.Headroom.ExternalCallCursorGrow Ext
      (FirTalos.HostedSteps.externalImplOfOracle
        (withPublicHost m scalarTable (fun _ _ _ _ => .refuse "no public host"))) := by
  intro request runtime response member called
  change (match withPublicHost m scalarTable (fun _ _ _ _ => .refuse "no public host") request.name
      (request.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world with
    | .ok value heap world _ => Except.ok ({ value := value.toLaneValue, heap, world } : ConcreteExternalResponse)
    | .refuse reason => Except.error (ConcreteError.source (.externalFailure request.name reason))
    | .panic message => Except.error (ConcreteError.source (.malformed message))
    | .exhausted witness => Except.error (ConcreteError.hostExhausted witness)) = Except.ok response at called
  cases reply : withPublicHost m scalarTable (fun _ _ _ _ => .refuse "no public host") request.name
      (request.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world with
  | ok value after world event? =>
    rw [reply] at called
    cases called
    have memory := scalarExternalTarget_memory_eq noLeaf member reply
    rw [memory]
  | refuse reason => rw [reply] at called; cases called
  | panic message => rw [reply] at called; cases called
  | exhausted witness => rw [reply] at called; cases called

end Fir.Compiler.Primitives
