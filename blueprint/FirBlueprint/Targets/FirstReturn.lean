import FirBlueprint.Targets.FirstRequest

/-!
# Returning a word supplied by the provider

Specialize the first request to a caller that returns the reply directly.
Each hypothesis on a provider is about a single call at the reached state.
The reply can change the world and need not be an input word.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Targets.UnifiedFragment

namespace Fir.FirstRequest

variable {p : ImpureProgram} {c : UnifiedCompilation} {entry name : Name}
  {decl : LCNF.LetDecl .impure} {callee : LCNF.Decl .impure}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {idx op imp host}
  {x y : UInt64} {world : Nat}

def reply (y : UInt64) (world : Nat) (before : RuntimeState) : ExternalResponse :=
  ⟨.scalar (.uint64 y), before.heap, before.nextLocation, world⟩

def concreteReply (y : UInt64) (world : Nat) (before : ConcreteRuntimeState) :
    ConcreteExternalResponse where
  value := .word64 y
  heap := before.heap
  world := world

theorem Resolved.related (r : Resolved target hosts name callee idx op imp host)
    (w : RefinementWitness) (x : UInt64) :
    ConcreteExternalRequestRel w (payload callee x)
      (declarationExternalRequest callee (words x)) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · have h := r.metadata.paramTypesSize
    rw [r.metadata.paramTypes, r.signature] at h
    exact h
  intro i kind lane value hk hl hv
  cases i with
  | zero =>
    simp [payload, declarationExternalRequest, words] at hk hl hv
    subst kind
    subst lane
    subst value
    exact .uint64
  | succ i => simp [payload] at hk

theorem Resolved.dispatch (r : Resolved target hosts name callee idx op imp host)
    {store : Wasm.Store Host} {next : ConcreteRuntimeState}
    (invoked : store.host.externals.invoke (payload callee x) store.host.runtime =
      .ok (next, .word64 y)) :
    host.invoke store [.i64 x] = .Return [.i64 y] (replaceRuntime store next) := by
  obtain ⟨decoded, request⟩ := r.decode x
  rw [r.invoke, externalStep, decoded]
  simp only [request, invoked]
  rfl

/-- Execute the precise instructions identified at the boundary. The setter
is in bounds because the compiled local layout still describes this frame. -/
private theorem returnCode {m : _root_.Wasm.Module} {env : Wasm.HostEnv Host}
    {store after : Wasm.Store Host} {locals : Wasm.Locals} {imp : Wasm.ImportDecl}
    {host : Wasm.HostFn Host} {arg id slot : Nat} {rest : Wasm.Program}
    (get : locals.get arg = some (.i64 x))
    (bound : slot < locals.params.length + locals.locals.length)
    (imported : m.imports[id]? = some imp)
    (installed : env.funcs[id]? = some host)
    (arity : imp.params.length = 1) (results : imp.results.length = 1)
    (called : host.invoke store [.i64 x] = .Return [.i64 y] after)
    (gas : Nat) :
    Wasm.exec (gas + 1) m store locals
      (.localGet arg :: .call id :: .localSet slot :: .localGet slot :: .ret :: rest) env =
      .Return after (.i64 y :: locals.values) := by
  obtain ⟨updated, set⟩ := locals_set?_exists (value := .i64 y) bound
  have written := (localUpdate_of_set? set).1
  have storeSet := locals_set?_with_values (.i64 y :: locals.values) set
  have read : ({updated with values := locals.values} : Wasm.Locals).get slot =
      some (.i64 y) := by simpa only [Wasm.Locals.get] using written
  rw [Wasm.exec]
  simp only [Wasm.execOne.eq_def, get]
  rw [Wasm.exec_call_host_cons imported installed]
  simp only [arity, results, List.take,
    List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    called, Wasm.exec, Wasm.execOne.eq_def, storeSet, read]


def sourceAfter (callee : LCNF.Decl .impure) (x y : UInt64) (world : Nat) : RuntimeState :=
  semanticExternalRuntimeAfter (declarationExternalRequest callee (words x)) {}
    (reply y world {})

/-- Six source steps suffice because this tail is exactly a return. -/
private theorem sourceRun {impl : ExternalImpl} {s staged waiting : MachineState}
    (first : coreStep (initialState p entry (words x)) = .next s)
    (push : coreStep s = .next staged)
    (issue : coreStep staged = .external (declarationExternalRequest callee (words x)) waiting)
    (rt : waiting.runtime = {})
    (saved : waiting.frames = [.bind decl.fvarId (.return decl.fvarId) s.env s.joins])
    (called : impl.call (declarationExternalRequest callee (words x)) {} =
      .ok (reply y world {}))
    (more : Nat) :
    runProgram (more + 6) impl p entry (words x) =
      .done (ReturnedObservation (sourceAfter callee x y world) (.scalar (.uint64 y))) := by
  simp only [runProgram, Fir.LeanIR.Impure.run, executeStep, first, push, issue, rt, called]
  simp [coreStep, resumeExternal, MachineState.withValue, saved, lookupValue, reply,
    observe, ReturnedObservation, sourceAfter, semanticExternalRuntimeAfter, semanticExternalEvent,
    rt]


def targetAfter (before : Wasm.Store Host) (callee : LCNF.Decl .impure)
    (x y : UInt64) (world : Nat) : Wasm.Store Host :=
  replaceRuntime before (before.host.runtime.applyExternalResponse (payload callee x)
    (concreteReply y world before.host.runtime))

/-- One selection for the entire export. For each input, the implementations
only need to agree on the result and world of this call and preserve their
heaps. Both exact runs include the event and use the reply as the result.
The final stores retain the entry witness. -/
def Returns (p : ImpureProgram) (c : UnifiedCompilation) (entry : Name)
    (callee : LCNF.Decl .impure) : Prop :=
  ∃ index function, Scalar.Export c entry index function ∧
    ∀ (provider : ConcreteExternalImpl) (x : UInt64),
    let before := initialStore c.symbolic c.target.wasmModule provider
    ∃ w, ConcreteRuntimeRel before.host.runtime w {} ∧
    ∀ (impl : ExternalImpl) (y : UInt64) (world : Nat),
      impl.call (declarationExternalRequest callee (words x)) {} = .ok (reply y world {}) →
      provider.call (payload callee x) before.host.runtime =
        .ok (concreteReply y world before.host.runtime) →
      let after := targetAfter before callee x y world
      let rt := sourceAfter callee x y world
      ConcreteRuntimeRel after.host.runtime w rt ∧
      (∀ more, runProgram (more + 6) impl p entry (words x) =
        .done (ReturnedObservation rt (.scalar (.uint64 y)))) ∧
      ∀ gas, Wasm.run (gas + 1) c.target.wasmModule index before [.i64 x] c.hosts.env =
        .Success [.i64 y] after

theorem Exported.returns
    (reached : Exported p c entry decl (.return decl.fvarId) name callee) :
    Returns p c entry callee := by
  obtain ⟨ctx, fn, index, function, exportEq, arity, results, aligned, start⟩ := reached
  refine ⟨index, function, exportEq, ?_⟩
  intro provider x before
  obtain ⟨s, first, empty, frames, source, _, id, slot, op, imp, hf, locals, arg, rest,
    w, resolved, _, found, _, state, frame, adapted, control, get, _⟩ := start provider x
  obtain ⟨staged, waiting, push, issue, rt, saved⟩ := source
  rw [frames] at saved
  rw [empty] at rt
  have related : ConcreteRuntimeRel before.host.runtime w {} := empty ▸ state.1
  refine ⟨w, related, ?_⟩
  intro impl y world called concrete after semantic
  have response : ConcreteExternalResponseRel w w
      (declarationExternalRequest callee (words x)) {} (payload callee x).resultKind
      (concreteReply y world before.host.runtime) (reply y world {}) :=
    ⟨.refl _, related.heap.auxiliary rfl rfl, .uint64, rfl⟩
  obtain ⟨invoked, _, same, _⟩ := ConcreteExternalImpl.invoke_refines
    related (resolved.related w x) concrete called response
  refine ⟨same, sourceRun first push issue rt saved called, ?_⟩
  have dispatch : hf.invoke before [.i64 x] = .Return [.i64 y] after :=
    resolved.dispatch (store := before) (x := x) invoked
  obtain ⟨_, resultIndex, suffix, _, resultFound, _, rfl⟩ := adapted.return_eq aligned
  rw [found] at resultFound
  cases resultFound
  have bound : slot < locals.params.length + locals.locals.length := by
    rw [frame.1, frame.2]
    simpa only [functionBindings, List.length_append, Array.length_toList] using
      findFVar?_lt_length found
  rw [StructuredWasmState.functionEntry, arity] at control
  obtain ⟨localEq, codeEq⟩ := StructuredWasmControl.running.inj control
  subst locals
  intro gas
  have execute := returnCode (rest := suffix) get bound resolved.imported resolved.installed
    resolved.arity resolved.results dispatch gas
  simp only [Wasm.run, exportEq.internal, exportEq.selected, arity, codeEq, results,
    List.cons_append, List.nil_append, execute]
  rfl

end Fir.FirstRequest
