import FirTalos.HostedOracleRelated

/-!
# Sequences of returning public imports

Each call consumes its predecessor's result. The source derivation records
the request, the matching import slot, and the successful oracle reply.
The simulation threads the changing heap, address map, world and observations
through the actual hosted Wasm machine, preserving the stack below the argument.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine FirTalos.HostedTrace
open private resultLane from FirTalos.HostedOracleRelated

private theorem decode_singleton (k : AbiKind) (a : LaneValue)
    (fit : (a.valueType == k.valueType) = true) :
    decodePhysicalLanes 0 [k] [physicalOfLane a] = .ok [a] := by
  have decoded : decodePhysicalLane k (physicalOfLane a) = .ok a := by
    cases a <;> cases h : k.valueType <;>
      simp [LaneValue.valueType, h, decodePhysicalLane, physicalOfLane,
        Word32.ofUInt32_ofNat_value] at fit ⊢ <;> contradiction
  rw [decodePhysicalLanes, decoded]
  rfl

/-- A source derivation for a chain of unary imports with an observable result
on every call. The syntactic suffix of the target program and the initial
time and store are independent of this relation. -/
inductive PublicCalls (m : Spec.Module) (src : Spec.ExternalOracle .bits32)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) :
    Spec.Runtime .bits32 → Spec.Value .bits32 → List Nat →
    Spec.Runtime .bits32 → Spec.Value .bits32 → Prop where
  | done (rt v) : PublicCalls m src wm env rt v [] rt v
  | call {rt last : Spec.Runtime .bits32} {a v result : Spec.Value .bits32}
      {q : Spec.Request .bits32} {caller : Spec.Roots} {o : Spec.OpenSlots}
      {h' : Spec.Heap .bits32} {w' : Nat} {report : Option String}
      {xs : Array (Spec.ObservableValue .bits32)} {r : Spec.ObservableValue .bits32}
      {id : Nat} {imp : Wasm.ImportDecl} {op : ExternalOperation}
      {k input : AbiKind} {ty : ImpureType} {ids : List Nat}
      (well : q.wellFormed m)
      (owns : Spec.Ownership m rt (Spec.requestRoots caller q) o)
      (closed : ∀ l, Spec.Reachable rt.heap q.args l → Spec.Closed o l)
      (args : q.args = #[a]) (typed : a.matchesType ty = true)
      (inputABI : impureTypeToAbiKind? ty = some input)
      (kinds : op.signature.params = #[input])
      (name : op.name = q.name) (abi : impureTypeToAbiKind? q.result = some k)
      (imported : wm.imports[id]? = some imp)
      (selected : env.funcs[id]? = some (externalFn op k))
      (arity : imp.params.length = 1) (resultArity : imp.results.length = 1)
      (reply : src q rt.heap rt.world = .ok v h' w' report)
      (visible : (q.publicIO || report.isSome) = true)
      (inputs : q.args.mapM (Spec.observe rt.heap) = .ok xs)
      (output : Spec.observe h' v = .ok r)
      (tail : PublicCalls m src wm env
        { rt with heap := h', world := w', trace := rt.trace.push ⟨q.name,xs,r,w',report⟩ }
        v ids last result) :
      PublicCalls m src wm env rt a (id :: ids) last result

/-- Every returning call costs one target step. All preceding observations
are retained. The bound on heap growth is cumulative over the whole run. -/
theorem PublicCalls.run
    {m : Spec.Module} {H : HeapRelation} {src : Spec.ExternalOracle .bits32}
    {oracle : TargetOracle} {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {rt last : Spec.Runtime .bits32} {v result : Spec.Value .bits32} {ids : List Nat}
    (calls : PublicCalls m src wm env rt v ids last result)
    {services : HostServices}
    (admissible : Spec.ExternalOracle.Admissible m src)
    (related : OracleRel m H src oracle) (frugal : Frugal m H src oracle)
    (observe : ExternalOracleObservationLaw services oracle)
    (terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (classify : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (start : FirTalos.Correctness.StructuredWasmState Host)
    (ls : Wasm.Locals) (below : List Wasm.Value) (rest : Wasm.Program)
    (frames : List FirTalos.Correctness.StructuredWasmFrame)
    {am : AddrMap} {store : Wasm.Store Host} {c : ConcreteValue} {time : Nat}
    (heap : H rt.heap store.host.runtime.heap am) (value : SpecValueRel am c v)
    (world : store.host.runtime.world = rt.world)
    (adapter : store.host.externals = externalImplOfOracle oracle)
    (trace : store.host.runtime.trace.map (services.observe oracle) =
      rt.trace.map (observed m))
    (reached : atTime (targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
        terminal classify wm env) start time =
      .inr ⟨store, .running { ls with values := physicalOfLane c.toLaneValue :: below }
        (ids.map Wasm.Instruction.call ++ rest), frames⟩) :
    ∃ (final : Wasm.Store Host) (out : ConcreteValue) (am' : AddrMap),
      atTime (targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
        terminal classify wm env) start (time + ids.length) =
        .inr ⟨final, .running { ls with values := physicalOfLane out.toLaneValue :: below }
          rest, frames⟩ ∧
      am.Extends am' ∧ H last.heap final.host.runtime.heap am' ∧
      SpecValueRel am' out result ∧
      final.host.runtime.heap.heapCursor + heapBytes rt.heap ≤
        store.host.runtime.heap.heapCursor + heapBytes last.heap ∧
      final.host.externals = externalImplOfOracle oracle ∧
      final.host.runtime.world = last.world ∧
      final.host.runtime.trace.map (services.observe oracle) = last.trace.map (observed m) := by
  induction calls generalizing am store c time with
  | done rt v =>
    exact ⟨store, c, am, reached, .refl _, heap, value, Nat.le_refl _, adapter, world, trace⟩
  | @call rt last a v result q caller o h' w' report xs r id imp op k input ty ids
      well owns closed args typed inputABI kinds name abi imported selected arity
      resultArity reply visible inputs output tail ih =>
    have argRel : TraceRel (SpecValueRel am)
        ([c.toLaneValue].toArray.map ConcreteValue.ofLaneValue) q.args := by
      rw [args]
      refine ⟨by simp, ?_⟩
      intro i _ hi
      have : i < 1 := hi
      have : i = 0 := by omega
      subst i
      simpa using value
    have decode : decodePhysicalLanes 0 op.signature.params.toList
        [physicalOfLane c.toLaneValue] = .ok [c.toLaneValue] := by
      rw [kinds]
      exact decode_singleton input _ (resultLane typed inputABI value)
    obtain ⟨next, d, mid, step, ext, heap', val', charge, adapter', world', _, seen⟩ :=
      externalImport_targetStep_of_related services wm env terminal classify id imp op k
        store { ls with values := physicalOfLane c.toLaneValue :: below }
        [physicalOfLane c.toLaneValue] below [c.toLaneValue]
        (ids.map Wasm.Instruction.call ++ rest) frames time admissible related frugal
        well owns closed reply visible inputs output name abi heap world argRel adapter
        (by
          intro out mem event ok
          apply observe (concreteExternalRequest op k [c.toLaneValue].toArray)
            store.host.runtime out mem w' event
          change oracle op.name _ _ _ = _
          rw [name, world]
          exact ok) imported selected arity rfl decode resultArity
    obtain ⟨final, out, am', run, ext', preserved, rel, bound, finish, same, events⟩ :=
      ih (time := time + 1) heap' val' world' adapter'
        (by rw [seen, trace]; exact (Array.map_push ..).symm)
        (by rw [atTime_succ, reached]; exact step)
    rw [List.length_cons, show time + (ids.length + 1) = time + 1 + ids.length by omega]
    refine ⟨final, out, am', run, ext.trans ext', preserved, rel, ?_, finish, same, events⟩
    change final.host.runtime.heap.heapCursor + heapBytes h' ≤
      next.host.runtime.heap.heapCursor + heapBytes last.heap at bound
    omega


/- Regression for state threading. Run the real import from a supported
module three times without resetting the store or the operand stack. -/
private def threeCalls (world : Nat) : Bool :=
  let ls : Wasm.Locals := { params := [], locals := [], values := [.i64 90, .i32 13] }
  let start : FirTalos.Correctness.StructuredWasmState Host :=
    ⟨collisionExternalStore world, .running ls [.call 0, .call 0, .call 0, .ret], []⟩
  let wrong : Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness := .goesWrong #[]
  match atTime (targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      (fun _ _ => wrong) (fun _ _ => wrong) collisionExternalTarget
      collisionExternalHosts.env) start 3 with
  | .inr ⟨store, .running { values := [.i64 out, .i32 lower], .. } [.ret], []⟩ =>
    let rt := store.host.runtime
    out == 90 && lower == 13 && rt.world == world + 3 &&
      rt.trace.map (·.worldAfter) == #[world + 1, world + 2, world + 3] &&
      rt.trace.all (·.name == `external)
  | _ => false

#guard threeCalls 0
#guard threeCalls 117

end FirTalos.HostedSteps
