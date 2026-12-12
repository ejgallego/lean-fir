import FirBlueprint.Targets.UnifiedScalarFlowExhaustion

/-! A successful call can feed another invocation on the same store.
Preserve the exact cursor and the full execution state for the next call. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

open FirTalos
open private declarationAbi from FirBlueprint.Targets.UnifiedFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family

open UnboxFrame.Entry (bytes)

theorem RoundPath.returns {p entry sym target hosts decl body env rt cost prior cursor
    w st inputs physical kinds v}
    (src : UnifiedProgram p entry)
    (lowered : lowerSupported p = .ok sym) (adapted : FirTalos.adapt sym = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sym = .ok hosts)
    (found : p.findDecl? entry = some decl) (source : decl.value = .code body)
    (params : declarationParameterKinds? p decl = some kinds)
    (bound : bindParams decl.params inputs = .ok env)
    (args : ConstructorArgumentsRelated w kinds.toList physical inputs.toList)
    (state : ExecutionState unifiedProvider rt st w cost)
    (boundary : st.host.runtime.heap.heapCursor + cost = cursor)
    (path : RoundPath p rt env body cost prior (some v)) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString st physical.reverse
      (fun last results => last.host.runtime.heap.heapCursor = cursor ∧
        ∃ word t k, results = [word] ∧ ExecutionState unifiedProvider prior last t 0 ∧
          PhysicalValueRel t k word v) := by
  have name : decl.name = entry := beq_iff_eq.mp (Array.find?_some
    (p := fun d : LCNF.Decl .impure => d.name == entry) found)
  subst entry
  obtain ⟨_, abi⟩ := declarationAbi src (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found))
  obtain ⟨_, _, root, _, _⟩ := ConcreteSupportedExport.exists_ofSupportedPipeline
    ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp src.supported)
      lowered adapted resolved found source abi
  let caller : Context := {program := p, localKinds := [], cachedDeclarations := cachedDeclarationNames p}
  obtain ⟨_, fn, _, ⟨row⟩⟩ := ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
    (caller := caller) rfl rfl src.namesUnique lowered adapted found source abi
  obtain ⟨scope, ready⟩ := PreparedBody.entry src (row.toSupportedFunction root)
  obtain ⟨frame, size⟩ := generatedEntryFrame row params bound args
  have run := path.wp src root (by simp) row.contextProgram ready row.localsAligned row.bodyAdapted
    state frame boundary (functionTerminal sym fn)
  rw [← row.targetBodyEq] at run
  refine ⟨_, row.canonicalExport src.namesUnique lowered adapted, ?_⟩
  apply terminatesWith_of_wp_body_at row.notImport row.targetFunctionFound
  have arity : row.targetFunction.numParams = physical.reverse.length := by simpa using size
  rw [arity, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ run
  intro r post
  cases r <;> try contradiction
  case Return last values =>
    rcases values with _ | ⟨word, _ | rest⟩ <;> try contradiction
    obtain ⟨endAt, t, k, st', repr⟩ := post
    exact ⟨endAt, word, t, k, by simp [row.singleResult, arity], st', repr⟩

def call? (c : UnifiedCompilation) (st : Wasm.Store Host) (x : BoxedScalar) :
    Option (Wasm.Result Host) := do
  let idx ← c.target.wasmModule.findExport entry.toString
  return Wasm.run 1 c.target.wasmModule idx st [physicalOfLane x.lane] c.hosts.env

variable {x : BoxedScalar} {rounds : List (List Nat)} {c : UnifiedCompilation}
    {st : Wasm.Store Host} {rt : RuntimeState} {w : RefinementWitness}

theorem paid_call (allowed : Allowed x.kind)
    (checked : checkUnifiedCompilation (program x.kind rounds) = .ok c)
    (state : ExecutionState unifiedProvider rt st w (rounds.length * bytes x))
    (safe : x.kind ≠ .uint64 ∨ Fits rounds) :
    ∃ last w', call? c st x = some (.Success [physicalOfLane x.lane] last) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + rounds.length * bytes x ∧
      ExecutionState unifiedProvider (after x rt rounds) last w' 0 := by
  have src := admitted allowed rounds
  obtain ⟨_, _, _, _, sym, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly src
  have eq : checkUnifiedCompilation (program x.kind rounds) = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lowered, adapted, resolved, Except.mapError, Bind.bind, Except.bind]
    rfl
  cases Except.ok.inj (checked.symm.trans eq)
  let env := bind [] (scalarId rounds.length) x.semanticValue
  have bound : bindParams (declaration x.kind rounds).params #[x.semanticValue] = .ok env := rfl
  have args : ConstructorArgumentsRelated w #[x.kind.abiKind].toList
      [physicalOfLane x.lane] #[x.semanticValue].toList :=
    .cons (physicalOfLane_related (x.valueRel _)) .nil
  have path := round_path (rt := rt) (env := env) (program x.kind rounds) allowed rounds []
    (by rw [List.append_nil]; exact lookup_bind_self ..) ((safe_iff allowed).mpr safe) (by simp)
  rw [List.append_nil] at path
  obtain ⟨idx, exported, limit, runs⟩ := RoundPath.returns
    (decl := declaration x.kind rounds) (body := body x.kind rounds)
    src lowered adapted resolved rfl rfl (signature allowed rounds).1 bound args state rfl path
  obtain ⟨j, ex, depth⟩ := (shallow x.kind rounds).depth (decl := declaration x.kind rounds)
    src rfl rfl checked
  obtain rfl := Option.some.inj (exported.symm.trans ex)
  obtain ⟨vals, last, ran, move, word, w', k, rfl, post, repr⟩ :=
    runs (limit+1) (Nat.le_succ _)
  rw [(UnboxFrame.Entry.precise repr).2, (depth _ _ _ limit).1] at ran
  refine ⟨last, w', ?_, move, post⟩
  simp only [call?, exported, Bind.bind, Option.bind, Pure.pure]
  exact congrArg some ran


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow.Family
