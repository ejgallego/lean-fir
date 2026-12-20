import FirBlueprint.Targets.RootedPaidAdvance
import FirBlueprint.Targets.ExternalSiteCurrent
import FirBlueprint.Targets.NamedEvidence

/-! Derive call-site evidence from the generated rows and carry the
postcondition of a paid binding through return and export. -/

set_option autoImplicit false

open private executeStep_source_return from FirTalos.Correctness.Program

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {physical : StructuredWasmState Host} {reserve cost : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}

/-! ### Separating static compiler layout from dynamic successful response -/

/-- Advance a paid external binding by deriving the static `ExternalCallShape`
fields directly from `Focus`'s validated compiler state via
`ExternalSite.currentRows`, separating static layout from the actual successful
response `(read, called)`. -/
theorem paidExternalAdvance_of_rows
    {name : Name} {xs : Array (LCNF.Arg .impure)} {callee : LCNF.Decl .impure}
    {vs : Array Value} {resp : ExternalResponse} {resKind : AbiKind}
    {extra : ConcreteExternalRequest → ConcreteRuntimeState →
      ConcreteExternalResponse → Prop}
    (fap : decl.value = .fap name xs)
    (found : ctx.program.findDecl? name = some callee)
    (ext : ∃ metadata, callee.value = .extern metadata)
    (nonempty : xs.isEmpty = false)
    (resKindEq : Fir.Wasm.letValueKind decl = .ok resKind)
    (dir : ∀ r : ExternalSite.Rows ctx decl name xs callee, r.profile.directional = true)
    (read : evalArgs env xs = .ok vs)
    (called : impl.call (declarationExternalRequest callee vs) rt = .ok resp)
    (law : PaidResponseAt (declarationExternalRequest callee vs) resKind
      physical.store.host.externals impl rt resp reserve cost extra)
    (fits : cost ≤ reserve)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.let decl tail))
      (.let decl tail) reserve physical) :
    let nextRt := semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt resp
    let resumed := sourceCodeState ctx nextRt (bind env decl.fvarId resp.value) tail
    ExecSteps impl 3 (sourceCodeState ctx rt env (.let decl tail)) resumed ∧
    ∃ prefixLength last cReq cResp,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (prefixLength + 1 + 1) physical last ∧
      Focus spec impl resumed tail (reserve - cost) last ∧
      last.store.host.externals = physical.store.host.externals ∧
      cReq.name = name ∧
      cReq.paramTypes = callee.params.map (·.type) ∧
      cReq.resultType = callee.type ∧
      cReq.resultKind = resKind ∧
      last.store.host.runtime =
        physical.store.host.runtime.applyExternalResponse cReq cResp ∧
      (∃ w w',
        ConcreteRuntimeRel physical.store.host.runtime w rt ∧
        ConcreteExternalRequestRel w cReq (declarationExternalRequest callee vs) ∧
        ConcreteExternalResponseRel w w' (declarationExternalRequest callee vs)
          rt resKind cResp resp) ∧
      extra cReq physical.store.host.runtime cResp := by
  have hAligned := aligned
  obtain ⟨_, _, _, _, _, _, _, _, current, _⟩ := aligned
  obtain ⟨r⟩ := ExternalSite.currentRows current fap found ext nonempty
  have hDir := dir r
  simp only [ExternalSite.Profile.directional, ExternalSite.Rows.profile,
    Bool.and_eq_true, beq_iff_eq] at hDir
  obtain ⟨⟨hSame, hRef⟩, hResEq⟩ := hDir
  have hEmitted := r.emittedCompiled
  rw [← hSame] at hEmitted
  have hAnn := r.annotation
  rw [hResEq] at hAnn
  have hResMatch : r.result = resKind := Except.ok.inj (hAnn.symm.trans resKindEq)
  let site : ExternalCallShape ctx impl rt env decl
      (semanticExternalRuntimeAfter (declarationExternalRequest callee vs) rt resp) resp.value :=
    ⟨name, xs, _, _, _, _, hRef, vs, callee, _, resp, r.fap, nonempty, r.found, r.ext, hAnn,
      r.rawCompiled, hEmitted, read, r.sig, r.written, called, rfl, rfl⟩
  have hLawSite : PaidResponseAt (declarationExternalRequest site.declaration site.semanticArgs)
      site.resultKind physical.store.host.externals impl rt site.response reserve cost extra := by
    change PaidResponseAt (declarationExternalRequest callee vs) r.result
      physical.store.host.externals impl rt resp reserve cost extra
    rw [hResMatch]
    exact law
  have hAdv := paidExternalAdvance (extra := extra) (cost := cost) site hLawSite fits hAligned
  simpa only [site, hResMatch] using hAdv

/-! ### Continuation return and export lift preserving store predicates -/

/-- Advance a validated `Focus` at `.return id` to a rooted terminal yield,
preserving the physical store literally (`last.store = physical.store`). -/
theorem returnFocus {id : FVarId} {actual : AbiKind}
    (read : lookup env id = some val)
    (compiled : getLocal ctx id = .ok (.localGet id, actual))
    (compat : actual.leanCompatible spec.sourceResultKind = true)
    (typed : SemanticValueAtAbi spec.sourceResultKind val)
    (aligned : Focus spec impl (sourceCodeState ctx rt env (.return id))
      (.return id) reserve physical) :
    ∃ src count last witness,
      ExecSteps impl 1 (sourceCodeState ctx rt env (.return id)) src ∧
      src.runtime = rt ∧
      executeStep impl src = .done (ReturnedObservation rt val) ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) count physical last ∧
      ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
        spec.sourceResultKind witness src last ∧
      last.store = physical.store := by
  have step := executeStep_source_return impl ctx rt env id val read
  obtain ⟨_, _, _, _, _, _, _, _, related, rooted⟩ := aligned
  obtain ⟨_, _, _, path, next, nextRoot, _⟩ :=
    related.advance_returnPreciseAtRoot_of_step rfl rooted
      (.ret compiled compat (fun eq => Option.some.inj (read.symm.trans eq) ▸ typed)) step
  refine ⟨_, _, _, _, .step step (.refl _), rfl, rfl, path, .returned next nextRoot, ?_⟩
  rw [next.yielded.targetStoreEq, related.core.core.focus.targetStoreEq]

/-- Lift a rooted terminal yield obtained from `Focus` into
`ConcreteExportTerminatesWith` while preserving an arbitrary store predicate
`extra` (e.g., exact cursor displacement or literal concrete trace/world). -/
theorem terminalExport_of_rootedYield {name : String} {count : Nat}
    {src : MachineState} {last : StructuredWasmState Host}
    {witness : RefinementWitness} {params : List Wasm.Value}
    {extra : Wasm.Store Host → Prop}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (arity : params.length = spec.targetFunction.numParams)
    (runtimeEq : src.runtime = after)
    (done : executeStep impl src = .done (ReturnedObservation after val))
    (targetPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (concreteStructuredFunctionEntry spec.targetFunction st params) last)
    (terminal : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program sym target hosts impl
      spec.sourceResultKind witness src last)
    (hExtra : extra last.store) :
    src.control = .yielded val ∧ src.frames = [] ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
        (fun final values =>
          RefinedReturnPost after val spec.sourceResultKind [] final values ∧ extra final) := by
  obtain ⟨control, empty, _⟩ := sourceExecReturned_terminal done
    (show (ReturnedObservation after val).outcome = .returned val from rfl)
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  have entryPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (StructuredWasmState.functionEntry spec.targetFunction st (params ++ [])) last := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← arity, List.take_length] using targetPath
  obtain ⟨_, suffix⟩ := yielded.finitePath_halted frames empty
  obtain ⟨bound, runs⟩ := StructuredWasmStep.finitePath_run_of_adapt
    spec.adapted spec.notImport spec.targetFunctionFound (entryPath.trans suffix)
  cases runtimeEq
  refine ⟨control, empty, spec.targetFunctionIndex, spec.exported, bound, fun fuel enough => ?_⟩
  refine ⟨_, _, ?_, yielded.refinedReturnPost [], ?_⟩
  · simpa only [spec.singleResult, List.take_succ_cons, List.take_zero,
      List.append_nil, ← arity, List.drop_length] using runs fuel enough
  · rw [← yielded.targetStoreEq]
    exact hExtra

end FirBlueprint.Targets.Rooted
