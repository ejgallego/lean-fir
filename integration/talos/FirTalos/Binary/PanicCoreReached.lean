module

public import FirTalos.Binary.PanicCoreOperation
public import FirTalos.Binary.SourceUnreachable
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.Binary.SourceUnreachable
import all FirTalos.HostedBalancedRC
import all FirTalos.HostedContinuation
import all FirTalos.HostedGeneralExternalCall

/-! Source justification at a compiled direct reporting call. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.Linking.Headroom
open private body_of_fault before_unreach from FirTalos.Binary.SourceUnreachable
open private split_program from FirTalos.HostedContinuation
open private external_preInvoke_or_fault externalImport_at_callIndex
  externalTypes_signature_params_list boundVals_eq_extArgs noFail_reportPanic noFail_observe
  from FirTalos.HostedGeneralExternalCall
open private NoFail noFail_pure noFail_bind noFail_checkedValue noFail_arrayMapM noFail_ensure
  from FirTalos.HostedBalancedRC

/-- The extra check is local to the next imported reporting call. -/
def Justified (mod : Spec.Module) (sm : Fir.Wasm.Module) (m : Wasm.Module)
    (s : StructuredWasmState Host) (budget : ReportBudget := unbounded) : Prop :=
  ∀ {ls l rest imp}, s.control = .running ls (.call l :: rest) → m.imports[l]? = some imp →
    reportSlot sm l → ReportArgs mod (ClosureTables.ofModule sm) s.store
      (ls.values.take imp.params.length).reverse budget


private theorem no_failure {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    {oracle : Spec.ExternalOracle .bits32} (panic : Spec.isPanicCore q.name q.attr = true) :
    NoFail (Spec.external oracle q rt) := by
  unfold Spec.external Spec.ask
  simp only [panic, ↓reduceIte]
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  cases reported : Spec.reportPanic q rt with
  | error err =>
    cases err with
    | invalid => intro why bad; cases bad
    | failure w => exact False.elim (noFail_reportPanic q rt w reported)
  | ok rep =>
    obtain ⟨v, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, rfl⟩ :=
      reportPanic_success_inv q rt rep reported
    simp only [Bind.bind, Except.bind]
    refine noFail_bind (noFail_checkedValue _ _) fun value => ?_
    refine noFail_bind (noFail_ensure _ _) fun _ => ?_
    split
    · refine noFail_bind (noFail_ensure _ _) fun _ => ?_
      exact noFail_bind (noFail_arrayMapM (noFail_observe rt.heap) q.args) fun _ =>
        noFail_bind (noFail_observe h value) fun _ => noFail_pure _
    · exact noFail_bind (noFail_arrayMapM (noFail_observe rt.heap) q.args) fun _ =>
        noFail_bind (noFail_observe h value) fun _ => noFail_pure _

/-- At the end of argument evaluation the actual target call passes the
observing guard on runs that are safe or end in explicit unreach. A small
run also passes the bounded guard. -/
theorem justified_direct
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {hosts : FirTalos.Concrete.ResolvedHosts} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop} {guard : FirTalos.Concrete.CallGuard}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap} {initial : StructuredWasmState Host}
    (checked : Spec.checkModule .bits32 mod)
    (imports : ExternalImportMap mod art)
    (st : SimStateRel mod entry art (ClosureTables.ofModule art.symbolic) hosts hostedServices
      oracle tgt caches closureCands CustomFrame budgetGuard input init am0 initial (.lists guard))
    {d : LCNF.LetDecl .impure} {args : Array Spec.Arg} {tail : Spec.Code}
    {decl : Spec.Decl} {attr : ExternAttrData}
    (body : st.body = .let d tail) (val : d.value = .fap panicFunction.name args)
    (nonempty : args.isEmpty = false)
    (found : mod.program.findDecl? panicFunction.name = some decl)
    (external : decl.value = .extern attr)
    (panic : Spec.isPanicCore panicFunction.name attr = true)
    (erased : ∀ (i : Nat) p a, decl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased)
    (safe : (∀ n t, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n ≠ .inl (.goesWrong t)) ∨
      StopsAtUnreach mod oracle (Spec.start mod entry input.args input.rt)) :
    ∃ x ls l rest imp,
      atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
        art.adapted.wasmModule hosts.env) initial (st.time + decl.params.size) = .inr x ∧
      x.control = .running ls (.call l :: rest) ∧ art.adapted.wasmModule.imports[l]? = some imp ∧
      reportSlot art.symbolic l ∧
      Justified mod art.symbolic art.adapted.wasmModule x ∧
      (SmallRun mod oracle entry input →
        Justified mod art.symbolic art.adapted.wasmModule x (withinRoom mod)) := by
  have src := st.sourceAt
  rw [body] at src
  rcases external_preInvoke_or_fault src val nonempty found external with
    ⟨ty, raw, env, result, values, _, rawEq, _, bind, ret, _, load, atCall, invoke⟩ |
    ⟨k, fault, origin⟩
  case inr =>
    rcases safe with ok | ⟨_, _, _, _, _, stop⟩
    · exact (ok _ _ fault).elim
    · cases body_of_fault stop src fault origin
  let q : Spec.Request .bits32 :=
    ⟨panicFunction.name, decl.params, result, values, (mod.metaOf panicFunction.name).publicIO,
      attr, (mod.metaOf panicFunction.name).resultMode⟩
  have sent : Spec.Dispatched mod panicFunction.name raw q :=
    ⟨rfl, decl, found, external, rfl, ret, rfl, rfl, env, bind, load⟩
  obtain ⟨nextRt, v, run⟩ : ∃ rt v, Spec.external oracle q st.rt = .ok (rt, v) := by
    cases run : Spec.external oracle q st.rt with
    | ok pair => exact ⟨pair.1, pair.2, rfl⟩
    | error err =>
      cases err with
      | failure why => exact (no_failure panic why run).elim
      | invalid =>
        have wrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) = .inl (.goesWrong st.rt.trace) := by
          rw [Spec.atTime, atCall]
          exact invoke _ run
        rcases safe with ok | ⟨_, _, _, _, _, stop⟩
        · exact (ok _ _ wrong).elim
        · cases before_unreach stop atCall wrong
  have next : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (st.n + 2) =
      .inr ⟨.ret v q.resultMode, .bind st.sc d.fvarId ty tail :: st.sFrames, nextRt⟩ := by
    rw [Spec.atTime, atCall]
    exact invoke _ run
  have comp := st.compiled
  rw [body] at comp
  obtain ⟨decl', _, _, _, found', argsComp, _, code⟩ := directCall_lowered val nonempty comp
  cases Option.some.inj (found.symm.trans found')
  have emitted := st.emitted
  rw [code, List.append_assoc] at emitted
  obtain ⟨argProg, _, argsEmit, afterEmit, prog⟩ := split_program emitted
  obtain ⟨callProg, restProg, callEmit, _, after⟩ := split_program afterEmit
  obtain ⟨l, dest, idx, rfl⟩ : ∃ l dest,
      callIndex? art.symbolic (.declaration panicFunction.name) = some l ∧
      callProg = [.call l, .localSet dest] := by
    simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at callEmit
    cases hi : callIndex? art.symbolic (.declaration panicFunction.name) with
    | none => simp [hi, throw] at callEmit
    | some l =>
      cases hd : findFVar? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId with
      | none => simp [hi, hd, throw] at callEmit
      | some dest =>
        simp only [hi, hd, Except.ok.injEq] at callEmit
        exact ⟨l, dest, rfl, callEmit.symm⟩
  obtain ⟨_, row, slot, key, types⟩ := imports _ _ _ found external
  obtain ⟨rfl, ⟨_, types', sig⟩, _⟩ :=
    externalImport_at_callIndex (fn := st.fn) (checkLabels := st.checkLabels)
      (adapt_source_valid art.adaptedFromSource) slot key idx
  rw [Option.some.inj (types'.symm.trans types)] at sig
  obtain ⟨_, size, _⟩ := externalTypes_signature_params_list (ps := decl.params.toList)
    (isPanic := Spec.isPanicCore panicFunction.name attr) (resExpr := decl.type) (sig := row.signature)
    (by simpa using sig)
  have imported : art.adapted.wasmModule.imports[l]? = some (importDecl row) := by
    rw [(Linker.rows art.adaptedFromSource).imports, List.getElem?_map, Array.getElem?_toList, slot]
    rfl
  have target : atTime (returnMachine (readInstance art init) (hostedServices.trap tgt)
      art.adapted.wasmModule hosts.env) initial st.time =
      .inr ⟨st.store, .running st.ls
        (argProg ++ ([.call l, .localSet dest] ++ restProg ++ st.outer)), st.curLabels ++ st.restWasm⟩ := by
    simpa [prog, after, List.append_assoc] using st.targetAt
  obtain ⟨cs, bound, len, boundLen, shape, rel, reached⟩ :=
    directCall_eval_args_general argsComp argsEmit st.image st.emptyStack rawEq bind erased target
  have canonical := boundVals_eq_extArgs boundLen (checkedModule_declarationParams_nodup checked found)
    shape load
  have related : TraceRel (SpecValueRel st.am) cs.toArray q.args := by
    change TraceRel _ _ values
    rw [canonical]
    exact rel
  have stack : ((cs.map fun c => physicalOfLane c.toLaneValue).reverse.take
      (importDecl row).params.length).reverse = cs.map (fun c => physicalOfLane c.toLaneValue) := by
    rw [List.take_of_length_le (by simp [importDecl, size, len]), List.reverse_reverse]
  refine ⟨_, _, _, _, _, reached, rfl, imported, ⟨row, slot, key⟩, ?_, ?_⟩
  · intro ls i rest imp call hit _
    cases call
    cases Option.some.inj (imported.symm.trans hit)
    simp only [stack]
    exact ⟨raw, q, oracle, st.rt, nextRt, v, guard, st.am, cs, sent, run, st.heapRel, related, rfl, trivial⟩
  · intro small ls i rest imp call hit _
    cases call
    cases Option.some.inj (imported.symm.trans hit)
    simp only [stack]
    exact ReportArgs.of_small sent run st.heapRel related st.traceRel small next rfl

end FirTalos.Binary.PanicCoreService
