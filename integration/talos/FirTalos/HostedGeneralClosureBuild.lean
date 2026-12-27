import Batteries.Tactic.OpenPrivate
import FirTalos.HostedClosurePap
import FirTalos.HostedGeneralSimulation
import FirTalos.HostedResetReuseExec

/-!
# Building a closure in the general simulation

One step of `SimStateRel` at `let d := f raw` with too few arguments for `f`.
The step works for every compiled module, with both kinds of hosts, at any
call depth and after any trace. The state relation needs two more facts about
the host (`ClosureFacts`): the function table is the one of the module, and no
arguments of an earlier closure call are pending. The step keeps both.
-/

set_option autoImplicit false
namespace FirTalos.HostedSteps
open Fir.Compiler.Primitives (MemRel)
open FirTalos.HostedReuse (pap_ends)
open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace
open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open private PersistentPreserved persistentPreserved_trans NoFail noFail_pure noFail_bind noFail_need noFail_ensure
  noFail_continueLet noFail_scopeArg noFail_arrayMapM from FirTalos.HostedBalancedRC
open private check_let_tail_dc' letValueKind_of_matchesType from FirTalos.HostedDirectCallContract
open private noFail_bindParams from FirTalos.HostedResetReuseExec
open private binderNamesUnique_let_step progress_of_runCode_or_fault from FirTalos.HostedGeneralSimulation

variable {mod : Spec.Module} {entry : Name} {art : HostedArtifact} {tables : ClosureTables}
  {hosts : FirTalos.Concrete.ResolvedHosts} {services : HostServices} {oracle : Spec.ExternalOracle .bits32}
  {tgt : TargetOracle} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
  {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
  {budgetGuard : Prop} {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
  {initial : StructuredWasmState Host} {reuse : FirTalos.Concrete.Hosting}

/-- What a state needs besides `SimStateRel` when the program has closures. -/
structure ClosureFacts (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
    budgetGuard input init am0 initial reuse) : Prop where
  idle : st.store.host.closureRemaining = 0
  dispatch : st.store.host.closureDispatch = tables.dispatch

/-- One step that keeps these facts. -/
def Stepped (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame
    budgetGuard input init am0 initial reuse) : Prop :=
  ∃ out : GeneralStepOutcome st, match out with
    | .next st' _ _ _ => ClosureFacts st'
    | _ => True

theorem checkInstructions_partialApply_push_labels {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {checkLabels : List Fir.Wasm.LabelTarget} {f : Name} {arity fixed : Nat} {raw : Array Spec.Arg}
    {kinds : Array AbiKind} {result : AbiKind} (size : kinds.size = raw.size) :
    ∀ (s : OperandStack) (flow : Flow),
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some s)
        ((raw.map operand).toList ++ [.call (.runtime (.partialApply f arity fixed kinds result))]) = .ok flow →
      ∃ k, flow.fallthrough = some (s ++ [k]) ∧ k = result := by
  intro s flow ok
  have loads : ∀ i ∈ (raw.map operand).toList, DeclArgInst i := by
    intro i mem
    rw [Array.toList_map] at mem
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    cases a with
    | erased => exact .erased
    | fvar y => exact .localGet y
    | type _ h => nomatch h
  rw [checkInstructions_append] at ok
  obtain ⟨before, okArgs, ok⟩ := bind_success ok
  obtain ⟨after, okCall, eq⟩ := bind_success ok
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  obtain ⟨ks, len, falls⟩ := checkInstructions_declArgs_push loads s before okArgs
  rw [falls] at okCall
  have sig := checkInstructions_runtimeCall_sig_labels okCall
  have fall := (checkInstructions_call_exact_result_labels sig (kRes := result) (by rfl) okCall).1
  have len' : ks.length = kinds.size := by simpa [size] using len
  refine ⟨result, ?_, rfl⟩
  rw [← eq]
  simpa [RuntimeOp.signature, List.length_append, len', Nat.add_sub_cancel, List.take_left] using fall

/-- **Building a closure.** At `let d := f raw` the simulation makes one step: the closure is
allocated and bound, or the source faults, or the address space has no room and the source needs
more than the budget. -/
theorem general_step_pap (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (tablesEq : tables = .ofModule art.symbolic) (known : ClosuresResolve art.symbolic)
    (customFrameMono : ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands CustomFrame budgetGuard input
      init am0 initial reuse)
    (facts : ClosureFacts st) {d : LCNF.LetDecl .impure} {tail : Spec.Code} {f : Name} {raw : Array Spec.Arg}
    (hBody : st.body = .let d tail) (hVal : d.value = .pap f raw) : Stepped st := by
  subst tablesEq
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  have hComp := st.compiled; rw [hBody] at hComp
  have hHyg := st.hygiene; rw [hBody] at hHyg; simp only [ImpureHygiene.codeBinders] at hHyg
  obtain ⟨hFreshD, hTailHyg⟩ := binderNamesUnique_let_step hHyg
  have hEnvExtD : ∀ v, EnvExtends st.sc.env (Spec.boundScope st.sc d.fvarId v).env :=
    fun v => EnvExtends.cons_fresh fun p hp => hFreshD p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
  obtain ⟨tDecl, g', hTyDecl, _, hChkRest⟩ := check_let_tail_dc' hChk0
  have hProg : (∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code st.sc (.let d tail), st.sFrames, st.rt⟩ = .inr next) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inl (.goesWrong st.rt.trace) := by
    apply progress_of_runCode_or_fault hSrcAt
    simp only [Spec.runCode]; unfold Spec.evalLet; rw [hVal]
    exact noFail_bind (noFail_need _) fun _ => noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_ensure _ _) fun _ => noFail_bind (noFail_arrayMapM (noFail_scopeArg st.sc) raw) fun _ =>
      noFail_bind noFail_bindParams fun _ => noFail_bind (noFail_pure _) fun _ => noFail_continueLet _ _ _ _ _ _
  rcases hProg with ⟨next, hStep⟩ | hFault
  case inr => exact ⟨.sourceFault (st.n + 1) st.rt.trace hFault rfl, trivial⟩
  obtain ⟨arity, kinds, kResult, restCode, last, hKind, hSize, hCodeEq, compiledRest, emittedRest, ends⟩ :=
    pap_ends hVal rfl hStep hComp st.emitted st.image art.adaptedFromSource resolved known facts.dispatch st.descriptors
      st.heapRel st.targetAt
  rcases ends with
    ⟨v, out, mem, am', nextEq, ⟨obj, hvObj⟩, hMatch, persStep, ext, postHeap, keepCharge, ⟨img'⟩, stackEq, later⟩ |
    ⟨failAt, witness, cut, noRoom, idxEq, classified, live, stopped⟩
  · have hVal0 := st.validated; rw [hCodeEq] at hVal0
    obtain ⟨kP, ky, flowRest, hKpEq, hFindY, hCompatY, hValRest, hBrSub⟩ :=
      checkInstructions_let_rest_kind_labels st.nodup (checkInstructions_partialApply_push_labels hSize) hVal0
    subst kP
    have hLVK : Fir.Wasm.checkedAbiKind d.type = .ok kResult := by simpa [Fir.Wasm.letValueKind, hVal] using hKind
    have hValKResult : ValueMatchesKind kResult v := by
      have hM := hMatch tDecl hTyDecl
      have hEr : tDecl ≠ .erased := by rintro rfl; rw [hvObj] at hM; cases obj <;> cases hM
      have hNotVoid : tDecl ≠ .void := by rintro rfl; rw [hvObj] at hM; cases obj <;> cases hM
      exact letValueKind_of_matchesType hLVK hTyDecl hNotVoid hEr hM
    have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
        ValueMatchesKind k' v := by
      intro k' hk'; rw [hFindY] at hk'; cases hk'
      exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp hValKResult
    have hAtNext : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) =
        .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, { st.rt with heap := next.rt.heap }⟩ := by
      rw [Spec.atTime, hSrcAt]; dsimp only; rw [hStep, nextEq]
    exact ⟨.next
      { st with
        n := st.n + 1, time := st.time + (raw.size + 2)
        sc := Spec.boundScope st.sc d.fvarId v, body := tail
        rt := { st.rt with heap := next.rt.heap }
        am := am', store := replaceHeap st.store mem, ls := out
        code := restCode, prog := last, curFlow := flowRest
        bodySub := .letTail (hBody ▸ st.bodySub)
        checkCode := ⟨g', hChkRest⟩, compiled := compiledRest, emitted := emittedRest
        validated := hValRest, image := img', emptyStack := stackEq.trans st.emptyStack
        kindSound := KindSound.bind st.kindSound hValKy
        hygiene := by simpa [Spec.boundScope] using hTailHyg
        labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv (hEnvExtD v)
        stackRel := st.stackRel.mono customFrameMono ext
        sourceAt := hAtNext
        cachesRel := st.cachesRel.replaceHeap ext _
        genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans persStep hP)
        amExt := st.amExt.trans ext, heapRel := postHeap, ready := rfl
        chargeKeep := fun hG {extra} b => keepCharge (traceBytes st.rt.trace + extra) (st.chargeKeep hG b)
        targetAt := later }
      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega)), ⟨facts.idle, facts.dispatch⟩⟩
  · refine ⟨.exhaustion failAt witness cut ?_ idxEq classified live stopped, trivial⟩
    intro hG extra hWithin room hSmall
    have hNextAtOracle : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (st.n + 1) = .inr next := by
      rw [Spec.atTime, hSrcAt]; exact hStep
    have hSmallBound := hSmall (st.n + 1) next hNextAtOracle
    have hTrSame : next.rt.trace = st.rt.trace := FirTalos.HostedReuse.pap_trace hVal hStep
    rw [hTrSame] at hSmallBound
    exact noRoom (traceBytes st.rt.trace + extra) (st.chargeKeep hG hWithin) (by omega)

end FirTalos.HostedSteps
