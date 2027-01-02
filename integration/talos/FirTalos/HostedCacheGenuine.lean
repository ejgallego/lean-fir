module

public import FirTalos.HostedGeneralResultType
public import FirTalos.HostedInitializerRows
public import FirTalos.HostedCacheKind
public import FirTalos.HostedInstanceStart
import all FirTalos.HostedGeneralResultType
import all FirTalos.HostedBalancedRC

/-!
# Types of genuine cache values

Peel off the bottom publication frame from a terminating initializer.
The retained value passes the declaration's result check, including when
the initializer calls an external. This proof uses only the source oracle
that witnesses genuineness. The resulting instance image is independent
of the oracle chosen for a later simulation.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open private TopResultTy topResultTy_step step_strip_bottom checkedValue_idem
  from FirTalos.HostedGeneralResultType
open private spec_stopped from FirTalos.HostedBalancedRC

private theorem same_checkedValue {h k : Spec.Heap .bits32} {x y : Spec.Value .bits32}
    {ty : ImpureType} (same : Fir.Compiler.Contract.Same h k x y)
    (checked : Spec.checkedValue x ty = .ok x) :
    Spec.checkedValue y ty = .ok y := by
  have matchTy : x.matchesType ty = y.matchesType ty := by
    cases same <;> rfl
  by_cases special : (ty == .erased || ty == .void) = true
  · unfold Spec.checkedValue at checked ⊢
    simp only [special, ↓reduceIte] at checked ⊢
    have xErased : x = .erased := by
      cases guard : Spec.ensure .fir (x.loc?.isNone && x.matchesType .tobject) with
      | error err => rw [guard] at checked; cases checked
      | ok _unit =>
          rw [guard] at checked
          cases checked
          rfl
    have yErased : y = .erased := by
      cases same <;> simp_all
    subst x
    subst y
    exact checked
  · unfold Spec.checkedValue at checked ⊢
    simp only [special, Bool.false_eq_true, ↓reduceIte] at checked ⊢
    rw [← matchTy] at ⊢
    cases guard : Spec.ensure .fir (x.matchesType ty) with
    | error err => rw [guard] at checked; cases checked
    | ok _unit => simp [guard] at checked ⊢

private theorem external_checkedValue {oracle : Spec.ExternalOracle .bits32}
    {req : Spec.Request .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (success : Spec.external oracle req rt = .ok (rt', v)) :
    Spec.checkedValue v req.result = .ok v := by
  unfold Spec.external at success
  obtain ⟨_, _, success⟩ := Spec.bind_ok success
  unfold Spec.ask at success
  dsimp only at success
  split at success <;>
    (obtain ⟨reply, _, hReply⟩ := Spec.bind_ok success
     cases reply with
     | refuse _ | panic _ => cases hReply
     | ok value heap world report =>
         dsimp only at hReply
         obtain ⟨checked, hChecked, hReply⟩ := Spec.bind_ok hReply
         obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
         split at hReply
         · obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
           obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
           obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
           cases hReply
           exact checkedValue_idem hChecked
         · obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
           obtain ⟨_, _, hReply⟩ := Spec.bind_ok hReply
           cases hReply
           exact checkedValue_idem hChecked)

private theorem bottom_pop {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {fr : Spec.Frame .bits32} {v : Spec.Value .bits32} {mode : Spec.ResultMode}
    {rt : Spec.Runtime .bits32} {next : Spec.State .bits32}
    (kind : ∃ name, fr = .cache name)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v mode, [fr], rt⟩ = .inr next) :
    ∃ rt', next = ⟨.ret v mode, [], rt'⟩ := by
  have advance : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v mode, [fr], rt⟩ = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step
    assumption
  obtain ⟨name, rfl⟩ := kind
  simp only [Spec.advance] at advance
  obtain ⟨rt', _, done⟩ := Spec.bind_ok advance
  cases done
  exact ⟨rt', rfl⟩

private theorem bottom_decomp {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {fr0 : Spec.Frame .bits32} {body : Spec.Code} {ty : ImpureType}
    {rt0 : Spec.Runtime .bits32}
    (kind : ∃ name, fr0 = .cache name)
    (j : Nat) :
    ∀ sJ, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code { result := some ty } body, [fr0], rt0⟩ j = .inr sJ →
    (∃ sBase, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code { result := some ty } body, [], rt0⟩ j = .inr sBase ∧
      sJ = ⟨sBase.control, sBase.frames ++ [fr0], sBase.rt⟩) ∨
    (∃ m vMid modeMid rtMid, j = m + 1 ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.code { result := some ty } body, [], rt0⟩ m = .inr ⟨.ret vMid modeMid, [], rtMid⟩ ∧
      Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
        ⟨.ret vMid modeMid, [fr0], rtMid⟩ = .inr sJ ∧
      ∃ rt', sJ = ⟨.ret vMid modeMid, [], rt'⟩) := by
  induction j with
  | zero =>
      intro sJ at0
      cases at0
      exact .inl ⟨⟨.code { result := some ty } body, [], rt0⟩, rfl, rfl⟩
  | succ j ih =>
      intro sJ atSucc
      rw [Spec.atTime] at atSucc
      cases prev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code { result := some ty } body, [fr0], rt0⟩ j with
      | inl _ => rw [prev] at atSucc; cases atSucc
      | inr sPrev =>
          rw [prev] at atSucc
          rcases ih sPrev prev with ⟨sBase, baseAt, rfl⟩ |
            ⟨m, vMid, modeMid, rtMid, jEq, baseAt, pop, rt', rfl⟩
          · by_cases isTopRet : sBase.frames = [] ∧ ∃ vM modeM, sBase.control = .ret vM modeM
            · obtain ⟨framesEmpty, vM, modeM, controlRet⟩ := isTopRet
              rcases sBase with ⟨control, frames, rt⟩
              dsimp only at framesEmpty controlRet
              subst frames
              subst control
              dsimp only [List.nil_append] at atSucc
              obtain ⟨rt', nextEq⟩ := bottom_pop kind atSucc
              exact .inr ⟨j, vM, modeM, rt, rfl, baseAt, atSucc, rt', nextEq⟩
            · have notRet : sBase.frames ≠ [] ∨ ∀ vM modeM, sBase.control ≠ .ret vM modeM := by
                by_cases framesEmpty : sBase.frames = []
                · right
                  intro vM modeM controlRet
                  exact isTopRet ⟨framesEmpty, vM, modeM, controlRet⟩
                · exact .inl framesEmpty
              rcases sBase with ⟨control, frames, rt⟩
              dsimp only at notRet atSucc
              have stripResult : ∃ control' frames' rt',
                  sJ = ⟨control', frames' ++ [fr0], rt'⟩ ∧
                  Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
                    ⟨control, frames, rt⟩ = .inr ⟨control', frames', rt'⟩ := by
                  cases fr0 with
                  | init name initKind rest entry args =>
                      obtain ⟨name', cache⟩ := kind
                      cases cache
                  | bind scope var bindTy tail =>
                      exact step_strip_bottom (by trivial) notRet atSucc
                  | apply extra =>
                      exact step_strip_bottom (by trivial) notRet atSucc
                  | cache name => exact step_strip_bottom (by trivial) notRet atSucc
              obtain ⟨control', frames', rt', rfl, baseStep⟩ := stripResult
              exact .inl ⟨⟨control', frames', rt'⟩,
                by rw [Spec.atTime, baseAt]; exact baseStep, rfl⟩
          · unfold Spec.step Spec.advance at atSucc
            cases whole : Spec.deepLive rt'.heap.size rt'.heap vMid with
            | false => simp [whole, Spec.ensure, bind, Except.bind] at atSucc
            | true =>
            cases observed : Spec.observe rt'.heap vMid with
            | error error => cases error <;> simp [whole, Spec.ensure, observed, bind, Except.bind] at atSucc
            | ok value => simp [whole, Spec.ensure, observed, bind, Except.bind, pure, Except.pure] at atSucc

private theorem checked_terminal_after_bottom {mod : Spec.Module}
    {oracle : Spec.ExternalOracle .bits32} {fr0 : Spec.Frame .bits32}
    {body : Spec.Code} {ty : ImpureType} {rt0 rt : Spec.Runtime .bits32}
    {v : Spec.Value .bits32} {mode : Spec.ResultMode} {j : Nat}
    (kind : ∃ name, fr0 = .cache name)
    (terminal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code { result := some ty } body, [fr0], rt0⟩ j = .inr ⟨.ret v mode, [], rt⟩) :
    Spec.checkedValue v ty = .ok v := by
  rcases bottom_decomp kind j ⟨.ret v mode, [], rt⟩ terminal with
    ⟨base, baseAt, stateEq⟩ | ⟨m, mid, midMode, midRt, timeEq, baseAt, pop, afterRt, stateEq⟩
  · have impossibleFrames : [] = base.frames ++ [fr0] := congrArg Spec.State.frames stateEq
    simp at impossibleFrames
  · have midChecked : Spec.checkedValue mid ty = .ok mid := by
      have all : ∀ j s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.code { result := some ty } body, [], rt0⟩ j = .inr s → TopResultTy none ty s := by
        intro j
        induction j with
        | zero => intro s atZero; cases atZero; rfl
        | succ j ih =>
            intro s atSucc
            rw [Spec.atTime] at atSucc
            cases prev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                ⟨.code { result := some ty } body, [], rt0⟩ j with
            | inl _ => rw [prev] at atSucc; cases atSucc
            | inr prevState =>
                rw [prev] at atSucc
                exact topResultTy_step (fun _ impossible => by cases impossible) (ih prevState prev) atSucc
      exact all m ⟨.ret mid midMode, [], midRt⟩ baseAt
    cases stateEq
    exact midChecked

private theorem terminal_ret_value_after_pop {mod : Spec.Module}
    {oracle : Spec.ExternalOracle .bits32} {v out : Spec.Value .bits32}
    {mode outMode : Spec.ResultMode} {rt rtOut rtFinal : Spec.Runtime .bits32}
    {fr : Spec.Frame .bits32} {next : Spec.State .bits32} {time : Nat}
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v mode, [fr], rt⟩ = .inr next)
    (popped : next = ⟨.ret v mode, [], rtOut⟩)
    (terminal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret v mode, [fr], rt⟩ time = .inr ⟨.ret out outMode, [], rtFinal⟩) :
    out = v := by
  cases time with
  | zero =>
      simp [Spec.atTime] at terminal
  | succ tail =>
      have atOne : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
          ⟨.ret v mode, [fr], rt⟩ 1 = .inr next := by
        simp [Spec.atTime, step]
      cases tail with
      | zero =>
          simp [Spec.atTime, step, popped] at terminal
          rcases terminal with ⟨⟨valueEq, _modeEq⟩, _runtimeEq⟩
          exact valueEq.symm
      | succ rest =>
          have stops : ∃ outc,
              Spec.step mod (Spec.stickyRcPolicy .bits32) oracle next = .inl outc := by
            cases whole : Spec.deepLive rtOut.heap.size rtOut.heap v with
            | false => exact ⟨.goesWrong rtOut.trace,
                by simp [Spec.step, Spec.advance, popped, whole, Spec.ensure, bind, Except.bind]⟩
            | true =>
            cases observe : Spec.observe rtOut.heap v with
            | error error =>
                cases error with
                | invalid => exact ⟨.goesWrong rtOut.trace, by simp [Spec.step, Spec.advance, popped, whole, Spec.ensure, observe, bind, Except.bind]⟩
                | failure why => exact ⟨.definedFail rtOut.trace rtOut.world why,
                    by simp [Spec.step, Spec.advance, popped, whole, Spec.ensure, observe, bind, Except.bind]⟩
            | ok value => exact ⟨.terminates rtOut.trace rtOut.world value,
                by simp [Spec.step, Spec.advance, popped, whole, Spec.ensure, observe, bind, Except.bind, pure, Except.pure]⟩
          obtain ⟨outc, stop⟩ := stops
          have atTwo : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.ret v mode, [fr], rt⟩ 2 = .inl outc := by
            simp [Spec.atTime, step, stop]
          have atTail := spec_stopped atTwo (by omega : 2 ≤ Nat.succ (Nat.succ rest))
          rw [terminal] at atTail
          cases atTail

private theorem params_empty_of_bindParams {params : Array Spec.Param}
    {env : Spec.Env .bits32}
    (success : Spec.bindParams [] params #[] = .ok env) : params = #[] := by
  have sizeZero : params.size = 0 := by
    by_contra nonzero
    have sizeNe : (params.size == 0) = false := by
      simp [nonzero]
    simp [Spec.bindParams, Spec.ensure, sizeNe, bind, Except.bind] at success
  exact Array.eq_empty_of_size_eq_zero sizeZero

private theorem ground_frame_enter_step
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {policy : Spec.ExclusivityPolicy .bits32} {rt : Spec.Runtime .bits32}
    {name : Name} {decl : Spec.Decl} {ty : ImpureType} {body : Spec.Code}
    {frame : Spec.Frame .bits32}
    (plan : Spec.GroundFrame mod rt name frame)
    (found : mod.program.findDecl? name = some decl)
    (params : decl.params = #[])
    (typeAtDecl : ImpureType.ofExpr? decl.type = some ty)
    (code : decl.value = .code body) :
    Spec.step mod policy oracle ⟨.call name #[], [], rt⟩ =
      .inr ⟨.code { result := some ty } body, [frame], rt⟩ := by
  have entered := plan.enter (p := policy) (o := oracle) (fr := [])
    found params typeAtDecl code
  unfold Spec.step
  rw [entered]

private theorem ret_frame_step_succeeds
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {value : Spec.Value .bits32} {mode : Spec.ResultMode}
    {rt : Spec.Runtime .bits32} {frame : Spec.Frame .bits32}
    {time : Nat} {outValue : Spec.Value .bits32} {outMode : Spec.ResultMode}
    {outRt : Spec.Runtime .bits32}
    (terminal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret value mode, [frame], rt⟩ time = .inr ⟨.ret outValue outMode, [], outRt⟩) :
    ∃ next, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret value mode, [frame], rt⟩ = .inr next := by
  cases nextStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret value mode, [frame], rt⟩ with
  | inr next => exact ⟨next, rfl⟩
  | inl outcome =>
      cases time with
      | zero => simp [Spec.atTime] at terminal
      | succ more =>
          have atOne : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.ret value mode, [frame], rt⟩ 1 = .inl outcome := by
            simp [Spec.atTime, nextStep]
          have stopped := spec_stopped atOne (by omega : 1 ≤ more + 1)
          rw [terminal] at stopped
          cases stopped

private theorem ret_frame_checkedValue
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {value outValue : Spec.Value .bits32} {mode outMode : Spec.ResultMode}
    {rt rtFinal : Spec.Runtime .bits32} {frame : Spec.Frame .bits32}
    {time : Nat} {ty : ImpureType}
    (kind : ∃ name, frame = .cache name)
    (typed : Spec.checkedValue value ty = .ok value)
    (terminal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.ret value mode, [frame], rt⟩ time = .inr ⟨.ret outValue outMode, [], rtFinal⟩) :
    Spec.checkedValue outValue ty = .ok outValue := by
  obtain ⟨next, step⟩ := ret_frame_step_succeeds terminal
  obtain ⟨_, popped⟩ := bottom_pop kind step
  have returnedEq := terminal_ret_value_after_pop step popped terminal
  simpa [returnedEq] using typed

private theorem ground_frame_code_checkedValue
    {mod : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {rt : Spec.Runtime .bits32} {name : Name} {decl : Spec.Decl}
    {ty : ImpureType} {body : Spec.Code} {frame : Spec.Frame .bits32}
    {s1 : Spec.State .bits32} {outValue : Spec.Value .bits32}
    {outMode : Spec.ResultMode} {outRt : Spec.Runtime .bits32} {time : Nat}
    (plan : Spec.GroundFrame mod rt name frame)
    (kind : ∃ cacheName, frame = .cache cacheName)
    (callStep : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.call name #[], [], rt⟩ = .inr s1)
    (found : mod.program.findDecl? name = some decl)
    (params : decl.params = #[])
    (typeAtDecl : ImpureType.ofExpr? decl.type = some ty)
    (code : decl.value = .code body)
    (terminal : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle s1 time =
      .inr ⟨.ret outValue outMode, [], outRt⟩) :
    Spec.checkedValue outValue ty = .ok outValue := by
  have entered := ground_frame_enter_step (policy := Spec.stickyRcPolicy .bits32)
    (oracle := oracle) plan found params typeAtDecl code
  have stateEq : s1 = ⟨.code { result := some ty } body, [frame], rt⟩ := by
    have both := callStep.symm.trans entered
    injection both with stateEq
  subst s1
  exact checked_terminal_after_bottom kind terminal

theorem genuine_checkedValue {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
    {h : Spec.Heap .bits32} {n : Name} {v : Spec.Value .bits32}
    {d : Spec.Decl} {ty : ImpureType}
    (initEmpty : m.initOrder = [])
    (found : m.program.findDecl? n = some d)
    (declType : ImpureType.ofExpr? d.type = some ty)
    (genuine : Genuine m src h n v) :
    Spec.checkedValue v ty = .ok v := by
  cases genuine with
  | run lookupNone _heapWF _caches source same =>
  rename_i rt0 roots0 trace0 world0 result0
  unfold SourceBehaves at source
  rcases source with ⟨_, raw, _runs, ending⟩
  cases raw with
  | terminates trace world _observedResult =>
      rcases ending with ⟨time, returned, mode, final, atFinal, terminalStep, outputEq⟩
      cases outputEq
      have sameFinal : Same final.heap h returned v := by
        exact same
      have startEq : Spec.start m n #[] rt0 =
          ⟨.initialize [] n #[], [], rt0⟩ := by
        simp [Spec.start, initEmpty]
      have atStart := atFinal
      rw [startEq] at atStart
      have initShift : ∀ j, Spec.atTime m (Spec.stickyRcPolicy .bits32) src
          ⟨.initialize [] n #[], [], rt0⟩ (j + 1) =
          Spec.atTime m (Spec.stickyRcPolicy .bits32) src
          ⟨.call n #[], [], rt0⟩ j := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Spec.atTime, ih, Spec.atTime]
      cases time with
      | zero => simp [Spec.atTime] at atStart
      | succ rest =>
          rw [initShift rest] at atStart
          cases rest with
          | zero => simp [Spec.atTime] at atStart
          | succ rest' =>
              have atCall := atStart
              have callStep : ∃ s1, Spec.step m (Spec.stickyRcPolicy .bits32) src
                  ⟨.call n #[], [], rt0⟩ = .inr s1 := by
                cases hStep : Spec.step m (Spec.stickyRcPolicy .bits32) src
                    ⟨.call n #[], [], rt0⟩ with
                | inr s1 => exact ⟨s1, rfl⟩
                | inl outcome =>
                    have atOne : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
                        ⟨.call n #[], [], rt0⟩ 1 = .inl outcome := by
                      simp [Spec.atTime, hStep]
                    have stopped := spec_stopped atOne (by omega : 1 ≤ rest' + 1)
                    rw [atCall] at stopped
                    cases stopped
              obtain ⟨s1, callStep⟩ := callStep
              have callShift : ∀ j s1,
                  Spec.step m (Spec.stickyRcPolicy .bits32) src ⟨.call n #[], [], rt0⟩ = .inr s1 →
                  Spec.atTime m (Spec.stickyRcPolicy .bits32) src ⟨.call n #[], [], rt0⟩ (j + 1) =
                    Spec.atTime m (Spec.stickyRcPolicy .bits32) src s1 j := by
                intro j
                induction j with
                | zero => intro s1 step; simp [Spec.atTime, step]
                | succ j ih => intro s1 step; rw [Spec.atTime, ih s1 step, Spec.atTime]
              have atS1 : Spec.atTime m (Spec.stickyRcPolicy .bits32) src s1 rest' =
                  .inr ⟨.ret returned mode, [], final⟩ := by
                rw [← callShift rest' s1 callStep]
                exact atCall
              have callAdvance : Spec.advance m (Spec.stickyRcPolicy .bits32) src
                  ⟨.call n #[], [], rt0⟩ = .ok (.inr s1) := by
                unfold Spec.step at callStep
                split at callStep <;> cases callStep
                assumption
              simp only [Spec.advance] at callAdvance
              obtain ⟨_, invokeOk, done⟩ := Spec.bind_ok callAdvance
              cases done
              have invokeOriginal := invokeOk
              unfold Spec.invoke at invokeOk
              rw [found] at invokeOk
              obtain ⟨_, foundOk, invokeOk⟩ := Spec.bind_ok invokeOk
              cases foundOk
              obtain ⟨env, paramsOk, invokeOk⟩ := Spec.bind_ok invokeOk
              have paramsEmpty := params_empty_of_bindParams paramsOk
              rw [declType] at invokeOk
              obtain ⟨resultTy, resultOk, invokeOk⟩ := Spec.bind_ok invokeOk
              cases resultOk
              dsimp only at invokeOk
              cases initClass : (m.metaOf n).initClass with
              | simpleGround =>
                  simp only [initClass] at invokeOk
                  obtain ⟨_, _, invokeOk⟩ := Spec.bind_ok invokeOk
                  rw [lookupNone] at invokeOk
                  cases valueEq : d.value with
                  | code body =>
                      have plan : Spec.GroundFrame m rt0 n (.cache n) := .ground initClass lookupNone
                      have bodyTyped := ground_frame_code_checkedValue plan (⟨n, rfl⟩)
                        callStep found paramsEmpty declType valueEq atS1
                      exact same_checkedValue sameFinal bodyTyped
                  | «extern» attr =>
                      simp only [valueEq] at invokeOk
                      simp [paramsEmpty, bind, Except.bind, pure, Except.pure] at invokeOk
                      obtain ⟨externalResult, externalOk, done⟩ := Spec.bind_ok invokeOk
                      cases externalResult with
                      | mk externalRt externalValue =>
                          cases done
                          have externalTyped : Spec.checkedValue externalValue ty = .ok externalValue :=
                            external_checkedValue externalOk
                          have finalTyped := ret_frame_checkedValue (⟨n, rfl⟩) externalTyped atS1
                          exact same_checkedValue sameFinal finalTyped
              | closedLazy =>
                  cases eager : (m.metaOf n).eager with
                  | true =>
                      have closedNotIO : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := by decide
                      simp [Spec.invoke, found, paramsEmpty, declType, initClass, eager,
                          closedNotIO, lookupNone, Spec.need, Spec.bindParams, Spec.ensure, bind,
                          Except.bind, pure, Except.pure] at invokeOriginal
                  | false =>
                      simp only [initClass] at invokeOk
                      obtain ⟨_, _, invokeOk⟩ := Spec.bind_ok invokeOk
                      rw [lookupNone] at invokeOk
                      obtain ⟨_, _, invokeOk⟩ := Spec.bind_ok invokeOk
                      cases valueEq : d.value with
                      | code body =>
                          have plan : Spec.GroundFrame m _ n (.cache n) :=
                            .load initClass eager lookupNone
                          have bodyTerminal := ground_frame_code_checkedValue plan
                            (⟨n, rfl⟩) callStep found paramsEmpty declType valueEq atS1
                          exact same_checkedValue sameFinal bodyTerminal
                      | «extern» attr =>
                          simp only [valueEq] at invokeOk
                          simp [paramsEmpty, bind, Except.bind, pure, Except.pure] at invokeOk
                          obtain ⟨externalResult, externalOk, done⟩ := Spec.bind_ok invokeOk
                          cases externalResult with
                          | mk externalRt externalValue =>
                              cases done
                              have externalTyped : Spec.checkedValue externalValue ty = .ok externalValue := by
                                exact external_checkedValue externalOk
                              have finalTyped := ret_frame_checkedValue
                                (⟨n, rfl⟩) externalTyped atS1
                              exact same_checkedValue sameFinal finalTyped
              | regular =>
                  simp [Spec.invoke, found, paramsEmpty, declType, initClass,
                      Spec.need, Spec.bindParams, Spec.ensure, bind,
                      Except.bind, pure, Except.pure] at invokeOriginal
              | ioInit =>
                  have ioEq : (DeclInitClass.ioInit == DeclInitClass.ioInit) = true := by decide
                  simp [Spec.invoke, found, paramsEmpty, declType, initClass, lookupNone,
                      ioEq, Spec.need, Spec.bindParams, Spec.ensure, bind,
                      Except.bind, pure, Except.pure] at invokeOriginal
              | initEffect | moduleInit =>
                  simp [Spec.invoke, found, paramsEmpty, declType, initClass,
                      Spec.need, Spec.bindParams, Spec.ensure, bind,
                      Except.bind, pure, Except.pure] at invokeOriginal
  | definedFail _ _ _ => simp at ending
  | silentDiverges _ _ => simp at ending
  | reacts stream =>
      dsimp only at ending
      by_cases inf : Spec.InfinitelyPublic m stream
      · rw [Spec.publicBehavior_reacts (R := SourceResult) (X := Empty) rt0.world inf] at ending
        simp [mapEvents] at ending
      · obtain ⟨_, _, _, publicSilent⟩ :=
          Spec.publicBehavior_silent (R := SourceResult) (X := Empty) rt0.world inf
        rw [publicSilent] at ending
        simp [mapEvents] at ending
  | goesWrong _ => simp at ending
  | exhausted _ _ impossible => cases impossible

/-- A supported hosted cache descriptor for a source declaration can only
contain a source value that has passed that declaration's result check. -/
theorem cacheValues_of_genuine
    {m : Spec.Module} {entry : Name} {art : FirTalos.HostedArtifact}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    (accepted : Accepted m entry)
    (sourceFacts : CacheSources m art)
    (genuineCaches : GenuineCaches m oracle input.rt) :
    CacheValues (FirTalos.Concrete.cacheDeclarations art.symbolic) input.rt.globals := by
  have initEmpty := accepted.start.2
  intro name kind value declared lookup
  obtain ⟨decl, ty, declFound, typeAtDecl, selected⟩ :=
    sourceFacts name kind declared
  have globalsMember : (name, value) ∈ input.rt.globals := by
    obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp lookup
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  have valueGenuine := genuineCaches (name, value) globalsMember
  have checked := genuine_checkedValue initEmpty declFound typeAtDecl valueGenuine
  exact checkedValue_matches_effective_kind selected ty typeAtDecl checked

/-- Initialization is a consequence of the legal source input and the
related start. In particular an arbitrary frugal oracle need not explain
the input caches a second time. -/
theorem initializeInstance_of_genuine
    {m : Spec.Module} {entry : Name} {art : HostedArtifact}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    {init : TargetInit} {am : AddrMap}
    (accepted : Accepted m entry)
    (sources : CacheSources m art)
    (genuine : GenuineCaches m oracle input.rt)
    (related : CachesRel am input.rt.globals init.state.caches)
    (externals : ConcreteExternalImpl) :
    InstanceImage art init am input.rt.globals (initializeInstance art init externals) := by
  refine initializeInstance_image _ _ _ _ _ related
    (cacheValues_of_genuine (input := input) accepted sources genuine) ?_
  intro name kind declared
  obtain ⟨decl, ty, _, repr, selected⟩ := sources _ _ declared
  exact effective_kind_not_reuseToken_of_type selected ty repr

open FirTalos.HostedSteps (initializeCacheSlots)

/-- All physical slots, warm and cold, include a healthy host. With no
declared slots, initialization leaves the healthy entry store intact. -/
theorem InstanceImage.initialReady
    {art : HostedArtifact} {init : TargetInit} {externals : ConcreteExternalImpl}
    {am : AddrMap} {gs : List (Name × Spec.Value .bits32)}
    (image : InstanceImage art init am gs (initializeInstance art init externals)) :
    (initializeInstance art init externals).host.failure? = none := by
  cases decls : FirTalos.Concrete.cacheDeclarations art.symbolic with
  | nil => rw [initializeInstance, decls, initializeCacheSlots]; rfl
  | cons pair rest =>
    rcases pair with ⟨name, kind⟩
    rcases image.slots.atSlot 0 name kind (by rw [decls]; rfl) with
      ⟨_, cold⟩ | ⟨_, _, _, _, warm⟩
    · exact cold.healthy
    · exact warm.healthy

/-- The compiled slot layout, values and host readiness are derived
without a contract premise about the shape of incoming caches. -/
theorem compiledCacheStart
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    {oracle : Spec.ExternalOracle .bits32} {input : SourceInput}
    {init : TargetInit} {am : AddrMap}
    (art : CompiledArtifact FirTalos.hostedBackend m.program entries entry)
    (accepted : Accepted m entry)
    (genuine : GenuineCaches m oracle input.rt)
    (related : CachesRel am input.rt.globals init.state.caches)
    (externals : ConcreteExternalImpl) :
    CacheRows m art.artifact (Fir.Wasm.cachedDeclarationNames m.program) ∧
    InstanceImage art.artifact init am input.rt.globals
      (initializeInstance art.artifact init externals) := by
  have sources := cacheSources_of_compile accepted.start.1 art.compiled
  exact ⟨sources.rows art.compiled, initializeInstance_of_genuine (input := input)
    (init := init) accepted sources genuine related externals⟩

end FirTalos.HostedSteps
