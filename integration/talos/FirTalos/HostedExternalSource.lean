module

public import FirTalos.HostedOracleRelated

/-!
# Source semantics for a non-nullary external call

These lemmas expose the exact request and source transition at a `.fap` call.
They keep refusal, panic, report, public-I/O, and returned values explicit for
the target refinement consumer.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open scoped Fir.LeanIR.Spec.RC

/-- A successfully evaluated non-nullary `.fap` suspends at the named call and
pushes exactly the binding frame that resumes its source continuation. -/
theorem source_fap_suspends
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {st : Spec.State .bits32}
    {sc : Spec.Scope .bits32} {d : LCNF.LetDecl .impure} {k : Spec.Code}
    {f : Name} {raw : Array (LCNF.Arg .impure)} {values : Array (Spec.Value .bits32)}
    {ty : ImpureType}
    (control : st.control = .code sc (.let d k))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap f raw)
    (operands : raw.mapM sc.arg = .ok values) :
    Spec.step m policy oracle st = .inr
      { st with control := .call f values, frames := .bind sc d.fvarId ty k :: st.frames } := by
  simp [Spec.step, Spec.advance, control, Spec.runCode, Spec.evalLet,
    resultType, call, operands, Spec.need, Bind.bind, Except.bind,
    Except.pure, pure]

/-- The real `.call` step with a saved `.bind` frame is determined by the
external computation. This exposes all three source outcomes without
identifying panicCore with an oracle call. -/
theorem externalCall_step_cases
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {q : Spec.Request .bits32}
    {rt : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {binder : FVarId}
    {ty : ImpureType} {tail : Spec.Code} {frames : List (Spec.Frame .bits32)}
    (rule : Spec.HostRule m q) :
    Spec.step m policy oracle
      ⟨.call q.name q.args, .bind sc binder ty tail :: frames, rt⟩ =
      match Spec.external oracle q rt with
      | .ok (out, value) =>
          .inr ⟨.ret value q.resultMode, .bind sc binder ty tail :: frames, out⟩
      | .error .invalid => .inl (.goesWrong rt.trace)
      | .error (.failure why) => .inl (.definedFail rt.trace rt.world why) := by
  have advance := rule.advance_eq (policy := policy) (oracle := oracle)
    (fr := .bind sc binder ty tail :: frames) (rt := rt)
  unfold Spec.step
  rw [advance]
  cases Spec.external oracle q rt with
  | ok pair => rcases pair with ⟨out,value⟩; rfl
  | error fault => cases fault <;> rfl

/-- A successful raw oracle reply records the exact source event, including
the report and post-call world. The two observe equations are the facts
consumed by the successful branch of `Contract.OracleRel`. -/
theorem external_ok_event
    {m : Spec.Module} {oracle : Spec.ExternalOracle .bits32}
    {q : Spec.Request .bits32} {rt : Spec.Runtime .bits32}
    {raw : Spec.Value .bits32} {heap : Spec.Heap .bits32} {world : Nat}
    {report : Option String} {value : Spec.Value .bits32}
    {argsObserved : Array (Spec.ObservableValue .bits32)}
    {valueObserved : Spec.ObservableValue .bits32}
    (rule : Spec.HostRule m q) (typed : q.typed rt.heap = true) (alive : q.argsLive rt.heap = true)
    (reply : oracle q rt.heap rt.world = .ok raw heap world report)
    (checked : Spec.checkedValue raw q.result = .ok value)
    (growth : rt.heap.size ≤ heap.size)
    (worldOK : q.publicIO = true ∨ world = rt.world)
    (argsObserve : q.args.mapM (Spec.observe rt.heap) = .ok argsObserved)
    (valueObserve : Spec.observe heap value = .ok valueObserved) :
    Spec.external oracle q rt = .ok
      (⟨heap, rt.globals, world,
        rt.trace.push ⟨q.name, argsObserved, valueObserved, world, report⟩⟩, value) := by
  have sizeOK : (rt.heap.size ≤ heap.size) = true := by
    simpa using (decide_eq_true growth)
  rw [Spec.external_ask typed alive]
  cases pubCase : q.publicIO with
  | false =>
      have sameWorld : world = rt.world := by
        rcases worldOK with publicTrue | sameWorld
        · simp [pubCase] at publicTrue
        · exact sameWorld
      simp [Spec.ask, rule.valid.1, reply, checked, sizeOK, pubCase, sameWorld,
        argsObserve, valueObserve, Spec.ensure, bind, Except.bind, pure, Except.pure]
  | true =>
      simp [Spec.ask, rule.valid.1, reply, checked, sizeOK, pubCase,
        argsObserve, valueObserve, Spec.ensure, bind, Except.bind, pure, Except.pure]

/-- A successful external call returns in the same saved frame. Its following
step consumes that `.bind` frame and resumes the source body with the checked
result bound to the original declaration variable. -/
theorem externalCall_success_then_resume
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {oracle : Spec.ExternalOracle .bits32} {q : Spec.Request .bits32}
    {rt out : Spec.Runtime .bits32} {sc : Spec.Scope .bits32} {binder : FVarId}
    {ty : ImpureType} {tail : Spec.Code} {frames : List (Spec.Frame .bits32)}
    {value : Spec.Value .bits32}
    (rule : Spec.HostRule m q)
    (externalRun : Spec.external oracle q rt = .ok (out, value))
    (binding : Spec.checkedValue value ty = .ok value) :
    Spec.step m policy oracle
        ⟨.call q.name q.args, .bind sc binder ty tail :: frames, rt⟩ =
      .inr ⟨.ret value q.resultMode, .bind sc binder ty tail :: frames, out⟩ ∧
    Spec.step m policy oracle
        ⟨.ret value q.resultMode, .bind sc binder ty tail :: frames, out⟩ =
      .inr ⟨.code { sc with env := (binder, value) :: sc.env } tail, frames, out⟩ := by
  constructor
  · rw [externalCall_step_cases rule, externalRun]
  · simp [Spec.step, Spec.advance, Spec.continueLet, binding]

/-- A non-panicCore external event is public exactly when the declaration is
public I/O or the successful source reply carries a report. -/
theorem externalEvent_isPublic
    {m : Spec.Module} {q : Spec.Request .bits32}
    {args : Array (Spec.ObservableValue .bits32)}
    {result : Spec.ObservableValue .bits32} {world : Nat} {report : Option String}
    (rule : Spec.HostRule m q) :
    Spec.isPublic m ⟨q.name, args, result, world, report⟩ =
      (q.publicIO || report.isSome) := by
  rcases rule.valid with ⟨leaf, ⟨decl, found, external, _, _, publicEq, _, _⟩⟩
  simp [Spec.isPublic, found, external, leaf, publicEq, Bool.or_comm]

end FirTalos.HostedSteps
