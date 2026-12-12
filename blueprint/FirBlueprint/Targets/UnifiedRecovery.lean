import FirBlueprint.Targets.UnifiedInterpreter
import FirBlueprint.Targets.UnifiedInversion
import FirBlueprint.Targets.UnifiedRunGuards

/-! Recovering a charged body derivation from an actual successful run.
Induct on available interpreter fuel. At each recursive boundary keep the
unconsumed suffix of the very same run, including pending caller frames. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (codeBinders)
open FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.SourceSafety
open FirBlueprint.Targets.JoinFragment
open private validationExternals from Fir.Validation.LCNF
open private FirBlueprint.Targets.CoreFragment.altBindersSublist from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.invokeSaturated from FirBlueprint.Targets.CoreFragmentExecution
open private FirBlueprint.Targets.JoinFragment.joinNames from FirBlueprint.Targets.JoinFragmentLowering
open private RuntimeJoins actualJoinsExtend selectedAlternative fvarId_eq_of_name_eq
  from FirBlueprint.Targets.JoinFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Recovery

private abbrev Running := GuardedRun validationExternals PendingCharge

/-- At a transfer, all lexical destinations remain visible in the actual
machine, which can retain additional joins installed along the path. -/
private inductive Resume (program : ImpureProgram) (joins : JoinEnv) (frames : List Frame)
    (obs : Observation) (fuel reserve : Nat) (runtime : RuntimeState) : UnifiedOutcome → Prop where
  | returned (rest : Running obs fuel reserve
      (atControl program runtime env actual frames (.yielded value))) :
      Resume program joins frames obs fuel reserve runtime (.returned value)
  | transfer (found : Fir.LeanIR.Impure.findJoinPoint? joins label = some dest)
      (visible : RuntimeJoins joins actual)
      (rest : Running obs fuel reserve
        (atControl program runtime env actual frames (.code dest.value))) :
      Resume program joins frames obs fuel reserve runtime (.transfer label env)

private def Recovered (program : ImpureProgram) (obs : Observation) (fuel reserve : Nat)
    (joins : JoinEnv) (frames : List Frame) (runtime : RuntimeState) (env : Env)
    (code : LCNF.Code .impure) : Prop :=
  ∃ final outcome cost n remaining,
    UnifiedExecutionBudget program joins runtime env code final outcome cost ∧
    n < fuel ∧ cost + remaining ≤ reserve ∧
    Resume program joins frames obs n remaining final outcome

private def AtFuel (program : ImpureProgram) (obs : Observation) (fuel : Nat) : Prop :=
  ∀ {reserve joins actual frames runtime env code},
    CheckedBody program joins code → RuntimeJoins joins actual →
    Running obs fuel reserve (atControl program runtime env actual frames (.code code)) →
    Recovered program obs fuel reserve joins frames runtime env code

variable {program : ImpureProgram} {entry : Name} {obs : Observation} {fuel reserve : Nat}
  {joins actual : JoinEnv} {frames : List Frame} {runtime : RuntimeState} {env : Env}
  {tail : LCNF.Code .impure}

/-- Recover first the continuation and, only on a transfer back to this
label, recover the join body from the remaining fuel and reserve. -/
private theorem recoverJoin {decl : LCNF.FunDecl .impure}
    (ih : ∀ n < fuel, AtFuel program obs n)
    (checked : CheckedBody program joins (.jp decl tail)) (visible : RuntimeJoins joins actual)
    (run : Running obs fuel reserve (atControl program runtime env actual frames (.code (.jp decl tail)))) :
    Recovered program obs fuel reserve joins frames runtime env (.jp decl tail) := by
  obtain ⟨after, _, eq, _, _, entered⟩ := run.advance (t :=
    atControl program runtime env ((decl.fvarId, decl) :: actual) frames (.code tail)) rfl
  obtain ⟨middle, outcome, cost, n, left, path, lt, le, exit⟩ :=
    ih after (by omega) checked.joinParts.1 (actualJoinsExtend visible decl) entered
  cases exit with
  | returned rest =>
    exact ⟨_, _, _, n, left, .pass path (by simp), by omega, by omega, .returned rest⟩
  | @transfer label dest nextJoins destEnv found agree rest =>
    have outer := outerJoins (FirBlueprint.Targets.JoinFragment.joinNames checked.unique).1 agree
    by_cases same : decl.fvarId.name = label.name
    · have eqLabel := fvarId_eq_of_name_eq same
      subst label
      have eqDest : decl = dest := by simpa [Fir.LeanIR.Impure.findJoinPoint?] using found
      subst dest
      obtain ⟨_, _, _, _, _, body, shorter, room, last⟩ :=
        ih n (by omega) checked.joinParts.2 outer rest
      exact ⟨_, _, _, _, _, .catch path body, by omega, by omega, last⟩
    · have outward : ∀ destination, UnifiedOutcome.transfer label destEnv ≠
          .transfer decl.fvarId destination := by
        intro destination eq
        cases eq
        exact same rfl
      have lookup : Fir.LeanIR.Impure.findJoinPoint? joins label = some dest := by
        simpa [Fir.LeanIR.Impure.findJoinPoint?, same] using found
      exact ⟨_, _, _, n, left, .pass path outward, by omega, by omega, .transfer lookup outer rest⟩

private theorem recoverCall {decl : LCNF.LetDecl .impure} {target : LCNF.Decl .impure}
    {args values calleeEnv body}
    (src : UnifiedProgram program entry) (ih : ∀ n < fuel, AtFuel program obs n)
    (tailOK : CheckedBody program joins tail) (visible : RuntimeJoins joins actual)
    (run : Running obs fuel reserve (atControl program runtime env actual frames (.code (.let decl tail))))
    (binder : decl.value = .fap target.name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? target.name = some target)
    (code : target.value = .code body) (positive : 0 < target.params.size)
    (bound : bindParams target.params values = .ok calleeEnv) :
    Recovered program obs fuel reserve joins frames runtime env (.let decl tail) := by
  let pending := Frame.bind decl.fvarId tail env actual :: frames
  let staged := atControl program runtime env actual pending (.invokeName target.name values)
  obtain ⟨_, _, eq, _, _, called⟩ := run.advance (t := staged) (by
    simp [executeStep, coreStep, evalLetValue, binder, operands, pushBindFrame, pending,
      atControl, staged, Bind.bind, Except.bind, pure, Except.pure])
  obtain ⟨n, _, first, _, _, entered⟩ := called.advance
    (t := atControl program runtime calleeEnv [] pending (.code body)) (by
      rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated
        (state := staged) rfl found positive bound, code])
  obtain ⟨middle, outcome, cost, m, left, callee, lt, le, exit⟩ :=
    ih n (by omega) (checkedDeclaration src found code) (fun _ _ h => h) entered
  cases exit with
  | transfer lookup => contradiction
  | @returned lastEnv lastJoins value rest =>
    obtain ⟨k, _, next, _, _, resumed⟩ := rest.advance (t :=
      atControl program middle (bind env decl.fvarId value) actual frames (.code tail)) rfl
    obtain ⟨final, result, bytes, f, r, cont, shorter, room, last⟩ :=
      ih k (by omega) tailOK visible resumed
    exact ⟨final, result, _, f, r, .call binder operands found code bound callee cont,
      by omega, by omega, last⟩

private theorem recoverLet {decl : LCNF.LetDecl .impure}
    (src : UnifiedProgram program entry) (ih : ∀ n < fuel, AtFuel program obs n)
    (checked : CheckedBody program joins (.let decl tail)) (visible : RuntimeJoins joins actual)
    (run : Running obs fuel reserve (atControl program runtime env actual frames (.code (.let decl tail)))) :
    Recovered program obs fuel reserve joins frames runtime env (.let decl tail) := by
  obtain ⟨⟨locals, kind, admissible⟩, tailOK⟩ := checked.letParts
  let start := atControl program runtime env actual frames (.code (.let decl tail))
  obtain ⟨⟨firstRuntime, action⟩, evaluated⟩ :=
    requireOk run (evalLetValue start decl) (by
      intro f eq
      change coreStep start = fail start f
      unfold coreStep
      simp only [show start.control = .code (.let decl tail) from rfl, eq])
  have moves : ∃ s, executeStep validationExternals start = .next s := by
    cases action <;>
      simp only [executeStep, coreStep, show start.control = .code (.let decl tail) from rfl,
        evaluated] <;> exact ⟨_, rfl⟩
  obtain ⟨s, step⟩ := moves
  obtain ⟨n, cost, first, charge, bound, next⟩ := run.advance step
  change PendingCharge start cost at charge
  have primitive (exec : ∃ middle value, UnifiedLetExecution program runtime env decl middle value cost) :
      Recovered program obs fuel reserve joins frames runtime env (.let decl tail) := by
    obtain ⟨middle, value, exec⟩ := exec
    obtain ⟨_, returned⟩ := run.success
    have allowed : CapacitiesFit start := CapacitiesFit.of_return run.done returned
    obtain ⟨count, path⟩ := exec.chargedStepsUnder src actual tail frames (.inr allowed)
    obtain ⟨k, left, eq, le, rest⟩ := next.afterFirst step path.execSteps
    obtain ⟨final, result, bytes, f, r, cont, shorter, room, last⟩ :=
      ih k (by omega) tailOK visible rest
    exact ⟨final, result, _, f, r, .letBind exec cont, by omega, by omega, last⟩
  by_cases call : ∃ name args, decl.value = .fap name args
  · obtain ⟨name, args, binder⟩ := call
    cases operands : evalArgs env args with
    | error =>
      simp [start, evalLetValue, binder, operands, Bind.bind, Except.bind] at evaluated
    | ok values =>
      rw [binder] at admissible
      obtain ⟨target, calleeEnv, rfl, found, positive, bound⟩ := saturated admissible operands
      cases code : target.value with
      | code body => exact recoverCall src ih tailOK visible run binder operands found code positive bound
      | extern metadata =>
        have inputs := charge.external (decl := decl) (tail := tail) rfl src run
          binder operands found positive bound code
        exact primitive (inputs.derive binder operands found code)
  · push Not at call
    have direct := charge.direct (tail := tail) rfl call evaluated
    exact primitive (direct.derive admissible call evaluated)

private theorem recover (source : UnifiedProgram program entry) (obs : Observation) (fuel : Nat) :
    AtFuel program obs fuel := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro reserve joins actual frames runtime env body checked visible run
    cases body with
    | «let» decl tail => exact recoverLet source ih checked visible run
    | jp decl tail => exact recoverJoin ih checked visible run
    | «return» id =>
      obtain ⟨value, found⟩ := requireSome run (lookup env id) (.unknownVar id)
        (by intro h; simp [atControl, coreStep, lookupValue, h])
      obtain ⟨n, c, eq, _, _, rest⟩ := run.advance (t :=
        atControl program runtime env actual frames (.yielded value)) (by
          simp [atControl, executeStep, coreStep, lookupValue, found])
      exact ⟨runtime, _, 0, n, reserve - c, .ret found, by omega, by omega, .returned rest⟩
    | jmp id args =>
      obtain ⟨_, locals, kind, ok⟩ := checked
      obtain ⟨dest, target⟩ := lexicalTarget ok
      have actualTarget := visible _ _ target
      obtain ⟨values, operands⟩ := requireOk run (evalArgs env args)
        (by intro f h; simp [atControl, coreStep, actualTarget, h])
      obtain ⟨destination, bound⟩ := requireOk run (bindParamsOver env dest.params values)
        (by intro f h; simp [atControl, coreStep, actualTarget, operands, h])
      obtain ⟨n, c, eq, _, _, rest⟩ := run.advance (t :=
        atControl program runtime destination actual frames (.code dest.value)) (by
          simp [atControl, executeStep, coreStep, actualTarget, operands, bound])
      exact ⟨runtime, _, 0, n, reserve - c, .jump target operands bound, by omega, by omega,
        .transfer target visible rest⟩
    | cases table =>
      obtain ⟨v, looked⟩ := requireOk run (lookupValue env table.discr)
        (by intro f h; simp [atControl, coreStep, h])
      obtain ⟨tag, tagged⟩ := requireOk run (getTag runtime v)
        (by intro f h; simp [atControl, coreStep, looked, h])
      obtain ⟨arm, chosen⟩ := requireSome run (chooseAlt tag table.alts.toList) .invalidCases
        (by intro h; simp [atControl, coreStep, looked, tagged, h])
      obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
      obtain ⟨unique, locals, kind, ok⟩ := checked
      rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at ok
      have sub := FirBlueprint.Targets.CoreFragment.altBindersSublist mem
      rw [codeBinders] at unique
      have armOK : CheckedBody program joins alt.getCode :=
        ⟨((sub.append_left _).map FVarId.name).nodup unique,
          locals, kind, ok.2 ⟨alt, Array.mem_toList_iff.mp mem⟩ (by simp)⟩
      obtain ⟨n, _, first, _, _, rest⟩ := run.advance (t :=
        atControl program runtime env actual frames (.code alt.getCode)) (by
          simp [atControl, executeStep, coreStep, looked, tagged, chosen])
      obtain ⟨final, result, bytes, f, r, cont, shorter, room, last⟩ :=
        ih n (by omega) armOK visible rest
      exact ⟨final, result, bytes, f, r, .cases ⟨v, tag, looked, tagged, chosen⟩ cont,
        by omega, by omega, last⟩
    | inc id amount check persistent tail _ =>
      obtain ⟨unique, locals, kind, ok⟩ := checked
      simp only [checkUnifiedCode, Bool.and_eq_true, Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨rfl, rfl⟩, _⟩, ok⟩ := ok
      obtain ⟨obj, found⟩ := requireSome run (lookup env id) (.unknownVar id)
        (by intro h; simp [atControl, coreStep, lookupValue, h])
      obtain ⟨middle, updated⟩ := requireOk run (incValue runtime obj amount true)
        (by intro f h; simp [atControl, coreStep, lookupValue, found, h])
      obtain ⟨n, c, first, charge, _, rest⟩ := run.advance (t :=
        atControl program middle env actual frames (.code tail)) (by
          simp [atControl, executeStep, coreStep, lookupValue, found, updated])
      have resolved := charge.resolve (fun guard => ⟨0, rfl, guard⟩)
      simp only [LocalCharge] at resolved
      rw [codeBinders] at unique
      obtain ⟨final, result, bytes, f, r, cont, shorter, room, last⟩ :=
        ih n (by omega) ⟨unique, locals, kind, ok⟩ visible rest
      exact ⟨final, result, bytes, f, r,
        .inc found updated (fun l cell eq => resolved.2 l cell (eq ▸ found)) cont,
        by omega, by omega, last⟩
    | dec id amount check persistent fields tail _ =>
      obtain ⟨unique, locals, kind, ok⟩ := checked
      simp only [checkUnifiedCode, Bool.and_eq_true, Bool.not_eq_true'] at ok
      obtain ⟨⟨⟨rfl, rfl⟩, _⟩, ok⟩ := ok
      obtain ⟨obj, found⟩ := requireSome run (lookup env id) (.unknownVar id)
        (by intro h; simp [atControl, coreStep, lookupValue, h])
      obtain ⟨middle, updated⟩ := requireOk run (decValue runtime obj amount true)
        (by intro f h; simp [atControl, coreStep, lookupValue, found, h])
      obtain ⟨n, _, first, _, _, rest⟩ := run.advance (t :=
        atControl program middle env actual frames (.code tail)) (by
          simp [atControl, executeStep, coreStep, lookupValue, found, updated])
      rw [codeBinders] at unique
      obtain ⟨final, result, bytes, f, r, cont, shorter, room, last⟩ :=
        ih n (by omega) ⟨unique, locals, kind, ok⟩ visible rest
      exact ⟨final, result, bytes, f, r, .dec found updated cont, by omega, by omega, last⟩
    | _ =>
      obtain ⟨_, _, _, ok⟩ := checked
      simp [checkUnifiedCode] at ok

end FirBlueprint.Targets.UnifiedFragment.Recovery

namespace FirBlueprint.Targets.UnifiedFragment

open Recovery

private theorem recoverEntry
    {program entry decl body args runtime env fuel reserve obs value}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (safe : SafeThrough validationExternals PendingCharge fuel
      (initialState program entry args runtime) reserve)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    ∃ final bytes, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
      bytes ≤ reserve ∧ obs = ReturnedObservation final value := by
  have started : Running obs fuel reserve (initialState program entry args runtime) :=
    ⟨done, ⟨value, returned⟩, safe⟩
  obtain ⟨n, _, _, _, _, entered⟩ := started.advance (t :=
    atControl program runtime env [] [] (.code body)) (by
      rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated
        (state := initialState program entry args runtime) rfl found positive bound, code]
      rfl)
  obtain ⟨final, outcome, cost, m, left, derivation, _, le, exit⟩ :=
    recover source obs n (checkedDeclaration source found code) (fun _ _ h => h) entered
  cases exit with
  | transfer lookup => contradiction
  | @returned lastEnv actual v rest =>
    have finish := rest.done
    cases m with
    | zero => contradiction
    | succ m =>
      have same : ReturnedObservation final v = obs := by
        exact RunResult.done.inj finish
      subst obs
      cases returned
      exact ⟨final, cost, derivation, by omega, rfl⟩

/-- Recover a charged derivation from a successful named interpreter run
and local safety of its prefix, for any reserve. Successful execution
ensures each capacity fits. The observation exposes heap, world and
trace. The existential final runtime also records internal state omitted
by the observation, such as the fresh-location cursor. -/
theorem unifiedExecution_of_runProgram
    {program entry decl body args runtime env fuel reserve obs value}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (safe : SafeInvocation fuel reserve program entry args runtime)
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    ∃ final bytes, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
      bytes ≤ reserve ∧ obs = ReturnedObservation final value := by
  exact recoverEntry source found code positive bound (relax safe) done returned

/-- No prior reserve or input derivations are needed. The named run
supplies all primitive operand domains, leaving only the four local
representation and ownership guards. -/
theorem unifiedExecution_of_guards
    {program entry decl body args runtime env fuel obs value}
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (guard : GuardsHold (initialState program entry args runtime))
    (done : runProgram fuel validationExternals program entry args runtime = .done obs)
    (returned : obs.outcome = .returned value) :
    ∃ final bytes, UnifiedExecutionBudget program [] runtime env body final (.returned value) bytes ∧
      obs = ReturnedObservation final value := by
  obtain ⟨_, safe⟩ := available guard fuel
  obtain ⟨_, _, execution, _, same⟩ :=
    recoverEntry source found code positive bound safe done returned
  exact ⟨_, _, execution, same⟩

end FirBlueprint.Targets.UnifiedFragment
