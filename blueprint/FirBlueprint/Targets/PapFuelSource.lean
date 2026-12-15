import FirBlueprint.Targets.PapResumeFiltered
import FirBlueprint.Targets.PapRunSource

/-! Actual source `runProgram` execution and exact fuel exhaustion cutoffs for
`resumeFilteredProgram first steps extras`, proved by declaration-lookup
transfer from `PairProgram.Invocation` and `PapRunSource`. -/

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem findDecl?_pairProgram_to_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    ∀ name d, (PairProgram.program first steps).findDecl? name = some d →
      (resumeFilteredProgram first steps extras).findDecl? name = some d := by
  intro name d hFind
  unfold Fir.LeanIR.Program.findDecl? PairProgram.program at hFind
  rw [← Array.find?_toList, List.toList_toArray] at hFind
  change ([PairProgram.project first, PairProgram.entry steps]).find?
      (fun decl => decl.name == name) = some d at hFind
  simp only [List.find?_cons, List.find?_nil] at hFind
  by_cases hProj : (`project == name) = true
  · have hEq : name = `project := (beq_iff_eq.mp hProj).symm
    subst hEq
    have hProjName : ((PairProgram.project first).name == `project) = true := rfl
    simp only [hProjName] at hFind
    cases hFind
    exact findDecl?_project_resumeFilteredProgram first steps extras hNotProject
  · have hProjFalse : ((PairProgram.project first).name == name) = false := by
      change (`project == name) = false
      cases h : (`project == name)
      · rfl
      · exact absurd h hProj
    simp only [hProjFalse] at hFind
    by_cases hMain : (`main == name) = true
    · have hEq : name = `main := (beq_iff_eq.mp hMain).symm
      subst hEq
      have hMainName : ((PairProgram.entry steps).name == `main) = true := rfl
      simp only [hMainName] at hFind
      cases hFind
      exact findDecl?_main_resumeFilteredProgram first steps extras
    · have hMainFalse : ((PairProgram.entry steps).name == name) = false := by
        change (`main == name) = false
        cases h : (`main == name)
        · rfl
        · exact absurd h hMain
      simp only [hMainFalse] at hFind
      cases hFind

private theorem evalLetValue_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s : MachineState} (hProg : s.program = prog1)
    {decl : LCNF.LetDecl .impure} {res : RuntimeState × LetAction}
    (hEval : evalLetValue s decl = .ok res) :
    evalLetValue { s with program := prog2 } decl = .ok res := by
  unfold evalLetValue at hEval ⊢
  cases hVal : decl.value with
  | pap name args =>
    rw [hVal] at hEval
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hEval ⊢
    cases hArgs : evalArgs s.env args with
    | error err =>
      rw [hArgs] at hEval
      cases hEval
    | ok argVals =>
      simp only [hArgs] at hEval ⊢
      cases hFind : s.program.findDecl? name with
      | none =>
        simp only [hFind] at hEval
        cases hEval
      | some target =>
        simp only [hFind] at hEval
        have hFind2 : prog2.findDecl? name = some target := hAgree name target (hProg ▸ hFind)
        rw [hFind2]
        exact hEval
  | _ =>
    rw [hVal] at hEval
    exact hEval

private theorem invokeDecl_next_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s s' : MachineState} (hProg : s.program = prog1)
    {name : Name} {args : Array Value}
    (hInv : invokeDecl s name args = .next s') :
    s'.program = prog1 ∧
    invokeDecl { s with program := prog2 } name args = .next { s' with program := prog2 } := by
  unfold invokeDecl at hInv ⊢
  cases hFind : s.program.findDecl? name with
  | none =>
    rw [hFind] at hInv
    cases hInv
  | some d =>
    rw [hFind] at hInv
    have hFind2 : prog2.findDecl? name = some d := hAgree name d (hProg ▸ hFind)
    rw [hFind2]
    dsimp only at hInv ⊢
    by_cases hLt : args.size < d.params.size
    · simp only [hLt, ↓reduceIte] at hInv ⊢
      cases hInv
      exact ⟨hProg, rfl⟩
    · simp only [hLt, ↓reduceIte] at hInv ⊢
      cases hBind : bindParams d.params (args.extract 0 d.params.size) with
      | error fault =>
        rw [hBind] at hInv
        cases hInv
      | ok env =>
        simp only [hBind] at hInv ⊢
        cases hVal : d.value with
        | code code =>
          simp only [hVal] at hInv ⊢
          cases hInv
          exact ⟨hProg, rfl⟩
        | extern _ =>
          simp only [hVal] at hInv
          cases hInv

private theorem invokeDecl_external_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s w : MachineState} (hProg : s.program = prog1)
    {name : Name} {args : Array Value} {req : ExternalRequest}
    (hInv : invokeDecl s name args = .external req w) :
    w.program = prog1 ∧
    invokeDecl { s with program := prog2 } name args =
      .external req { w with program := prog2 } := by
  unfold invokeDecl at hInv ⊢
  cases hFind : s.program.findDecl? name with
  | none =>
    rw [hFind] at hInv
    cases hInv
  | some d =>
    rw [hFind] at hInv
    have hFind2 : prog2.findDecl? name = some d := hAgree name d (hProg ▸ hFind)
    rw [hFind2]
    dsimp only at hInv ⊢
    by_cases hLt : args.size < d.params.size
    · simp only [hLt, ↓reduceIte] at hInv
      cases hInv
    · simp only [hLt, ↓reduceIte] at hInv ⊢
      cases hBind : bindParams d.params (args.extract 0 d.params.size) with
      | error fault =>
        rw [hBind] at hInv
        cases hInv
      | ok env =>
        simp only [hBind] at hInv ⊢
        cases hVal : d.value with
        | code code =>
          simp only [hVal] at hInv
          cases hInv
        | extern _ =>
          simp only [hVal] at hInv ⊢
          cases hInv
          exact ⟨hProg, rfl⟩

private theorem invokeClosure_next_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s s' : MachineState} (hProg : s.program = prog1)
    {fn : Value} {args : Array Value}
    (hInv : invokeClosure s fn args = .next s') :
    s'.program = prog1 ∧
    invokeClosure { s with program := prog2 } fn args = .next { s' with program := prog2 } := by
  unfold invokeClosure at hInv ⊢
  cases fn with
  | object ref =>
    cases ref with
    | tagged _ => cases hInv
    | heap loc =>
      dsimp only at hInv ⊢
      cases hTake : takeClosureApplication s.runtime loc with
      | error fault =>
        simp only [hTake] at hInv
        cases hInv
      | ok res =>
        rcases res with ⟨rt, name, arity, fixed⟩
        simp only [hTake] at hInv ⊢
        exact invokeDecl_next_program_transfer hAgree (s := { s with runtime := rt }) hProg hInv
  | usize _ | scalar _ | erased | reuseToken _ => cases hInv

private theorem invokeClosure_external_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s w : MachineState} (hProg : s.program = prog1)
    {fn : Value} {args : Array Value} {req : ExternalRequest}
    (hInv : invokeClosure s fn args = .external req w) :
    w.program = prog1 ∧
    invokeClosure { s with program := prog2 } fn args =
      .external req { w with program := prog2 } := by
  unfold invokeClosure at hInv ⊢
  cases fn with
  | object ref =>
    cases ref with
    | tagged _ => cases hInv
    | heap loc =>
      dsimp only at hInv ⊢
      cases hTake : takeClosureApplication s.runtime loc with
      | error fault =>
        simp only [hTake] at hInv
        cases hInv
      | ok res =>
        rcases res with ⟨rt, name, arity, fixed⟩
        simp only [hTake] at hInv ⊢
        exact invokeDecl_external_program_transfer hAgree (s := { s with runtime := rt }) hProg hInv
  | usize _ | scalar _ | erased | reuseToken _ => cases hInv

private theorem coreStep_next_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s s' : MachineState} (hProg : s.program = prog1)
    (hStep : coreStep s = .next s') :
    s'.program = prog1 ∧
    coreStep { s with program := prog2 } = .next { s' with program := prog2 } := by
  rcases s with ⟨prog, ctrl, env, joins, frames, rt⟩
  subst hProg
  unfold coreStep at hStep ⊢
  cases ctrl with
  | yielded value =>
    dsimp only at hStep ⊢
    cases frames with
    | nil => cases hStep
    | cons frame rest =>
      cases frame <;> cases hStep <;> exact ⟨rfl, rfl⟩
  | invokeName name args =>
    dsimp only at hStep ⊢
    by_cases hEmpty : args.isEmpty = true
    · simp only [hEmpty, ↓reduceIte] at hStep ⊢
      cases hGlob : findGlobal? rt.globals name with
      | some value =>
        simp only [hGlob] at hStep ⊢
        cases hStep
        exact ⟨rfl, rfl⟩
      | none =>
        simp only [hGlob] at hStep ⊢
        exact invokeDecl_next_program_transfer hAgree rfl hStep
    · simp only [hEmpty] at hStep ⊢
      exact invokeDecl_next_program_transfer hAgree rfl hStep
  | invokeValue fn args =>
    dsimp only at hStep ⊢
    exact invokeClosure_next_program_transfer hAgree rfl hStep
  | code code =>
    dsimp only at hStep ⊢
    cases code with
    | «let» decl cont =>
      dsimp only at hStep ⊢
      cases hEval : evalLetValue
          { program := prog, control := .code (.let decl cont), env, joins, frames, runtime := rt }
          decl with
      | error fault =>
        simp only [hEval] at hStep
        cases hStep
      | ok res =>
        rcases res with ⟨rt', act⟩
        simp only [hEval] at hStep
        have hEval2 := evalLetValue_program_transfer hAgree
          (s := { program := prog, control := .code (.let decl cont), env, joins, frames, runtime := rt })
          rfl hEval
        simp only [hEval2]
        cases act <;> cases hStep <;> exact ⟨rfl, rfl⟩
    | «fun» _ _ h => nomatch h
    | _ =>
      simp only [fail] at hStep ⊢
      repeat (first | (cases hStep; done) | (cases hStep; simp) | (split at hStep <;> try simp_all))

private theorem coreStep_external_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    {s w : MachineState} (hProg : s.program = prog1) {req : ExternalRequest}
    (hStep : coreStep s = .external req w) :
    w.program = prog1 ∧
    coreStep { s with program := prog2 } = .external req { w with program := prog2 } := by
  rcases s with ⟨prog, ctrl, env, joins, frames, rt⟩
  subst hProg
  unfold coreStep at hStep ⊢
  cases ctrl with
  | yielded value =>
    dsimp only at hStep
    cases frames with
    | nil => cases hStep
    | cons frame rest => cases frame <;> cases hStep
  | invokeName name args =>
    dsimp only at hStep ⊢
    by_cases hEmpty : args.isEmpty = true
    · simp only [hEmpty, ↓reduceIte] at hStep ⊢
      cases hGlob : findGlobal? rt.globals name with
      | some _ => simp only [hGlob] at hStep; cases hStep
      | none =>
        simp only [hGlob] at hStep ⊢
        exact invokeDecl_external_program_transfer hAgree rfl hStep
    · simp only [hEmpty] at hStep ⊢
      exact invokeDecl_external_program_transfer hAgree rfl hStep
  | invokeValue fn args =>
    dsimp only at hStep ⊢
    exact invokeClosure_external_program_transfer hAgree rfl hStep
  | code code =>
    dsimp only at hStep
    cases code with
    | «fun» _ _ h => nomatch h
    | _ =>
      simp only [fail] at hStep
      repeat (first | cases hStep | (split at hStep <;> try simp_all [fail]))

private theorem executeStep_next_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    (impl : ExternalImpl) {s s' : MachineState} (hProg : s.program = prog1)
    (hStep : executeStep impl s = .next s') :
    s'.program = prog1 ∧
    executeStep impl { s with program := prog2 } = .next { s' with program := prog2 } := by
  unfold executeStep at hStep ⊢
  cases hCore : coreStep s with
  | next nextState =>
    simp only [hCore] at hStep
    cases hStep
    obtain ⟨hNextProg, hCore2⟩ := coreStep_next_program_transfer hAgree hProg hCore
    rw [hCore2]
    exact ⟨hNextProg, rfl⟩
  | done obs =>
    simp only [hCore] at hStep
    cases hStep
  | external req waiting =>
    simp only [hCore] at hStep
    obtain ⟨hWaitProg, hCore2⟩ := coreStep_external_program_transfer hAgree hProg hCore
    rw [hCore2]
    dsimp only at hStep ⊢
    cases hCall : impl.call req waiting.runtime with
    | error fault =>
      simp only [hCall] at hStep
      cases hStep
    | ok resp =>
      simp only [hCall] at hStep ⊢
      cases hStep
      exact ⟨hWaitProg, rfl⟩

/-- A program extension preserving every successful declaration lookup
transports any finite sequence of nonterminal steps, including external
calls. Only the program field changes. -/
theorem execSteps_program_transfer
    {prog1 prog2 : ImpureProgram}
    (hAgree : ∀ name d, prog1.findDecl? name = some d → prog2.findDecl? name = some d)
    (impl : ExternalImpl) {n : Nat} {s t : MachineState} (hProg : s.program = prog1)
    (hSteps : ExecSteps impl n s t) :
    t.program = prog1 ∧
    ExecSteps impl n { s with program := prog2 } { t with program := prog2 } := by
  induction hSteps with
  | refl state =>
    exact ⟨hProg, .refl _⟩
  | step head tail ih =>
    obtain ⟨hMidProg, hHead2⟩ := executeStep_next_program_transfer hAgree impl hProg head
    obtain ⟨hEndProg, hTail2⟩ := ih hMidProg
    exact ⟨hEndProg, .step hHead2 hTail2⟩

private theorem answer_eq_tagged (first : Bool) (a b : UInt64) :
    (if first then Value.object (.tagged a) else Value.object (.tagged b)) =
      Value.object (.tagged (if first then a else b)) := by
  cases first <;> rfl

/-- Executing `resumeFilteredProgram q.first q.steps extras` from `main` with `q.args`
reaches `{ q.finished with program := resumeFilteredProgram q.first q.steps extras }`
in exactly `q.steps.length + 7` steps whenever `extras` does not shadow `` `project``. -/
theorem resumeFilteredProgram_steps
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (impl : ExternalImpl) :
    ExecSteps impl (q.steps.length + 7)
      (initialState (resumeFilteredProgram q.first q.steps extras) `main q.args)
      { q.finished with program := resumeFilteredProgram q.first q.steps extras } := by
  have hAgree := findDecl?_pairProgram_to_resumeFilteredProgram q.first q.steps extras hNotProject
  exact (execSteps_program_transfer hAgree impl rfl (papRunSource_steps q impl)).2

/-- Exact `runProgram` completion characterization for `resumeFilteredProgram`:
it finishes with observation `obs` if and only if at least `q.steps.length + 8`
fuel is provided and `obs = ReturnedObservation q.consumed q.answer`. -/
theorem resumeFilteredProgram_runProgram_done_obs_iff
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (impl : ExternalImpl) (fuel : Nat) (obs : Observation) :
    runProgram fuel impl (resumeFilteredProgram q.first q.steps extras) `main q.args {} =
      .done obs ↔
      q.steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer :=
  FirBlueprint.Targets.SourceFuel.result_iff
    (resumeFilteredProgram_steps q extras hNotProject impl)
    rfl

/-- Exact `runProgram` fuel exhaustion cutoff for `resumeFilteredProgram`:
it runs out of fuel if and only if strictly fewer than `q.steps.length + 8`
fuel units are provided. -/
theorem resumeFilteredProgram_runProgram_outOfFuel_iff
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (impl : ExternalImpl) (fuel : Nat) :
    (∃ state,
      runProgram fuel impl (resumeFilteredProgram q.first q.steps extras) `main q.args {} =
        .outOfFuel state) ↔
      fuel < q.steps.length + 8 := by
  cases hRun : runProgram fuel impl (resumeFilteredProgram q.first q.steps extras) `main q.args {} with
  | done obs =>
    have ⟨hGe, _⟩ :=
      (resumeFilteredProgram_runProgram_done_obs_iff q extras hNotProject impl fuel obs).mp hRun
    constructor
    · rintro ⟨_, h⟩
      cases h
    · intro hLt
      omega
  | outOfFuel state =>
    constructor
    · intro _
      by_contra hGe
      have hDone :=
        (resumeFilteredProgram_runProgram_done_obs_iff q extras hNotProject impl fuel
          (ReturnedObservation q.consumed q.answer)).mpr ⟨by omega, rfl⟩
      rw [hRun] at hDone
      cases hDone
    · intro _
      exact ⟨state, rfl⟩

/-- Whenever `fuel < q.steps.length + 8`, `runProgram` on `resumeFilteredProgram`
exhausts fuel at the program-transferred state reached in `fuel` steps from
`q.start`. -/
theorem resumeFilteredProgram_runProgram_outOfFuel_of_lt
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (impl : ExternalImpl) {fuel : Nat}
    (hlt : fuel < q.steps.length + 8) :
    ∃ state,
      ExecSteps impl fuel q.start state ∧
      runProgram fuel impl (resumeFilteredProgram q.first q.steps extras) `main q.args {} =
        .outOfFuel { state with program := resumeFilteredProgram q.first q.steps extras } := by
  obtain ⟨state, hSteps, _⟩ := papRunSource_runProgram_outOfFuel_of_lt q impl hlt
  have hAgree := findDecl?_pairProgram_to_resumeFilteredProgram q.first q.steps extras hNotProject
  have hSteps' := (execSteps_program_transfer hAgree impl rfl hSteps).2
  exact ⟨state, hSteps, FirBlueprint.Targets.SourceFuel.exhausted_iff.mpr hSteps'⟩

/-- Actual source execution of `resumeFilteredProgram first steps extras` under
`rejectExternals` with exact fuel `steps.length + 8` returns the selected tagged
argument `.object (.tagged (if first then a else b))` for arbitrary `a b : UInt64`,
balanced `steps` (exclusive or shared), and nonshadowing `extras`. -/
theorem resumeFilteredProgram_runProgram_exact_fuel
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (a b : UInt64) {owners : Nat}
    (hBalanced : rcBalance 1 steps = some owners)
    (hNotProject : `project ∉ extras.map Prod.fst) :
    runProgram (steps.length + 8) rejectExternals
      (resumeFilteredProgram first steps extras) `main
      #[.object (.tagged a), .object (.tagged b)] =
      .done (ReturnedObservation
        (PairProgram.Invocation.consumed ⟨first, steps, a, b, owners, hBalanced⟩)
        (.object (.tagged (if first then a else b)))) := by
  let q : PairProgram.Invocation := ⟨first, steps, a, b, owners, hBalanced⟩
  have hDone :=
    (resumeFilteredProgram_runProgram_done_obs_iff q extras hNotProject
      rejectExternals (steps.length + 8) (ReturnedObservation q.consumed q.answer)).mpr
      ⟨Nat.le_refl _, rfl⟩
  have hAns : q.answer = .object (.tagged (if first then a else b)) :=
    answer_eq_tagged first a b
  simpa [q, PairProgram.Invocation.args, PairProgram.Invocation.left,
    PairProgram.Invocation.right, hAns] using hDone

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
