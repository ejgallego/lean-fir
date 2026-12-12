import FirBlueprint.Targets.UnifiedGuardedPreservation

/-! A syntactic sufficient condition for all four run guards. The
invariant follows the actual machine, including saved continuations. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private caseBodySmaller joinBodySmaller from FirBlueprint.Contracts.UnifiedFragment
open private selectedAlternative from FirBlueprint.Targets.JoinFragmentPreservation
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Static

/-- Neither the scalar box check nor either Array resource test can
be required by a binding accepted here. -/
def checkValue : LCNF.LetValue .impure → Bool
  | .unbox .. => false
  | .fap name _ => name != ``Array.push && name != ``Array.get!Internal
  | _ => true

def checkBody : LCNF.Code .impure → Bool
  | .return _ | .jmp .. | .unreach .. => true
  | .let decl tail => checkValue decl.value && checkBody tail
  | .jp join tail => checkBody join.value && checkBody tail
  | .cases cs => cs.alts.attach.all fun alt => checkBody alt.val.getCode
  | .dec _ _ _ _ _ tail => checkBody tail
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf

def check (program : ImpureProgram) : Bool :=
  program.decls.all fun decl =>
    match decl.value with
    | .code code => checkBody code
    | .extern _ => true

private def Joins (joins : JoinEnv) : Prop :=
  ∀ id decl, Fir.LeanIR.Impure.findJoinPoint? joins id = some decl → checkBody decl.value = true

private def FrameOK : Frame → Prop
  | .bind _ code _ joins => checkBody code = true ∧ Joins joins
  | _ => True

private def Frames (frames : List Frame) : Prop := ∀ frame ∈ frames, FrameOK frame

private def ControlOK : Control → Prop
  | .code body => checkBody body = true
  | _ => True

private structure Valid (s : MachineState) : Prop where
  program : check s.program = true
  joins : Joins s.joins
  frames : Frames s.frames
  control : ControlOK s.control

private theorem Valid.guard {s : MachineState} (ok : Valid s) : StepGuard s := by
  have valid := ok.control
  unfold StepGuard
  cases ctrl : s.control <;> try trivial
  rw [ctrl] at valid
  rename_i code
  change checkBody code = true at valid
  cases code <;> try trivial
  case inc => simp [checkBody] at valid
  case «let» decl tail =>
    rw [checkBody, Bool.and_eq_true] at valid
    have allowed := valid.1
    change LetGuard s decl
    unfold LetGuard
    cases val : decl.value <;> try trivial
    case unbox => simp [val, checkValue] at allowed
    case fap =>
      simp only [val, checkValue, Bool.and_eq_true, bne_iff_ne] at allowed
      intro target data values found code operands
      exact ⟨fun eq => False.elim (allowed.1 eq), fun eq => False.elim (allowed.2 eq)⟩

private theorem Frames.cons {fs f} (tail : Frames fs) (head : FrameOK f) : Frames (f :: fs) := by
  intro g h
  rcases List.mem_cons.mp h with rfl | mem
  · exact head
  · exact tail g mem

private theorem Joins.cons {js} {j : LCNF.FunDecl .impure} (prev : Joins js)
    (ok : checkBody j.value = true) : Joins ((j.fvarId, j) :: js) := by
  intro id decl found
  rw [Fir.LeanIR.Impure.findJoinPoint?] at found
  split at found
  · cases found
    exact ok
  · exact prev _ _ found

/-- A blocked external resumes with a value, preserving all saved code. -/
private def ResultOK : CoreResult → Prop
  | .next s => Valid s
  | .external req s => ∀ response, Valid (resumeExternal req s response)
  | .done _ => True

private theorem invoke {s : MachineState} (ok : Valid s) (name : Name) (args : Array Value) :
    ResultOK (invokeDecl s name args) := by
  unfold invokeDecl
  split
  · trivial
  · rename_i decl found
    split
    · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
    · dsimp only
      cases bindParams decl.params (args.extract 0 decl.params.size)
      · trivial
      · have member := Array.mem_of_find?_eq_some found
        have checked := Array.all_eq_true'.mp ok.program decl member
        have pushed : Frames (if (args.extract decl.params.size args.size).isEmpty then s.frames
            else .apply (args.extract decl.params.size args.size) :: s.frames) := by
          split
          · exact ok.frames
          · exact ok.frames.cons trivial
        have frames : ∀ fs, Frames fs →
            Frames (if decl.params.isEmpty && args.isEmpty then .cache name :: fs else fs) := by
          intro fs h
          split
          · exact h.cons trivial
          · exact h
        have empty : Joins [] := by intro _ _ h; contradiction
        cases code : decl.value
        · exact ⟨ok.program, empty, frames _ pushed, by rw [code] at checked; exact checked⟩
        · intro response
          exact ⟨ok.program, empty, frames _ pushed, trivial⟩


private theorem Valid.core {s : MachineState} (ok : Valid s) : ResultOK (coreStep s) := by
  have valid := ok.control
  unfold coreStep
  cases ctrl : s.control with
  | invokeName name args =>
    dsimp only
    split
    · split
      · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
      · exact invoke ok _ _
    · exact invoke ok _ _
  | invokeValue fn args =>
    dsimp only
    unfold invokeClosure
    split
    · split
      · trivial
      · apply invoke
        exact ⟨ok.program, ok.joins, ok.frames, valid⟩
    · trivial
  | yielded v =>
    cases frames : s.frames with
    | nil => trivial
    | cons frame fs =>
      have head := ok.frames frame (by simp [frames])
      have tail : Frames fs := fun f mem => ok.frames f (by rw [frames]; exact List.mem_cons_of_mem _ mem)
      cases frame with
      | bind => exact ⟨ok.program, head.2, tail, head.1⟩
      | apply | cache => exact ⟨ok.program, ok.joins, tail, trivial⟩
  | code code =>
    rw [ctrl] at valid
    change checkBody code = true at valid
    cases code <;> simp only [checkBody, Bool.and_eq_true] at valid <;> try contradiction
    case «let» decl tail =>
      have rest := valid.2
      dsimp only
      split
      · trivial
      · exact ⟨ok.program, ok.joins, ok.frames, rest⟩
      · exact ⟨ok.program, ok.joins, ok.frames.cons ⟨rest, ok.joins⟩, trivial⟩
      · exact ⟨ok.program, ok.joins, ok.frames.cons ⟨rest, ok.joins⟩, trivial⟩
    case jp =>
      obtain ⟨body, tail⟩ := valid
      exact ⟨ok.program, ok.joins.cons body, ok.frames, tail⟩
    case jmp =>
      dsimp only
      split
      · trivial
      · rename_i decl found
        split
        · trivial
        · split
          · trivial
          · exact ⟨ok.program, ok.joins, ok.frames, ok.joins _ _ found⟩
    case cases =>
      dsimp only
      split
      · trivial
      · split
        · trivial
        · split
          · rename_i arm chosen
            obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
            have checked := Array.all_eq_true'.mp valid ⟨alt, Array.mem_toList_iff.mp mem⟩
              (Array.mem_attach ..)
            exact ⟨ok.program, ok.joins, ok.frames, checked⟩
          · trivial
    case «return» =>
      dsimp only
      split
      · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
      · trivial
    case unreach => trivial
    case dec =>
      dsimp only
      split
      · exact ⟨ok.program, ok.joins, ok.frames, valid⟩
      · split
        · trivial
        · split
          · exact ⟨ok.program, ok.joins, ok.frames, valid⟩
          · trivial

private theorem Valid.advance {s t : MachineState} {impl : ExternalImpl} (ok : Valid s)
    (step : executeStep impl s = .next t) : Valid t := by
  have core := ok.core
  unfold executeStep at step
  cases eq : coreStep s with
  | done => rw [eq] at step; contradiction
  | next =>
    rw [eq] at core step
    cases step
    exact core
  | external req wait =>
    rw [eq] at core step
    cases called : impl.call req wait.runtime with
    | error => simp [called] at step
    | ok resp =>
      simp only [called] at step
      cases step
      exact core resp

private theorem Valid.after {s t : MachineState} {impl n} (ok : Valid s)
    (path : ExecSteps impl n s t) : Valid t := by
  induction path with
  | refl => exact ok
  | step step _ ih => exact ih (ok.advance step)

/-- The check covers all arguments and initial runtimes at once. -/
theorem guards {program : ImpureProgram} (checked : check program = true)
    (entry : Name) (args : Array Value) (runtime : RuntimeState) :
    GuardsHold (initialState program entry args runtime) := by
  have start : Valid (initialState program entry args runtime) :=
    ⟨checked, by intro _ _ h; contradiction, by intro _ h; contradiction, trivial⟩
  intro _ _ _ path _
  exact (start.after path).guard


/-- For admitted programs passing the scan, a raw return suffices to
obtain a metered return. There is no runtime safety premise. -/
theorem measured_iff {program entry decl body args env runtime fuel obs value}
    (checked : check program = true)
    (source : UnifiedProgram program entry)
    (found : program.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (returned : obs.outcome = .returned value) :
    (∃ bytes, measuredProgram fuel program entry args runtime = some (.done obs, bytes)) ↔
      runProgram fuel validationExternals program entry args runtime = .done obs := by
  constructor
  · rintro ⟨_, metered⟩
    exact SourceMeter.run_eq metered
  · intro done
    exact (guards_iff_measured source found code positive bound done returned).mp
      (guards checked entry args runtime)

end FirBlueprint.Targets.UnifiedFragment.Static
