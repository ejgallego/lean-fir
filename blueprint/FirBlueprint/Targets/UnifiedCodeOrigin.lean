import FirBlueprint.Targets.UnifiedGuardedPreservation

/-! Running code, saved continuations and jump destinations all come
from declarations of the original program, under any external handler. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open Fir.LeanIR.ImpureHygiene (codeBinders)
open private FirBlueprint.Targets.CoreFragment.altBindersSublist from FirBlueprint.Targets.CoreFragmentLowering
open private selectedAlternative from FirBlueprint.Targets.JoinFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment

def continuation? : LCNF.Code .impure → Option (LCNF.Code .impure)
  | .let _ k | .jp _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ _ k | .dec _ _ _ _ _ k | .del _ k => some k
  | .return _ | .unreach _ | .cases _ | .jmp .. => none

/-- Syntactic provenance, without claiming reachability. -/
inductive Origin (p : ImpureProgram) : LCNF.Code .impure → Prop where
  | declaration (found : p.findDecl? name = some decl) (source : decl.value = .code body) :
      Origin p body
  | tail {code : LCNF.Code .impure} (outer : Origin p code) (next : continuation? code = some rest) : Origin p rest
  | join (outer : Origin p (.jp decl rest)) : Origin p decl.value
  | branch (outer : Origin p (.cases cs)) (member : alt ∈ cs.alts.toList) :
      Origin p alt.getCode

namespace Origin

variable {p : ImpureProgram}

private def Joins (p : ImpureProgram) (joins : JoinEnv) : Prop :=
  ∀ id decl, Fir.LeanIR.Impure.findJoinPoint? joins id = some decl → Origin p decl.value

private def FrameOK (p : ImpureProgram) : Frame → Prop
  | .bind _ code _ joins => Origin p code ∧ Joins p joins
  | _ => True

private def Frames (p : ImpureProgram) (frames : List Frame) : Prop :=
  ∀ frame ∈ frames, FrameOK p frame

private def ControlOK (p : ImpureProgram) : Control → Prop
  | .code body => Origin p body
  | _ => True

private structure Valid (p : ImpureProgram) (s : MachineState) : Prop where
  program : s.program = p
  joins : Joins p s.joins
  frames : Frames p s.frames
  control : ControlOK p s.control

private theorem Frames.cons {fs f} (tail : Frames p fs) (head : FrameOK p f) : Frames p (f :: fs) := by
  intro g h
  rcases List.mem_cons.mp h with rfl | mem
  · exact head
  · exact tail g mem

private theorem Joins.cons {js} {j : LCNF.FunDecl .impure} (prev : Joins p js)
    (ok : Origin p j.value) : Joins p ((j.fvarId, j) :: js) := by
  intro id decl found
  rw [Fir.LeanIR.Impure.findJoinPoint?] at found
  split at found
  · cases found
    exact ok
  · exact prev _ _ found

/-- A blocked external resumes with a value, preserving all saved code. -/
private def ResultOK (p : ImpureProgram) : CoreResult → Prop
  | .next s => Valid p s
  | .external req s => ∀ response, Valid p (resumeExternal req s response)
  | .done _ => True

private theorem invoke {s : MachineState} (ok : Valid p s) (name : Name) (args : Array Value) :
    ResultOK p (invokeDecl s name args) := by
  unfold invokeDecl
  split
  · trivial
  · rename_i decl found
    split
    · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
    · dsimp only
      cases bindParams decl.params (args.extract 0 decl.params.size)
      · trivial
      · have foundP : p.findDecl? name = some decl := by rw [← ok.program]; exact found
        have pushed : Frames p (if (args.extract decl.params.size args.size).isEmpty then s.frames
            else .apply (args.extract decl.params.size args.size) :: s.frames) := by
          split
          · exact ok.frames
          · exact ok.frames.cons trivial
        have frames : ∀ fs, Frames p fs →
            Frames p (if decl.params.isEmpty && args.isEmpty then .cache name :: fs else fs) := by
          intro fs h
          split
          · exact h.cons trivial
          · exact h
        have empty : Joins p [] := by intro _ _ h; contradiction
        cases code : decl.value
        · exact ⟨ok.program, empty, frames _ pushed, .declaration foundP code⟩
        · intro response
          exact ⟨ok.program, empty, frames _ pushed, trivial⟩


private theorem Valid.core {s : MachineState} (ok : Valid p s) : ResultOK p (coreStep s) := by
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
      have tail : Frames p fs := fun f mem => ok.frames f (by rw [frames]; exact List.mem_cons_of_mem _ mem)
      cases frame with
      | bind => exact ⟨ok.program, head.2, tail, head.1⟩
      | apply | cache => exact ⟨ok.program, ok.joins, tail, trivial⟩
  | code code =>
    rw [ctrl] at valid
    change Origin p code at valid
    cases code <;> try contradiction
    case «let» decl tail =>
      have rest : Origin p tail := valid.tail rfl
      dsimp only
      split
      · trivial
      · exact ⟨ok.program, ok.joins, ok.frames, rest⟩
      · exact ⟨ok.program, ok.joins, ok.frames.cons ⟨rest, ok.joins⟩, trivial⟩
      · exact ⟨ok.program, ok.joins, ok.frames.cons ⟨rest, ok.joins⟩, trivial⟩
    case jp =>
      exact ⟨ok.program, ok.joins.cons valid.join, ok.frames, valid.tail rfl⟩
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
            exact ⟨ok.program, ok.joins, ok.frames, valid.branch mem⟩
          · trivial
    case «return» =>
      dsimp only
      split
      · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
      · trivial
    case unreach => trivial
    case inc | dec | oset | uset | sset | setTag | del =>
      dsimp only
      repeat' first
        | exact ⟨ok.program, ok.joins, ok.frames, valid.tail rfl⟩
        | trivial
        | split

private theorem Valid.advance {s t : MachineState} {impl : ExternalImpl} (ok : Valid p s)
    (step : executeStep impl s = .next t) : Valid p t := by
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

private theorem Valid.after {s t : MachineState} {impl n} (ok : Valid p s)
    (path : ExecSteps impl n s t) : Valid p t := by
  induction path with
  | refl => exact ok
  | step step _ ih => exact ih (ok.advance step)

theorem reachable {entry args runtime impl n current}
    (path : ExecSteps impl n (initialState p entry args runtime) current) :
    current.program = p ∧ ∀ code, current.control = .code code → Origin p code := by
  have start : Valid p (initialState p entry args runtime) :=
    ⟨rfl, by intro _ _ h; contradiction, by intro _ h; contradiction, trivial⟩
  have now := start.after path
  refine ⟨now.program, ?_⟩
  intro code ctrl
  have valid := now.control
  rw [ctrl] at valid
  exact valid

/-- The runtime join environment may differ from the lexical one.
Every reached code block still has an original lexical check. -/
theorem checked {entry body} (source : UnifiedProgram p entry) (origin : Origin p body) :
    ∃ joins, CheckedBody p joins body := by
  induction origin with
  | declaration found code => exact ⟨[], checkedDeclaration source found code⟩
  | join _ ih =>
    obtain ⟨_, checked⟩ := ih
    exact ⟨_, checked.joinParts.2⟩
  | branch _ mem ih =>
    obtain ⟨joins, unique, locals, kind, ok⟩ := ih
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at ok
    have sub := FirBlueprint.Targets.CoreFragment.altBindersSublist mem
    rw [codeBinders] at unique
    exact ⟨joins, ((sub.append_left _).map FVarId.name).nodup unique,
      locals, kind, ok.2 ⟨_, Array.mem_toList_iff.mp mem⟩ (by simp)⟩
  | @tail rest code _ next ih =>
    obtain ⟨joins, checked⟩ := ih
    cases code <;> simp only [continuation?, Option.some.injEq] at next <;> try contradiction
    all_goals subst rest
    case «let» => exact ⟨_, checked.letParts.2⟩
    case jp => exact ⟨_, checked.joinParts.1⟩
    all_goals
      obtain ⟨unique, locals, kind, ok⟩ := checked
      simp only [checkUnifiedCode, Bool.and_eq_true] at ok
      first
      | contradiction
      | rw [codeBinders] at unique
        exact ⟨joins, unique, locals, kind, ok.2⟩

end Origin

end FirBlueprint.Targets.UnifiedFragment
