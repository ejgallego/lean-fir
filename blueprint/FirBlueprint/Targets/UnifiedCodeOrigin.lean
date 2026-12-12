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

/-- Code that may become active after an arbitrary call or jump needs
a fresh check. A direct value binding or increment may instead carry
information about the actual local environment and runtime forward. -/
structure BlockPolicy (p : ImpureProgram) where
  start : LCNF.Code .impure → Prop
  active : LCNF.Code .impure → RuntimeState → Env → Prop
  enter : ∀ {code}, start code → ∀ {rt env}, active code rt env
  declaration : ∀ {name decl body}, p.findDecl? name = some decl →
    decl.value = .code body → start body
  binding : ∀ {s : MachineState} {decl body rt action},
    active (.let decl body) s.runtime s.env →
    evalLetValue s decl = .ok (rt, action) →
    match action with
    | .value v => active body rt (bind s.env decl.fvarId v)
    | _ => start body
  join : ∀ {rt env decl body}, active (.jp decl body) rt env → start decl.value ∧ start body
  branch : ∀ {rt env cs alt}, active (.cases cs) rt env → alt ∈ cs.alts.toList → start alt.getCode
  increment : ∀ {rt env id amount check persist body rt'},
    active (.inc id amount check persist body) rt env →
    ((persist = true ∧ rt' = rt) ∨ (persist = false ∧ ∃ v, lookupValue env id = .ok v ∧
        incValue rt v amount check = .ok rt')) →
    active body rt' env
  remaining : ∀ {rt env code body}, active code rt env → continuation? code = some body →
    (match code with | .let .. | .inc .. | .jp .. => False | _ => True) → start body

namespace BlockPolicy

variable {p : ImpureProgram} {rule : BlockPolicy p}

private def Joins (rule : BlockPolicy p) (joins : JoinEnv) : Prop :=
  ∀ id decl, Fir.LeanIR.Impure.findJoinPoint? joins id = some decl → rule.start decl.value

private def FrameOK (rule : BlockPolicy p) : Frame → Prop
  | .bind _ code _ joins => rule.start code ∧ Joins rule joins
  | _ => True

private def Frames (rule : BlockPolicy p) (frames : List Frame) : Prop :=
  ∀ frame ∈ frames, FrameOK rule frame

private def ControlOK (rule : BlockPolicy p) (rt : RuntimeState) (env : Env) : Control → Prop
  | .code body => rule.active body rt env
  | _ => True

private structure Valid (rule : BlockPolicy p) (s : MachineState) : Prop where
  program : s.program = p
  joins : Joins rule s.joins
  frames : Frames rule s.frames
  control : ControlOK rule s.runtime s.env s.control

private theorem Frames.cons {fs f} (tail : Frames rule fs) (head : FrameOK rule f) : Frames rule (f :: fs) := by
  intro g h
  rcases List.mem_cons.mp h with rfl | mem
  · exact head
  · exact tail g mem

private theorem Joins.cons {js} {j : LCNF.FunDecl .impure} (prev : Joins rule js)
    (ok : rule.start j.value) : Joins rule ((j.fvarId, j) :: js) := by
  intro id decl found
  rw [Fir.LeanIR.Impure.findJoinPoint?] at found
  split at found
  · cases found
    exact ok
  · exact prev _ _ found

/-- A blocked external resumes with a value, preserving all saved code. -/
private def ResultOK (rule : BlockPolicy p) : CoreResult → Prop
  | .next s => Valid rule s
  | .external req s => ∀ response, Valid rule (resumeExternal req s response)
  | .done _ => True

private theorem invoke {s : MachineState} (ok : Valid rule s) (name : Name) (args : Array Value) :
    ResultOK rule (invokeDecl s name args) := by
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
        have pushed : Frames rule (if (args.extract decl.params.size args.size).isEmpty then s.frames
            else .apply (args.extract decl.params.size args.size) :: s.frames) := by
          split
          · exact ok.frames
          · exact ok.frames.cons trivial
        have frames : ∀ fs, Frames rule fs →
            Frames rule (if decl.params.isEmpty && args.isEmpty then .cache name :: fs else fs) := by
          intro fs h
          split
          · exact h.cons trivial
          · exact h
        have empty : Joins rule [] := by intro _ _ h; contradiction
        cases code : decl.value
        · exact ⟨ok.program, empty, frames _ pushed, rule.enter (rule.declaration foundP code)⟩
        · intro response
          exact ⟨ok.program, empty, frames _ pushed, trivial⟩


private theorem Valid.core {s : MachineState} (ok : Valid rule s) : ResultOK rule (coreStep s) := by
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
        exact ⟨ok.program, ok.joins, ok.frames, by simp [ctrl, ControlOK]⟩
    · trivial
  | yielded v =>
    cases frames : s.frames with
    | nil => trivial
    | cons frame fs =>
      have head := ok.frames frame (by simp [frames])
      have tail : Frames rule fs := fun f mem => ok.frames f (by rw [frames]; exact List.mem_cons_of_mem _ mem)
      cases frame with
      | bind => exact ⟨ok.program, head.2, tail, rule.enter head.1⟩
      | apply | cache => exact ⟨ok.program, ok.joins, tail, trivial⟩
  | code code =>
    rw [ctrl] at valid
    change rule.active code s.runtime s.env at valid
    cases code <;> try contradiction
    case «let» decl tail =>
      dsimp only
      split
      · trivial
      · rename_i val
        exact ⟨ok.program, ok.joins, ok.frames, rule.binding (s := s) valid val⟩
      · rename_i val
        exact ⟨ok.program, ok.joins,
          ok.frames.cons ⟨rule.binding (s := s) valid val, ok.joins⟩, trivial⟩
      · rename_i val
        exact ⟨ok.program, ok.joins,
          ok.frames.cons ⟨rule.binding (s := s) valid val, ok.joins⟩, trivial⟩
    case jp =>
      have parts := rule.join valid
      exact ⟨ok.program, ok.joins.cons parts.1, ok.frames, rule.enter parts.2⟩
    case jmp =>
      dsimp only
      split
      · trivial
      · rename_i decl found
        split
        · trivial
        · split
          · trivial
          · exact ⟨ok.program, ok.joins, ok.frames, rule.enter (ok.joins _ _ found)⟩
    case cases =>
      dsimp only
      split
      · trivial
      · split
        · trivial
        · split
          · rename_i arm chosen
            obtain ⟨alt, mem, rfl⟩ := selectedAlternative chosen
            exact ⟨ok.program, ok.joins, ok.frames, rule.enter (rule.branch valid mem)⟩
          · trivial
    case «return» =>
      dsimp only
      split
      · exact ⟨ok.program, ok.joins, ok.frames, trivial⟩
      · trivial
    case unreach => trivial
    case inc =>
      dsimp only
      split
      · exact ⟨ok.program, ok.joins, ok.frames, rule.increment valid (.inl ⟨by assumption, rfl⟩)⟩
      · rename_i skip
        split
        · trivial
        · rename_i v found
          split
          · rename_i changed
            exact ⟨ok.program, ok.joins, ok.frames,
              rule.increment valid (.inr ⟨Bool.eq_false_iff.mpr skip, v, found, changed⟩)⟩
          · trivial
    case dec | oset | uset | sset | setTag | del =>
      dsimp only
      repeat' first
        | exact ⟨ok.program, ok.joins, ok.frames, rule.enter (rule.remaining valid rfl trivial)⟩
        | trivial
        | split

private theorem Valid.advance {s t : MachineState} {impl : ExternalImpl} (ok : Valid rule s)
    (step : executeStep impl s = .next t) : Valid rule t := by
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

private theorem Valid.after {s t : MachineState} {impl n} (ok : Valid rule s)
    (path : ExecSteps impl n s t) : Valid rule t := by
  induction path with
  | refl => exact ok
  | step step _ ih => exact ih (ok.advance step)

theorem reachable (rule : BlockPolicy p) {entry args runtime impl n current}
    (path : ExecSteps impl n (initialState p entry args runtime) current) :
    current.program = p ∧ ∀ code, current.control = .code code → rule.active code current.runtime current.env := by
  have start : Valid rule (initialState p entry args runtime) :=
    ⟨rfl, by intro _ _ h; contradiction, by intro _ h; contradiction, trivial⟩
  have now := start.after path
  refine ⟨now.program, ?_⟩
  intro code ctrl
  have valid := now.control
  rw [ctrl] at valid
  exact valid

end BlockPolicy

namespace Origin

variable {p : ImpureProgram}

private def policy (p : ImpureProgram) : BlockPolicy p where
  start := Origin p
  active code _ _ := Origin p code
  enter h := h
  declaration := .declaration
  binding := by
    intro _ _ _ _ action outer _
    cases action <;> exact outer.tail rfl
  join outer := ⟨outer.join, outer.tail rfl⟩
  branch outer mem := outer.branch mem
  increment outer _ := outer.tail rfl
  remaining outer next _ := outer.tail next

theorem reachable {entry args runtime impl n current}
    (path : ExecSteps impl n (initialState p entry args runtime) current) :
    current.program = p ∧ ∀ code, current.control = .code code → Origin p code :=
  (policy p).reachable path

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
