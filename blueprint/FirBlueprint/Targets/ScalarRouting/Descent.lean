import FirBlueprint.Targets.ScalarRouting.Frames

/-!
# Persistent callers

In an infinite source run, look for the first nonreturning child
of the current activation. A child that returns lets us continue
the search in a smaller piece of the caller's syntax.

At such a child, remove the saved stack, simulate the isolated run
and put the callers back underneath it. Determinism at each target
step identifies this framed execution with the original path. Thus
the actual callers persist even *between* matched cuts.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness

namespace Fir.Scalar

variable {p : ImpureProgram} {impl : ExternalImpl}

variable (src : SourceRun impl) in
/-- The current activation never produces a value for its caller. -/
def Pending (i : Nat) : Prop :=
  ¬ ∃ j ≥ i, ∃ v, (src.state j).control = .yielded v ∧
    (src.state j).frames = (src.state i).frames

variable {src : SourceRun impl}

/-- Removing the bottom of the stack gives a run of the same machine
from this activation on its own. The original stack remains underneath
at every source step. -/
theorem Pending.trim {i : Nat} (h : Pending src i)
    (trim : ∀ j, Trims (src.state j) (src.state (j+1))) :
    ∃ solo : SourceRun impl, solo.state 0 = {src.state i with frames := []} ∧
      ∀ n, src.state (i+n) = withFrameSuffix (solo.state n) (src.state i).frames := by
  let base := (src.state i).frames
  let Top := fun n => {fs // (src.state (i+n)).frames = fs ++ base}
  have step (n : Nat) (fs : Top n) :
      ∃ more, (src.state (i+(n+1))).frames = more ++ base ∧
        executeStep impl {src.state (i+n) with frames := fs.val} =
          .next {src.state (i+(n+1)) with frames := more} := by
    obtain ⟨more, stack, head⟩ :=
      trim (i+n) fs.property (fun v ctrl eq => h ⟨i+n, by omega, v, ctrl, eq⟩)
    exact ⟨more, stack, by simp only [executeStep, head]; rfl⟩
  let parts : ∀ n, Top n := Nat.rec ⟨[], rfl⟩ fun n fs =>
    ⟨Classical.choose (step n fs), (Classical.choose_spec (step n fs)).1⟩
  refine ⟨⟨fun n => {src.state (i+n) with frames := (parts n).val},
    fun n => (Classical.choose_spec (step n (parts n))).2⟩, rfl, fun n => ?_⟩
  have stack : (src.state (i+n)).frames = (parts n).val ++ (src.state i).frames :=
    (parts n).property
  simp only [withFrameSuffix, ← stack]
  rfl

variable (src : SourceRun impl)

private theorem advanceAt {i t}
    (head : coreStep (src.state i) = .next t) : src.state (i+1) = t := by
  have step : executeStep impl (src.state i) = .next (src.state (i+1)) := src.step_next i
  simp only [executeStep, head] at step
  exact (ExecResult.next.inj step).symm

private theorem enter {i name args tail body} {decl : LCNF.LetDecl .impure}
    {d : LCNF.Decl .impure}
    (active : (src.state i).control = .code (.let decl tail))
    (site : decl.value = .fap name args) (positive : args.isEmpty = false)
    (found : (src.state i).program.findDecl? name = some d)
    (defined : d.value = .code body) (arity : args.size = d.params.size) :
    (∃ vs, (src.state (i+1)).control = .invokeName name vs) ∧
    (src.state (i+2)).control = .code body ∧
    (src.state (i+2)).program = (src.state i).program ∧
    (src.state (i+2)).frames =
      .bind decl.fvarId tail (src.state i).env (src.state i).joins :: (src.state i).frames := by
  obtain ⟨vs, count, first, _⟩ := calling (impl := impl) (src.step_next i) active site
  have pos := positiveArity positive arity
  obtain ⟨_, second, _⟩ := entering (impl := impl) (src.step_next (i+1))
    (name := name) (vs := vs) (by rw [first]) (by rw [first]; exact found)
    defined (count.trans arity) pos
  rw [second, first]
  exact ⟨⟨vs, rfl⟩, rfl, rfl, rfl⟩

private theorem Pending.later {src : SourceRun impl} {i j}
    (h : Pending src i) (le : i ≤ j) (same : (src.state j).frames = (src.state i).frames) :
    Pending src j := by
  rintro ⟨m, bound, v, yielded, eq⟩
  exact h ⟨m, le.trans bound, v, yielded, eq.trans same⟩

/-- A pending activation must itself make a pending call. Skip a
returning child by following its actual yield back into the caller.
Only the caller's remaining code is smaller in the induction. -/
private theorem descend {i code}
    (program : ∀ n, (src.state n).program = p)
    (shape : Body p code) (active : (src.state i).control = .code code)
    (pending : Pending src i) :
    ∃ j ≥ i, ∃ name args, (src.state j).control = .invokeName name args ∧
      (∃ body, (src.state (j+1)).control = .code body) ∧
      binds (src.state (j+1)).frames = binds (src.state i).frames + 1 ∧
      Pending src (j+1) := by
  induction shape generalizing i with
  | ret =>
    obtain ⟨v, step, _⟩ := returning (impl := impl) (src.step_next i) active
    exact (pending ⟨i+1, Nat.le_succ _, v, by rw [step], by rw [step]⟩).elim
  | branch _ walk =>
    obtain ⟨alt, mem, step, _⟩ := branching (impl := impl) (src.step_next i) active
    have same : (src.state (i+1)).frames = (src.state i).frames := by rw [step]
    obtain ⟨j, le, name, args, hit, body, count, child⟩ := walk alt mem
      (i := i+1) (by rw [step]) (pending.later (Nat.le_succ _) same)
    exact ⟨j, by omega, name, args, hit, body, same ▸ count, child⟩
  | @call decl tail _ _ _ _ site positive found defined arity _ walk =>
    obtain ⟨⟨vs, staged⟩, head, _, stack⟩ := enter src active site positive
      ((program i).symm ▸ found) defined arity
    by_cases h : ∃ j ≥ i+2, ∃ v, (src.state j).control = .yielded v ∧
        (src.state j).frames = (src.state (i+2)).frames
    · obtain ⟨j, le, v, yielded, frames⟩ := h
      rw [stack] at frames
      have step : src.state (j+1) = { src.state j with
          control := .code tail, env := bind (src.state i).env decl.fvarId v,
          joins := (src.state i).joins, frames := (src.state i).frames } :=
        advanceAt src (i := j) (by simp only [coreStep, yielded, frames])
      have same : (src.state (j+1)).frames = (src.state i).frames := by rw [step]
      obtain ⟨l, le', n, args, hit, body, count, child⟩ := walk (i := j+1)
        (by rw [step]) (pending.later (by omega) same)
      exact ⟨l, by omega, n, args, hit, body, same ▸ count, child⟩
    · exact ⟨i+1, Nat.le_succ _, _, vs, staged, ⟨_, head⟩, by rw [stack]; rfl, h⟩

/-- The root of an infinite run cannot yield. Repeatedly select the
pending call in its body. This is a fact about the source alone. -/
theorem pendingCalls {code}
    (live : ∀ m, Active p (src.state m))
    (active : (src.state 0).control = .code code) (empty : (src.state 0).frames = []) :
    ∃ j : Nat → Nat, ∀ n, j n < j (n+1) ∧
      (∃ name args, (src.state (j n)).control = .invokeName name args) ∧
      Pending src (j n+1) ∧ binds (src.state (j n+1)).frames = n+1 := by
  let Live := fun n i => (∃ c, (src.state i).control = .code c) ∧
    Pending src i ∧ binds (src.state i).frames = n
  let Point := fun n => {i // Live n i}
  have first : Live 0 0 := by
    refine ⟨⟨_, active⟩, ?_, by rw [empty]; rfl⟩
    rintro ⟨j, _, v, term, stack⟩
    have step : executeStep impl (src.state j) = .next (src.state (j+1)) := src.step_next j
    simp only [executeStep, coreStep, term, stack, empty] at step
    contradiction
  have next (n) (a : Point n) : ∃ j ≥ a.val,
      (∃ name args, (src.state j).control = .invokeName name args) ∧ Live (n+1) (j+1) := by
    obtain ⟨⟨c, head⟩, pending, level⟩ := a.property
    have ready := (live a.val).ready
    rw [head, Ready] at ready
    obtain ⟨j, le, name, args, stage, body, deep, child⟩ :=
      descend src (fun m => (live m).program) ready head pending
    exact ⟨j, le, ⟨name, args, stage⟩, body, child, by rw [deep, level]⟩
  let seq : ∀ n, Point n := Nat.rec ⟨0, first⟩ fun n a =>
    ⟨Classical.choose (next n a) + 1, (Classical.choose_spec (next n a)).2.2⟩
  let j := fun n => Classical.choose (next n (seq n))
  have chosen (n) : (seq n).val ≤ j n ∧
      (∃ name args, (src.state (j n)).control = .invokeName name args) ∧ Live (n+1) (j n+1) :=
    Classical.choose_spec (next n (seq n))
  refine ⟨j, ?_⟩
  intro n
  have later : j n + 1 ≤ j (n+1) := (chosen (n+1)).1
  obtain ⟨_, ⟨name, args, staged⟩, _, stays, count⟩ := chosen n
  exact ⟨later, ⟨name, args, staged⟩, stays, count⟩

variable {sym : Fir.Wasm.Module} {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
  {root : AbiKind} {w : RefinementWitness} {dst : TargetRun target hosts} {k : Nat → Nat}

variable {src} in
/-- If an activation runs forever, its callers remain saved even
between cuts, at every structured transition of the original run. -/
theorem Tracks.held {i code}
    (run : Tracks p sym target hosts impl root w src dst k)
    (active : (src.state i).control = .code code) (pending : Pending src i) :
    (∀ j ≥ i, (src.state i).frames <:+ (src.state j).frames) ∧
    (∀ m ≥ k i, (dst.state (k i)).frames <:+ (dst.state m).frames) := by
  obtain ⟨solo, start, top⟩ := pending.trim fun n =>
    ((run.link n).active.next run.fragment (src.step_next n)).2.2.trim
  constructor
  · intro j le
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨_, (congrArg MachineState.frames (top n)).symm⟩
  obtain ⟨result, pair⟩ := (atCode (run.link i).paired active).isolate
  have live : Active p {src.state i with frames := []} :=
    ⟨(run.link i).active.program, (run.link i).active.ready, by simp⟩
  obtain ⟨inner, alone, _⟩ := tracks run.fragment live pair solo start
  intro m le
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [dst.withCallers inner alone n]
  exact ⟨_, rfl⟩

/-- One strictly ordered sequence of suspended callers, indexed by the
depth before entry. Both saved stacks remain suffixes through every later
step of their respective machines. No bound on intervening calls or returns is required. -/
def Descent (src : SourceRun impl) (dst : TargetRun target hosts) (k : Nat → Nat) : Prop :=
  ∃ j : Nat → Nat, ∀ n,
    let i := j n
    i < j (n+1) ∧ k i < k (j (n+1)) ∧
    (∃ name args, (src.state i).control = .invokeName name args) ∧
    Pending src (i+1) ∧
    depth (dst.state (k i)).frames = n ∧ depth (dst.state (k i + 1)).frames = n+1 ∧
    (∀ m ≥ i+1, (src.state (i+1)).frames <:+ (src.state m).frames) ∧
    (∀ j ≥ k i + 1, (dst.state (k i + 1)).frames <:+ (dst.state j).frames)

/-- Match every persistent call with its real target transition. -/
theorem Tracks.descent {code}
    (run : Tracks p sym target hosts impl root w src dst k)
    (active : (src.state 0).control = .code code) (empty : (src.state 0).frames = []) :
    Descent src dst k := by
  obtain ⟨j, chain⟩ := pendingCalls src (fun i => (run.link i).active) active empty
  refine ⟨j, fun n => ?_⟩
  obtain ⟨later, ⟨name, args, staged⟩, stays, count⟩ := chain n
  obtain ⟨one, ⟨entry⟩⟩ := run.enter staged
  have deep := ((atCode (run.link _).paired entry.active).calls).trans count
  have before : depth (dst.state (k (j n))).frames = n := by
    rw [entry.pushed] at deep
    exact Nat.succ.inj deep
  have lt := run.mono _ _ later
  rw [one] at lt deep
  refine ⟨later, lt, ⟨name, args, staged⟩, stays, before, deep, ?_⟩
  have h := run.held entry.active stays
  rw [one] at h
  exact h

/-- Every fixed call-depth budget is eventually exceeded for good,
including during returns from all subsequent finite side calls. -/
theorem Descent.unbounded {src : SourceRun impl} (spine : Descent src dst k) :
    ∀ limit, ∃ start, ∀ m ≥ start, limit < depth (dst.state m).frames := by
  obtain ⟨j, chain⟩ := spine
  intro limit
  obtain ⟨_, _, _, _, _, count, _, held⟩ := chain limit
  refine ⟨k (j limit) + 1, ?_⟩
  intro m bound
  calc
    limit < depth (dst.state (k (j limit) + 1)).frames := by rw [count]; omega
    _ ≤ depth (dst.state m).frames := ((held m bound).filter isCall).length_le
end Fir.Scalar
