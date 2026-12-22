import FirBlueprint.Targets.ScalarRouting.Structured

/-!
# Exhaustion and traps in the Talos runner

A structured path has no budget. Talos uses fuel for nested calls
and control. We predict a result of the actual runner and show how
both the single-instruction executor and the program executor preserve
that prediction. The proof recurses on the target budget.

An infinite path predicts exhaustion at every budget. For an explicit
unreachable instruction, only the finite path leading to it needs to
be paid for. This proof uses the same zero loop parameter condition as
the existing finite return adequacy theorem.
-/

namespace FirTalos.Correctness
namespace Execution
variable {α : Type} {m : Wasm.Module} {h : Wasm.HostEnv α}
  {s t : StructuredWasmState α}

def Live (m : Wasm.Module) (h : Wasm.HostEnv α) (s : StructuredWasmState α) : Prop :=
  ∃ path : InfiniteTrajectory (StructuredWasmStep m h), path.state 0 = s

theorem Live.next (live : Live m h s) : ∃ t, StructuredWasmStep m h s t ∧ Live m h t := by
  obtain ⟨p, rfl⟩ := live
  exact ⟨p.state 1, p.step_next 0, ⟨fun n => p.state (n+1), fun n => p.step_next (n+1)⟩, rfl⟩

theorem Live.after (live : Live m h s) (tr : StructuredWasmStep m h s t) : Live m h t := by
  obtain ⟨_, head, rest⟩ := live.next
  rwa [structured_unique tr head]

theorem Live.prepend (live : Live m h t) (tr : StructuredWasmStep m h s t) : Live m h s := by
  obtain ⟨p, rfl⟩ := live
  let states : Nat → StructuredWasmState α := fun n => Nat.casesOn n s p.state
  refine ⟨⟨states, ?_⟩, rfl⟩
  rintro (_ | n)
  · exact tr
  · exact p.step_next n

/-- At this gas budget, the flat instruction at the cursor can reproduce
any successful fallthrough it has at any budget. A finite prefix needs
only finitely many such bounds. -/
def Paid (m : Wasm.Module) (h : Wasm.HostEnv α) (fuel : Nat) (s : StructuredWasmState α) : Prop :=
  ∀ {l i rest}, s.control = .running l (i :: rest) → StructuredWasmFlatInstruction m i →
    ∀ {other st' l'}, Wasm.execOne other m s.store l i h = .Fallthrough st' l' →
      Wasm.execOne fuel m s.store l i h ≠ .OutOfFuel

theorem Paid.mono {n k} (paid : Paid m h n s) (le : n ≤ k) : Paid m h k s := by
  intro l i rest ctrl flat other st' l' done
  have enough := paid ctrl flat done
  rwa [Wasm.execOne_fuel_mono le enough]

theorem Paid.exists (m : Wasm.Module) (h : Wasm.HostEnv α) (s : StructuredWasmState α) :
    ∃ n, Paid m h n s := by
  cases ctrl : s.control with
  | running l code =>
    cases code with
    | nil => exact ⟨0, fun eq => by simp [ctrl] at eq⟩
    | cons i rest =>
      by_cases can : ∃ n, Wasm.execOne n m s.store l i h ≠ .OutOfFuel
      · obtain ⟨n, found⟩ := can
        refine ⟨n, ?_⟩
        intro _ _ _ eq _ _ _ _ _
        cases ctrl.symm.trans eq
        exact found
      · refine ⟨0, ?_⟩
        intro _ _ _ eq _ n _ _ done
        cases ctrl.symm.trans eq
        exact (can ⟨n, by rw [done]; intro h; cases h⟩).elim
  | _ => exact ⟨0, fun eq => by simp [ctrl] at eq⟩

/-- For a divergent execution any gas is sufficient to witness exhaustion.
A finite path to an unreachable instruction needs a budget for each prefix
and at least one unit when the instruction itself is reached. -/
inductive Predicts (m : Wasm.Module) (h : Wasm.HostEnv α) :
    Wasm.Result α → Nat → StructuredWasmState α → Prop where
  | forever {n s} (more : Live m h s) : Predicts m h .OutOfFuel n s
  | stop {n st l rest fs} : Predicts m h (.Trap st "unreachable") (n + 1) ⟨st, .running l (.unreachable :: rest), fs⟩
  | step {n st s t} (move : StructuredWasmStep m h s t) (paid : Paid m h (n + 1) s)
      (more : Predicts m h (.Trap st "unreachable") n t) : Predicts m h (.Trap st "unreachable") (n + 1) s

variable {goal : Wasm.Result α} {n : Nat}

theorem Predicts.mono {k} (p : Predicts m h goal n s) (le : n ≤ k) :
    Predicts m h goal k s := by
  induction p generalizing k with
  | forever live => exact .forever live
  | stop => cases k with
    | zero => omega
    | succ => exact .stop
  | step move paid _ ih =>
    cases k with
    | zero => omega
    | succ => exact .step move (paid.mono le) (ih (by omega))

theorem Predicts.of_path {st}
    (path : FinitePath (StructuredWasmStep m h) n s t)
    (endPoint : ∃ gas, Predicts m h (.Trap st "unreachable") gas t) :
    ∃ gas, Predicts m h (.Trap st "unreachable") gas s := by
  induction path with
  | refl => exact endPoint
  | @cons before _ _ _ step _ ih =>
    obtain ⟨gas, tail⟩ := ih endPoint
    obtain ⟨f, pay⟩ := Paid.exists m h before
    exact ⟨max f gas + 1, .step step (pay.mono (by omega)) (tail.mono (by omega))⟩

theorem unreachable_stuck {st l rest fs}
    (step : StructuredWasmStep m h ⟨st, .running l (.unreachable :: rest), fs⟩ t) : False := by
  cases step with
  | @atomic gas _ _ _ _ _ _ _ _ done =>
    cases gas <;> simp [Wasm.execOne.eq_def] at done

theorem Predicts.after (p : Predicts m h goal n s) (step : StructuredWasmStep m h s t) :
    Predicts m h goal n t := by
  cases p with
  | forever live => exact .forever (live.after step)
  | stop => exact (unreachable_stuck step).elim
  | step head _ tail =>
    cases structured_unique head step
    exact tail.mono (Nat.le_succ _)

/-- A break back to the head of a loop needs to see the same bound.
The step used at the loop head merely replaces one explicit frame step. -/
theorem Predicts.redirect {u : StructuredWasmState α}
    (p : Predicts m h goal n s) (step : StructuredWasmStep m h s t)
    (instead : StructuredWasmStep m h u t) (cheap : Paid m h n u) :
    Predicts m h goal n u := by
  cases p with
  | forever live => exact .forever ((live.after step).prepend instead)
  | stop => exact (unreachable_stuck step).elim
  | step head _ tail =>
    cases structured_unique head step
    exact .step instead cheap tail

theorem Predicts.head (p : Predicts m h goal (n+1) s) :
    (∃ st l rest fs, s = ⟨st, .running l (.unreachable :: rest), fs⟩ ∧ goal = .Trap st "unreachable") ∨
      ∃ t, StructuredWasmStep m h s t ∧ (goal = .OutOfFuel ∨ Paid m h (n+1) s) ∧
        Predicts m h goal n t := by
  cases p with
  | forever live =>
    obtain ⟨t, step, rest⟩ := live.next
    exact .inr ⟨t, step, .inl rfl, .forever rest⟩
  | stop => exact .inl ⟨_, _, _, _, rfl, rfl⟩
  | step step paid tail => exact .inr ⟨_, step, .inr paid, tail⟩

theorem Predicts.absurd (bad : Predicts m h goal n s)
    (stuck : ∀ {t}, StructuredWasmStep m h s t → False)
    (other : ∀ {l rest}, s.control = .running l (.unreachable :: rest) → False) : False := by
  rcases (bad.mono (Nat.le_succ _)).head with ⟨_, _, _, _, rfl, _⟩ | ⟨_, tr, _⟩
  · exact other rfl
  · exact stuck tr

def Keeps (m : Wasm.Module) (h : Wasm.HostEnv α) (goal : Wasm.Result α)
    (fuel : Nat) (rest : Wasm.Program) (fs : List StructuredWasmFrame) : Wasm.Continuation α → Prop
  | .OutOfFuel => goal = .OutOfFuel
  | .Trap st msg => goal = .Trap st msg
  | .Fallthrough st l => Predicts m h goal fuel ⟨st, .running l rest, fs⟩
  | .Break k st l => Predicts m h goal fuel ⟨st, .breaking k l, fs⟩
  | .Return st vs => Predicts m h goal fuel ⟨st, .returning vs, fs⟩
  | _ => False

theorem Keeps.succ {n rest fs c} (k : Keeps m h goal n rest fs c) :
    Keeps m h goal (n+1) rest fs c := by
  cases c <;> simp only [Keeps] at k ⊢
  all_goals first | exact k | exact k.mono (Nat.le_succ n)

def One (m : Wasm.Module) (h : Wasm.HostEnv α) (goal : Wasm.Result α) (fuel : Nat) : Prop :=
  ∀ {st l i rest fs}, WasmInstructionHasZeroLoopParams i →
    Predicts m h goal fuel ⟨st, .running l (i :: rest), fs⟩ →
    Keeps m h goal fuel rest fs (Wasm.execOne fuel m st l i h)

def Many (m : Wasm.Module) (h : Wasm.HostEnv α) (goal : Wasm.Result α) (fuel : Nat) : Prop :=
  ∀ {st l prog fs}, WasmProgramHasZeroLoopParams prog →
    Predicts m h goal fuel ⟨st, .running l prog, fs⟩ →
    Keeps m h goal fuel [] fs (Wasm.exec fuel m st l prog h)

theorem many {fuel} (one : One m h goal fuel) : Many m h goal fuel := by
  intro st l prog fs shape live
  induction prog generalizing st l with
  | nil => rw [Wasm.exec]; exact live
  | cons i rest ih =>
    have k := one shape.1 live
    rw [Wasm.exec]
    cases e : Wasm.execOne fuel m st l i h <;> rw [e] at k
    case Fallthrough => exact ih shape.2 k
    all_goals exact k

theorem atom {fuel st l i rest fs f st' l'}
    (flat : StructuredWasmFlatInstruction m i)
    (paid : goal = .OutOfFuel ∨ Paid m h fuel ⟨st, .running l (i :: rest), fs⟩)
    (done : Wasm.execOne f m st l i h = .Fallthrough st' l')
    (live : Predicts m h goal fuel ⟨st', .running l' rest, fs⟩) :
    Keeps m h goal fuel rest fs (Wasm.execOne fuel m st l i h) := by
  by_cases e : Wasm.execOne fuel m st l i h = .OutOfFuel
  · rw [e]
    exact paid.resolve_right fun enough => enough rfl flat done e
  have eq : Wasm.execOne fuel m st l i h = Wasm.execOne f m st l i h := by
    rcases Nat.le_total fuel f with le | le
    · exact (Wasm.execOne_fuel_mono le e).symm
    · exact Wasm.execOne_fuel_mono le (by rw [done]; simp)
  rw [eq, done]
  exact live

theorem label {fuel r below rest fs c}
    (k : Keeps m h goal fuel [] (.label r below rest :: fs) c) :
    Keeps m h goal fuel rest fs
      (match (generalizing := false) c with
      | .Fallthrough s l => .Fallthrough s { l with values := l.values.take r ++ below }
      | .Break 0 s l => .Fallthrough s { l with values := l.values.take r ++ below }
      | .Break (n+1) s l => .Break n s l
      | other => other) := by
  cases c <;> simp only [Keeps] at k
  case Fallthrough => exact k.after .leaveLabel
  case Return => exact k.after .returnLabel
  case Break n _ _ =>
    cases n
    · exact k.after .breakLabelZero
    · exact k.after .breakLabelSucc
  all_goals first | exact k | contradiction

set_option maxHeartbeats 2500000 in
theorem one (shape : WasmModuleHasZeroLoopParams m) (fuel : Nat) : One m h goal fuel := by
  induction fuel with
  | zero =>
    intro st l i rest fs _ p
    rw [Wasm.execOne.eq_def]
    cases p
    exact rfl
  | succ f ih =>
    have prog : Many m h goal f := many ih
    intro st l i rest fs ok live
    rcases live.head with ⟨_, _, _, _, eq, rfl⟩ | ⟨_, step, pay, more⟩
    · cases eq
      rw [Wasm.execOne.eq_def]
      exact rfl
    cases step with
    | atomic flat done => exact atom (.atomic flat) pay done (more.mono (Nat.le_succ _))
    | importedCall found done => exact atom (.importedCall found) pay done (more.mono (Nat.le_succ _))
    | beginBreak | beginReturn =>
      simp only [Wasm.execOne.eq_def]
      exact more.mono (Nat.le_succ _)
    | @enterCall id fn _ _ _ _ miss found =>
      apply Keeps.succ
      have k := prog (shape fn (List.mem_iff_getElem?.mpr ⟨_, found⟩)) more
      simp only [Wasm.execOne.eq_def, Wasm.run_eq miss, found]
      generalize Wasm.exec _ _ _ _ _ _ = res at k ⊢
      cases res <;> simp only [Keeps] at k
      case Fallthrough => exact k.after .leaveCall
      case Return => exact k.after .returnCall
      case Break => exact False.elim (k.absurd (fun h => by cases h) (fun h => by cases h))
      all_goals first | exact k | contradiction
    | enterBlock =>
      apply Keeps.succ
      simp only [Wasm.execOne.eq_def]
      exact label (prog ok more)
    | enterIffThen nz =>
      apply Keeps.succ
      simp only [Wasm.execOne.eq_def, ite_eq_left nz]
      exact label (prog ok.1 more)
    | enterIffElse =>
      apply Keeps.succ
      simp only [Wasm.execOne.eq_def, ne_eq, not_true_eq_false, ite_false]
      exact label (prog ok.2 more)
    | @enterLoop a r body rest st l fs =>
      apply Keeps.succ
      obtain rfl := ok.1
      have k := prog ok.2 more
      simp only [Wasm.execOne_loop_succ]
      generalize Wasm.exec _ _ _ _ _ _ = res at k ⊢
      cases res <;> simp only [Keeps] at k
      case Fallthrough => exact k.after .leaveLoop
      case Return => exact k.after .returnLoop
      case Break n st' l' =>
        cases n
        · apply ih ok
          refine k.redirect .breakLoopZero ?_ ?_
          · simpa only [List.take_zero, List.nil_append, List.drop_zero] using
              (@StructuredWasmStep.enterLoop α m h 0 r body rest _ _ fs)
          · intro l i rest ctrl flat
            cases ctrl
            cases flat with
            | atomic shape => exact shape.elim
        · exact k.after .breakLoopSucc
      all_goals first | exact k | contradiction

theorem Predicts.run {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store α} {args gas}
    (prediction : Predicts m h goal gas (StructuredWasmState.functionEntry fn initial args))
    (shape : WasmModuleHasZeroLoopParams m)
    (miss : m.imports[idx]? = none) (found : m.funcs[idx - m.imports.length]? = some fn) :
    Wasm.run gas m idx initial args h = goal := by
  have k := many (one (goal := goal) (h := h) shape gas)
    (shape fn (List.mem_iff_getElem?.mpr ⟨_, found⟩))
    (fs := []) (l := fn.toLocals (args.take fn.numParams).reverse) (st := initial) prediction
  simp only [Wasm.run_eq miss, found]
  generalize Wasm.exec _ _ _ _ _ _ = res at k ⊢
  cases res <;> simp only [Keeps] at k
  case Fallthrough =>
    exact False.elim ((k.after .haltFallthrough).absurd (fun h => by cases h) (fun h => by cases h))
  case Return =>
    exact False.elim ((k.after .haltReturn).absurd (fun h => by cases h) (fun h => by cases h))
  case Break => exact False.elim (k.absurd (fun h => by cases h) (fun h => by cases h))
  case Trap | OutOfFuel => exact k.symm
  all_goals contradiction

end Execution

variable {α : Type} {m : Wasm.Module} {h : Wasm.HostEnv α}
    {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store α} {args : List Wasm.Value}

theorem InfiniteTrajectory.run_exhausts
    (path : InfiniteTrajectory (StructuredWasmStep m h))
    (start : path.state 0 = StructuredWasmState.functionEntry fn initial args)
    (shape : WasmModuleHasZeroLoopParams m)
    (miss : m.imports[idx]? = none) (found : m.funcs[idx - m.imports.length]? = some fn)
    (gas : Nat) : Wasm.run gas m idx initial args h = .OutOfFuel :=
  Execution.Predicts.run (gas := gas) (.forever ⟨path, start⟩) shape miss found

/-- A reachable unreachable instruction forces the Talos trap with the exact
store once the runner has sufficient fuel. The prefix bound is existential. -/
theorem FinitePath.run_unreachable {n st l rest fs}
    (path : FinitePath (StructuredWasmStep m h) n
      (StructuredWasmState.functionEntry fn initial args)
      ⟨st, .running l (.unreachable :: rest), fs⟩)
    (shape : WasmModuleHasZeroLoopParams m)
    (miss : m.imports[idx]? = none) (found : m.funcs[idx - m.imports.length]? = some fn) :
    ∃ bound, ∀ gas ≥ bound, Wasm.run gas m idx initial args h = .Trap st "unreachable" := by
  obtain ⟨n, prediction⟩ := Execution.Predicts.of_path (st := st) path ⟨1, .stop⟩
  exact ⟨n, fun gas le => (prediction.mono le).run shape miss found⟩

end FirTalos.Correctness
