module

public import FirTalos.Binary.Linking

/-!
# A call of a helper as an operation

A proof about a helper is about `Wasm.run`: called with these arguments, it
returns these results. `operation_call` turns this into the premise of the
linking theorem, for an operation whose code is a call of the helper.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Wasm FirTalos.Correctness FirTalos.ExecSteps FirTalos.Binary.Endless

variable {α : Type} {m : Module} {env : HostEnv α}

/-- One step above the frame of a call. The frame can have any code and any frames below it. -/
theorem lift_step {x y : StructuredWasmState α} (h : StructuredWasmStep m env x y) (r : Nat) (below : List Value) (s : Locals)
    (rest : Program) (frames : List StructuredWasmFrame) (fs : List StructuredWasmFrame)
    (at_ : x.frames = fs ++ [.call r below s []]) :
    (∃ gs, y.frames = gs ++ [.call r below s []] ∧
      StructuredWasmStep m env ⟨x.store, x.control, fs ++ .call r below s rest :: frames⟩
        ⟨y.store, y.control, gs ++ .call r below s rest :: frames⟩) ∨
    ∃ s', y = ⟨y.store, .running s' [], []⟩ ∧
      StructuredWasmStep m env ⟨x.store, x.control, fs ++ .call r below s rest :: frames⟩ ⟨y.store, .running s' rest, frames⟩ := by
  cases h <;> dsimp only at at_ ⊢
  case importedCall => subst at_; exact .inl ⟨_, rfl, .importedCall (by assumption) (by assumption)⟩
  all_goals first
    | (subst at_; exact .inl ⟨_, rfl, by constructor! <;> assumption⟩)
    | (subst at_; exact .inl ⟨_ :: fs, rfl, by constructor! <;> assumption⟩)
    | (cases fs with
        | nil => simp at at_
        | cons g gs => simp at at_)
    | (cases fs with
        | nil => cases at_; exact .inr ⟨_, rfl, by constructor!⟩
        | cons g gs => cases at_; exact .inl ⟨gs, rfl, by constructor!⟩)
    | (cases fs with
        | nil => cases at_
        | cons g gs => cases at_; exact .inl ⟨_ :: gs, rfl, by constructor!⟩)
    | (cases fs with
        | nil => cases at_
        | cons g gs => cases at_; exact .inl ⟨gs, rfl, by constructor!⟩)

theorem depth_above (fs : List StructuredWasmFrame) (r : Nat) (below : List Value) (s : Locals) (rest : Program)
    (frames : List StructuredWasmFrame) : callDepth frames < callDepth (fs ++ .call r below s rest :: frames) := by
  induction fs with
  | nil => simp [callDepth]
  | cons f fs ih => cases f <;> simp only [List.cons_append, callDepth] <;> omega

/-- A call that comes back, seen as a walk that stays above its caller. -/
theorem lift_path {n : Module} {count : Nat} {x y : StructuredWasmState Unit} (path : FinitePath (StructuredWasmStep n {}) count x y)
    {s' : Locals} (last : y = ⟨y.store, .running s' [], []⟩) {r : Nat} {below : List Value} {s : Locals} (rest : Program)
    (frames : List StructuredWasmFrame) {new old : StructuredWasmState Unit → Prop}
    (above : ∀ z, callDepth frames < callDepth z.frames → old z) : ∀ {fs : List StructuredWasmFrame},
    x.frames = fs ++ [.call r below s []] →
    Walk n new old ⟨x.store, x.control, fs ++ .call r below s rest :: frames⟩ ⟨y.store, .running s' rest, frames⟩ := by
  induction path with
  | refl => intro fs at_; rw [last] at at_; simp at at_
  | cons first tail ih =>
    intro fs at_
    obtain ⟨gs, at', step⟩ | ⟨t, eq, step⟩ := lift_step first r below s rest frames fs at_
    · exact .before step (above _ (depth_above ..)) (ih last at')
    · cases tail with
      | refl => rw [last] at eq; cases eq; rw [last] at step ⊢; exact .one step
      | cons second more =>
        rw [eq] at second
        cases second
        cases more with
        | refl => cases last
        | cons third _ => cases third

/-- Take one step that leaves the old view unchanged. The two views may
coincide when the helper preserves memory. -/
theorem walk_before_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b b' : Store Unit} {x y z : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y) (hStore : y.store = b)
    (hRest : Walk n (Quiet view depth b') (Quiet view depth b) y z) :
    Walk n (Quiet view depth b') (Quiet view depth b) x z :=
  .before hStep (.inr (congrArg view hStore)) hRest

/-- Join two paths at a state that already satisfies the new invariant. -/
theorem walk_trans_after {n : Wasm.Module} {new old : StructuredWasmState Unit → Prop}
    {x y z : StructuredWasmState Unit}
    (h1 : Walk n new old x y) (hNew : new y) (h2 : Walk n new new y z) :
    Walk n new old x z := by
  induction h1 with
  | one step => exact .after step hNew h2
  | before step hOld _ ih => exact .before step hOld (ih hNew h2)
  | after step hN _ ih => exact .after step hN (ih hNew h2)

/-- An internal call that returns gives a walk in every caller context.
Only states at the caller's depth expose the observer's view of the store. -/
theorem walk_call {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b b' : Store Unit} {s : Locals} {vs' : List Value} {i N : Nat}
    {rest : Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Success vs' b') :
    Walk n (Quiet view (callDepth frames) b')
      (Quiet view (callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b', .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨_, path⟩ := run_steps (s := s) (rest := []) (frames := []) emitted hRun
  generalize e :
    (⟨b', .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have hSt : y.store = b' := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tailPath =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp' => rw [closed] at imp'; simp at imp'
    | enterCall none' found' =>
      have hLift := lift_path tailPath (by rw [← e]) rest frames
        (old := Quiet view (callDepth frames) b)
        (new := Quiet view (callDepth frames) b')
        (fun _ hw => .inl hw) (fs := []) rfl
      rw [hSt] at hLift
      exact .before (.enterCall none' found') (.inl (by simp [callDepth])) hLift

/-- An exhaustion trace extends backwards over a single step. -/
theorem exhausts_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b : Store Unit} {x y : StructuredWasmState Unit}
    (hStep : StructuredWasmStep n {} x y)
    (hEx : Exhausts n view cut b y) : Exhausts n view cut b x := by
  obtain ⟨last, st, msg, path, trap, hCut, hView⟩ := hEx
  exact ⟨last, st, msg, (finiteReaches_of_step hStep).trans path, trap, hCut, hView⟩

/-- The trap case of a call in an arbitrary caller context. -/
theorem exhausts_call_trap {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {cut : Store Unit → Prop} {b b' : Store Unit} {s : Wasm.Locals} {i N : Nat} {msg : String}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (emitted : Emitted n)
    (hRun : Wasm.run N n i b s.values {} = .Trap b' msg)
    (hCut : cut b') (hView : view b' = view b) :
    Exhausts n view cut b ⟨b, .running s (.call i :: rest), frames⟩ := by
  obtain ⟨last, path, trap⟩ := run_traps (rest := rest) (frames := frames) emitted hRun
  exact ⟨last, b', msg, path, trap, hCut, hView⟩

/-- An operation whose code is a call of the function `i` of the linked module. -/
theorem operation_call {H V : Type} {m n : Module} {env : HostEnv H} {R : Store H → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store H → Prop} {z : Shape} {k i : Nat} {g : Function}
    (closed : n.imports = []) (emitted : Emitted n) (_found : n.funcs[i]? = some g)
    (returns : ∀ {a a' : Store H} {b : Store Unit} {vs vs' : List Value} {fuel : Nat}, R a b →
      run fuel m k a vs env = .Success vs' a' →
      (∃ fuel b', run fuel n i b vs {} = .Success vs' b' ∧ R a' b') ∨
        ∃ fuel b' msg, run fuel n i b vs {} = .Trap b' msg ∧ full b' ∧ view b' = view b)
    (traps : ∀ {a a' : Store H} {b : Store Unit} {vs : List Value} {fuel : Nat} {msg : String}, R a b →
      run fuel m k a vs env = .Trap a' msg → ends a' →
      ∃ fuel b' msg, run fuel n i b vs {} = .Trap b' msg ∧ full b' ∧ view b' = view b) :
    Operation m n env R view full ends z k [.call i] where
  returns {a a' b s s' t fuel} rel more done := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
    rw [execOne_call_eq] at done
    split at done
    case h_1 vs' st ran =>
      cases done
      rw [← more.values] at ran
      obtain ⟨f, b', ran', rel'⟩ | ⟨f, b', msg, ran', full', same⟩ := returns rel ran
      · refine .inl ⟨b', { t with values := vs' }, rel', more.withValues _, fun rest frames => ?_⟩
        exact walk_call closed emitted ran'
      · refine .inr fun rest frames => ?_
        exact exhausts_call_trap emitted ran' full' same
    all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
    rw [execOne_call_eq] at done
    split at done
    case h_2 st msg' ran =>
      cases done
      rw [← more.values] at ran
      obtain ⟨f, b', msg', ran', full', same⟩ := traps rel ran ended
      exact exhausts_call_trap emitted ran' full' same
    all_goals cases done

/-- The same for a host function: `args` are its arguments in order, and `tail` is the
rest of the stack of the caller. -/
theorem operation_helper {H V : Type} {m n : Module} {env : HostEnv H} {R : Store H → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store H → Prop} {z : Shape} {k i : Nat} {g : Function} {imp : ImportDecl} {hf : HostFn H}
    (closed : n.imports = []) (emitted : Emitted n) (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some hf)
    (returns : ∀ {a a' : Store H} {b : Store Unit} {args vs tail : List Value}, R a b → hf.invoke a args = .Return vs a' →
      TerminatesWith {} n i b (args.reverse ++ tail) (fun b' out => out = vs.take imp.results.length ++ tail ∧ R a' b') ∨
        ∃ fuel b' msg, run fuel n i b (args.reverse ++ tail) {} = .Trap b' msg ∧ full b' ∧ view b' = view b)
    (traps : ∀ {a a' : Store H} {b : Store Unit} {args tail : List Value} {msg : String}, R a b → hf.invoke a args = .Trap a' msg →
      ends a' → ∃ fuel b' msg, run fuel n i b (args.reverse ++ tail) {} = .Trap b' msg ∧ full b' ∧ view b' = view b) :
    Operation m n env R view full ends z k [.call i] := by
  have split_ (vs : List Value) : (vs.take imp.params.length).reverse.reverse ++ vs.drop imp.params.length = vs := by
    rw [List.reverse_reverse, List.take_append_drop]
  refine operation_call closed emitted found ?_ ?_
  · intro a a' b vs vs' fuel rel ran
    simp only [run, imported, host] at ran
    split at ran
    · next out st invoked =>
      cases ran
      have h := returns (tail := vs.drop imp.params.length) rel invoked
      rw [split_] at h
      refine h.imp (fun h => ?_) id
      obtain ⟨N, h⟩ := h
      obtain ⟨out', b', ran, rfl, rel'⟩ := h N (Nat.le_refl _)
      exact ⟨N, b', ran, rel'⟩
    all_goals cases ran
  · intro a a' b vs fuel msg rel ran ended
    simp only [run, imported, host] at ran
    split at ran
    case h_2 st msg' invoked =>
      cases ran
      have h := traps (tail := vs.drop imp.params.length) rel invoked ended
      rwa [split_] at h
    all_goals cases ran

end FirTalos.Linking
