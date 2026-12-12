import FirBlueprint.Targets.UnifiedGetMachine

/-! Repeated compiled Array reads. The same three argument words are
used at every call and every returned value is retained by the caller. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)


namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

def run (m : Wasm.Module) (idx : Nat) (env : Wasm.HostEnv Host) (args : List Wasm.Value) :
    Nat → Wasm.Store Host → Wasm.Result Host
  | 0, st => .Success [] st
  | n+1, st =>
    match Wasm.run 1 m idx st args env with
    | .Success values next =>
      match run m idx env args n next with
      | .Success rest final => .Success (values ++ rest) final
      | failed => failed
    | failed => failed

def evaluate? (st : Wasm.Store Host) (f a i : Word32) (n : Nat) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let idx ← c.target.wasmModule.findExport entry.toString
  return run c.target.wasmModule idx c.hosts.env (arguments f a i) n st

def Ready (st : Wasm.Store Host) (w : RefinementWitness) (req : ConcreteExternalRequest)
    (value : Value) (left : Option Nat) : Prop :=
  st.host.externals = unifiedProvider ∧ ∃ s, LiveHeapRel st.host.runtime.heap w s ∧
    Selected s w req value ∧ Credits s value left

def Enough (left : Option Nat) (count : Nat) : Prop :=
  ∀ remaining, left = some remaining → count ≤ remaining

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {st : Wasm.Store Host}
  {w : RefinementWitness} {f a i : Word32} {value : Value} {left : Option Nat}

theorem Ready.step (start : Ready st w (request f a i) value left)
    (layout : Layout m env) (room : left ≠ some 0) :
    ∃ word last, Wasm.run 1 m 1 st (arguments f a i) env = .Success [physical word] last ∧
      ValueRel w .tobject (.word32 word) value ∧
      Ready last w (request f a i) value (left.map (· - 1)) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + 1 ∧ last.host.failure? = none := by
  obtain ⟨installed, s, related, read, credits⟩ := start
  obtain ⟨after, inc, cases⟩ := outcome related read credits.live
  rcases cases with ⟨bad, _⟩ | ⟨_, result, word, call, repr, post, cursor⟩
  · exact False.elim (room (credits.full_iff.mp bad))
  obtain ⟨frame, left'⟩ := credits.after room inc
  exact ⟨word, _, success layout installed call, repr, ⟨installed, after, post,
    frame.selected read, left'⟩, cursor, by simp [advance, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse], rfl⟩

theorem Ready.stop (start : Ready st w (request f a i) value (some 0))
    (layout : Layout m env) :
    ∃ last msg, Wasm.run 1 m 1 st (arguments f a i) env = .Trap last msg ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      last.host.runtime = st.host.runtime ∧ Ready last w (request f a i) value (some 0) := by
  obtain ⟨installed, s, related, read, credits⟩ := start
  have bad := (error_iff related read credits.live _).mpr ⟨credits.full_iff.mpr rfl, rfl⟩
  obtain ⟨last, msg, run, fault, same, provider⟩ := failure layout installed bad
  refine ⟨last, msg, run, fault, same, provider, s, ?_, read, credits⟩
  rwa [same]

def Answers (w : RefinementWitness) (value : Value) (n : Nat) (values : List Wasm.Value) : Prop :=
  values.length = n ∧ ∀ x ∈ values, ∃ word,
    x = physical word ∧ ValueRel w .tobject (.word32 word) value

theorem repeated (layout : Layout m env) (start : Ready st w (request f a i) value left)
    {n : Nat} (room : Enough left n) :
    ∃ values last, run m 1 env (arguments f a i) n st = .Success values last ∧
      Answers w value n values ∧ Ready last w (request f a i) value (left.map (· - n)) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + n ∧
      (0 < n → last.host.failure? = none) := by
  induction n generalizing st left with
  | zero =>
    exact ⟨[], st, rfl, ⟨rfl, by simp⟩, by simpa using start, rfl, rfl, by simp⟩
  | succ n ih =>
    have positive : left ≠ some 0 := fun eq => Nat.not_succ_le_zero _ (room 0 eq)
    obtain ⟨word, mid, step, repr, next, cursor, trace, clear⟩ := start.step layout positive
    have remaining : Enough (left.map (· - 1)) n := by
      intro k eq
      obtain ⟨r, prev, rfl⟩ := Option.map_eq_some_iff.mp eq
      have := room _ prev
      omega
    obtain ⟨values, last, runs, ⟨length, members⟩, final, used, events, clean⟩ := ih next remaining
    simp only [run, step, runs]
    refine ⟨_, last, rfl, ⟨by simp [length], ?_⟩, ?_, used.trans cursor, ?_, ?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨word, rfl, repr⟩
      · exact members x tail
    · have eq : (left.map (· - 1)).map (· - n) = left.map (· - (n+1)) := by
        cases left <;> simp [Nat.sub_sub, Nat.add_comm]
      rwa [← eq]
    · omega
    · intro _
      cases n with
      | zero => rw [run] at runs; cases runs; exact clear
      | succ => exact clean (by omega)

theorem exhausted (layout : Layout m env) {limit n : Nat}
    (start : Ready st w (request f a i) value (some limit)) (short : limit < n) :
    ∃ last msg, run m 1 env (arguments f a i) n st = .Trap last msg ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      Ready last w (request f a i) value (some 0) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + limit := by
  induction limit generalizing st n with
  | zero =>
    obtain ⟨last, msg, trap, fault, same, final⟩ := start.stop layout
    cases n with
    | zero => omega
    | succ =>
      rw [run, trap]
      exact ⟨_, _, rfl, fault, final, by rw [same], by rw [same, Nat.add_zero]⟩
  | succ limit ih =>
    obtain ⟨_, mid, step, _, next, cursor, trace, _⟩ := start.step layout (by simp)
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨last, msg, trap, fault, final, used, events⟩ := ih (n := n) next (by omega)
      simp only [run, step, trap]
      exact ⟨last, msg, rfl, fault, final, used.trans cursor, by omega⟩

/-- All the answers represent the selected source object. The heap cursor
does not move and the trace records one event per successful retain. -/
theorem evaluate_success (start : Ready st w (request f a i) value left)
    {n : Nat} (room : Enough left n) :
    ∃ values last, evaluate? st f a i n = some (.Success values last) ∧
      Answers w value n values ∧ Ready last w (request f a i) value (left.map (· - n)) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + n ∧
      (0 < n → last.host.failure? = none) := by
  obtain ⟨_, ok, _, layout⟩ := compiled
  obtain ⟨_, _, run, post⟩ := repeated layout start room
  simp only [evaluate?, ok, Except.toOption, Bind.bind, Option.bind_some, layout.exportIndex, run]
  exact ⟨_, _, rfl, post⟩

theorem evaluate_trap {limit n : Nat}
    (start : Ready st w (request f a i) value (some limit)) (short : limit < n) :
    ∃ last msg, evaluate? st f a i n = some (.Trap last msg) ∧
      last.host.failure? = some IncrementFirstOverflow.overflowFailure ∧
      Ready last w (request f a i) value (some 0) ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + limit := by
  obtain ⟨_, ok, _, layout⟩ := compiled
  obtain ⟨_, _, run, post⟩ := exhausted layout start short
  simp only [evaluate?, ok, Except.toOption, Bind.bind, Option.bind_some, layout.exportIndex, run]
  exact ⟨_, _, rfl, post⟩

theorem evaluate_iff (start : Ready st w (request f a i) value left) (n : Nat) :
    (∃ values last, evaluate? st f a i n = some (.Success values last)) ↔ Enough left n := by
  constructor
  · rintro ⟨values, last, ok⟩ limit rfl
    by_contra insufficient
    obtain ⟨_, _, trap, _⟩ := evaluate_trap start (Nat.lt_of_not_ge insufficient)
    rw [trap] at ok
    cases ok
  · intro room
    obtain ⟨values, last, ok, _⟩ := evaluate_success start room
    exact ⟨values, last, ok⟩


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
