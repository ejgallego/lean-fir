import Fir.Compiler.Target
import Fir.Wasm.Concrete.SpecBridge
import FirTalos.Correctness.StructuredWasmMachine

open Lean Fir.LeanIR Fir.Compiler Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Correctness

namespace FirTalos.GenericTargetMachine

/-! # Generic executable semantics for Talos structured Wasm

The host state, imported functions, trap interpretation, and accepted atomic
instructions belong to each artifact. Structured control flow and run
construction are common to every such artifact. -/

/-- One deterministic total step of the executable structured machine.
`terminal` interprets the complete returned Wasm value list, `trace` records wrong
behavior, and `classifyTrap` interprets a trap raised by Talos. -/
def targetStepWithTerminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) (stepIdx : Nat)
    (st : StructuredWasmState σ) :
    Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ) :=
  let wrong (store : Wasm.Store σ) : Behavior E R ExhaustionWitness :=
    .goesWrong (trace store)
  match st.control, st.frames with
  | .halted values, [] => .inl (terminal st.store values)
  | .halted _, _ => .inl (wrong st.store)
  | .running locals [], [] => .inr ⟨st.store, .halted locals.values, []⟩
  | .running locals [], .label resultArity belowStack rest :: frames =>
      .inr ⟨st.store, .running { locals with values := locals.values.take resultArity ++ belowStack } rest, frames⟩
  | .running locals [], .loop _ resultArity belowStack _ rest :: frames =>
      .inr ⟨st.store, .running { locals with values := locals.values.take resultArity ++ belowStack } rest, frames⟩
  | .running locals [], .call resultArity callerRemainder callerLocals rest :: frames =>
      .inr ⟨st.store, .running { callerLocals with values := locals.values.take resultArity ++ callerRemainder } rest, frames⟩
  | .returning values, [] => .inr ⟨st.store, .halted values, []⟩
  | .returning values, .label _ _ _ :: frames => .inr ⟨st.store, .returning values, frames⟩
  | .returning values, .loop _ _ _ _ _ :: frames => .inr ⟨st.store, .returning values, frames⟩
  | .returning values, .call resultArity callerRemainder callerLocals rest :: frames =>
      .inr ⟨st.store, .running { callerLocals with values := values.take resultArity ++ callerRemainder } rest, frames⟩
  | .breaking 0 locals, .label resultArity belowStack rest :: frames =>
      .inr ⟨st.store, .running { locals with values := locals.values.take resultArity ++ belowStack } rest, frames⟩
  | .breaking (level + 1) locals, .label _ _ _ :: frames =>
      .inr ⟨st.store, .breaking level locals, frames⟩
  | .breaking 0 locals, .loop paramArity resultArity belowStack body rest :: frames =>
      .inr ⟨st.store, .running { locals with values := locals.values.take paramArity ++ belowStack } body,
            .loop paramArity resultArity belowStack body rest :: frames⟩
  | .breaking (level + 1) locals, .loop _ _ _ _ _ :: frames =>
      .inr ⟨st.store, .breaking level locals, frames⟩
  | .breaking _ _, _ => .inl (wrong st.store)
  | .running locals (.block p r body [] [] :: rest), frames =>
      .inr ⟨st.store, .running locals body, .label r (locals.values.drop p) rest :: frames⟩
  | .running _ (.block _ _ _ _ _ :: _), _ => .inl (wrong st.store)
  | .running locals (.loop p r body [] [] :: rest), frames =>
      .inr ⟨st.store, .running locals body, .loop p r (locals.values.drop p) body rest :: frames⟩
  | .running _ (.loop _ _ _ _ _ :: _), _ => .inl (wrong st.store)
  | .running locals (.iff p r thenBody elseBody [] [] :: rest), frames =>
      match locals.values with
      | .i32 c :: vs =>
          if c = 0 then
            .inr ⟨st.store, .running { locals with values := vs } elseBody,
                  .label r (vs.drop p) rest :: frames⟩
          else
            .inr ⟨st.store, .running { locals with values := vs } thenBody,
                  .label r (vs.drop p) rest :: frames⟩
      | _ => .inl (wrong st.store)
  | .running _ (.iff _ _ _ _ _ _ :: _), _ => .inl (wrong st.store)
  | .running locals (.br level :: _), frames => .inr ⟨st.store, .breaking level locals, frames⟩
  | .running locals (.ret :: _), frames => .inr ⟨st.store, .returning locals.values, frames⟩
  | .running locals (.call id :: rest), frames =>
      match mod.imports[id]? with
      | some _ =>
          match Wasm.execOne 1 mod st.store locals (.call id) env with
          | .Fallthrough nextStore nextLocals => .inr ⟨nextStore, .running nextLocals rest, frames⟩
          | .Trap trapStore _ => .inl (classifyTrap stepIdx trapStore)
          | _ => .inl (wrong st.store)
      | none =>
          match mod.funcs[id - mod.imports.length]? with
          | some fn =>
              .inr ⟨st.store,
                    .running (fn.toLocals (locals.values.take fn.numParams).reverse) fn.body,
                    .call fn.results.length (locals.values.drop fn.numParams) locals rest :: frames⟩
          | none => .inl (wrong st.store)
  | .running locals (inst :: rest), frames =>
      if isAtomic inst then
        match Wasm.execOne 1 mod st.store locals inst env with
        | .Fallthrough nextStore nextLocals => .inr ⟨nextStore, .running nextLocals rest, frames⟩
        | .Trap trapStore _ => .inl (classifyTrap stepIdx trapStore)
        | _ => .inl (wrong st.store)
      else .inl (wrong st.store)

/-- The Wasm32 `i32`-return specialization used by existing clients. Other
terminal value shapes remain wrong behavior under this client contract. -/
def targetStep {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) (stepIdx : Nat)
    (st : StructuredWasmState σ) :
    Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ) :=
  targetStepWithTerminal isAtomic trace
    (fun store values =>
      match values with
      | [.i32 w] => terminal store w
      | _ => .goesWrong (trace store))
    classifyTrap mod env stepIdx st

/-- Indexed finite execution prefix of a deterministic target stepper. -/
def atTime {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (st : StructuredWasmState σ) :
    Nat → Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)
  := fun n => Nat.rec (.inr st) (fun i previous =>
      match previous with
      | .inl b => .inl b
      | .inr s => step i s) n

@[simp] theorem atTime_zero {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (st : StructuredWasmState σ) : atTime step st 0 = .inr st := rfl

@[simp] theorem atTime_succ {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (st : StructuredWasmState σ) (n : Nat) :
    atTime step st (n + 1) =
      match atTime step st n with
      | .inl b => .inl b
      | .inr s => step n s := rfl

/-- Infinite execution path of a target stepper. -/
structure Path {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (st : StructuredWasmState σ)
    (states : Nat → StructuredWasmState σ) : Prop where
  start : states 0 = st
  follows : ∀ n, step n (states n) = .inr (states (n + 1))

namespace Path

theorem atTime_eq {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (p : Path step st states) (n : Nat) :
    atTime step st n = .inr (states n) := by
  induction n with
  | zero =>
      exact congrArg
        (Sum.inr : StructuredWasmState σ →
          Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)) p.start.symm
  | succ n ih =>
      change (match atTime step st n with
        | Sum.inl b => Sum.inl b
        | Sum.inr s => step n s) = .inr (states (n + 1))
      rw [ih]
      exact p.follows n

end Path

theorem stopped {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st : StructuredWasmState σ} {n k : Nat} {b : Behavior E R ExhaustionWitness}
    (h : atTime step st n = .inl b) (le : n ≤ k) :
    atTime step st k = .inl b := by
  induction le with
  | refl => exact h
  | step _ ih => simp [atTime_succ, ih]

/-- A maximal run has a finite behavior or an infinite path whose outcome is
provided by the client. This accommodates both silent loops and reactive
streams while sharing the same deterministic prefix machine. -/
inductive RunsWithOutcome {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (pathOutcome : ∀ {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ},
      Path step st states → Behavior E R ExhaustionWitness → Prop)
    (st : StructuredWasmState σ) : Behavior E R ExhaustionWitness → Prop where
  | finite {n b} : atTime step st n = .inl b → RunsWithOutcome step pathOutcome st b
  | infinite {states b} (p : Path step st states) : pathOutcome p b →
      RunsWithOutcome step pathOutcome st b

/-- Every total deterministic stepper has either a finite behavior or an
infinite path with a client-supplied outcome. -/
theorem totalWithOutcome {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {pathOutcome : ∀ {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ},
      Path step st states → Behavior E R ExhaustionWitness → Prop}
    (st : StructuredWasmState σ)
    (pathTotal : ∀ {states} (p : Path step st states), ∃ b, pathOutcome p b) :
    ∃ b, RunsWithOutcome step pathOutcome st b := by
  by_cases stops : ∃ n b, atTime step st n = .inl b
  · obtain ⟨n, b, h⟩ := stops
    exact ⟨b, .finite h⟩
  have live (n : Nat) : ∃ s, atTime step st n = .inr s := by
    cases h : atTime step st n with
    | inl b => exact False.elim (stops ⟨n, b, h⟩)
    | inr s => exact ⟨s, rfl⟩
  let states := fun n => (live n).choose
  have path : Path step st states := by
    refine ⟨(Sum.inr.inj (live 0).choose_spec).symm, fun n => ?_⟩
    have current : atTime step st n = .inr (states n) := (live n).choose_spec
    have next : atTime step st (n + 1) = .inr (states (n + 1)) :=
      (live (n + 1)).choose_spec
    change (match atTime step st n with
      | Sum.inl b => Sum.inl b
      | Sum.inr s => step n s) = .inr (states (n + 1)) at next
    rw [current] at next
    exact next
  obtain ⟨b, outcome⟩ := pathTotal path
  exact ⟨b, .infinite path outcome⟩

/-- Run determinism reduces to uniqueness of the client's outcomes for one
infinite path. -/
theorem uniqueWithOutcome {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {pathOutcome : ∀ {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ},
      Path step st states → Behavior E R ExhaustionWitness → Prop}
    {st : StructuredWasmState σ} {b c : Behavior E R ExhaustionWitness}
    (pathUnique : ∀ {states} {p q : Path step st states} {b c},
      pathOutcome p b → pathOutcome q c → b = c)
    (x : RunsWithOutcome step pathOutcome st b)
    (y : RunsWithOutcome step pathOutcome st c) : b = c := by
  cases x with
  | @finite n b e =>
      cases y with
      | @finite k c f =>
          exact Sum.inl.inj ((stopped e (Nat.le_max_left n k)).symm.trans
            (stopped f (Nat.le_max_right n k)))
      | infinite p _ => rw [p.atTime_eq] at e; contradiction
  | infinite p hOut =>
      cases y with
      | finite e => rw [p.atTime_eq] at e; contradiction
      | infinite q hOut' =>
          have sameStates : _ = _ := funext fun n =>
            Sum.inr.inj ((p.atTime_eq n).symm.trans (q.atTime_eq n))
          cases sameStates
          exact pathUnique hOut hOut'

/-- Observation law for an actual machine step: visible traces only append,
existing positions keep their values, and a step that does not append also
preserves the observed world. -/
def TraceStepLaw {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat) : Prop :=
  ∀ n s t, step n s = .inr t →
    (trace s).size ≤ (trace t).size ∧
    (∀ i, i < (trace s).size → (trace t)[i]? = (trace s)[i]?) ∧
    ((trace s).size = (trace t).size → trace t = trace s ∧ world t = world s)

/-- Every finite segment of an infinite path obeys its actual stepper's
append-only trace and stable-world guarantees. -/
theorem Path.extendsTrace {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (p : Path step st states)
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (law : TraceStepLaw (fun n s => step n s) trace world)
    {n k : Nat} (le : n ≤ k) :
    (trace (states n)).size ≤ (trace (states k)).size ∧
    (∀ i, i < (trace (states n)).size →
      (trace (states k))[i]? = (trace (states n))[i]?) ∧
    ((trace (states n)).size = (trace (states k)).size →
      trace (states k) = trace (states n) ∧ world (states k) = world (states n)) := by
  induction le with
  | refl => exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | @step k _ ih =>
      obtain ⟨mono, prev, same⟩ := ih
      obtain ⟨nextMono, nextPrev, nextSame⟩ := law k (states k) (states (Nat.succ k)) (p.follows k)
      change (trace (states k)).size ≤ (trace (states k.succ)).size at nextMono
      change ((trace (states k)).size = (trace (states k.succ)).size →
        trace (states k.succ) = trace (states k) ∧ world (states k.succ) = world (states k)) at nextSame
      refine ⟨Nat.le_trans mono nextMono, fun i hi => ?_, ?_⟩
      · exact (nextPrev i (Nat.lt_of_lt_of_le hi mono)).trans (prev i hi)
      · intro equal
        have previousEqual : (trace (states n)).size = (trace (states k)).size := by omega
        have nextEqual : (trace (states k)).size = (trace (states k.succ)).size := by omega
        obtain ⟨tracePrev, worldPrev⟩ := same previousEqual
        obtain ⟨traceNext, worldNext⟩ := nextSame nextEqual
        exact ⟨traceNext.trans tracePrev, worldNext.trans worldPrev⟩

/-- An infinite path settles at a finite visible trace and world. -/
def PathSettles {σ E : Type}
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (states : Nat → StructuredWasmState σ)
    (tr : Array E) (w : Nat) : Prop :=
  ∃ cut, ∀ n, cut ≤ n → trace (states n) = tr ∧ world (states n) = w

/-- An infinite path emits every position of an event stream, consistently
across all finite prefixes. -/
def PathEmits {σ E : Type}
    (trace : StructuredWasmState σ → Array E)
    (states : Nat → StructuredWasmState σ)
    (events : Nat → E) : Prop :=
  (∀ n i, i < (trace (states n)).size →
    (trace (states n))[i]? = some (events i)) ∧
  (∀ i, ∃ n, i < (trace (states n)).size)

/-- The client-visible classification of an infinite trace path. -/
def TraceOutcome {σ E R : Type}
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (states : Nat → StructuredWasmState σ) : Behavior E R ExhaustionWitness → Prop
  | .silentDiverges tr w => PathSettles trace world states tr w
  | .reacts events => PathEmits trace states events
  | _ => False

/-- Every infinite path under `TraceStepLaw` is either silent after a finite
prefix or emits an infinite, prefix-consistent event stream. -/
theorem traceOutcome_total {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (p : Path step st states)
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (law : TraceStepLaw (fun n s => step n s) trace world) :
    ∃ b : Behavior E R ExhaustionWitness, TraceOutcome (R := R) trace world states b := by
  by_cases stable : ∃ n, ∀ k, n ≤ k →
      (trace (states n)).size = (trace (states k)).size
  · obtain ⟨n, fixed⟩ := stable
    exact ⟨.silentDiverges (trace (states n)) (world (states n)),
      ⟨n, fun k hk => (p.extendsTrace trace world law hk).2.2 (fixed k hk)⟩⟩
  have more (n : Nat) : ∃ k, (trace (states n)).size < (trace (states k)).size := by
    apply Classical.byContradiction
    intro none
    exact stable ⟨n, fun k le => Nat.le_antisymm (p.extendsTrace trace world law le).1
      (Nat.le_of_not_gt fun lt => none ⟨k, lt⟩)⟩
  have grows (i : Nat) : ∃ n, i < (trace (states n)).size := by
    induction i with
    | zero =>
        obtain ⟨k, hk⟩ := more 0
        exact ⟨k, by omega⟩
    | succ i ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨k, hk⟩ := more n
        exact ⟨k, by omega⟩
  let stream := fun i => (trace (states (grows i).choose))[i]'(grows i).choose_spec
  refine ⟨.reacts stream, ⟨?_, grows⟩⟩
  intro n i hi
  let k := (grows i).choose
  have hk := (grows i).choose_spec
  have eq : (trace (states n))[i]? = (trace (states k))[i]? := by
    rcases Nat.le_total n k with le | le
    · exact ((p.extendsTrace trace world law le).2.1 i hi).symm
    · exact (p.extendsTrace trace world law le).2.1 i hk
  rw [eq, Array.getElem?_eq_getElem hk]

/-- Silent and reactive outcomes on one path are incompatible, and each class
has at most one trace/world result under the same actual step law. -/
theorem traceOutcome_unique {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (p : Path step st states)
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (law : TraceStepLaw (fun n s => step n s) trace world)
    {b c : Behavior E R ExhaustionWitness}
    (hb : TraceOutcome (R := R) trace world states b)
    (hc : TraceOutcome (R := R) trace world states c) : b = c := by
  cases b with
  | terminates tr w result => cases hb
  | definedFail tr w failure => cases hb
  | goesWrong tr => cases hb
  | exhausted tr w evidence => cases hb
  | silentDiverges tr w =>
      cases c with
      | terminates tr' w' result => cases hc
      | definedFail tr' w' failure => cases hc
      | goesWrong tr' => cases hc
      | exhausted tr' w' evidence => cases hc
      | silentDiverges tr' w' =>
          obtain ⟨i, stable⟩ := hb
          obtain ⟨j, stable'⟩ := hc
          obtain ⟨trEq, wEq⟩ := stable (max i j) (Nat.le_max_left i j)
          obtain ⟨trEq', wEq'⟩ := stable' (max i j) (Nat.le_max_right i j)
          have ht : tr = tr' := trEq.symm.trans trEq'
          have hw : w = w' := wEq.symm.trans wEq'
          cases ht; cases hw; rfl
      | reacts events =>
          obtain ⟨cut, settled⟩ := hb
          obtain ⟨emits, unbounded⟩ := hc
          obtain ⟨n, grows⟩ := unbounded tr.size
          have monotone := (p.extendsTrace trace world law (Nat.le_max_left n cut)).1
          rw [(settled (max n cut) (Nat.le_max_right n cut)).1] at monotone
          omega
  | reacts events =>
      cases c with
      | terminates tr w result => cases hc
      | definedFail tr w failure => cases hc
      | goesWrong tr => cases hc
      | exhausted tr w evidence => cases hc
      | silentDiverges tr w =>
          obtain ⟨cut, settled⟩ := hc
          obtain ⟨emits, unbounded⟩ := hb
          obtain ⟨n, grows⟩ := unbounded tr.size
          have monotone := (p.extendsTrace trace world law (Nat.le_max_left n cut)).1
          rw [(settled (max n cut) (Nat.le_max_right n cut)).1] at monotone
          omega
      | reacts events' =>
          obtain ⟨emits, unbounded⟩ := hb
          obtain ⟨emits', unbounded'⟩ := hc
          have eq : events = events' := by
            funext i
            obtain ⟨n, hi⟩ := unbounded i
            exact Option.some.inj ((emits n i hi).symm.trans (emits' n i hi))
          rw [eq]

/-- Maximal runs classified by generic append-only trace and world observers. -/
abbrev TraceRuns {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (trace : StructuredWasmState σ → Array E)
    (world : StructuredWasmState σ → Nat)
    (st : StructuredWasmState σ) : Behavior E R ExhaustionWitness → Prop :=
  RunsWithOutcome step (fun {_st states} _p b => TraceOutcome trace world states b) st

namespace TraceRuns

theorem finite {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E}
    {world : StructuredWasmState σ → Nat}
    {st : StructuredWasmState σ} {n b}
    (h : atTime step st n = .inl b) : TraceRuns step trace world st b :=
  RunsWithOutcome.finite h

theorem silent {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E}
    {world : StructuredWasmState σ → Nat}
    {st : StructuredWasmState σ} {states tr w}
    (p : Path step st states) (h : PathSettles trace world states tr w) :
    TraceRuns step trace world st (.silentDiverges tr w) := .infinite p h

theorem reactive {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E}
    {world : StructuredWasmState σ → Nat}
    {st : StructuredWasmState σ} {states events}
    (p : Path step st states) (h : PathEmits trace states events) :
    TraceRuns step trace world st (.reacts events) := .infinite p h

theorem total {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E}
    {world : StructuredWasmState σ → Nat}
    (st : StructuredWasmState σ)
    (law : TraceStepLaw (fun n s => step n s) trace world) :
    ∃ b, TraceRuns step trace world st b := by
  apply totalWithOutcome st
  intro states p
  exact traceOutcome_total p trace world law

theorem unique {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {trace : StructuredWasmState σ → Array E}
    {world : StructuredWasmState σ → Nat}
    {st : StructuredWasmState σ} {b c}
    (law : TraceStepLaw (fun n s => step n s) trace world)
    (x : TraceRuns step trace world st b) (y : TraceRuns step trace world st c) : b = c := by
  let outcome : ∀ {s : StructuredWasmState σ} {states}, Path step s states →
      Behavior E R ExhaustionWitness → Prop :=
    fun {_s states} _p b => TraceOutcome (R := R) trace world states b
  change RunsWithOutcome step outcome st b at x
  change RunsWithOutcome step outcome st c at y
  apply uniqueWithOutcome (st := st) (pathOutcome := outcome)
  · intro states p q b c hb hc
    dsimp [outcome] at hb hc
    exact traceOutcome_unique p trace world law hb hc
  · exact x
  · exact y

end TraceRuns

/-- The ordinary silent-loop specialization of `RunsWithOutcome`. -/
abbrev Runs {σ E R : Type}
    (step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ))
    (silent : StructuredWasmState σ → Behavior E R ExhaustionWitness)
    (st : StructuredWasmState σ) : Behavior E R ExhaustionWitness → Prop :=
  RunsWithOutcome step (fun {_st _states} _p b => b = silent st) st

namespace Runs

export RunsWithOutcome (finite infinite)

theorem total {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {silent : StructuredWasmState σ → Behavior E R ExhaustionWitness}
    (st : StructuredWasmState σ) : ∃ b, Runs step silent st b := by
  apply totalWithOutcome st
  intro states p
  exact ⟨silent st, rfl⟩

theorem unique {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {silent : StructuredWasmState σ → Behavior E R ExhaustionWitness}
    {st : StructuredWasmState σ} {b c : Behavior E R ExhaustionWitness}
    (x : Runs step silent st b) (y : Runs step silent st c) : b = c :=
  uniqueWithOutcome (fun {_states} {_p _q} {_b _c} h₁ h₂ => h₁.trans h₂.symm) x y

theorem infinite {σ E R : Type}
    {step : Nat → StructuredWasmState σ →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState σ)}
    {silent : StructuredWasmState σ → Behavior E R ExhaustionWitness}
    {st : StructuredWasmState σ} {states : Nat → StructuredWasmState σ}
    (p : Path step st states) : Runs step silent st (silent st) := by
  apply RunsWithOutcome.infinite p
  rfl

end Runs

/-- Completeness obligation for a concrete host/atomic subset: every
structured step is either executed or reported as undefined behavior by the
generic total stepper. -/
def Complete {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) : Prop :=
  ∀ n {s t}, StructuredWasmStep mod env s t →
    targetStep isAtomic trace terminal classifyTrap mod env n s = .inr t ∨
      ∃ tr, targetStep isAtomic trace terminal classifyTrap mod env n s = .inl (.goesWrong tr)

/-- Completeness for the list-valued terminal machine: every genuine
structured transition is either executed or reported as `goesWrong`. -/
def CompleteWithTerminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ) : Prop :=
  ∀ n {s t}, StructuredWasmStep mod env s t →
    targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n s = .inr t ∨
      ∃ tr, targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n s = .inl (.goesWrong tr)

private theorem execOne_fallthrough_agree {α} {f g : Nat} {m : Wasm.Module}
    {store : Wasm.Store α} {locals : Wasm.Locals} {inst : Wasm.Instruction}
    {env : Wasm.HostEnv α} {nextStore : Wasm.Store α} {nextLocals : Wasm.Locals}
    {result : _}
    (executed : Wasm.execOne f m store locals inst env = .Fallthrough nextStore nextLocals)
    (atFuel : Wasm.execOne g m store locals inst env = result)
    (notOutOfFuel : result ≠ .OutOfFuel) : result = .Fallthrough nextStore nextLocals := by
  have atCombined₁ := Wasm.execOne_fuel_mono
    (f₁ := f) (f₂ := f + g) (by omega) (by rw [executed]; simp)
  have atCombined₂ := Wasm.execOne_fuel_mono
    (f₁ := g) (f₂ := f + g) (by omega) (by rw [atFuel]; exact notOutOfFuel)
  rw [← atFuel, ← atCombined₂, atCombined₁, executed]

/-- Talos's one-step transition relation is complete for every module and host.
The executable step either performs a genuine transition or reports
`goesWrong` when an atomic instruction is rejected or out of unit fuel, or
when a typed block, loop, or conditional falls outside the adapter's
structured-control grammar. -/
theorem completeWithTerminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} :
    CompleteWithTerminal isAtomic trace terminal classifyTrap mod env := by
  intro n s t h
  cases h with
  | @atomic fuel store nextStore locals nextLocals inst rest frames emitted executed =>
      let instruction : Wasm.Instruction := inst
      cases inst with
      | block p r body paramTypes resultTypes =>
          cases paramTypes with
          | nil =>
              cases resultTypes with
              | nil => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
              | cons vt vts =>
                  right
                  exact ⟨trace store, by simp [targetStepWithTerminal]⟩
          | cons vt vts =>
              right
              exact ⟨trace store, by simp [targetStepWithTerminal]⟩
      | loop p r body paramTypes resultTypes =>
          cases paramTypes with
          | nil =>
              cases resultTypes with
              | nil => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
              | cons vt vts =>
                  right
                  exact ⟨trace store, by simp [targetStepWithTerminal]⟩
          | cons vt vts =>
              right
              exact ⟨trace store, by simp [targetStepWithTerminal]⟩
      | iff p r thenBody elseBody paramTypes resultTypes =>
          cases paramTypes with
          | nil =>
              cases resultTypes with
              | nil => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
              | cons vt vts =>
                  right
                  exact ⟨trace store, by simp [targetStepWithTerminal]⟩
          | cons vt vts =>
              right
              exact ⟨trace store, by simp [targetStepWithTerminal]⟩
      | br level => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
      | call id => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
      | ret => simp [FirTalos.Correctness.IsEmittedAtomicInstruction] at emitted
      | _ =>
        by_cases accepted : isAtomic instruction = true
        · cases resultEq : Wasm.execOne 1 mod store locals instruction env with
          | Fallthrough nextStore' nextLocals' =>
              have agreement := execOne_fallthrough_agree executed resultEq (by simp)
              cases agreement
              exact .inl (by simp [targetStepWithTerminal, instruction, accepted, resultEq])
          | OutOfFuel =>
              exact .inr ⟨trace store, by simp [targetStepWithTerminal, instruction, accepted, resultEq]⟩
          | _ =>
              have agreement := execOne_fallthrough_agree executed resultEq (by simp)
              cases agreement
        · exact .inr ⟨trace store, by simp [targetStepWithTerminal, instruction, accepted]⟩
  | @importedCall fuel id imp store nextStore locals nextLocals rest frames isImport executed =>
      cases resultEq : Wasm.execOne 1 mod store locals (.call id) env with
      | Fallthrough nextStore' nextLocals' =>
          have agreement := execOne_fallthrough_agree executed resultEq (by simp)
          cases agreement
          exact .inl (by simp [targetStepWithTerminal, isImport, resultEq])
      | OutOfFuel =>
          exact .inr ⟨trace store, by simp [targetStepWithTerminal, isImport, resultEq]⟩
      | _ =>
          have agreement := execOne_fallthrough_agree executed resultEq (by simp)
          cases agreement
  | enterCall notImport found =>
      exact .inl (by simp [targetStepWithTerminal, notImport, found])
  | enterIffThen nonzero =>
      exact .inl (by simp [targetStepWithTerminal, nonzero])
  | _ => exact .inl (by simp [targetStepWithTerminal])

/-- The i32 client contract is an exact specialization of the generic
list-valued terminal completeness theorem. -/
theorem complete {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} :
    Complete isAtomic trace terminal classifyTrap mod env := by
  intro n s t h
  let listTerminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness :=
    fun store values =>
      match values with
      | [.i32 w] => terminal store w
      | _ => .goesWrong (trace store)
  have generic : CompleteWithTerminal isAtomic trace listTerminal classifyTrap mod env :=
    completeWithTerminal isAtomic trace listTerminal classifyTrap
  rcases generic n h with reached | ⟨tr, wrong⟩
  · exact .inl (by simpa [targetStep, listTerminal] using reached)
  · exact .inr ⟨tr, by simpa [targetStep, listTerminal] using wrong⟩

private theorem snoc {α} {step : α → α → Prop} {n a c}
    (p : FinitePath step (n + 1) a c) :
    ∃ b, FinitePath step n a b ∧ step b c := by
  induction n generalizing a with
  | zero =>
      cases p with
      | cons h t => cases t; exact ⟨_, .refl _, h⟩
  | succ n ih =>
      cases p with
      | cons h t =>
          obtain ⟨b, q, last⟩ := ih t
          exact ⟨b, .cons h q, last⟩

/-- Follow a genuine finite structured path with the executable stepper. If an
unsupported atomic instruction stopped it early, the stopping behavior is
reported explicitly as `goesWrong`. -/
theorem follow {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {n : Nat}
    (complete : Complete isAtomic trace terminal classifyTrap mod env)
    {s t : StructuredWasmState σ}
    (p : FinitePath (StructuredWasmStep mod env) n s t) :
    atTime (fun i q => targetStep isAtomic trace terminal classifyTrap mod env i q) s n =
      .inr t ∨ ∃ tr, atTime
        (fun i q => targetStep isAtomic trace terminal classifyTrap mod env i q) s n =
          .inl (.goesWrong tr) := by
  induction n generalizing t with
  | zero =>
      cases p
      exact .inl rfl
  | succ n ih =>
      obtain ⟨mid, pre, last⟩ := snoc p
      rcases ih pre with reached | ⟨tr, stopped⟩
      · rw [atTime_succ, reached]
        rcases complete n last with step | ⟨tr, step⟩
        · exact .inl step
        · exact .inr ⟨tr, step⟩
      · exact .inr ⟨tr, by rw [atTime_succ, stopped]⟩

/-- List-terminal form of `follow`, shared by clients whose Wasm result may
contain any number and shape of values. -/
theorem followWithTerminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {n : Nat}
    (complete : CompleteWithTerminal isAtomic trace terminal classifyTrap mod env)
    {s t : StructuredWasmState σ}
    (p : FinitePath (StructuredWasmStep mod env) n s t) :
    atTime (fun i q => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env i q) s n =
      .inr t ∨ ∃ tr, atTime
        (fun i q => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env i q) s n =
          .inl (.goesWrong tr) := by
  induction n generalizing t with
  | zero =>
      cases p
      exact .inl rfl
  | succ n ih =>
      obtain ⟨mid, pre, last⟩ := snoc p
      rcases ih pre with reached | ⟨tr, stopped⟩
      · rw [atTime_succ, reached]
        rcases complete n last with step | ⟨tr, step⟩
        · exact .inl step
        · exact .inr ⟨tr, step⟩
      · exact .inr ⟨tr, by rw [atTime_succ, stopped]⟩

/-- A generic strict cut records an actually reached imported call and the
direct `Wasm.execOne` trap. Its classified result is computed later from that
same trap store, so callers do not assume a target run as part of the cut. -/
structure ValidCut {σ E R : Type}
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (mod : Wasm.Module) (env : Wasm.HostEnv σ)
    (start : StructuredWasmState σ)
    (stepIdx : Nat) : Type where
  state : StructuredWasmState σ
  locals : Wasm.Locals
  rest : Wasm.Program
  id : Nat
  imp : Wasm.ImportDecl
  trapStore : Wasm.Store σ
  message : String
  path : FinitePath (StructuredWasmStep mod env) stepIdx start state
  control : state.control = .running locals (.call id :: rest)
  imported : mod.imports[id]? = some imp
  failed : Wasm.execOne 1 mod state.store locals (.call id) env = .Trap trapStore message

/-- A list-terminal strict cut follows the genuine structured prefix and
classifies the direct failing imported call. An earlier unsupported step is
reported separately as `goesWrong`. -/
theorem cut_is_real_or_wrong_with_terminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (silent : StructuredWasmState σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {start : StructuredWasmState σ}
    (complete : CompleteWithTerminal isAtomic trace terminal classifyTrap mod env)
    {stepIdx : Nat} (cut : ValidCut classifyTrap mod env start stepIdx) :
    Runs (fun n st => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n st)
      silent start (classifyTrap stepIdx cut.trapStore) ∨
      ∃ tr, atTime (fun n st => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n st)
        start stepIdx = .inl (.goesWrong tr) := by
  rcases followWithTerminal isAtomic trace terminal classifyTrap complete cut.path with live | wrong
  · left
    apply Runs.finite (n := stepIdx + 1)
    rw [atTime_succ, live]
    simp [targetStepWithTerminal, cut.control, cut.imported, cut.failed]
  · exact .inr wrong

/-- Strict list-terminal cut theorem when no earlier unsupported target step
was encountered along the exact prefix recorded by the cut. -/
theorem cut_is_real_with_terminal {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (silent : StructuredWasmState σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {start : StructuredWasmState σ}
    (complete : CompleteWithTerminal isAtomic trace terminal classifyTrap mod env)
    {stepIdx : Nat} (cut : ValidCut classifyTrap mod env start stepIdx)
    (noWrong : ∀ tr, atTime
      (fun n st => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n st)
      start stepIdx ≠ .inl (.goesWrong tr)) :
    Runs (fun n st => targetStepWithTerminal isAtomic trace terminal classifyTrap mod env n st)
      silent start (classifyTrap stepIdx cut.trapStore) := by
  rcases cut_is_real_or_wrong_with_terminal isAtomic trace terminal classifyTrap silent complete cut
      with real | ⟨tr, wrong⟩
  · exact real
  · exact False.elim (noWrong tr wrong)

/-- A strict cut describes an actual target exhaustion unless an unsupported
instruction made the executable target go wrong earlier. This result works
for every host state and every `HostEnv`. -/
theorem cut_is_real_or_wrong {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (silent : StructuredWasmState σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {start : StructuredWasmState σ}
    (complete : Complete isAtomic trace terminal classifyTrap mod env)
    {stepIdx : Nat} (cut : ValidCut classifyTrap mod env start stepIdx) :
    Runs (fun n st => targetStep isAtomic trace terminal classifyTrap mod env n st)
      silent start (classifyTrap stepIdx cut.trapStore) ∨
      ∃ tr, atTime (fun n st => targetStep isAtomic trace terminal classifyTrap mod env n st)
        start stepIdx = .inl (.goesWrong tr) := by
  let listTerminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness :=
    fun store values =>
      match values with
      | [.i32 w] => terminal store w
      | _ => .goesWrong (trace store)
  have generic : CompleteWithTerminal isAtomic trace listTerminal classifyTrap mod env := by
    intro n s t h
    rcases complete n h with reached | ⟨tr, wrong⟩
    · exact .inl (by simpa [targetStep, listTerminal] using reached)
    · exact .inr ⟨tr, by simpa [targetStep, listTerminal] using wrong⟩
  have result := cut_is_real_or_wrong_with_terminal isAtomic trace listTerminal classifyTrap
    silent generic cut
  simpa [targetStep, listTerminal] using result

/-- When the machine has not gone wrong before a strict cut, that cut is an
actual target run ending in `.exhausted`. -/
theorem cut_is_real {σ E R : Type}
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store σ → Array E)
    (terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness)
    (classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness)
    (silent : StructuredWasmState σ → Behavior E R ExhaustionWitness)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {start : StructuredWasmState σ}
    (complete : Complete isAtomic trace terminal classifyTrap mod env)
    {stepIdx : Nat} (cut : ValidCut classifyTrap mod env start stepIdx)
    (noWrong : ∀ tr, atTime
      (fun n st => targetStep isAtomic trace terminal classifyTrap mod env n st)
      start stepIdx ≠ .inl (.goesWrong tr)) :
    Runs (fun n st => targetStep isAtomic trace terminal classifyTrap mod env n st)
      silent start (classifyTrap stepIdx cut.trapStore) := by
  let listTerminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness :=
    fun store values =>
      match values with
      | [.i32 w] => terminal store w
      | _ => .goesWrong (trace store)
  have generic : CompleteWithTerminal isAtomic trace listTerminal classifyTrap mod env := by
    intro n s t h
    rcases complete n h with reached | ⟨tr, wrong⟩
    · exact .inl (by simpa [targetStep, listTerminal] using reached)
    · exact .inr ⟨tr, by simpa [targetStep, listTerminal] using wrong⟩
  have genericNoWrong : ∀ tr, atTime
      (fun n st => targetStepWithTerminal isAtomic trace listTerminal classifyTrap mod env n st)
      start stepIdx ≠ .inl (.goesWrong tr) := by
    intro tr wrong
    exact noWrong tr (by simpa [targetStep, listTerminal] using wrong)
  have result := cut_is_real_with_terminal isAtomic trace listTerminal classifyTrap
    silent generic cut genericNoWrong
  simpa [targetStep, listTerminal] using result

/-- Every non-terminal transition of `targetStepWithTerminal` is a genuine
Talos `StructuredWasmStep`, proved by splitting the matcher directly (avoiding
case-splitting all ~200 `Wasm.Instruction` constructors). -/
theorem targetStepWithTerminal_sound {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    (atomicEmitted : ∀ {inst}, isAtomic inst = true → IsEmittedAtomicInstruction inst)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {stepIdx : Nat}
    {st next : StructuredWasmState σ}
    (hStep : targetStepWithTerminal isAtomic trace terminal classifyTrap mod env stepIdx st = .inr next) :
    StructuredWasmStep mod env st next := by
  rcases st with ⟨store, ctrl, frames⟩
  unfold targetStepWithTerminal at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · cases hStep
  · cases hStep; exact .haltFallthrough
  · cases hStep; exact .leaveLabel
  · cases hStep; exact .leaveLoop
  · cases hStep; exact .leaveCall
  · cases hStep; exact .haltReturn
  · cases hStep; exact .returnLabel
  · cases hStep; exact .returnLoop
  · cases hStep; exact .returnCall
  · cases hStep; exact .breakLabelZero
  · cases hStep; exact .breakLabelSucc
  · cases hStep; exact .breakLoopZero
  · cases hStep; exact .breakLoopSucc
  · cases hStep
  · cases hStep; exact .enterBlock
  · cases hStep
  · cases hStep; exact .enterLoop
  · cases hStep
  · rename_i locals p r thenBody elseBody rest
    rcases locals with ⟨ps, ls, vals⟩
    cases vals with
    | nil => cases hStep
    | cons v vs =>
        cases v with
        | i32 c =>
            dsimp only at hStep
            by_cases hc : c = 0
            · subst hc
              simp only [↓reduceIte, Sum.inr.injEq] at hStep
              subst hStep
              exact StructuredWasmStep.enterIffElse (locals := { params := ps, locals := ls, values := vs })
            · simp only [hc, ↓reduceIte, Sum.inr.injEq] at hStep
              subst hStep
              exact StructuredWasmStep.enterIffThen (locals := { params := ps, locals := ls, values := vs }) hc
        | _ => cases hStep
  · cases hStep
  · cases hStep; exact .beginBreak
  · cases hStep; exact .beginReturn
  · rename_i locals id rest
    cases hImp : mod.imports[id]? with
    | some imp =>
        rw [hImp] at hStep
        cases hExec : Wasm.execOne 1 mod store locals (.call id) env <;>
          rw [hExec] at hStep <;> cases hStep
        exact .importedCall hImp hExec
    | none =>
        rw [hImp] at hStep
        cases hFn : mod.funcs[id - mod.imports.length]? with
        | none => rw [hFn] at hStep; cases hStep
        | some fn =>
            rw [hFn] at hStep
            cases hStep
            exact .enterCall hImp hFn
  · rename_i locals inst rest _ _ _ _ _ _ _ _ _
    split at hStep
    · rename_i hAt
      cases hExec : Wasm.execOne 1 mod store locals inst env <;>
        rw [hExec] at hStep <;> cases hStep
      exact .atomic (atomicEmitted hAt) hExec
    · cases hStep

/-- Soundness of the `i32`-terminal specialization `targetStep`. -/
theorem targetStep_sound {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    (atomicEmitted : ∀ {inst}, isAtomic inst = true → IsEmittedAtomicInstruction inst)
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {stepIdx : Nat}
    {st next : StructuredWasmState σ}
    (hStep : targetStep isAtomic trace terminal classifyTrap mod env stepIdx st = .inr next) :
    StructuredWasmStep mod env st next :=
  targetStepWithTerminal_sound atomicEmitted hStep

/-- Every non-terminal transition of `targetStepWithTerminal` either leaves
`st.store` unchanged or executes an imported call or accepted atomic
instruction, proved by splitting the matcher directly without enumerating all
`Wasm.Instruction` constructors. -/
theorem targetStepWithTerminal_store_rel {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {stepIdx : Nat}
    {st next : StructuredWasmState σ}
    {P : Wasm.Store σ → Wasm.Store σ → Prop}
    (hRefl : ∀ s, P s s)
    (hImport : ∀ id imp locals nextStore nextLocals,
      mod.imports[id]? = some imp →
      Wasm.execOne 1 mod st.store locals (.call id) env = .Fallthrough nextStore nextLocals →
      P st.store nextStore)
    (hAtomic : ∀ inst locals nextStore nextLocals,
      isAtomic inst = true →
      Wasm.execOne 1 mod st.store locals inst env = .Fallthrough nextStore nextLocals →
      P st.store nextStore)
    (hStep : targetStepWithTerminal isAtomic trace terminal classifyTrap mod env stepIdx st = .inr next) :
    P st.store next.store := by
  rcases st with ⟨store, ctrl, frames⟩
  unfold targetStepWithTerminal at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · cases hStep
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · cases hStep
  · cases hStep; exact hRefl store
  · cases hStep
  · cases hStep; exact hRefl store
  · cases hStep
  · rename_i locals p r thenBody elseBody rest
    rcases locals with ⟨ps, ls, vals⟩
    cases vals with
    | nil => cases hStep
    | cons v vs =>
        cases v with
        | i32 c =>
            dsimp only at hStep
            by_cases hc : c = 0
            · simp only [hc, ↓reduceIte, Sum.inr.injEq] at hStep
              subst hStep; exact hRefl store
            · simp only [hc, ↓reduceIte, Sum.inr.injEq] at hStep
              subst hStep; exact hRefl store
        | _ => cases hStep
  · cases hStep
  · cases hStep; exact hRefl store
  · cases hStep; exact hRefl store
  · rename_i locals id rest
    cases hImp : mod.imports[id]? with
    | some imp =>
        rw [hImp] at hStep
        cases hExec : Wasm.execOne 1 mod store locals (.call id) env <;>
          rw [hExec] at hStep <;> cases hStep
        exact hImport id imp locals _ _ hImp hExec
    | none =>
        rw [hImp] at hStep
        cases hFn : mod.funcs[id - mod.imports.length]? with
        | none => rw [hFn] at hStep; cases hStep
        | some fn =>
            rw [hFn] at hStep
            cases hStep
            exact hRefl store
  · rename_i locals inst rest _ _ _ _ _ _ _ _ _
    split at hStep
    · rename_i hAt
      cases hExec : Wasm.execOne 1 mod store locals inst env <;>
        rw [hExec] at hStep <;> cases hStep
      exact hAtomic inst locals _ _ hAt hExec
    · cases hStep

/-- Store-relation helper specialized to `targetStep`. -/
theorem targetStep_store_rel {σ E R : Type}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store σ → Array E}
    {terminal : Wasm.Store σ → UInt32 → Behavior E R ExhaustionWitness}
    {classifyTrap : Nat → Wasm.Store σ → Behavior E R ExhaustionWitness}
    {mod : Wasm.Module} {env : Wasm.HostEnv σ} {stepIdx : Nat}
    {st next : StructuredWasmState σ}
    {P : Wasm.Store σ → Wasm.Store σ → Prop}
    (hRefl : ∀ s, P s s)
    (hImport : ∀ id imp locals nextStore nextLocals,
      mod.imports[id]? = some imp →
      Wasm.execOne 1 mod st.store locals (.call id) env = .Fallthrough nextStore nextLocals →
      P st.store nextStore)
    (hAtomic : ∀ inst locals nextStore nextLocals,
      isAtomic inst = true →
      Wasm.execOne 1 mod st.store locals inst env = .Fallthrough nextStore nextLocals →
      P st.store nextStore)
    (hStep : targetStep isAtomic trace terminal classifyTrap mod env stepIdx st = .inr next) :
    P st.store next.store :=
  targetStepWithTerminal_store_rel hRefl hImport hAtomic hStep

end FirTalos.GenericTargetMachine
