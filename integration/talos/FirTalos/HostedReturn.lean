module

public import FirTalos.HostedContinuation
public import Fir.Compiler.HeapResult

/-!
# A direct return from a compiled code boundary

Load the selected local, execute the actual return, pop the top-level
control marker and read out one physical result. The instance projection
of cache slots is a parameter. The heap and world are always read from
the reached store.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

/-- Interpret a single returned Wasm lane without guessing an object type. -/
def returnedLane : Wasm.Value → Option ConcreteValue
  | .i32 x => some (.word32 (Word32.ofUInt32 x))
  | .i64 x => some (.word64 x)
  | .f32 x => some (.float32 x)
  | .f64 x => some (.float64 x)
  | _ => none

theorem returnedLane_physical (v : ConcreteValue) :
    returnedLane (physicalOfLane v.toLaneValue) = some v := by
  cases v <;> simp only [ConcreteValue.toLaneValue, physicalOfLane, returnedLane,
    Word32.ofUInt32_ofNat_value]

abbrev CacheProjection := Wasm.Store Host → List (Name × ConcreteValue)
abbrev HostedOutcome := Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness

/- An infinite stream of successful imports need not have infinitely many
observable events. Use the same order and final-world convention as
`Spec.publicBehavior`. In particular, an entirely hidden stream diverges
silently at the initial world. -/
noncomputable section
open Classical

def InfinitelyObserved (observe : ConcreteExternalEvent → Option Observed)
    (f : Nat → ConcreteExternalEvent) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ (observe (f i)).isSome

variable {observe : ConcreteExternalEvent → Option Observed} {f : Nat → ConcreteExternalEvent}

/-- Append-only raw traces remain append-only after private events are
removed. The orientation of the equality agrees with `MatchesWrongPrefix`. -/
theorem filterMap_tracePrefix (observe : ConcreteExternalEvent → Option Observed)
    {tr full : Array ConcreteExternalEvent} (le : tr.size ≤ full.size)
    (same : ∀ i, i < tr.size → full[i]? = tr[i]?) :
    TracePrefixRel (fun s e => e = s) (tr.filterMap observe) (full.filterMap observe) := by
  have front : full.extract 0 tr.size = tr := by
    apply Array.ext (by simp [Nat.min_eq_left le])
    intro i _ hi
    have atIndex := same i hi
    rw [Array.getElem?_eq_getElem (hi.trans_le le), Array.getElem?_eq_getElem hi] at atIndex
    simpa using Option.some.inj atIndex
  have splitLog : full = tr ++ full.extract tr.size full.size := by
    calc
      full = full.extract 0 tr.size ++ full.extract tr.size full.size := by
        rw [Array.extract_append_extract, Nat.zero_min, Nat.max_eq_right le, Array.extract_size]
      _ = _ := by rw [front]
  have projected := congrArg (fun a => Array.filterMap observe a) splitLog
  rw [Array.filterMap_append (by simp)] at projected
  rw [projected]
  exact ⟨by simp, fun _ hi _ => Array.getElem_append_left hi⟩

def observedPrefix (observe : ConcreteExternalEvent → Option Observed)
    (f : Nat → ConcreteExternalEvent) (n : Nat) : Array Observed :=
  (Array.ofFn fun i : Fin n => f i).filterMap observe

private theorem observedPrefix_succ (n : Nat) :
    observedPrefix observe f (n + 1) =
      match observe (f n) with
      | none => observedPrefix observe f n
      | some x => (observedPrefix observe f n).push x := by
  unfold observedPrefix
  rw [Array.ofFn_succ, Array.filterMap_push (by simp)]
  cases observe (f n) <;> simp

theorem observedPrefix_mono {n k : Nat} (le : n ≤ k) :
    TracePrefixRel (fun s e => e = s)
      (observedPrefix observe f n) (observedPrefix observe f k) := by
  apply filterMap_tracePrefix
  · simpa
  · simp only [Array.size_ofFn]
    intro i hi
    simp [hi, hi.trans_le le]

/-- Infinitely many visible calls give unbounded projected prefixes, even
when the number of hidden calls between successive reports is unbounded. -/
theorem InfinitelyObserved.unbounded (inf : InfinitelyObserved observe f) (i : Nat) :
    ∃ k, i < (observedPrefix observe f k).size := by
  have more (n : Nat) : ∃ k, (observedPrefix observe f n).size <
      (observedPrefix observe f k).size := by
    obtain ⟨j, le, seen⟩ := inf n
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp seen
    refine ⟨j+1, ?_⟩
    rw [observedPrefix_succ, ha]
    simp only [Array.size_push]
    exact Nat.lt_succ_of_le (observedPrefix_mono (observe := observe) (f := f) le).1
  induction i with
  | zero =>
    obtain ⟨k, h⟩ := more 0
    exact ⟨k, by omega⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨k, h⟩ := more n
    exact ⟨k, by omega⟩

/-- Read position `i` from any long enough projected prefix. -/
def observedStream (inf : InfinitelyObserved observe f) (i : Nat) : Observed :=
  (observedPrefix observe f (inf.unbounded i).choose)[i]'(inf.unbounded i).choose_spec

theorem observedStream_prefix (inf : InfinitelyObserved observe f) (n : Nat) :
    StreamPrefixRel Eq (observedPrefix observe f n) (observedStream inf) := by
  intro i hi
  unfold observedStream
  rcases le_total n (inf.unbounded i).choose with le | le
  · exact ((observedPrefix_mono le).2 i hi (inf.unbounded i).choose_spec).symm
  · exact (observedPrefix_mono le).2 i (inf.unbounded i).choose_spec hi

theorem filterMap_eq_observedPrefix {tr : Array ConcreteExternalEvent}
    (atPos : ∀ i, i < tr.size → tr[i]? = some (f i)) :
    tr.filterMap observe = observedPrefix observe f tr.size := by
  have eq : tr = Array.ofFn fun i : Fin tr.size => f i := by
    apply Array.ext (by simp)
    intro i hi _
    have h := atPos i hi
    rw [Array.getElem?_eq_getElem hi] at h
    simpa using Option.some.inj h
  exact congrArg (fun a => Array.filterMap observe a) eq

/-- The projected trace of an actual reactive path emits the selected stream. -/
theorem pathEmits_observed {σ : Type} {trace : StructuredWasmState σ → Array ConcreteExternalEvent}
    {states : Nat → StructuredWasmState σ} (emits : PathEmits trace states f)
    (inf : InfinitelyObserved observe f) :
    PathEmits (fun s => (trace s).filterMap observe) states (observedStream inf) := by
  unfold PathEmits
  dsimp only
  constructor
  · intro n
    rw [filterMap_eq_observedPrefix (emits.1 n)]
    intro i hi
    rw [Array.getElem?_eq_getElem hi, observedStream_prefix inf _ i hi]
  · intro i
    obtain ⟨k, hk⟩ := inf.unbounded i
    obtain ⟨n, hn⟩ := emits.2 k
    exact ⟨n, by rw [filterMap_eq_observedPrefix (emits.1 n)]
                 exact hk.trans_le (observedPrefix_mono hn.le).1⟩

def HiddenTail (observe : ConcreteExternalEvent → Option Observed)
    (f : Nat → ConcreteExternalEvent) (cut : Nat) : Prop :=
  ∀ i, cut ≤ i → observe (f i) = none

theorem hiddenTail_exists (finite : ¬ InfinitelyObserved observe f) :
    ∃ cut, HiddenTail observe f cut := by
  unfold InfinitelyObserved at finite
  obtain ⟨n, last⟩ := not_forall.mp finite
  refine ⟨n, fun i le => ?_⟩
  cases h : observe (f i) with
  | none => rfl
  | some v => exact False.elim (last ⟨i, le, by simp [h]⟩)

def observedWorld (initial : Nat) (f : Nat → ConcreteExternalEvent) : Nat → Nat
  | 0 => initial
  | n + 1 => (f n).worldAfter

/-- Project the concrete import log exactly once, at the behavior boundary.
Finite outcomes keep their actual world and result or failure. -/
def filterMapEvents (observe : ConcreteExternalEvent → Option Observed) (initial : Nat) :
    HostedOutcome → RawTargetBehavior
  | .terminates tr w v => .terminates (tr.filterMap observe) w v
  | .definedFail tr w e => .definedFail (tr.filterMap observe) w e
  | .goesWrong tr => .goesWrong (tr.filterMap observe)
  | .exhausted tr w e => .exhausted (tr.filterMap observe) w e
  | .silentDiverges tr w => .silentDiverges (tr.filterMap observe) w
  | .reacts f =>
    if inf : InfinitelyObserved observe f then
      .reacts (observedStream inf)
    else
      let cut := Nat.find (hiddenTail_exists inf)
      .silentDiverges (observedPrefix observe f cut)
        (observedWorld initial f cut)

theorem filterMapEvents_reacts (initial : Nat) (inf : InfinitelyObserved observe f) :
    filterMapEvents observe initial (.reacts f) = .reacts (observedStream inf) := by
  simp [filterMapEvents, inf]

theorem HiddenTail.stable {cut k : Nat} (tail : HiddenTail observe f cut) (le : cut ≤ k) :
    observedPrefix observe f k = observedPrefix observe f cut := by
  induction le with
  | refl => rfl
  | @step n le ih => rw [observedPrefix_succ, tail n le]; exact ih

/-- The shortest hidden tail fixes the last visible world. Any later raw
prefix projects to the very same trace. -/
theorem filterMapEvents_silent (initial : Nat) (finite : ¬ InfinitelyObserved observe f) :
    ∃ cut, HiddenTail observe f cut ∧ (∀ k, HiddenTail observe f k → cut ≤ k) ∧
      filterMapEvents observe initial (.reacts f) =
        .silentDiverges (observedPrefix observe f cut) (observedWorld initial f cut) := by
  have existsTail := hiddenTail_exists finite
  exact ⟨Nat.find existsTail, Nat.find_spec existsTail, fun _ h => Nat.find_min' existsTail h,
    by simp [filterMapEvents, finite]⟩

/-- A source fault can precede either an infinite public stream or a finite
public trace followed by an infinite hidden tail. In either case the
already-simulated prefix is preserved. -/
theorem filterMapEvents_matchesPrefix (init : TargetInit)
    (cutOK : Array Observed → Nat → ExhaustionWitness → Prop)
    (observe : ConcreteExternalEvent → Option Observed) {tr : Array ConcreteExternalEvent}
    (atPos : ∀ i, i < tr.size → tr[i]? = some (f i)) :
    Behavior.MatchesWrongPrefix Eq cutOK (keepHost init (filterMapEvents observe init.world
      (.reacts f))) (tr.filterMap observe) := by
  rw [filterMap_eq_observedPrefix atPos]
  by_cases inf : InfinitelyObserved observe f
  · rw [filterMapEvents_reacts _ inf]
    exact fun i hi => (observedStream_prefix inf _ i hi).symm
  obtain ⟨cut, tail, _, silent⟩ := filterMapEvents_silent init.world inf
  rw [silent]
  change TracePrefixRel (fun s e => e = s) _ (observedPrefix observe f cut)
  rcases le_total tr.size cut with le | le
  · exact observedPrefix_mono le
  rw [tail.stable le]
  exact (TraceRel.refl _).toPrefix

end

def readReturn (cache : CacheProjection) (store : Wasm.Store Host)
    (values : List Wasm.Value) : HostedOutcome :=
  match values with
  | [w] =>
    match returnedLane w with
    | some v => .terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, v⟩
    | none => .goesWrong store.host.runtime.trace
  | _ => .goesWrong store.host.runtime.trace

variable {mod : Spec.Module} {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
  {oracle : Spec.ExternalOracle .bits32} {policy : Spec.ExclusivityPolicy .bits32}
  {ctx : Fir.Wasm.Context} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {source : Fir.Wasm.Module} {x : FVarId} {i : Nat}
  {code : List Fir.Wasm.Instruction} {program : Wasm.Program}

private theorem return_compiled (ok : compileCode ctx (.return x) = .ok code) :
    code = [.localGet x, .ret] := by
  have core := finishCompileResult_eq_ok_iff.mp ok
  rw [compileCodeCore.eq_def] at core
  simp only at core
  cases found : findLocalKind? ctx.localKinds x with
  | none =>
    simp [liftCompileResult, getLocal, Bind.bind, ExceptT.bind, ExceptT.bindCont,
      ExceptT.mk, found] at core
    cases core
  | some kind =>
    have read : getLocal ctx x = .ok (.localGet x, kind) := by simp only [getLocal, found]
    exact (Except.ok.inj (ok.symm.trans (compileCode_return read)))

private theorem return_adapted
    (ok : instructions source fn labels [.localGet x, .ret] = .ok program)
    (found : findFVar? (fn.params.toList ++ fn.locals.toList) x = some i) :
    program = [.localGet i, .ret] := by
  simp only [instructions, instruction_localGet found] at ok
  simp [instruction, bind, Except.bind, pure, Except.pure] at ok
  exact ok.symm

/-- Kept return values are never discarded by the source result check. -/
def KeepsResult (sc : Spec.Scope .bits32) : Prop :=
  ∀ t, sc.result = some t → t ≠ .erased ∧ t ≠ .void

private theorem return_source (ctrl : st.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next) :
    ∃ v, sc.get x = .ok v ∧ next = {st with control := .ret v} := by
  have run : Spec.advance mod policy oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, ret, done⟩ := Spec.bind_ok run
  cases done
  obtain ⟨v, get, ret⟩ := Spec.bind_ok ret
  cases dest : sc.result with
  | none =>
    rw [dest] at ret
    cases ret
    exact ⟨v, get, rfl⟩
  | some t =>
    obtain ⟨unmasked, valued⟩ := kept t dest
    have checked : (t == .erased || t == .void) = false := by
      cases t <;> first | contradiction | rfl
    rw [dest] at ret
    simp only [Spec.checkedValue, checked, Bool.false_eq_true, ↓reduceIte] at ret
    obtain ⟨_, check, ret⟩ := Spec.bind_ok ret
    obtain ⟨_, _, check⟩ := Spec.bind_ok check
    cases check
    cases ret
    exact ⟨v, get, rfl⟩

variable {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {wm : Wasm.Module} {env : Wasm.HostEnv Host}
  {initial before : StructuredWasmState Host} {tables : ClosureTables}
  {seed : AddrMap} {E : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop}
  {outer : Wasm.Program}

abbrev returnMachine (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (wm : Wasm.Module) (env : Wasm.HostEnv Host) :=
  targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) trap) wm env

private theorem execute_return {ls : Wasm.Locals} {store : Wasm.Store Host}
    {c : ConcreteValue} {time : Nat}
    (atLoad : atTime (returnMachine cache trap wm env) initial time =
      .inr ⟨store, .running ls (.localGet i :: .ret :: outer), []⟩)
    (load : ls.get i = some (physicalOfLane c.toLaneValue))
    (empty : ls.values = []) :
    atTime (returnMachine cache trap wm env) initial (time + 4) =
      .inl (.terminates store.host.runtime.trace store.host.runtime.world
        ⟨⟨store.host.runtime.heap, cache store⟩, c⟩) := by
  have get : Wasm.execOne 1 wm store ls (.localGet i) env =
      .Fallthrough store {ls with values := [physicalOfLane c.toLaneValue]} := by
    simp only [Wasm.execOne.eq_def, load, empty]
  rw [atTime_succ, atTime_succ, atTime_succ, atTime_succ, atLoad]
  simp only [returnMachine, targetStepWithTerminal, hostedAtomic, ↓reduceIte,
    get, readReturn, returnedLane_physical]

/-- At a compiled return with no enclosing target frame, all four remaining
steps, including the terminal readout, are determined by the matched local.
The return consumes no additional heap. -/
theorem CodeImage.return_at {time : Nat}
    (current : CodeImage mod tables seed ctx source fn labels [] outer [] view event st before)
    (ctrl : st.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod policy oracle st = .inr next)
    (reached : atTime (returnMachine cache trap wm env) initial time = .inr before) :
    ∃ v c m, next = {st with control := .ret v} ∧ seed.Extends m ∧
      HeapRel tables st.rt.heap before.store.host.runtime.heap m ∧
      SpecValueRel m c v ∧
      atTime (returnMachine cache trap wm env) initial (time + 4) =
        .inl (.terminates before.store.host.runtime.trace before.store.host.runtime.world
          ⟨⟨before.store.host.runtime.heap, cache before.store⟩, c⟩) := by
  obtain ⟨v, get, state⟩ := return_source ctrl kept step
  obtain ⟨store, pc, frames⟩ := before
  obtain ⟨_, _, saved, sc', body, code, targetCode, ls, m, eq, compiled, adapted, run,
    empty, ext, rel, _, ⟨image⟩⟩ := current
  rw [ctrl] at eq
  cases eq
  obtain ⟨c, found, val⟩ := image.reads trivial get
  obtain ⟨i, slot, read⟩ := image.physical found
  rw [return_compiled compiled] at adapted
  rw [return_adapted adapted slot] at run
  change pc = _ at run
  change frames = [] at saved
  subst pc frames
  exact ⟨v, c, m, state, ext, rel, val, execute_return reached read empty⟩

variable {observe : ConcreteExternalEvent → Option Observed} {entry : Name}
  {input : SourceInput} {init : TargetInit} {n time : Nat} {behavior : HostedOutcome}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

private theorem mapped_trace {events : Array ConcreteExternalEvent} {wanted : Array Observed}
    (aligned : TraceRel (fun e a => observe e = some a) events wanted) :
    TraceRel Eq (events.filterMap observe) wanted := by
  have eq : events.map observe = wanted.map some := by
    apply Array.ext (by simp [aligned.1])
    intro i left right
    simp only [Array.getElem_map]
    exact aligned.2 i _ _
  have same : events.filterMap observe = wanted := by
    simpa only [Array.filterMap_map, Function.id_comp, Array.filterMap_some] using
      congrArg (fun a => Array.filterMap id a) eq
  rw [same]
  exact TraceRel.refl _

/-- The actual target behavior from a reached return refines source
termination under the contract result relation. This requires closed
ownership, matching cache slots, and matching public traces
at the return boundary. No terminal or source observation is assumed. -/
theorem CodeImage.return_refines
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (fresh : input.rt.trace = #[])
    (start : StateRel (HeapRel tables) seed input.rt init.state input.base init.hostAddrs)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (current : CodeImage mod tables seed ctx source fn labels [] outer []
      (fun tr => tr.filterMap observe) Eq st before)
    (ctrl : st.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (root : st.frames = [])
    (closed : (evidence.cuts (n + 1)).slots = Spec.noSlots)
    (caches : ∀ m, seed.Extends m → CachesRel m st.rt.globals (cache before.store))
    (genuine : GenuineCaches mod oracle st.rt)
    (imported : ImportedCallObservationLaw wm env)
    (reached : atTime (returnMachine cache trap wm env) initial time = .inr before)
    (run : TraceRuns (returnMachine cache trap wm env) hostedTrace hostedWorld initial behavior)
    (cut : Array Observed → Nat → ExhaustionWitness → Prop) :
    ∃ b, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input b ∧
      Behavior.Refines Eq (ResultRel mod oracle (HeapRel tables)) cut
        (keepHost init (filterMapEvents observe init.world behavior)) b := by
  obtain ⟨v, c, m, state, ext, heap, val, terminal⟩ := current.return_at ctrl kept step reached
  have final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + 1) = .inr ⟨.ret v, [], st.rt⟩ := by
    rw [Spec.atTime, sourceAt]
    change Spec.step _ _ _ st = _
    rw [step, state]
    simp [root]
  have only := hostedTraceRuns_unique imported run (.finite terminal)
  rw [only]
  exact owned_return_refines (out := ⟨before.store.host.runtime.heap, cache before.store⟩)
    evidence fresh final closed start ext heap (caches m ext) genuine val
    current.trace current.world cut

private theorem follow_interval
    {imported : ImportedCallObservationLaw wm env}
    {rel : Spec.State .bits32 → StructuredWasmState Host → Prop}
    (interval : RankedAdvance (target := localMachine (readReturn cache) trap imported)
      rel codeRank st next time before)
    (reached : atTime (returnMachine cache trap wm env) initial time = .inr before) :
    atTime (returnMachine cache trap wm env) initial interval.last =
      .inr (interval.states interval.last) := by
  suffices follow : ∀ k, time ≤ k → k ≤ interval.last →
      atTime (returnMachine cache trap wm env) initial k = .inr (interval.states k) from
    follow interval.last interval.mono (Nat.le_refl _)
  intro k le
  induction le with
  | refl => intro _; rw [interval.starts, reached]
  | @step j le ih =>
    intro endIndex
    rw [atTime_succ, ih (Nat.le_of_succ_le endIndex)]
    exact interval.follows j le endIndex

/-- Apply the prefix theorem to arbitrary straight-line code ending at a
direct return. The source and target times can differ. The conclusion
uses the contract's result and host-address relation on every actual run
from the matched target prefix.

The source has no outstanding caller shares, cached constants or result
pointer in this case. The intermediate expressions can allocate. Neither
the target time of the return nor any intermediate map is an input. -/
theorem CodeImage.local_return_refines {count : Nat} {last : Spec.State .bits32}
    {v : Spec.Value .bits32}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (fresh : input.rt.trace = #[]) (empty : input.base = [])
    (small : SmallRun mod oracle entry input)
    (start : StateRel (HeapRel tables) seed input.rt init.state input.base init.hostAddrs)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (root : st.frames = []) (uncached : st.rt.globals = [])
    (current : CodeImage mod tables seed ctx source fn labels [] outer [] id
      (fun e a => observe e = some a) st before)
    (final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + count) = .inr last)
    (domain : ∀ i, i < count → ∀ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + i) = .inr s → LocalControl s)
    (ctrl : last.control = .code sc (.return x)) (kept : KeepsResult sc)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle last =
      .inr {last with control := .ret v}) (immediate : v.loc? = none)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (imported : ImportedCallObservationLaw target.wasmModule hosts.env)
    (reached : atTime (returnMachine (fun _ => []) trap target.wasmModule hosts.env)
      initial time = .inr before)
    (run : TraceRuns (returnMachine (fun _ => []) trap target.wasmModule hosts.env)
      hostedTrace hostedWorld initial behavior)
    (cut : Array Observed → Nat → ExhaustionWitness → Prop) :
    ∃ b, SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry input b ∧
      Behavior.Refines Eq (ResultRel mod oracle (HeapRel tables)) cut
        (keepHost init (filterMapEvents observe init.world behavior)) b := by
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted.1 entryArgs owned admissible
  have upto : ∃ t s, CodeImage mod tables seed ctx source fn labels [] outer [] id
        (fun e a => observe e = some a) last s ∧ last.frames = [] ∧ last.rt.globals = [] ∧
        atTime (returnMachine (fun _ => []) trap target.wasmModule hosts.env)
          initial t = .inr s := by
    cases count with
    | zero =>
      rw [Nat.add_zero, sourceAt] at final
      cases final
      exact ⟨time, before, current, root, uncached, reached⟩
    | succ k =>
      obtain ⟨⟨block⟩, fs, gs⟩ := CodeImage.advance_prefix
        (finish := readReturn (fun _ => [])) (trap := trap) accepted admissible entryArgs
        owned small adapted resolved imported current sourceAt final
        (fun i le => domain i (Nat.lt_succ_of_le le)) time
      exact ⟨block.last, _, block.related, fs.trans root, gs.trans uncached,
        follow_interval block reached⟩
  obtain ⟨t, s, related, noFrames, noCaches, atReturn⟩ := upto
  have atResult : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + count + 1) =
        .inr ⟨.ret v, [], last.rt⟩ := by
    rw [Spec.atTime, final]
    change Spec.step _ _ _ last = _
    rw [step]
    simp [noFrames]
  have closed := closed_final_of_no_owned evidence atResult empty (.inl immediate)
  have projected : CodeImage mod tables seed ctx source fn labels [] outer []
      (fun tr => tr.filterMap observe) Eq last s :=
    ⟨mapped_trace related.trace, related.world, related.saved, related.code⟩
  apply projected.return_refines evidence fresh start final ctrl kept step noFrames closed
    _ _ imported atReturn run cut
  · intro _ _
    rw [noCaches]
    exact ⟨rfl, by simp⟩
  · intro g mem
    rw [noCaches] at mem
    contradiction

end FirTalos.HostedSteps
