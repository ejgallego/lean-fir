import FirTalos.HostedContinuation
import Fir.Compiler.HeapResult

/-!
# A direct return from a compiled code boundary

Load the selected local, execute the actual return, pop the top-level
control marker and read out one physical result. The instance projection
of cache slots is a parameter. The heap and world are always read from
the reached store.
-/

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
  {seed : AddrMap} {event : ConcreteExternalEvent → Observed → Prop}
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
    (current : CodeImage mod tables seed ctx source fn labels [] outer [] id event st before)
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

variable {observe : ConcreteExternalEvent → Observed} {entry : Name}
  {input : SourceInput} {init : TargetInit} {n time : Nat} {behavior : HostedOutcome}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

private theorem mapped_trace {events : Array ConcreteExternalEvent} {wanted : Array Observed}
    (aligned : TraceRel (fun e a => observe e = a) events wanted) :
    TraceRel Eq (events.map observe) wanted := by
  refine ⟨by rw [Array.size_map, aligned.1], ?_⟩
  intro i left right
  rw [Array.getElem_map]
  exact aligned.2 i _ right

/-- The actual target behavior from a reached return refines source
termination under the contract result relation. This requires closed
ownership, matching cache slots, and pointwise projected input events
at the return boundary. No terminal or source observation is assumed. -/
theorem CodeImage.return_refines
    (evidence : Tier1Evidence mod entry oracle (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (fresh : input.rt.trace = #[])
    (start : StateRel (HeapRel tables) seed input.rt init.state input.base init.hostAddrs)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (current : CodeImage mod tables seed ctx source fn labels [] outer [] id
      (fun e a => observe e = a) st before)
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
        (keepHost init (mapEvents observe behavior)) b := by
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
    (mapped_trace current.trace) current.world cut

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
      (fun e a => observe e = a) st before)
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
        (keepHost init (mapEvents observe behavior)) b := by
  obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
    accepted entryArgs owned admissible
  have upto : ∃ t s, CodeImage mod tables seed ctx source fn labels [] outer [] id
        (fun e a => observe e = a) last s ∧ last.frames = [] ∧ last.rt.globals = [] ∧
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
  apply related.return_refines evidence fresh start final ctrl kept step noFrames closed
    _ _ imported atReturn run cut
  · intro _ _
    rw [noCaches]
    exact ⟨rfl, by simp⟩
  · intro g mem
    rw [noCaches] at mem
    contradiction

end FirTalos.HostedSteps
