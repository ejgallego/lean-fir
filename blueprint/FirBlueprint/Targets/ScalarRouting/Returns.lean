import FirBlueprint.Targets.ScalarRouting.Forward

/-!
# Returning to a saved caller

Start with an arbitrary staged link. If the callee yields to it,
the original caller stack stays under every target step up to that
return. The machine then pops one frame and writes the result slot.
Its other locals, operand tail and older callers are restored.
The continuation is linked at the original export's result type.

Every staged call in an invocation that returns must itself return.
A finite prefix that has discarded the saved callers already witnesses
a return, regardless of what comes next. In an infinite execution a
particular call may return or stay suspended.
Both alternatives refer to the very same target trajectory. The cut
at the resumed source caller follows the write or coincides with it.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos (AdaptedModule)
open FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)

namespace Fir.Scalar

variable {p : ImpureProgram} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {root result : AbiKind} {w : RefinementWitness}
  {rt : RuntimeState} {st : _root_.Wasm.Store Host}
  {s : MachineState} {t : StructuredWasmState Host}

/-- Until this activation returns, all source executions preserve the
suspended callers, even before the last step of a finite prefix. -/
private theorem sourceUnder {n s₀ u base}
    (steps : ExecSteps impl n s₀ u) :
    ∀ {q mid}, q ≤ n → ExecSteps impl q (withFrameSuffix s₀ base) mid →
      base <:+ mid.frames ∧ (∀ v, mid.control = .yielded v → mid.frames = base → q = n) := by
  induction steps with
  | refl =>
    intro i mid le path
    cases Nat.eq_zero_of_le_zero le
    cases path
    exact ⟨⟨_, rfl⟩, fun _ _ _ => rfl⟩
  | @step n a b last first _ ih =>
    intro i mid le path
    cases path with
    | refl =>
      refine ⟨⟨_, rfl⟩, ?_⟩
      intro v yielded same
      have empty : a.frames = [] := by
        simpa [withFrameSuffix] using congrArg List.length same
      change a.control = .yielded v at yielded
      simp [executeStep, coreStep, yielded, empty] at first
    | step start rest =>
      have lifted := ExecSteps.withFrameSuffix (suffix := base) (.step first (.refl _))
      cases lifted with
      | step head tail =>
        cases tail
        cases ExecResult.next.inj (start.symm.trans head)
        obtain ⟨suffix, endOnly⟩ := ih (Nat.le_of_succ_le_succ le) rest
        exact ⟨suffix, fun v ctrl eq => congrArg Nat.succ (endOnly v ctrl eq)⟩

/-- As long as this activation has not yielded to its caller, its
saved stack is a suffix. Stop at the first yield, even when the given
prefix has already advanced to another call or a missing branch. -/
theorem Active.firstReturn {n u} {top base : List Frame}
    (live : Active p s) (fragment : Fragment p)
    (steps : ExecSteps impl n s u) (split : s.frames = top ++ base)
    (past : (¬ base <:+ u.frames) ∨ ∃ v, u.control = .yielded v ∧ u.frames = base) :
    ∃ i ≤ n, ∃ last reply,
      ExecSteps impl i {s with frames := top} last ∧
      last.control = .yielded reply ∧ last.frames = [] ∧
      ExecSteps impl (n-i) {last with frames := base} u := by
  induction steps generalizing top with
  | refl =>
    obtain ⟨_, yielded, eq⟩ := past.resolve_left (not_not_intro ⟨top, split.symm⟩)
    have nil : top = [] := by simpa using congrArg List.length (split.symm.trans eq)
    subst top
    rw [← eq]
    exact ⟨0, le_rfl, _, _, .refl _, yielded, rfl, .refl _⟩
  | @step n a b u head tail ih =>
    by_cases hit : ∃ w, a.control = .yielded w ∧ a.frames = base
    · obtain ⟨w, now, eq⟩ := hit
      have nil : top = [] := by simpa using congrArg List.length (split.symm.trans eq)
      subst top
      rw [← eq]
      exact ⟨0, Nat.zero_le _, _, _, .refl _, now, rfl, .step head tail⟩
    obtain ⟨next, _, move⟩ := live.next fragment head
    obtain ⟨more, frames, same⟩ := move.trim split fun w ctrl eq => hit ⟨w, ctrl, eq⟩
    obtain ⟨i, le, last, reply, solo, ctrl, nil, rest⟩ := ih next frames past
    refine ⟨i+1, Nat.succ_le_succ le, last, reply, .step ?_ solo, ctrl, nil, ?_⟩
    · simp only [executeStep, same]
    · simpa using rest

private theorem unwind {expected src dst}
    (stack : ConcreteStructuredSupportedFrameStack p sym target hosts result expected src dst)
    (empty : src = []) (store : _root_.Wasm.Store Host) (vs : List _root_.Wasm.Value) :
    ∃ count, FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      ⟨store, .returning vs, dst⟩ ⟨store, .returning vs, []⟩ := by
  induction stack with
  | nil => exact ⟨0, .refl _⟩
  | @case _ _ _ _ below rest n _ ih =>
    obtain ⟨_, path⟩ := ih empty
    exact ⟨_, (structuredWasmReturnCaseLabelsFinitePath
      (belowStack := below) (rest := rest) n).trans path⟩
  | direct | saturated | lazy => cases empty

private theorem writeSlot {m : _root_.Wasm.Module} {h raw vs rest idx tail frames}
    {l : _root_.Wasm.Locals}
    (path : FinitePath (StructuredWasmStep m h) 2
      ⟨st, .returning (raw :: vs), .call 1 rest l (.localSet idx :: tail) :: frames⟩ t) :
    ∃ l', t = ⟨st, .running l' tail, frames⟩ ∧ l'.values = rest ∧ LocalUpdate l l' idx raw := by
  cases path with | cons first path =>
  cases first
  cases path with | cons step last =>
  cases last
  generalize e : _root_.Wasm.Locals.mk _ _ _ = fresh at step
  cases step with | atomic _ run =>
  subst fresh
  rename_i fuel a b _
  change _root_.Wasm.execOne fuel m st {l with values := raw :: rest} (.localSet idx) h = _ at run
  cases fuel <;> rw [_root_.Wasm.execOne.eq_def] at run
  · contradiction
  simp only at run
  split at run <;> try contradiction
  rename_i updated write
  cases run
  have result := localUpdate_of_set? write
  exact ⟨_, rfl, rfl, result⟩

variable {name : Name} {args : Array Value} {child : MachineState} {start : StructuredWasmState Host}

/-- Apply the saved source continuation to the reply. -/
def CallEntry.resume (e : CallEntry p sym target hosts impl root w name args s child t start)
    (v : Value) : MachineState :=
  {s with control := .code e.continuation, env := bind s.env e.resultId v, frames := e.outer}

/-- The same physical call frame persists up to the pop, including
all intervening steps in nested calls. The last two steps
return to this frame and write the physical word into the selected slot. -/
def CallEntry.Resumes (e : CallEntry p sym target hosts impl root w name args s child t start)
    (v : Value) (l : _root_.Wasm.Locals) : Prop :=
  ∃ raw vs n,
    let atPop : StructuredWasmState Host := ⟨t.store, .returning (raw :: vs), start.frames⟩
    let resumed : StructuredWasmState Host := ⟨t.store, .running l e.tail, t.frames⟩
    PhysicalValueRel w e.row.sourceResultKind raw v ∧
    FinitePath (StructuredWasmStep target.wasmModule hosts.env) n start atPop ∧
    (∀ {q mid}, q ≤ n →
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) q start mid →
      start.frames <:+ mid.frames) ∧
    FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2 atPop resumed ∧
    LocalUpdate e.saved l e.resultIndex raw ∧ l.values = e.rest ∧
    LinkedAt p sym target hosts impl root w s.runtime t.store (e.resume v) resumed

/-- The child's caller stack persists through this many steps. No
earlier yield can be a reply to that stack. -/
def UntilReply (impl : ExternalImpl) (child : MachineState) (n : Nat) : Prop :=
  ∀ {q mid}, q ≤ n → ExecSteps impl q child mid →
    child.frames <:+ mid.frames ∧
    (∀ v, mid.control = .yielded v → mid.frames = child.frames → q = n)

/-- One framed call, its first source yield to this caller, and its
corresponding structured prefix through the write to the result slot. -/
def RoundTrip (p : ImpureProgram) (sym : Fir.Wasm.Module) (target : AdaptedModule)
    (hosts : ResolvedHosts) (impl : ExternalImpl) (root : AbiKind) (w : RefinementWitness)
    (rt : RuntimeState) (st : _root_.Wasm.Store Host)
    (name : Name) (args : Array Value) (s child : MachineState) (t : StructuredWasmState Host)
    (count : Nat) (arrived : MachineState) (v : Value) : Prop :=
  s.control = .invokeName name args ∧ executeStep impl s = .next child ∧
  arrived.control = .yielded v ∧ arrived.frames = child.frames ∧
  ExecSteps impl count child arrived ∧
  UntilReply impl child count ∧
  ∃ start, StructuredWasmStep target.wasmModule hosts.env t start ∧
    LinkedAt p sym target hosts impl root w rt st child start ∧
    ∃ e : CallEntry p sym target hosts impl root w name args s child t start,
      executeStep impl arrived = .next (e.resume v) ∧ ∃ l, e.Resumes v l

/-- If the isolated callee returns, the framed call resumes its saved caller. -/
theorem LinkedAt.returns {count final v}
    (link : LinkedAt p sym target hosts impl root w rt st s t)
    (fragment : Fragment p) (staged : s.control = .invokeName name args)
    (invoke : executeStep impl s = .next child)
    (steps : ExecSteps impl count {child with frames := []} final)
    (yielded : final.control = .yielded v) (empty : final.frames = []) :
    RoundTrip p sym target hosts impl root w rt st name args s child t
      count {final with frames := child.frames} v := by
  obtain ⟨u, start, inv, call, next, ⟨e⟩⟩ := link.enter fragment staged
  have eq := ExecResult.next.inj (inv.symm.trans invoke)
  subst u
  refine ⟨staged, invoke, yielded, rfl, ?_, ?_, start, call, next, e, ?_⟩
  · simpa only [withFrameSuffix, List.nil_append, empty] using ExecSteps.withFrameSuffix steps
      (suffix := child.frames)
  · exact sourceUnder (base := child.frames) steps
  have live : Active p {child with frames := []} :=
    ⟨next.active.program, next.active.ready, by simp⟩
  let sim := simulation fragment sym target hosts impl e.row.sourceResultKind w s.runtime t.store
  have init : sim.relation {child with frames := []} {start with frames := []} :=
    ⟨live, e.solo, next.runtime.trans link.runtime.symm, next.store.trans link.store.symm⟩
  obtain ⟨_, endTarget, path, linked, _⟩ := sim.execSteps init steps
  obtain ⟨_, _, last, locals, raw, _, _, y, frames⟩ :=
    linked.paired.terminalYield_of_control yielded empty
  have sameStore := y.targetStoreEq.symm.trans linked.store
  subst last
  obtain ⟨_, clean⟩ := unwind frames empty t.store (raw :: locals.values)
  have lastEq : endTarget = ⟨t.store, .returning (raw :: locals.values), endTarget.frames⟩ := by
    rw [← y.targetStoreEq, ← y.targetControlEq]
    rfl
  rw [← lastEq] at clean
  obtain ⟨lifted, held⟩ := (path.trans clean).withCallers .haltReturn start.frames
  simp only [List.nil_append] at lifted held
  let arrived := {final with frames := child.frames}
  have pop : executeStep impl arrived = .next (e.resume v) := by
    simp only [arrived, executeStep, coreStep, yielded, e.sameFrames, e.pending, CallEntry.resume,
      linked.active.program, link.active.program, linked.runtime]
  refine ⟨pop, ?_⟩
  obtain ⟨z, write, paired, store⟩ :=
    e.rebind (y := arrived) linked.active.program yielded linked.runtime e.sameFrames y.valueRelated pop
  have both : FinitePath (StructuredWasmStep target.wasmModule hosts.env) 2
      ⟨t.store, .returning (raw :: locals.values), start.frames⟩ z := by
    rw [e.pushed]
    exact .cons .returnCall write
  have actual := both
  rw [e.pushed] at actual
  obtain ⟨l, rfl, values, updated⟩ := writeSlot actual
  have atPop : Active p arrived :=
    ⟨linked.active.program, linked.active.ready, next.active.saved⟩
  obtain ⟨active, same, _⟩ := atPop.next fragment pop
  exact ⟨l, raw, _, _, y.valueRelated, lifted, held, both, updated, values,
    active, paired, same.trans linked.runtime, store⟩

/-- Once the original stack is gone, or the child is yielding to it,
recover the first reply and retain the rest of the run. In particular,
a drop in depth suffices even if the caller will trap or loop. -/
theorem LinkedAt.returnsWithin {n u}
    (link : LinkedAt p sym target hosts impl root w rt st s t)
    (fragment : Fragment p) (staged : s.control = .invokeName name args)
    (invoke : executeStep impl s = .next child)
    (path : ExecSteps impl n child u)
    (past : (¬ child.frames <:+ u.frames) ∨ ∃ v, u.control = .yielded v ∧ u.frames = child.frames) :
    ∃ i ≤ n, ∃ y reply, ExecSteps impl (n-i) y u ∧
      RoundTrip p sym target hosts impl root w rt st name args s child t i y reply := by
  obtain ⟨active, _⟩ := link.active.next fragment invoke
  obtain ⟨i, le, last, reply, solo, done, empty, tail⟩ :=
    active.firstReturn fragment path (top := []) rfl past
  exact ⟨i, le, {last with frames := child.frames}, reply, tail,
    link.returns fragment staged invoke solo done empty⟩

open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.SourceFuel

/-- Every staged invocation on a returning run comes back to *its own*
caller. Neither the child's result nor its termination is an assumption.
The observed invocation may be inside other calls. The top-level return
connects the structured path at this very call to the runner's answer. -/
theorem Preserves.firstResume {e c index fn xs inputs n fuel obs answer}
    (proof : Preserves p e c st index fn root xs inputs)
    (seen : runProgram (n+1) rejectExternals p e xs = .outOfFuel s)
    (site : s.control = .invokeName name args)
    (done : runProgram fuel rejectExternals p e xs = .done obs)
    (returned : obs.outcome = .returned answer) :
    ∃ k t, FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) k
        (StructuredWasmState.functionEntry fn st inputs) t ∧
      LinkedAt p c.symbolic c.target c.hosts rejectExternals root (witness c) {} st s t ∧
      Finished c.target c.hosts index t st inputs {} answer root [] ∧
      ∃ child count y reply, RoundTrip p c.symbolic c.target c.hosts rejectExternals
        root (witness c) {} st name args s child t count y reply := by
  obtain ⟨k, t, initial, link, _⟩ := proof.cut seen
  obtain ⟨_, finish⟩ := proof.finite done returned
  refine ⟨k, t, initial, link, finish.after initial, ?_⟩
  obtain ⟨bound, _, last, steps, endStep⟩ := done_iff.mp done
  obtain ⟨hit, empty, _⟩ := sourceExecReturned_terminal endStep returned
  obtain ⟨_, _, suffix⟩ := (exhausted_at_iff steps endStep).mp seen
  generalize bound - (n+1) = left at suffix
  cases suffix with
  | refl => rw [site] at hit; contradiction
  | @step _ _ child _ entry rest =>
    obtain ⟨_, _, _, _, _, trip⟩ :=
      link.returnsWithin proof.fragment site entry rest (by
        rw [empty]
        cases child.frames <;> simp [hit])
    exact ⟨_, _, _, _, trip⟩

variable {src : SourceRun impl} {dst : TargetRun target hosts} {k : Nat → Nat}

/-- The frame stays in place through the child's return. One step
pops it and the next writes the result. The duration counts physical
steps from entry up to the pop. -/
def CallEntry.RestoredOn
    (e : CallEntry p sym target hosts impl root w name args s child t start)
    (dst : TargetRun target hosts) (i d : Nat) (v : Value) (l : _root_.Wasm.Locals) : Prop :=
  (∀ m, i ≤ m → m ≤ i+d → start.frames <:+ (dst.state m).frames) ∧
  (∃ raw, PhysicalValueRel w e.row.sourceResultKind raw v ∧ LocalUpdate e.saved l e.resultIndex raw ∧
    dst.state (i+d+1) = ⟨t.store, .running {e.saved with values := raw :: e.rest}
      (.localSet e.resultIndex :: e.tail), t.frames⟩) ∧
  dst.state (i+d+2) = ⟨t.store, .running l e.tail, t.frames⟩

theorem CallEntry.Resumes.visits
    {e : CallEntry p sym target hosts impl root w name args s child t start}
    {v l i}
    (h : e.Resumes v l) (beginning : dst.state i = start) :
    ∃ d, e.RestoredOn dst i d v l := by
  obtain ⟨raw, vs, n, value, body, hold, pop, updated, _⟩ := h
  have trip := dst.finitePath_segment i (n+2)
  rw [beginning] at trip
  have full := trip.structured_eq (body.trans pop)
  refine ⟨n, ?_, ?_, full⟩
  · intro m le bound
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le le
    have reached := dst.finitePath_segment i q
    rw [beginning] at reached
    exact hold (by omega) reached
  · have before := dst.finitePath_segment i n
    rw [beginning] at before
    have step := dst.step_next (i+n)
    rw [before.structured_eq body, e.pushed] at step
    have hit := structured_unique step (.returnCall (resultArity := 1))
    exact ⟨raw, value, updated, hit⟩

/-- By the cut for the resumed source caller, the physical caller has
received the result. Depth excludes every state up to the pop.
The pending assignment cannot itself be a code boundary. -/
theorem Tracks.writtenByResume {i a d reply l}
    (run : Tracks p sym target hosts impl root w src dst k)
    {e : CallEntry p sym target hosts impl root w name args (src.state i) (src.state (i+1))
        (dst.state (k i)) (dst.state (k (i+1)))}
    (written : e.RestoredOn dst (k (i+1)) d reply l)
    (after : i+1 ≤ a) (back : src.state a = e.resume reply) :
    k (i+1) + d + 2 ≤ k a := by
  obtain ⟨hold, ⟨_, _, _, pop⟩, _⟩ := written
  have code : (src.state a).control = .code e.continuation := by rw [back]; rfl
  have view := atCode (run.link a).paired code
  have shallow := view.calls
  have deep := (atCode (run.link (i+1)).paired e.active).calls
  rw [back] at shallow
  rw [e.sameFrames, e.pending] at deep
  have less : depth (dst.state (k a)).frames < depth (dst.state (k (i+1))).frames := by
    rw [shallow, deep]
    exact Nat.lt_succ_self (binds e.outer)
  have bound : k (i+1) + d < k a := by
    by_contra h
    exact less.not_ge ((hold _ (run.mono _ _ after) (Nat.le_of_not_gt h)).filter isCall).length_le
  by_contra early
  have eq : k a = k (i+1) + d + 1 := by omega
  have ctrl := congrArg StructuredWasmState.control ((congrArg dst.state eq).trans pop)
  exact (view.boundary (run.link a).active.ready).1 ctrl

/-- Staging a subsequent call requires actual target work, even when
some intervening case selections take no target steps. -/
theorem Tracks.beforeStage {a j code}
    (run : Tracks p sym target hosts impl root w src dst k)
    (before : (src.state a).control = .code code) (later : a ≤ j)
    (staged : (src.state j).control = .invokeName name args) : k a < k j := by
  refine lt_of_le_of_ne (run.mono _ _ later) ?_
  intro eq
  obtain ⟨_, ⟨e⟩⟩ := run.enter staged
  have ctrl := (congrArg (fun n => (dst.state n).control) eq).trans e.staged
  exact ((atCode (run.link a).paired before).boundary (run.link a).active.ready).2 ctrl

/-- A staged call either stays pending or yields to this caller. The same
trajectory witnesses the pop and the subsequent result binding by
the cut for the resumed caller. The machines can take different
numbers of steps to get there. -/
theorem Tracks.call {i : Nat}
    (run : Tracks p sym target hosts impl root w src dst k)
    (stage : (src.state i).control = .invokeName name args) :
    k (i+1) = k i + 1 ∧
    ∃ e : CallEntry p sym target hosts impl root w name args (src.state i) (src.state (i+1))
        (dst.state (k i)) (dst.state (k (i+1))),
      (Pending src (i+1) ∧
        ∀ m ≥ k (i+1), (dst.state (k (i+1))).frames <:+ (dst.state m).frames) ∨
      ∃ n reply l,
        (src.state (i+1+n)).control = .yielded reply ∧
        (src.state (i+1+n)).frames = (src.state (i+1)).frames ∧
        (∀ j < n, ∀ v, (src.state (i+1+j)).control = .yielded v →
          (src.state (i+1+j)).frames ≠ (src.state (i+1)).frames) ∧
        src.state (i+1+n+1) = e.resume reply ∧ e.Resumes reply l ∧
        ∃ d, e.RestoredOn dst (k (i+1)) d reply l ∧ k (i+1) + d + 2 ≤ k (i+1+n+1) := by
  obtain ⟨one, ⟨entry⟩⟩ := run.enter stage
  refine ⟨one, ?_⟩
  by_cases never : Pending src (i+1)
  · exact ⟨entry, .inl ⟨never, (run.held entry.active never).2⟩⟩
  obtain ⟨j, le, v, hit, back⟩ := Classical.not_not.mp never
  obtain ⟨count, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨n, _, last, reply, _, _, _, yielded, same, steps, first, start, call, _, e, pop, l, h⟩ :=
    (run.link i).returnsWithin run.fragment stage (src.step_next i)
      (sourceWindow (src := src) (i+1) count) (.inr ⟨_, hit, back⟩)
  have equal := RunResult.outOfFuel.inj
    ((exhausted_iff.mpr steps).symm.trans (exhausted_iff.mpr (sourceWindow (src := src) (i+1) n)))
  subst last
  have step : StructuredWasmStep target.wasmModule hosts.env (dst.state (k i)) (dst.state (k (i+1))) :=
    one.symm ▸ dst.step_next (k i)
  have next := structured_unique call step
  subst start
  have after := ExecResult.next.inj ((src.step_next (i+1+n)).symm.trans pop)
  obtain ⟨d, written⟩ := h.visits (dst := dst) (i := k (i+1)) rfl
  refine ⟨e, .inr ⟨n, reply, l, yielded, same, ?_, after, h, d, written,
    run.writtenByResume written (by omega) after⟩⟩
  intro q lt arg event stack
  exact lt.ne ((first lt.le (sourceWindow (src := src) (i+1) q)).2 arg event stack)

end Fir.Scalar
