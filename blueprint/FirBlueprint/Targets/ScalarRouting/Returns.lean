import FirBlueprint.Targets.ScalarRouting.Runs

/-!
# Returning to a saved caller

Start with an arbitrary staged link. If the callee yields to it,
the original caller stack stays under every target step up to that return. The machine then pops one frame and writes the result
slot. Its other locals, operand tail and older callers are restored.
The continuation is linked at the original export's result type.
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

/-- A yield on the original stack witnesses a return. Stop at the
first such point. A later call can reuse the identical stack, so
the later value need not coincide with this reply. -/
theorem Active.firstReturn {n u v} {top base : List Frame}
    (live : Active p s) (fragment : Fragment p)
    (steps : ExecSteps impl n s u) (split : s.frames = top ++ base)
    (yielded : u.control = .yielded v) (back : u.frames = base) :
    ∃ i ≤ n, ∃ last reply,
      ExecSteps impl i {s with frames := top} last ∧
      last.control = .yielded reply ∧ last.frames = [] ∧
      ExecSteps impl (n-i) {last with frames := base} u := by
  induction steps generalizing top with
  | refl =>
    have nil : top = [] := by simpa using congrArg List.length (split.symm.trans back)
    subst top
    subst base
    exact ⟨0, le_rfl, _, _, .refl _, yielded, rfl, .refl _⟩
  | @step n a b u head tail ih =>
    by_cases hit : ∃ w, a.control = .yielded w ∧ a.frames = base
    · obtain ⟨w, now, eq⟩ := hit
      have nil : top = [] := by simpa using congrArg List.length (split.symm.trans eq)
      subst top
      rw [← eq]
      exact ⟨0, Nat.zero_le _, _, _, .refl _, now, rfl, .step head tail⟩
    obtain ⟨next, _, trim⟩ := live.next fragment head
    obtain ⟨more, frames, same⟩ := trim split fun w ctrl eq => hit ⟨w, ctrl, eq⟩
    obtain ⟨i, le, last, reply, solo, ctrl, nil, rest⟩ := ih next frames yielded back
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
  (∀ {q mid}, q ≤ count → ExecSteps impl q child mid →
    child.frames <:+ mid.frames ∧ (∀ r, mid.control = .yielded r → mid.frames = child.frames →
      q = count)) ∧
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

/-- Any return to the saved caller gives a round trip. Use the first
hit, even if a later activation happens to reuse the same stack. -/
theorem LinkedAt.returnsWithin {n u v}
    (link : LinkedAt p sym target hosts impl root w rt st s t)
    (fragment : Fragment p) (staged : s.control = .invokeName name args)
    (invoke : executeStep impl s = .next child)
    (path : ExecSteps impl n child u)
    (yielded : u.control = .yielded v) (back : u.frames = child.frames) :
    ∃ i ≤ n, ∃ y reply, ExecSteps impl (n-i) y u ∧
      RoundTrip p sym target hosts impl root w rt st name args s child t i y reply := by
  obtain ⟨active, _⟩ := link.active.next fragment invoke
  obtain ⟨i, le, last, reply, solo, done, empty, tail⟩ :=
    active.firstReturn fragment path (top := []) rfl yielded back
  exact ⟨i, le, {last with frames := child.frames}, reply, tail,
    link.returns fragment staged invoke solo done empty⟩

end Fir.Scalar
