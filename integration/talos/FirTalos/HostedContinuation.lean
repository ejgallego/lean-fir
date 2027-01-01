module

public import FirTalos.HostedReads
public import FirTalos.HostedConstructors
public import FirTalos.HostedTrace
public import Fir.Compiler.Simulation.Ranked
public import Fir.Wasm.LowerInversion

/-!
# Re-entering the compiled continuation

At a source code boundary the entire remaining body has lowered and adapted
successfully. The relation retains the public trace, world, original host
addresses, expression stack, outer program and frames. A successful local
binding must recover the same relation on the actual compiled suffix.
-/

@[expose] public section

namespace FirTalos.HostedSteps

variable {spell : Lean.Name → String}

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop} {tables : ClosureTables} {seed m : AddrMap}
  {mod : Spec.Module} {entry : Name} {input : SourceInput} {oracle : Spec.ExternalOracle .bits32}
  {sc : Spec.Scope .bits32} {decl : LCNF.LetDecl .impure} {tail : Spec.Code}
  {st next : Spec.State .bits32} {ctx : Fir.Wasm.Context}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {initial : Wasm.Store Host} {ls : Wasm.Locals} {frames : List StructuredWasmFrame}
  {stack : List Wasm.Value} {outer : Wasm.Program}
  {before after : StructuredWasmState Host}

/-- State relation internal to a compiled function. The image of the locals
is total on successful source lookups. It can contain addresses of dead
objects, but a read of such an object still needs a successful source step. -/
structure CodeImage (mod : Spec.Module) (tables : ClosureTables) (seed : AddrMap)
    (ctx : Fir.Wasm.Context) (source : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (labels : LabelContext) (stack : List Wasm.Value) (outer : Wasm.Program)
    (frames : List StructuredWasmFrame) (view : Array ConcreteExternalEvent → Array E)
    (event : E → Observed → Prop) (st : Spec.State .bits32) (before : StructuredWasmState Host) :
    Prop where
  trace : TraceRel event (view before.store.host.runtime.trace)
    (publicObservedTrace mod st.rt.trace)
  world : before.store.host.runtime.world = st.rt.world
  saved : before.frames = frames
  code : ∃ sc body compiled program ls m,
    st.control = .code sc body ∧
    compileCode ctx body = .ok compiled ∧
    instructions source fn labels compiled = .ok program ∧
    before.control = .running ls (program ++ outer) ∧ ls.values = stack ∧ seed.Extends m ∧
    HeapRel tables st.rt.heap before.store.host.runtime.heap m ∧
    WithinCharge before.store.host.runtime.heap st.rt.heap ∧
    Nonempty (LocalImage m sc (fun _ => True) fn ls)

private theorem split_program {a b : List Fir.Wasm.Instruction} {program : Wasm.Program}
    (ok : instructions source fn labels (a ++ b) = .ok program) :
    ∃ first last, instructions source fn labels a = .ok first ∧
      instructions source fn labels b = .ok last ∧ program = first ++ last := by
  rw [instructions_append] at ok
  cases l : instructions source fn labels a <;> cases r : instructions source fn labels b <;>
    simp [l, r, bind, Except.bind, pure, Except.pure] at ok
  exact ⟨_, _, rfl, rfl, ok.symm⟩

private theorem reenter {code : List Fir.Wasm.Instruction} {rest : Wasm.Program}
    (trace : TraceRel event (view initial.host.runtime.trace) (publicObservedTrace mod st.rt.trace))
    (world : initial.host.runtime.world = st.rt.world)
    (compiled : compileCode ctx tail = .ok code)
    (emitted : instructions source fn labels code = .ok rest)
    (same : ls.values = stack) (extendsSeed : seed.Extends m)
    (result : BindingAfter tables st sc decl.fvarId tail m (fun _ => True) fn
      initial ls (rest ++ outer) frames next after) :
    CodeImage mod tables seed ctx source fn labels stack outer frames view event next after := by
  obtain ⟨s, sw, t, tw⟩ := result.observations
  obtain ⟨v, out, m', bound, run, saved, values, _, ext, heap, charge, ⟨image⟩⟩ := result
  refine ⟨by rw [s, t]; exact trace, by rw [sw, tw]; exact world, saved,
    Spec.boundScope sc decl.fvarId v, tail, code, rest, out, m', ?_, compiled, emitted, run,
    values.trans same, extendsSeed.trans ext, heap, charge, ?_⟩
  · exact congrArg Spec.State.control bound
  · exact ⟨{image with reads := fun _ get => image.reads (.inr trivial) get}⟩

/-- Binding cases whose full lowering currently has a local segment proof.
The object-loan rules require a value-producing result, and the allocating
constructor case needs a reference layout. -/
inductive LocalBinding (d : LCNF.LetDecl .impure) : Prop where
  | literal (l) (rhs : d.value = .lit l)
  | object (i x) (rhs : d.value = .oproj i x)
      (kept : ∀ t, ImpureType.ofExpr? d.type = some t → t ≠ .erased ∧ t ≠ .void)
  | usize (i x) (rhs : d.value = .uproj i x)
  | scalar (i off x) (rhs : d.value = .sproj i off x)
  | unbox (x) (rhs : d.value = .unbox x)
  | shared (x) (rhs : d.value = .isShared x)
  | ctor (info fields) (rhs : d.value = .ctor info fields) (ref : info.isRef = true)

variable {isAtomic : Wasm.Instruction → Bool}
  {terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness}
  {fallback : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness}

abbrev viewEvents (view : Array ConcreteExternalEvent → Array E)
    (rt : ConcreteRuntimeState) : Array E := view rt.trace

/-- One local binding preserves the entire code relation. The hypothesis
on code is success of lowering and adapting the remaining body, contained
in the relation itself. No split point or standalone emission of the
current expression is supplied by the caller. -/
theorem CodeImage.advance_let {n : Nat}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc (.let decl tail))
    (kind : LocalBinding decl)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (small : SmallRun mod oracle entry input)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (constAtomic : ∀ v, isAtomic (.const v) = true)
    (longAtomic : ∀ v, isAtomic (.constI64 v) = true)
    (getAtomic : ∀ i, isAtomic (.localGet i) = true)
    (setAtomic : ∀ i, isAtomic (.localSet i) = true)
    (law : TraceStepLaw
      (targetStepWithTerminal isAtomic (fun s => view s.host.runtime.trace)
        terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env)
      (fun s => view s.store.host.runtime.trace) (fun s => s.store.host.runtime.world))
    (time : Nat) :
    let machine := structuredTargetTraceMachineWithTerminal isAtomic
      (fun s => view s.host.runtime.trace) (fun s => s.host.runtime.world)
      terminal (classifyHeapTrap (viewEvents view) fallback) target.wasmModule hosts.env law
    Nonempty (SegmentAdvance (target := machine)
      (CodeImage mod tables seed ctx source fn labels stack outer frames view event)
      next time before) ∧
      next.frames = st.frames ∧ next.rt.globals = st.rt.globals := by
  intro machine
  obtain ⟨initial, pc, fs⟩ := before
  obtain ⟨trace, world, saved, sc', body, code, program, ls, m, state, ok, emitted,
    run, same, ext, heap, charge, ⟨image⟩⟩ := current
  rw [ctrl] at state
  cases state
  obtain ⟨value, suffix, compiled, continued, rfl⟩ := compileCode_let_inv ok
  obtain ⟨first, last, emit, final, rfl⟩ := split_program emitted
  change fs = frames at saved
  change pc = _ at run
  subst fs pc
  rw [List.append_assoc]
  let result := BindingAfter tables st sc decl.fvarId tail m (fun _ => True) fn
    initial ls (last ++ outer) frames
  suffices localRun : Nonempty (SegmentAdvance (target := machine) result next time
      ⟨initial, .running ls (first ++ (last ++ outer)), frames⟩) by
    obtain ⟨segment, begins, starts, related⟩ := localRun
    refine ⟨⟨segment, begins, starts,
      reenter trace world continued final same ext related⟩, ?_⟩
    obtain ⟨_, _, _, bound, _⟩ := related
    rw [bound]
    exact ⟨rfl, rfl⟩
  cases kind with
  | literal l rhs =>
    exact literal_segment small reached ctrl rhs step compiled adapted resolved emit heap
      charge image constAtomic longAtomic setAtomic law (last ++ outer) frames time
  | ctor info fields rhs ref =>
    obtain ⟨advance, _⟩ := constructor_segment (observe := viewEvents view) accepted admissible
      entryArgs owned reached ctrl rhs ref step compiled emit image (fun _ _ => trivial)
      constAtomic getAtomic adapted resolved heap charge small setAtomic law
      (last ++ outer) frames time
    exact ⟨advance⟩
  | object i x rhs kept =>
    obtain ⟨advance, _⟩ := object_projection_segment (reuse := .frontier)
      (trace := fun s => view s.host.runtime.trace) (world := fun s => s.host.runtime.world)
      rhs kept ctrl step compiled emit trivial
      heap image adapted resolved
      constAtomic getAtomic setAtomic law (last ++ outer) frames time
    exact ⟨advance.segment, advance.beginsAt, advance.startsAt,
      advance.relatedAtEnd.binding heap charge⟩
  | usize i x rhs =>
    obtain ⟨advance, _⟩ := usize_projection_segment (reuse := .frontier)
      (trace := fun s => view s.host.runtime.trace) (world := fun s => s.host.runtime.world)
      rhs ctrl step compiled emit trivial
      heap image adapted resolved
      constAtomic getAtomic setAtomic law (last ++ outer) frames time
    exact ⟨advance.segment, advance.beginsAt, advance.startsAt,
      advance.relatedAtEnd.binding heap charge⟩
  | scalar i off x rhs =>
    obtain ⟨advance, _⟩ := scalar_projection_segment (reuse := .frontier)
      (trace := fun s => view s.host.runtime.trace) (world := fun s => s.host.runtime.world)
      rhs ctrl step compiled emit trivial
      heap image adapted resolved
      constAtomic getAtomic setAtomic law (last ++ outer) frames time
    exact ⟨advance.segment, advance.beginsAt, advance.startsAt,
      advance.relatedAtEnd.binding heap charge⟩
  | unbox x rhs =>
    obtain ⟨advance, _⟩ := unbox_segment (reuse := .frontier)
      (trace := fun s => view s.host.runtime.trace) (world := fun s => s.host.runtime.world)
      rhs ctrl step compiled emit trivial
      heap image adapted resolved
      constAtomic getAtomic setAtomic law (last ++ outer) frames time
    exact ⟨advance.segment, advance.beginsAt, advance.startsAt,
      advance.relatedAtEnd.binding heap charge⟩
  | shared x rhs =>
    obtain ⟨advance, _⟩ := isShared_segment (reuse := .frontier)
      (trace := fun s => view s.host.runtime.trace) (world := fun s => s.host.runtime.world)
      rhs ctrl step compiled emit trivial
      heap image adapted resolved
      constAtomic getAtomic setAtomic law (last ++ outer) frames time
    exact ⟨advance.segment, advance.beginsAt, advance.startsAt,
      advance.relatedAtEnd.binding heap charge⟩

/-- Structural measure for elided instructions inside a function. A host
call or a control transfer that consumes target steps can reset this measure. -/
noncomputable def codeRank (s : Spec.State .bits32) : Nat :=
  match s.control with
  | .code _ k => sizeOf k
  | _ => 0

inductive Elided : Spec.Code → Spec.Code → Prop where
  | inc (x n check k) : Elided (.inc x n check true k) k
  | dec (x n check fields k) : Elided (.dec x n check true fields k) k

private theorem Elided.lower {body : Spec.Code} (skip : Elided body tail) :
    compileCode ctx body = compileCode ctx tail := by
  cases skip with
  | inc => exact compileCode_inc_persistent_eq
  | dec => exact compileCode_dec_persistent_eq

private theorem Elided.source_step {body : Spec.Code} {policy : Spec.ExclusivityPolicy .bits32}
    (skip : Elided body tail) (ctrl : st.control = .code sc body)
    (step : Spec.step mod policy oracle st = .inr next) :
    next = {st with control := .code sc tail} ∧ codeRank next < codeRank st := by
  have run : Spec.advance mod policy oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  cases skip with
  | inc =>
    simp only [Spec.advance, ctrl, Spec.runCode, ↓reduceIte] at run
    cases run
    exact ⟨rfl, by simp [codeRank, ctrl]⟩
  | dec =>
    simp only [Spec.advance, ctrl, Spec.runCode, ↓reduceIte] at run
    obtain ⟨_, dec, done⟩ := Spec.bind_ok run
    obtain ⟨_, _, erased⟩ := Spec.bind_ok dec
    cases erased
    cases done
    exact ⟨rfl, by simp [codeRank, ctrl]⟩

/-- Persistent reference-count operations match the same target state and
the very same compiled continuation, with a strict decrease in code size. -/
theorem CodeImage.elided {body : Spec.Code} {policy : Spec.ExclusivityPolicy .bits32}
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames view event st before)
    (ctrl : st.control = .code sc body) (skip : Elided body tail)
    (step : Spec.step mod policy oracle st = .inr next) :
    CodeImage mod tables seed ctx source fn labels stack outer frames view event next before ∧
      codeRank next < codeRank st := by
  obtain ⟨rfl, decrease⟩ := skip.source_step ctrl step
  obtain ⟨trace, world, saved, sc', b, code, program, ls, m, state, ok, emitted,
    run, same, ext, heap, charge, image⟩ := current
  rw [ctrl] at state
  cases state
  rw [skip.lower] at ok
  exact ⟨⟨trace, world, saved, sc, tail, code, program, ls, m, rfl, ok, emitted, run,
    same, ext, heap, charge, image⟩, decrease⟩

open FirTalos.HostedTrace

/-- Step domain for the following prefix theorem. -/
inductive LocalControl (s : Spec.State .bits32) : Prop where
  | binding {sc d k} (ctrl : s.control = .code sc (.let d k)) (kind : LocalBinding d)
  | persistent {sc body tail} (ctrl : s.control = .code sc body) (skip : Elided body tail)

variable {eventRel : ConcreteExternalEvent → Observed → Prop}
  {finish : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness}
  {trap : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness}

/-- The concrete atomic operation classifier and its proven trace law.
The remaining store premise concerns successful imported calls alone. -/
abbrev localMachine
    (finish : Wasm.Store Host → List Wasm.Value → Behavior ConcreteExternalEvent R ExhaustionWitness)
    (trap : Nat → Wasm.Store Host → Behavior ConcreteExternalEvent R ExhaustionWitness)
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    (imported : ImportedCallObservationLaw wm env) : TraceMachine :=
  structuredTargetTraceMachineWithTerminal hostedAtomic
    (fun s => s.host.runtime.trace) (fun s => s.host.runtime.world)
    finish (classifyHeapTrap (viewEvents id) trap) wm env (targetTraceStepLaw imported)

/-- One admitted code step advances this same state relation. No atomic
opcode, emitted prefix, resolved call index or trace-law hypotheses remain
for the caller to supply individually. -/
theorem CodeImage.advance {n : Nat}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (small : SmallRun mod oracle entry input)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (imported : ImportedCallObservationLaw target.wasmModule hosts.env)
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames id eventRel st before)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (step : Spec.step mod (Spec.stickyRcPolicy .bits32) oracle st = .inr next)
    (kind : LocalControl st)
    (time : Nat) :
    Nonempty (RankedAdvance (target := localMachine finish trap imported)
      (CodeImage mod tables seed ctx source fn labels stack outer frames id eventRel)
      codeRank st next time before) ∧
      next.frames = st.frames ∧ next.rt.globals = st.rt.globals := by
  cases kind with
  | binding ctrl rhs =>
    obtain ⟨⟨move⟩, stable⟩ := current.advance_let (isAtomic := hostedAtomic) (terminal := finish)
      (fallback := trap) ctrl rhs accepted admissible entryArgs owned small reached step
      adapted resolved (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (targetTraceStepLaw imported) time
    exact ⟨⟨.ofSegment move⟩, stable⟩
  | persistent ctrl skip =>
    obtain ⟨same, less⟩ := current.elided ctrl skip step
    have eq := (skip.source_step ctrl step).1
    refine ⟨⟨.erased less same⟩, ?_⟩
    rw [eq]
    exact ⟨rfl, rfl⟩

/-- Any nonempty finite sequence of these bindings and persistent updates
executes as one actual target interval. Successful execution at the final
source index determines every preceding step. The caller supplies no
intermediate source state, target time, instruction split or heap map. -/
theorem CodeImage.advance_prefix {n count : Nat}
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (small : SmallRun mod oracle entry input)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (imported : ImportedCallObservationLaw target.wasmModule hosts.env)
    (current : CodeImage mod tables seed ctx source fn labels stack outer frames id eventRel st before)
    (reached : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (final : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + (count + 1)) = .inr next)
    (domain : ∀ i, i ≤ count → ∀ s, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) (n + i) = .inr s → LocalControl s)
    (time : Nat) :
    Nonempty (RankedAdvance (target := localMachine finish trap imported)
      (CodeImage mod tables seed ctx source fn labels stack outer frames id eventRel)
      codeRank st next time before) ∧
      next.frames = st.frames ∧ next.rt.globals = st.rt.globals := by
  induction count generalizing next with
  | zero =>
    rw [Spec.atTime, reached] at final
    exact advance accepted admissible entryArgs owned small adapted resolved imported
      current reached final (domain 0 (Nat.le_refl _) _ reached) time
  | succ count ih =>
    rw [Nat.add_succ n (count + 1), Spec.atTime] at final
    cases run : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + (count + 1)) with
    | inl => rw [run] at final; contradiction
    | inr middle =>
      rw [run] at final
      obtain ⟨⟨earlier⟩, fs, gs⟩ := ih run (fun i le => domain i (Nat.le_succ_of_le le))
      obtain ⟨⟨one⟩, fs', gs'⟩ := advance (finish := finish) (trap := trap) accepted admissible entryArgs
        owned small adapted resolved imported earlier.related run final
        (domain _ (Nat.le_refl _) _ run) earlier.last
      exact ⟨⟨earlier.append one⟩, fs'.trans fs, gs'.trans gs⟩

end FirTalos.HostedSteps
