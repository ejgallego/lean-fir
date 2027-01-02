module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.LinkerStringRead
public import FirTalos.Binary.JointTable
import all FirTalos.Binary.LinkerStringRead

/-!
# Existing proofs as parts of an entry

* `HelperInstalled.of_steps`: a family whose code comes in one step.
* `StepAt.of_installs`: placement of a helper that calls nothing.
* `StepAt.of_does`, `HelperInstalled.of_known`: placement of runtime operations.
* `HelperStore.scalar`, `retarget`: a `ScalarHelperOperation`, proved for the target of
  one family, holds for the target of the table. `Operation.retarget` is the same for
  inline code, and the two targets need to agree on related heaps only.
* `HelperEntry.plain`: the whole entry for helpers that call nothing and
  whose operation is a `ScalarHelperOperation`.
* `box_from_entry_facts`: the capabilities are enough for an operation that
  allocates, in both runs. Start from here for an allocating helper.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.ExternalOracleBridge FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Resident.Reuse Fir.Wasm.Emit Headroom
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)


/-- If each step makes final code, so does a batch. Later steps leave this code
alone, because it calls helpers only. -/
theorem StepAt.steps {I : List ResidentLinker.Step → FwModule → Prop} (inv : PlanInvariant I)
    {make : List Ins → List FwFunction → Prop} {t : CallTarget}
    (step : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ {ss m out}, I (s :: ss) m →
      applyStep false s m = .ok out → StepAt make t m out) (rest : List ResidentLinker.Step) :
    ∀ (xs : List ResidentLinker.Step), (∀ s ∈ xs, s ≠ .cacheSets ∧ isTailCallStep s = false) →
      ∀ {m out}, I (xs ++ rest) m → applySteps false xs m = .ok out → StepAt make t m out
  | [], _, m, out, _, ok => by
    rw [applySteps] at ok; cases ok
    exact ⟨_, .inl rfl, fun i f at_ _ => ⟨f, at_, fun _ _ h => h⟩⟩
  | s :: xs, all, m, out, ready, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, ok⟩ := Linker.bind_ok ok
    obtain ⟨nc, light⟩ := all s (by simp)
    have one := step_track (W := fun _ => False) light (fun _ h => h.elim) m a first
    have more := steps_track (W := fun _ => False) xs
      (fun s mem => ⟨(all s (List.mem_cons_of_mem _ mem)).2, fun _ h => h.elim⟩) a out ok
    obtain ⟨p, kind, rows⟩ := step s nc light ready first
    rcases kind with rfl | ⟨fs, made, root, calls⟩
    · obtain ⟨q, last, rows'⟩ := StepAt.steps inv step rest xs
        (fun s mem => all s (List.mem_cons_of_mem _ mem)) (inv.step light ready first) ok
      refine ⟨q, last, fun i f at_ cells => ?_⟩
      obtain ⟨g, there, blocks⟩ := rows i f at_ cells
      obtain ⟨g', there', link⟩ := one i f at_
      cases there.symm.trans there'
      obtain ⟨h, there, blocks'⟩ := rows' i g there (link.cells cells).cells
      exact ⟨h, there, fun j l block => blocks' j l (blocks j l block)⟩
    · refine ⟨p, .inr ⟨fs, made, fun f mem => (root f mem).next more.stay more.names, calls⟩, fun i f at_ cells => ?_⟩
      obtain ⟨g, there, blocks⟩ := rows i f at_ cells
      obtain ⟨g', there', link⟩ := one i f at_
      cases there.symm.trans there'
      obtain ⟨h, there, link'⟩ := more i g there
      exact ⟨h, there, fun j l block => (link'.cells (link.cells cells).cells).stays j l _ (blocks j l block)
        (calls.imp (fun _ ⟨f, mem, eq⟩ => by rw [eq]; exact (root f mem).helper) _)⟩

/-- The linker part of a family whose code comes in one step. -/
def HelperInstalled.of_steps {owns : CallTarget → Prop} {make : Make} (Names Real : StepInv)
    (names : ∀ source, PlanInvariant (Names source)) (real : ∀ source, RunInvariant (Real source))
    (start : ∀ {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
      {p s : FwModule} {d : ResidentPanicReport.Descriptor},
      compileBinaryArtifact program entries = .ok art →
      ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d) →
      Linker.Front (Linker.artifactFrontPolicy art entries) p s →
      Names (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s ∧
        Real (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s)
    (step : ∀ source t, owns t → ∀ s, s ≠ .cacheSets → isTailCallStep s = false →
      ∀ {ss m out}, Names source (s :: ss) m → applyStep false s m = .ok out → StepAt (make source t) t m out)
    (finish : ∀ source t p fs x, owns t → make source t p fs → Real source [] x →
      (∀ f ∈ fs.head?, Has x.functions [f]) → Has x.functions fs) : HelperInstalled owns make where
  Names := Names
  Real := Real
  names := names
  real := real
  start := start
  batch source t own {xs ss _ _} whole ready run :=
    StepAt.steps (names source) (step source t own) ss xs whole.light ready run
  finish := finish

/-- The placement of a family whose helpers call nothing. -/
theorem StepAt.of_installs {F : Name → FwFunction → Prop} {n : Name} {s : ResidentLinker.Step}
    (h : Installs F n s) {m out : FwModule} (run : applyStep false s m = .ok out) :
    StepAt (fun p fs => ∃ f, F n f ∧ p = [.call (.declaration f.name)] ∧ fs = [f]) (.declaration n) m out := by
  rcases h m out run with rows | ⟨f, made, root, _, rows⟩
  · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
    obtain ⟨g, there, slot⟩ := rows i f at_
    exact ⟨g, there, (slot cells).2⟩
  · refine ⟨_, .inr ⟨[f], ⟨f, made, rfl, rfl⟩, by simpa using root, ?_⟩, fun i f at_ cells => ?_⟩
    · simp [Calls, CallsOne]
    · obtain ⟨g, there, slot⟩ := rows i f at_
      exact ⟨g, there, (slot cells).2⟩

/-- The placement of runtime operations, as for the core and the closures. -/
theorem StepAt.of_does {G : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} {m out : FwModule}
    (h : DoesAt G op s m) (run : applyStep false s m = .ok out) :
    StepAt (fun p fs => ∃ f, G op p f ∧ fs = [f]) (.runtime op) m out := by
  obtain ⟨p, kind, rows⟩ := h out run
  refine ⟨p, kind.imp id ?_, rows⟩
  rintro ⟨f, made, root, calls⟩
  exact ⟨[f], ⟨f, made, rfl⟩, by simpa using root, by simpa using calls⟩

/-- The linker part of an entry from the known steps of runtime operations, as
`closureOps_knownUnder` states them. The invariant is the same on probes and on
real modules. `behind` are the functions that the helper calls. -/
def HelperInstalled.of_known {G : FwModule → Maker} {D : RuntimeOp → Prop} {I : StepInv}
    (behind : FwModule → List FwFunction → Prop) (inv : ∀ source, PlanInvariant (I source))
    (start : ∀ {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
      {p s : FwModule} {d : ResidentPanicReport.Descriptor},
      compileBinaryArtifact program entries = .ok art →
      ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d) →
      Linker.Front (Linker.artifactFrontPolicy art entries) p s →
      I (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s)
    (known : ∀ source s, s ≠ .cacheSets → KnownUnder (I source) (G source) D s)
    (some_ : ∀ source, ∃ fs, behind source fs)
    (finish : ∀ source fs x, behind source fs → I source [] x → Has x.functions fs) :
    HelperInstalled (fun t => ∃ op, t = .runtime op ∧ D op)
      (fun source t p fs => ∃ op f gs, t = .runtime op ∧ G source op p f ∧ behind source gs ∧ fs = f :: gs) :=
  .of_steps I I inv (fun source => (inv source).run)
  (start := fun ok install front => ⟨start ok install front, start ok install front⟩)
  (step := by
    rintro source _ ⟨op, rfl, d⟩ s nc light ss m out ready run
    obtain ⟨p, kind, rows⟩ := known source s nc light op d m ready out run
    refine ⟨p, kind.imp id ?_, rows⟩
    rintro ⟨f, made, root, calls⟩
    obtain ⟨gs, b⟩ := some_ source
    exact ⟨f :: gs, ⟨op, f, gs, rfl, made, b, rfl⟩, by simpa using root, by simpa using calls⟩)
  (finish := by
    rintro source t p fs x _ ⟨op, f, gs, _, _, b, rfl⟩ ready there u mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact there u rfl u (List.mem_singleton.mpr rfl)
    · exact finish source gs x b ready u mem)

/-- What the existing scalar operations ask of the stores. -/
theorem HelperStore.scalar {V : Type} {tgt : TargetOracle} {n : Wasm.Module} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop} (store : HelperStore tgt n start g dispatch descriptors R view full ends) :
    ScalarStore tgt start g R ends where
  pinned := store.pinned
  memory := store.reading.store
  clear := store.clean
  exhausted := store.exhausted
  silent := store.silent

/-! ### Another target

Each existing proof is about the target of its own family. The table has one
target, which agrees with that one at the names of the family or refuses. -/

open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead

def AgreesOn (one all : TargetOracle) (n : Name) (s : MemoryState) : Prop :=
  ∀ args w, all n args s w = one n args s w ∨ ∃ r, all n args s w = .refuse r

def AgreesAt (one all : TargetOracle) (n : Name) : Prop :=
  ∀ args s w, all n args s w = one n args s w ∨ ∃ r, all n args s w = .refuse r

def withTarget (tgt : TargetOracle) (a : Store Host) : Store Host :=
  { a with host := { a.host with externals := hostedServices.externals tgt } }

theorem withTarget_self {tgt : TargetOracle} {a : Store Host}
    (pin : a.host.externals = hostedServices.externals tgt) : withTarget tgt a = a := by
  unfold withTarget; rw [← pin]

@[simp] theorem withTarget_twice (x y : TargetOracle) (a : Store Host) :
    withTarget x (withTarget y a) = withTarget x a := rfl

/-- If `all` answers a request, `one` gives the same answer and observation. -/
theorem AgreesOn.call {one all : TargetOracle} {q : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    (agrees : AgreesOn one all q.name rt.heap) :
    (∀ r, (hostedServices.externals all).call q rt = .ok r →
      (hostedServices.externals one).call q rt = .ok r ∧
        ∀ v w, hostedServices.observe one (q.event rt.heap rt.world v w) = none →
          hostedServices.observe all (q.event rt.heap rt.world v w) = none) ∧
    (∀ e, (∀ n r, e ≠ .source (.externalFailure n r)) → (hostedServices.externals all).call q rt = .error e →
      (hostedServices.externals one).call q rt = .error e) := by
  cases core : q.isPanicCore with
  | true => simp [hostedServices, core, ConcreteExternalRequest.event]
  | false =>
    rcases agrees (q.args.map ConcreteValue.ofLaneValue) rt.world with same | ⟨r, no⟩
    · simp [hostedServices, core, ConcreteExternalRequest.event, ExternalOracleReply, same]
    · refine ⟨fun _ h => ?_, fun e ne h => ?_⟩
      · simp [hostedServices, core, ExternalOracleReply, no] at h
      · simp [hostedServices, core, ExternalOracleReply, no] at h
        exact absurd h.symm (ne _ _)

theorem AgreesOn.invoke {one all : TargetOracle} {op : ExternalOperation} {a : Store Host}
    (agrees : AgreesOn one all op.name a.host.runtime.heap)
    {hf : HostFn Host} (row : hf = externalVoidFn op ∨ ∃ k, hf = externalFn op k) (pin : a.host.externals = hostedServices.externals all) (args : List Value) :
    (∀ vs a', hf.invoke a args = .Return vs a' →
      hf.invoke (withTarget one a) args = .Return vs (withTarget one a') ∧
      a'.host.externals = hostedServices.externals all ∧
      ∃ e, a'.host.runtime.trace = a.host.runtime.trace.push e ∧
        (hostedServices.observe one e = none → hostedServices.observe all e = none)) ∧
    (∀ msg a', hf.invoke a args = .Trap a' msg → HostedExhausted a' →
      hf.invoke (withTarget one a) args = .Trap (withTarget one a') msg ∧
      a'.host.externals = hostedServices.externals all) := by
  have quiet {e : ConcreteError} {b : Store Host} {msg : String} {a' : Store Host}
      (h : (trap (clearFailure b) (.runtime e.toTrap) : HostResult Host) = .Trap a' msg)
      (ended : HostedExhausted a') : ∀ n r, e ≠ .source (.externalFailure n r) := by
    rintro n r rfl
    cases h
    rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [ConcreteError.toTrap] at h
  rcases row with rfl | ⟨k, rfl⟩
  all_goals
    simp only [externalFn, externalVoidFn, externalStep, externalVoidStep]
    cases dec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      refine ⟨fun _ _ h => by simp [trap] at h, fun msg a' h ended => ?_⟩
      have bad := decodePhysicalLanes_error_not_runtime dec
      simp only [trap] at h
      cases h
      rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> (simp at h; exact absurd h (bad _))
    | ok lanes =>
      simp only [ConcreteExternalImpl.invoke, pin]
      generalize eq : concreteExternalRequest op _ lanes.toArray = q
      have ag : AgreesOn one all q.name a.host.runtime.heap := by rw [← eq]; exact agrees
      obtain ⟨good, bad⟩ := ag.call
      cases call : (hostedServices.externals all).call q a.host.runtime with
      | error e =>
        refine ⟨fun _ _ h => by simp [bind, Except.bind, trap] at h, fun msg a' h ended => ?_⟩
        simp only [bind, Except.bind] at h
        have there := bad e (quiet h ended) call
        have there' : (hostedServices.externals one).call q (withTarget one a).host.runtime = .error e := there
        simp only [show (withTarget one a).host.externals = hostedServices.externals one from rfl, there',
          bind, Except.bind]
        cases h
        exact ⟨rfl, pin⟩
      | ok r =>
        obtain ⟨there, see⟩ := good r call
        have there' : (hostedServices.externals one).call q (withTarget one a).host.runtime = .ok r := there
        simp only [show (withTarget one a).host.externals = hostedServices.externals one from rfl, there',
          bind, Except.bind, pure, Except.pure]
        split
        · refine ⟨fun vs a' h => ?_, fun _ _ h => by cases h⟩
          cases h
          exact ⟨rfl, pin, _, rfl, see _ _⟩
        · refine ⟨fun _ _ h => by simp [trap] at h, fun msg a' h ended => ?_⟩
          simp only [trap] at h
          cases h
          rcases ended with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

/-- **An operation of one family holds for the target of the table.** The two
targets have to agree on the heaps that `R` allows. `K` is what `R` knows of the
heap and the operation needs. -/
theorem Operation.retarget {V : Type} {one all : TargetOracle} {m n : Wasm.Module} {env : HostEnv Host}
    {start g : Nat} {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop} {z : Shape} {k : Nat} {q : Program} {imp : Wasm.ImportDecl} {hf : HostFn Host}
    {o : ExternalOperation} (K : MemoryState → Prop) (store : ScalarStore all start g R ends)
    (agrees : ∀ {a b}, R a b → AgreesOn one all o.name a.host.runtime.heap)
    (known : ∀ {a b}, R a b → K a.host.runtime.heap)
    (impAt : m.imports[k]? = some imp) (at_ : env.funcs[k]? = some hf)
    (row : hf = externalVoidFn o ∨ ∃ k, hf = externalFn o k)
    (op : ∀ {R' ends'}, ScalarStore one start g R' ends' → (∀ {a b}, R' a b → K a.host.runtime.heap) →
      Operation m n env R' view full ends' z k q) : Operation m n env R view full ends z k q := by
  -- The relation for one run. A step that the old proof may add and that `all`
  -- would observe is remembered by its place in the trace.
  let R' (N : Nat) (a : Store Host) (b : Store Unit) : Prop :=
    a.host.externals = hostedServices.externals one ∧ StoreView start g a b ∧
    a.host.failure? = none ∧ N ≤ a.host.runtime.trace.size ∧ K a.host.runtime.heap ∧
    (R (withTarget all a) b ∨ ∃ i e, N ≤ i ∧ a.host.runtime.trace[i]? = some e ∧
      ¬ (hostedServices.observe one e = none → hostedServices.observe all e = none))
  have store' (N : Nat) : ScalarStore one start g (R' N) (fun a => ends (withTarget all a)) := {
    pinned := fun r => r.1
    memory := fun r => r.2.1
    clear := fun r => r.2.2.1
    exhausted := fun a h => show HostedExhausted (withTarget all a) from store.exhausted _ h
    silent := by
      rintro a b e ⟨pin, mem, clean, size, know, h⟩ hidden
      refine ⟨pin, ⟨mem.memory, mem.lists, mem.frontier⟩, rfl, ?_, know, ?_⟩
      · show N ≤ (a.host.runtime.trace.push e).size
        simp; omega
      · rcases h with h | ⟨i, e', le, at_, no⟩
        · by_cases ok : hostedServices.observe one e = none → hostedServices.observe all e = none
          · exact .inl (store.silent h (ok hidden))
          · exact .inr ⟨_, e, size, by simp [replaceRuntime], ok⟩
        · refine .inr ⟨i, e', le, ?_, no⟩
          show (a.host.runtime.trace.push e)[i]? = some e'
          have lt := (Array.getElem?_eq_some_iff.mp at_).1
          rw [Array.getElem?_push_lt lt]
          exact (Array.getElem?_eq_getElem lt).symm.trans at_ }
  have begin_ {a b} (rel : R a b) : R' a.host.runtime.trace.size (withTarget one a) b :=
    ⟨rfl, ⟨(store.memory rel).memory, (store.memory rel).lists, (store.memory rel).frontier⟩,
      show a.host.failure? = none from store.clear rel, Nat.le_refl _, show K a.host.runtime.heap from known rel,
      .inl (by rw [withTarget_twice, withTarget_self (store.pinned rel)]; exact rel)⟩
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    have old := op (store' a.host.runtime.trace.size) (fun r => r.2.2.2.2.1)
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at_] at run
      cases inv : hf.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 =>
        rw [inv] at run
        cases run
        obtain ⟨inv', pin', e, trace, see⟩ := ((agrees rel).invoke row (store.pinned rel) _).1 _ _ inv
        have run' : execOne (fuel + 1) m (withTarget one a) s (.call k) env =
            .Fallthrough (withTarget one a') { s with values := vs.take imp.results.length ++ s.values.drop imp.params.length } := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, at_, inv']
        rcases old.returns (begin_ rel) more run' with ⟨b', t', ⟨_, _, _, _, _, h⟩, more', walk⟩ | out
        · refine .inl ⟨b', t', ?_, more', walk⟩
          rcases h with h | ⟨i, e', le, at', no⟩
          · rwa [withTarget_twice, withTarget_self pin'] at h
          · have at' : a'.host.runtime.trace[i]? = some e' := at'
            rw [trace] at at'
            have lt := (Array.getElem?_eq_some_iff.mp at').1
            simp at lt
            have : i = a.host.runtime.trace.size := by omega
            subst this
            simp at at'
            subst at'
            exact absurd see no
        · exact .inr out
  · intro a a' b s t fuel msg rel more run ended
    have old := op (store' a.host.runtime.trace.size) (fun r => r.2.2.2.2.1)
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run
      simp only [Wasm.run, impAt, at_] at run
      cases inv : hf.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 =>
        rw [inv] at run
        cases run
        obtain ⟨inv', pin'⟩ := ((agrees rel).invoke row (store.pinned rel) _).2 _ _ inv (store.exhausted _ ended)
        have run' : execOne (fuel + 1) m (withTarget one a) s (.call k) env = .Trap (withTarget one a') msg := by
          rw [FirTalos.ExecSteps.execOne_call_eq]
          simp only [Wasm.run, impAt, at_, inv']
        exact old.traps (begin_ rel) more run' (by rw [withTarget_twice, withTarget_self pin']; exact ended)

theorem retarget {one all : TargetOracle} {art : BinaryArtifact} {hosted : HostedArtifact}
    {n : Name} {l : Nat} {helper : FwFunction} (agrees : AgreesAt one all n)
    (op : ScalarHelperOperation art hosted one n l helper) : ScalarHelperOperation art hosted all n l helper := by
  intro rows decoded hosts d sym resolved imp srcImp srcAt impAt key i actual adapted same adapt func g heap
    R ends store V view full z
  obtain ⟨types, kind?, host, -, -, -, hostAt, fn⟩ := Concrete.resolveHostsIn_external_at resolved srcAt key
  have at_ : hosts.env.funcs[l]? = some host.function := by
    simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
  have row : ∃ o : ExternalOperation, o.name = n ∧
      (host.function = externalVoidFn o ∨ ∃ k, host.function = externalFn o k) := by
    cases kind? with
    | none => exact ⟨_, rfl, .inl fn⟩
    | some k => exact ⟨_, rfl, .inr ⟨k, fn⟩⟩
  obtain ⟨o, rfl, row⟩ := row
  exact Operation.retarget (fun _ => True) store (fun {a _} _ args w => agrees args a.host.runtime.heap w)
    (fun _ => trivial) impAt at_ row
    (fun store' _ => op d sym resolved srcImp srcAt impAt key same adapt func heap store')

/-! ### Families of plain helpers

A plain helper calls nothing and keeps the memory. Then the three facts that a
family proves today, with the host part, are the entry. -/

/-- The module of the family, as the hosted module sees it. -/
abbrev seen (art : BinaryArtifact) (hosted : HostedArtifact) : BinaryArtifact :=
  { art with source := hosted.symbolic }

def HelperEntry.plain {prims : Primitives} {host : Spec.Module → TargetOracle}
    (Own : Name → Prop) (Typed : Spec.Module → Name → Prop) (F : Name → FwFunction → Prop)
    (own : ∀ {m n}, Typed m n → Own n)
    (names : ∀ {n}, Own n → ¬ Binary.ExternalNames.Flat n)
    (ordinary : ∀ {m n d attr}, Typed m n → m.program.findDecl? n = some d →
      d.value = .extern attr → Spec.isPanicCore n attr = false)
    (free : ∀ {n f}, Own n → F n f → Linker.Free f.name)
    (still : ∀ {n f}, Own n → F n f → Still f.body)
    (installs : ∀ n, Own n → ∀ s, s ≠ .cacheSets → isTailCallStep s = false → Installs F n s)
    (served : Served prims host Typed)
    (one : Spec.Module → ClosureTables → TargetOracle)
    (agrees : ∀ {m entry tables n}, ProgramFacts m entry → Typed m n → AgreesAt (one m tables) (typedTarget m tables (host m)) n)
    (operation : ∀ {mod entry entries art hosted before n f l}, ProgramFacts mod entry →
      compileBinaryArtifact mod.program entries = .ok art → WarmImports art hosted before →
      Typed mod n → F n f →
      ScalarHelperOperation (seen art hosted) hosted (one mod (ClosureTables.ofModule hosted.symbolic)) n l f) :
    HelperEntry prims host where
  covers m t := ∃ n, t = .declaration n ∧ Typed m n
  owns t := ∃ n, t = .declaration n ∧ Own n
  owned := fun ⟨n, eq, h⟩ => ⟨n, eq, own h⟩
  make _ t p fs := ∃ n f, t = .declaration n ∧ Own n ∧ F n f ∧ p = [.call (.declaration f.name)] ∧ fs = [f]
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact names (own h)
  ordinary := by rintro m n d attr ⟨_, eq, h⟩; cases eq; exact ordinary h
  free := by
    rintro _ _ _ _ ⟨n, f, _, h, made, _, rfl⟩ g mem
    cases List.mem_singleton.mp mem
    exact free h made
  falls := by
    rintro _ _ _ _ ⟨n, f, _, h, made, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served.related p t }
  installed := .of_steps (fun _ _ _ => True) (fun _ _ _ => True) (fun _ => .any) (fun _ => .any)
    (start := fun _ _ _ => ⟨trivial, trivial⟩)
    (step := by
      rintro source _ ⟨n, rfl, h⟩ s nc light ss m out _ run
      exact (StepAt.of_installs (installs n h s nc light) run).imp
        fun p fs ⟨f, made, call, eq⟩ => ⟨n, f, rfl, h, made, call, eq⟩)
    (finish := by
      rintro source t p fs x _ ⟨n, g, _, _, _, _, rfl⟩ _ there
      exact there g rfl)
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved _ n T start tables j q hit V R view full cut ends env' store mode
    obtain ⟨nm, eq, typed⟩ := covered
    have key : row.key = .external nm := by
      have eq : targetOf art.source row = .declaration nm := eq
      unfold targetOf at eq
      split at eq
      · next k => cases eq; exact k
      · cases eq
    have teq : t = .declaration nm := eq
    rw [teq] at made
    obtain ⟨_, f, e, _, isF, call, rfl⟩ := made
    cases e
    obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved orig key
    have hostAt : hosts.env.funcs[l]? = some hostRow.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]
    refine mode.lift at_ hostAt ?_
    have srcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
    obtain ⟨i, rfl, idx⟩ := compiled_prepared_external_call_hit_at site.compiled site.imports.base srcAt key hit call
    obtain ⟨k, fn, atIndex, mem, eq', adapt, func⟩ := decoded_func_of_callIndex site.bytes idx
    obtain ⟨_, there, move⟩ := moved f (by simp) ⟨k, mem, eq'⟩
    obtain ⟨_, atIndex', same⟩ := HelperAt.of_mem_callIndex site.bytes.valid site.bytes.closed there
      (moved_same_of_still move (still (own typed) isF)) idx
    cases Option.some.inj (atIndex.symm.trans atIndex')
    have op : ScalarHelperOperation (seen art hosted) hosted (typedTarget mod tables (host mod)) nm l f :=
      retarget (agrees site.program typed)
        (operation (l := l) site.program site.compiled site.imports typed isF)
    exact op site.bytes rfl site.resolved row orig at_ key same adapt func site.frontier store.scalar

/-! ### The interface is there, and it is enough to allocate -/

/-- The relation of either run, pinned to the target of the table, gives the
store of an entry. The premises are facts that FirTalos proves for both runs. -/
theorem HelperStore.pin {V : Type} {tgt : TargetOracle} {n : Wasm.Module} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop}
    (clean : ∀ {a b}, R a b → a.host.failure? = none)
    (dispatched : ∀ {a b}, R a b → a.host.closureDispatch = dispatch ∧ a.host.closureDescriptors = descriptors)
    (exhausted : ∀ a, ends a → HostedExhausted a)
    (silent : ∀ {a b e}, R a b → hostedServices.observe tgt e = Option.none →
      R (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b)
    (reading : Reading R ends start g) (writing : Writing R ends start g)
    (allocating : Allocating n R view full ends start g)
    (viewLow : ∀ {b b'}, b'.mem.pages = b.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (viewGrow : ∀ {a b b'}, R a b → b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b) :
    HelperStore tgt n start g dispatch descriptors (Pinned (hostedServices.externals tgt) R) view full ends where
  pinned r := r.2
  clean r := clean r.1
  dispatched r := dispatched r.1
  exhausted := exhausted
  silent r h := ⟨silent r.1 h, r.2⟩
  reading := {
    store := fun r => reading.store r.1
    clear := fun r => ⟨reading.clear r.1, r.2⟩
    refusal := reading.refusal }
  writing := {
    store := fun r => writing.store r.1
    clear := fun r => ⟨writing.clear r.1, r.2⟩
    refusal := writing.refusal
    base := writing.base
    replace := fun r quiet after => ⟨writing.replace r.1 quiet after, r.2⟩ }
  allocating := {
    store := fun r => allocating.store r.1
    startBase := allocating.startBase
    startLe := fun r => allocating.startLe r.1
    releasedAbove := fun r => allocating.releasedAbove r.1
    frontier := fun r => allocating.frontier r.1
    pageAlign := fun r => allocating.pageAlign r.1
    zeroTail := fun r => allocating.zeroTail r.1
    cap := fun r => allocating.cap r.1
    clear := fun r => ⟨allocating.clear r.1, r.2⟩
    keep := fun r h1 h2 h3 h4 h5 h6 h7 h8 len same low =>
      ⟨allocating.keep r.1 h1 h2 h3 h4 h5 h6 h7 h8 len same low, r.2⟩
    oom := fun r => allocating.oom r.1
    endsIsOom := allocating.endsIsOom }
  viewLow := viewLow
  viewGrow r := viewGrow r.1

/-- An allocating operation of the core, from what an entry gets and nothing
else. So the interface is strong enough for a helper that allocates, in both
runs with one proof. -/
theorem box_from_entry_facts {V : Type} {tgt : TargetOracle} {m n : Wasm.Module} {env env' : HostEnv Host}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full cut : Store Unit → Prop}
    {ends : Store Host → Prop} {z : Shape} {k i allocIdx start g : Nat} {kind : BoxedScalarKind}
    {resultKind : AbiKind} {imp : ImportDecl} {sm : FwModule} {f : FwFunction} {allocFn tf : Wasm.Function}
    (store : HelperStore tgt n start g dispatch descriptors R view full ends)
    (mode : Mode n env env' g R cut ends)
    (spec : BoxFunctionSpec kind resultKind f)
    (closed : n.imports = []) (emitted : FirTalos.ExecSteps.Emitted n) (mem32 : n.memIs64 = false)
    (index : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (allocFound : n.funcs[allocIdx]? = some allocFn)
    (adapted : FirTalos.function sm f = .ok tf) (found : n.funcs[i]? = some tf)
    (imported : m.imports[k]? = some imp) (results : imp.results.length = 1)
    (host : env.funcs[k]? = some (CallGuard.strict.wrap (.box kind.abiKind resultKind)
      { boxFn kind resultKind with invoke := boxReuse kind })) :
    Operation m n env' R view cut ends z k [.call i] :=
  let ⟨_, at_, returns, traps⟩ := mode.row host
  operation_box_of_invocations store.allocating spec closed emitted mem32 (fun _ => index) (fun _ => allocAdapted)
    (fun _ => allocFound) adapted found imported results at_ returns traps

end FirTalos.Linking.Joint
