module

public import FirTalos.Binary.ExternalWarmRows
public import FirTalos.Binary.ExternalWordContract

/-!
# One table of helpers for the binary contract

A family of primitives is one `HelperEntry`. `HelperEntry.union` makes one
entry out of two, so the joint theorem is about a single entry. The statement is
in `JointContract.lean`. The closure operations have their own entry, in
`JointClosure.lean`.

What a family has to prove:

| Field | To prove | Example |
| --- | --- | --- |
| `covers` | Nothing. Choose the calls, and check the source signature here. | `Fixed.Typed` |
| `owns` | Nothing. The calls whose code the family installs, by name only. | `SupportedWidth` |
| `make` | Nothing. The code of a call, the helper it calls and the functions behind it. | `HelperEntry.plain` |
| `names`, `ordinary`, `free`, `falls` | Finite facts about names and code. | `Fixed.entry` |
| `served` | The host answers as the primitive does, within the memory bound. | `Fixed.served`, `ArraySize.served` |
| `installed` | What a batch of linker steps does to the calls. | `HelperInstalled.of_steps`, `StepAt.of_installs` |
| `reserved` | The call site reserves the scratch locals of inline code. | `Decision.reserved`; nothing, if `scratch` is empty |
| `operates` | One call in the linked module agrees with the host call. | `HelperEntry.plain` |

The parts `served`, `installed` and `operates` do not depend on each other.
`Fixed` is in `JointFixedWidth.lean`, `ArraySize` in `JointArraySize.lean`,
`Decision` in `JointNatDecision.lean`. A number helper takes two steps of the linker, see
`JointNumberSteps.lean`.
`JointHelpers.lean` turns proofs of the older forms into these fields: a helper
that calls nothing needs only `HelperEntry.plain`.
The final table is over `tableHostIn`, which allocates from the released blocks.
`JointReleased.lean` moves an entry over `tableHost` there, and has the guide for
primitives that allocate.

The host of an entry is a `TableHost`: it takes the closure descriptors of the compiled program, which a release
reads. A host that ignores them is used as it is, through the coercion.

No field may assume anything about a run or about the arguments of a call. The
theorem supplies `TypedCall`: the arguments are related, live and typed.

Limits of this version:
* A primitive reports nothing. `HelperStore` has no capability for a report.
* The functions in `fs` call helpers only. A function that contains runtime
  operations is rewritten by later steps, so it does not arrive as it was made.
* The host has to use exactly the memory that the helper uses. So a helper
  that leaves temporary blocks, or returns an argument where the primitive
  makes a new object, does not fit.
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
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep callSiteRewritesForStep)


abbrev FwFunction := Fir.Wasm.Function
abbrev FwModule := Fir.Wasm.Module
abbrev Ins := Fir.Wasm.Instruction

/-! ## 1. Calls that the theorem has to consider -/

/-- A call with arguments that a run of an accepted program can make. The
theorem supplies this for every call. A helper never has to assume it. -/
def TypedCall (m : Spec.Module) (tables : ClosureTables) (n : Name)
    (args : Array ConcreteValue) (s : MemoryState) : Prop :=
  ∃ (q : Spec.Request .bits32) (h : Spec.Heap .bits32) (am : AddrMap),
    n = q.name ∧ q.wellFormed m ∧ q.typed h = true ∧ LiveArgs h q.args ∧ SharesPaid h q ∧
    MemRel true tables h s am ∧ TraceRel (SpecValueRel am) args q.args

noncomputable def typedTarget (m : Spec.Module) (tables : ClosureTables) (host : TargetOracle) :
    TargetOracle := by
  classical
  exact fun n args s w =>
    if TypedCall m tables n args s then host n args s w else .refuse "no related typed arguments"

/-! ## 2. The host side of a family -/

/-- What every entry may use of the program. -/
structure ProgramFacts (m : Spec.Module) (entry : Name) : Prop where
  accepted : Accepted m entry
  priv : PrivatePrimitives m

/-- The host of a table of helpers. It takes the closure descriptors of the program: a helper that releases an
object reads them, and so does its host. The theorem supplies the descriptors of the compiled program. -/
abbrev TableHost := ClosureDescriptorTable → Spec.Module → TargetOracle

/-- A host that does not read the descriptors. -/
instance : Coe (Spec.Module → TargetOracle) TableHost := ⟨fun host _ => host⟩

/-- What the host answers for the primitives that `covers` selects. The heap
relation includes the released blocks, so the host has to allocate exactly as
the helper does. -/
structure Served (prims : Primitives) (host : TableHost)
    (covers : Spec.Module → Name → Prop) : Prop where
  /-- The primitive answers, and it reports nothing. Only for a heap that some
  memory represents and that pays for the call's consumed shares (`SharesPaid`). -/
  total : ∀ {m : Spec.Module} {entry : Name} {tables : ClosureTables} {q : Spec.Request .bits32}
    {h : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap} (w : Nat), ProgramFacts m entry →
    covers m q.name → q.wellFormed m → q.typed h = true → LiveArgs h q.args → SharesPaid h q →
    MemRel true tables h s am →
    ∃ v h', prims.meaning q h w = .ok v h' w none
  /-- Refinement, with the bound on memory and the monotone frontier. -/
  related : ∀ {m : Spec.Module} {entry : Name} {tables : ClosureTables} {q : Spec.Request .bits32}
    {h h' : Spec.Heap .bits32} {s : MemoryState} {am : AddrMap} {args : Array ConcreteValue}
    {w : Nat} {v : Spec.Value .bits32}, ProgramFacts m entry →
    covers m q.name → q.wellFormed m → q.typed h = true → LiveArgs h q.args → SharesPaid h q →
    MemRel true tables h s am → TraceRel (SpecValueRel am) args q.args →
    prims.meaning q h w = .ok v h' w none →
    (∃ e, host tables.descriptors m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', host tables.descriptors m q.name args s w = .ok x t w none ∧
      h.size ≤ h'.size ∧ am.Extends am' ∧ MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧
      s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q

/-- The target host declines every name outside `scope`. -/
def Declines (scope : Name → Prop) (host : TargetOracle) : Prop :=
  ∀ n args s w, ¬ scope n → host n args s w = .refuse "unselected"

/-- The source host gives the primitives of `scope` their meaning, and declines every other name with the same reason
as the target host. A run that calls only names of `scope` cannot tell this host from the original one. -/
structure ScopedHost (scope : Name → Prop) (m : Spec.Module) (prims : Primitives) (src : Spec.ExternalOracle .bits32) : Prop where
  admissible : Spec.ExternalOracle.Admissible m src
  agrees : ∀ q h w, q.wellFormed m → q.publicIO = false → scope q.name → src q h w = prims.meaning q h w
  declines : ∀ q h w, ¬ scope q.name → src q h w = .refuse "unselected"

/-- The family has no `panicCore`. `HelperEntry.quiet` proves it for an entry. -/
def NoPanicCore (covers : Spec.Module → Name → Prop) : Prop :=
  ∀ {m n d attr}, covers m n → m.program.findDecl? n = some d → d.value = .extern attr → Spec.isPanicCore n attr = false

theorem external_of_wellFormed {m : Spec.Module} {q : Spec.Request .bits32}
    (wf : q.wellFormed m) : ExternalDecl m q.name :=
  let ⟨_, d, found, ext, _⟩ := wf
  ⟨d, found, _, ext⟩

section Hosts
variable {prims : Primitives} {host : TableHost}
  {covers : Spec.Module → Name → Prop} {m : Spec.Module} {src : Spec.ExternalOracle .bits32}
  {tables : ClosureTables} {entry : Name}

theorem Served.source (served : Served prims host covers) (quiet : NoPanicCore covers)
    (prog : ProgramFacts m entry) (from_ : ScopedHost (covers m) m prims src)
    {q : Spec.Request .bits32} {h : Spec.Heap .bits32} (w : Nat) (sel : covers m q.name) (wf : q.wellFormed m)
    (typed : q.typed h = true) (live : LiveArgs h q.args) (paid : SharesPaid h q)
    {s : MemoryState} {am : AddrMap} (mem : MemRel true tables h s am) :
    q.publicIO = false ∧ ∃ v h', prims.meaning q h w = .ok v h' w none ∧ src q h w = .ok v h' w none := by
  obtain ⟨v, h', ok⟩ := served.total w prog sel wf typed live paid mem
  have io : q.publicIO = false := by
    obtain ⟨_, d, found, ext, _, _, same, _⟩ := id wf
    rw [← same]; exact prog.priv _ d found _ ext (quiet sel found ext)
  exact ⟨io, v, h', ok, (from_.agrees q h w wf io sel).trans ok⟩

/-- The premise of the hosted contract follows for the whole program. -/
theorem Served.oracleRel (served : Served prims host covers) (quiet : NoPanicCore covers)
    (shut : Declines (covers m) (host tables.descriptors m)) (prog : ProgramFacts m entry) (from_ : ScopedHost (covers m) m prims src) :
    PaidOracleRel m (MemRel true tables) src (typedTarget m tables (host tables.descriptors m)) := by
  intro q h s am args w wf typed live paid mem vals
  have here : TypedCall m tables q.name args s := ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩
  by_cases sel : covers m q.name
  · obtain ⟨io, v, h', ok, same⟩ := served.source quiet prog from_ w sel wf typed live paid mem
    rw [same]
    simp only [typedTarget, here, ↓reduceIte]
    rcases served.related prog sel wf typed live paid mem vals ok with
      ⟨e, out, _⟩ | ⟨x, t, am', out, size, ext, next, val, _⟩
    · exact .inl ⟨e, out⟩
    · exact .inr ⟨x, t, am', none, out, size, ext, next, val, by simp [io]⟩
  · rw [from_.declines q h w sel]
    simp only [typedTarget, here, ↓reduceIte]
    exact shut _ _ _ _ sel

theorem Served.frugal (served : Served prims host covers) (quiet : NoPanicCore covers)
    (prog : ProgramFacts m entry) (from_ : ScopedHost (covers m) m prims src) :
    PaidFrugal m (MemRel true tables) src (typedTarget m tables (host tables.descriptors m)) := by
  intro q h s am args w wf typed live paid mem vals
  have here : TypedCall m tables q.name args s := ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩
  by_cases sel : covers m q.name
  · obtain ⟨_, v, h', ok, same⟩ := served.source quiet prog from_ w sel wf typed live paid mem
    simp only [typedTarget, here, ↓reduceIte, same]
    rcases served.related prog sel wf typed live paid mem vals ok with
      ⟨e, out, short⟩ | ⟨x, t, am', out, _, _, _, _, _, cost⟩
    · refine ⟨fun _ _ _ _ eq fits => ?_, fun _ _ _ _ _ _ _ _ _ bad => ?_⟩
      · cases eq; omega
      · rw [out] at bad; cases bad
    · refine ⟨fun _ _ _ _ _ _ _ bad => ?_, fun _ _ _ _ _ _ _ _ eq got => ?_⟩
      · rw [out] at bad; cases bad
      · rw [out] at got; cases eq; cases got; exact cost
  · have none_ := from_.declines q h w sel
    exact ⟨fun _ _ _ _ eq => (by rw [none_] at eq; cases eq), fun _ _ _ _ _ _ _ _ eq => (by rw [none_] at eq; cases eq)⟩

/-- **The host of the table has the laws of a target host.** They hold for the host itself, because `typedTarget`
differs from it only on calls that the laws do not ask about. -/
theorem Served.laws (served : Served prims host covers) (quiet : NoPanicCore covers)
    (shut : Declines (covers m) (host tables.descriptors m)) (prog : ProgramFacts m entry) (from_ : ScopedHost (covers m) m prims src) :
    PaidOracleRel m (MemRel true tables) src (host tables.descriptors m) ∧
      PaidFrugal m (MemRel true tables) src (host tables.descriptors m) := by
  have same {q : Spec.Request .bits32} {h s am args} (w : Nat) (wf : q.wellFormed m) (typed : q.typed h = true)
      (live : LiveArgs h q.args) (paid : SharesPaid h q) (mem : MemRel true tables h s am)
      (vals : TraceRel (SpecValueRel am) args q.args) :
      typedTarget m tables (host tables.descriptors m) q.name args s w = host tables.descriptors m q.name args s w := by
    have here : TypedCall m tables q.name args s := ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩
    simp only [typedTarget, here, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · intro q h s am args w wf typed live paid mem vals
    have := served.oracleRel quiet shut prog from_ q h s am args w wf typed live paid mem vals
    rwa [same w wf typed live paid mem vals] at this
  · intro q h s am args w wf typed live paid mem vals
    have := served.frugal quiet prog from_ q h s am args w wf typed live paid mem vals
    rwa [same w wf typed live paid mem vals] at this

/-- The third premise of the headroom theorem. -/
theorem Served.cursorGrow (served : Served prims host covers) (shut : Declines (covers m) (host tables.descriptors m))
    (prog : ProgramFacts m entry) :
    ∀ {n args s w x t w' e}, typedTarget m tables (host tables.descriptors m) n args s w = .ok x t w' e →
      s.heapCursor ≤ t.heapCursor := by
  intro n args s w x t w' e ok
  by_cases here : TypedCall m tables n args s
  · simp only [typedTarget, here, ↓reduceIte] at ok
    by_cases sel : covers m n
    · obtain ⟨q, h, am, rfl, wf, typed, live, paid, mem, vals⟩ := here
      obtain ⟨v, h', known⟩ := served.total w prog sel wf typed live paid mem
      rcases served.related prog sel wf typed live paid mem vals known with
        ⟨_, out, _⟩ | ⟨_, _, _, out, _, _, _, _, grow, _⟩
      · rw [out] at ok; cases ok
      · rw [out] at ok; cases ok; exact grow
    · rw [shut _ _ _ _ sel] at ok; cases ok
  · simp [typedTarget, here] at ok

end Hosts

/-! ## 3. The linker side of a family -/

/-- `make source t p fs`: a call of `t` becomes the code `p`, which calls the
first function of `fs`. The others are the functions that it uses, directly or
not. They can belong to several families. Inline code without a call has the
empty list. `source` is the prepared module. -/
abbrev Make := FwModule → CallTarget → List Ins → List FwFunction → Prop

/-- What the linker does to the calls of `t` between `m` and `out`. -/
def StepAt (make : List Ins → List FwFunction → Prop) (t : CallTarget) (m out : FwModule) : Prop :=
  ∃ p, (p = [.call t] ∨ ∃ fs, make p fs ∧ (∀ f ∈ fs.head?, Rooted out.functions f) ∧
      Calls (fun n => ∃ f ∈ fs.head?, n = f.name) p) ∧
    ∀ (i : Nat) f, m.functions[i]? = some f → Cells f → ∃ g, out.functions[i]? = some g ∧
      ∀ (j : Nat) l, f.body[j]? = some (.block l [.call t]) → g.body[j]? = some (.block l p)

/-- The steps `xs`, in front of `ss`, run as one batch. The linker runs a batch
on a probe and then puts the result into the real functions. Only the step for
the caches and the tail calls end a batch. -/
structure Batch (xs ss : List ResidentLinker.Step) : Prop where
  light : ∀ s ∈ xs, s ≠ .cacheSets ∧ isTailCallStep s = false
  closed : ∀ s ∈ ss.head?, s = .cacheSets ∨ isTailCallStep s = true

abbrev StepInv := FwModule → List ResidentLinker.Step → FwModule → Prop

/-- What the linker installs for the calls that `owns` selects. -/
structure HelperInstalled (owns : CallTarget → Prop) (make : Make) where
  /-- Holds of the probes too, where the bodies are empty. -/
  Names : StepInv
  /-- Holds of the modules that the linker really makes. -/
  Real : StepInv
  names : ∀ source, PlanInvariant (Names source)
  real : ∀ source, RunInvariant (Real source)
  start : ∀ {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {p s : FwModule} {d : ResidentPanicReport.Descriptor},
    compileBinaryArtifact program entries = .ok art →
    ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d) →
    Linker.Front (Linker.artifactFrontPolicy art entries) p s →
    Names (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s ∧
      Real (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s
  /-- It is about a batch, not about a step: a number helper takes two steps, and
  the code between them is not final. If each step makes final code,
  `HelperInstalled.of_steps` applies. -/
  batch : ∀ source t, owns t → ∀ {xs ss m out}, Batch xs ss → Names source (xs ++ ss) m →
    applySteps false xs m = .ok out → StepAt (make source t) t m out
  /-- With the helper itself, the functions behind it are there at the end. The
  theorem tracks the helper itself. -/
  finish : ∀ source t p fs x, owns t → make source t p fs → Real source [] x →
    (∀ f ∈ fs.head?, Has x.functions [f]) → Has x.functions fs

/-! ## 4. The operation -/

/-- All that an operation can use of the relation between the two stores. `R`
is not given to it. A field added here is one more hypothesis for the entries,
so entries that exist keep their proofs. -/
structure HelperStore {V : Type} (tgt : TargetOracle) (n : Wasm.Module)
    (start g : Nat) (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (R : Store Host → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (ends : Store Host → Prop) : Prop where
  pinned : ∀ {a b}, R a b → a.host.externals = hostedServices.externals tgt
  clean : ∀ {a b}, R a b → a.host.failure? = none
  dispatched : ∀ {a b}, R a b → a.host.closureDispatch = dispatch ∧ a.host.closureDescriptors = descriptors
  exhausted : ∀ a, ends a → HostedExhausted a
  silent : ∀ {a b e}, R a b → hostedServices.observe tgt e = Option.none →
    R (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b
  reading : Reading R ends start g
  writing : Writing R ends start g
  allocating : Allocating n R view full ends start g
  viewLow : ∀ {b b'}, b'.mem.pages = b.mem.pages →
    (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b
  viewGrow : ∀ {a b b'}, R a b → b.mem.pages ≤ b'.mem.pages →
    (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b

/-- One proof of an operation serves both runs. In the run that observes, the
linked code may exhaust memory and `cut` says how that looks. In the bounded
run every reply leaves room, so the code must not exhaust memory. The two
hypotheses are those of the allocating core operations. -/
structure Mode (n : Wasm.Module) (env env' : HostEnv Host) (g : Nat)
    (R : Store Host → Store Unit → Prop) (cut : Store Unit → Prop) (ends : Store Host → Prop) : Prop where
  row : ∀ {k : Nat} {hf : HostFn Host}, env.funcs[k]? = some hf → ∃ hf', env'.funcs[k]? = some hf' ∧
    (∀ {a a' b args vs}, R a b → hf'.invoke a args = .Return vs a' →
      hf.invoke a args = .Return vs a' ∧
        ((a'.host.runtime.heap.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536) ∨
          cut (setFrontierStore b g ResidentAllocator.oomFrontierMark))) ∧
    ∀ {a a' b args msg}, R a b → hf'.invoke a args = .Trap a' msg → ends a' →
      hf.invoke a args = .Trap a' msg ∧ cut (setFrontierStore b g ResidentAllocator.oomFrontierMark)
  cutOom : ∀ {a b a' b'}, R a b → R a' b' →
    cut (setFrontierStore b g ResidentAllocator.oomFrontierMark) →
    cut (setFrontierStore b' g ResidentAllocator.oomFrontierMark)

theorem Mode.observing {V : Type} {n : Wasm.Module} {env : HostEnv Host} {start g : Nat}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop} (alloc : Allocating n R view full ends start g) :
    Mode n env env g R full ends where
  row at_ := ⟨_, at_, fun rel run => ⟨run, .inr (alloc.oom rel).1⟩, fun rel run _ => ⟨run, (alloc.oom rel).1⟩⟩
  cutOom _ rel' _ := (alloc.oom rel').1

theorem Mode.bounded {n : Wasm.Module} {env : HostEnv Host} {g : Nat}
    {R : Store Host → Store Unit → Prop} (cap : ∀ {a b}, R a b → b.memoryCap n 0 = 65536) :
    Mode n env (boundedEnv env) g R (fun _ => False) (fun _ => False) where
  row at_ := ⟨_, boundedEnv_at at_, fun rel run =>
    have h := boundedFn_return.mp run
    ⟨h.1, .inl ⟨h.2, cap rel⟩⟩, fun _ _ bad => bad.elim⟩
  cutOom _ _ h := h

/-- An operation that never needs room does not see the mode. -/
theorem Mode.lift {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host} {g : Nat}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {cut : Store Unit → Prop}
    {ends : Store Host → Prop} {z : Shape} {k : Nat} {imp : Wasm.ImportDecl} {q : Program} {hf : HostFn Host}
    (mode : Mode n env env' g R cut ends) (imported : m.imports[k]? = some imp) (host : env.funcs[k]? = some hf)
    (op : Operation m n env R view cut ends z k q) : Operation m n env' R view cut ends z k q := by
  obtain ⟨hf', at_, returns, traps⟩ := mode.row host
  refine ⟨?_, ?_⟩
  · intro a a' b s s' t fuel rel more run
    refine op.returns (fuel := fuel) rel more ?_
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run ⊢
      simp only [Wasm.run, imported, at_, host] at run ⊢
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Trap => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Return vs a1 => rw [inv] at run; rw [(returns rel inv).1]; exact run
  · intro a a' b s t fuel msg rel more run ended
    refine op.traps (fuel := fuel) (msg := msg) rel more ?_ ended
    cases fuel with
    | zero => rw [execOne.eq_def] at run; cases run
    | succ fuel =>
      rw [FirTalos.ExecSteps.execOne_call_eq] at run ⊢
      simp only [Wasm.run, imported, at_, host] at run ⊢
      cases inv : hf'.invoke a (s.values.take imp.params.length).reverse with
      | Return => rw [inv] at run; cases run
      | Throw => rw [inv] at run; cases run
      | Trap a1 m1 => rw [inv] at run; cases run; rw [(traps rel inv ended).1]

/-- The call that an import row stands for in the prepared module. -/
def targetOf (source : FwModule) (imp : Fir.Wasm.Import) : CallTarget :=
  match imp.key with
  | .external n => .declaration n
  | .runtime op => .runtime (Renaming.renOp (BinaryNames.reference source) op)

/-- The names of the scratch locals of inline code do not occur in `f`. -/
def LocalsApart (scratch : List FVarId) (f : FwFunction) : Prop :=
  (∀ e ∈ f.params, e.1 ∉ scratch) ∧ ∀ e ∈ f.locals, e.1 ∉ scratch

/-- The fixed data of one linked artifact, all supplied by the theorem. -/
structure Site (mod : Spec.Module) (entries : Array Name) (entry : Name) (art : BinaryArtifact)
    (hosted : HostedArtifact) (before p s : FwModule) (d : ResidentPanicReport.Descriptor)
    (c : Linker.Code) (ρ : Nat → Nat) (g₀ g : Nat) (rows : List Wasm.Function) (decoded : Wasm.Module)
    (hosts : FirTalos.Concrete.ResolvedHosts) : Prop where
  program : ProgramFacts mod entry
  compiled : compileBinaryArtifact mod.program entries = .ok art
  imports : WarmImports art hosted before
  placed : CoreCachePlaced entries art p s d c ρ g₀
  bytes : Decoded art.linked art.bytes rows decoded
  resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts
  frontier : Linker.HeapStart art.linked g

/-- The law for one call in the linked module. -/
def Operates (host : TableHost)
    (covers : Spec.Module → CallTarget → Prop) (make : Make) (scratch : CallTarget → List FVarId) : Prop :=
  ∀ {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts},
    Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts →
    ∀ {l : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl},
      hosted.symbolic.imports[l]? = some row → hosted.adapted.wasmModule.imports[l]? = some imp →
      let t := targetOf art.source row
      covers mod t →
      ∀ {fs : List FwFunction}, make (prepare art.source) t (c t) fs →
        (∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h) →
        (∀ f ∈ before.functions, t ∈ Linker.targets f.body → LocalsApart (scratch t) f) →
      let n := translated art.linked rows
      let T := Linker.table before art.linked c ρ
      let start := linkedReportFinish art.linked
      let tables := ClosureTables.ofModule hosted.symbolic
      ∀ {j q}, T.code j l q →
      ∀ {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
        {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host},
        HelperStore (typedTarget mod tables (host tables.descriptors mod)) n start g
          (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends →
        Mode n hosts.env env' g R cut ends →
        Operation hosted.adapted.wasmModule n env' R view cut ends (T.shape j) l q

/-! ## 5. The entry -/

/-- One family of helpers. Everything is about all programs: no field mentions
a run, and none has a premise that only holds for some arguments. -/
structure HelperEntry (prims : Primitives) (host : TableHost) where
  /-- The calls of this family. For a declaration this checks the signature. A
  condition on the arguments does not belong here. -/
  covers : Spec.Module → CallTarget → Prop
  /-- The calls whose code the family installs, whatever their signature. -/
  owns : CallTarget → Prop
  owned : ∀ {m t}, covers m t → owns t
  /-- Relates a call to its new code. It holds for the prepared module, whose
  names are the final ones. -/
  make : Make
  /-- Scratch locals of inline code. -/
  scratch : CallTarget → List FVarId
  /-- A call site reserves them, so the linker refuses a caller that has one of
  the names. This gives the last premise of `Operates`. -/
  reserved : ∀ {t v}, v ∈ scratch t → ∀ (art : BinaryArtifact) entries,
    ∃ s ∈ (Linker.artifactFrontPolicy art entries).steps, ∃ r ∈ callSiteRewritesForStep s,
      r.target = t ∧ v ∈ r.locals.map (·.1)
  /-- A primitive is private and is not `panicCore`. The names of the linker are flat. -/
  names : ∀ {m n}, covers m (.declaration n) → ¬ Binary.ExternalNames.Flat n
  ordinary : ∀ {m n d attr}, covers m (.declaration n) → m.program.findDecl? n = some d →
    d.value = .extern attr → Spec.isPanicCore n attr = false
  /-- The linker keeps these names for helpers. -/
  free : ∀ {source t p fs}, make source t p fs → ∀ f ∈ fs, Linker.Free f.name
  /-- The code has no jump out of it, so it can replace the call. -/
  falls : ∀ {source t p fs}, make source t p fs → Linker.Falls p ∧ p ≠ []
  /-- Host side. It has to include the released blocks of the heap. -/
  served : Served prims host fun m n => covers m (.declaration n)
  /-- Linker side. `HelperInstalled.of_known` takes the known runtime steps. -/
  installed : HelperInstalled owns make
  /-- The helper against the host, for every store relation `R` with the
  capabilities of `HelperStore`. `retarget` takes a proof for another target. -/
  operates : Operates host covers make scratch

/-- The names of the declarations that the table covers. -/
abbrev HelperEntry.scope {prims : Primitives} {host : TableHost} (E : HelperEntry prims host)
    (m : Spec.Module) (n : Name) : Prop := E.covers m (.declaration n)

theorem HelperEntry.quiet {prims : Primitives} {host : TableHost} (E : HelperEntry prims host) :
    NoPanicCore fun m n => E.covers m (.declaration n) := E.ordinary

/-! ## 8. Two entries make one

So the theorem over one entry is the theorem over any finite table. -/

theorem RunInvariant.and {I J : List ResidentLinker.Step → FwModule → Prop}
    (a : RunInvariant I) (b : RunInvariant J) : RunInvariant (fun ss m => I ss m ∧ J ss m) where
  cache h ok := ⟨a.cache h.1 ok, b.cache h.2 ok⟩
  tails n t h := ⟨a.tails n t h.1, b.tails n t h.2⟩
  plan light h ok := ⟨a.plan light h.1 ok, b.plan light h.2 ok⟩

theorem StepAt.imp {make make' : List Ins → List FwFunction → Prop} {t : CallTarget} {m out : FwModule}
    (h : ∀ p fs, make p fs → make' p fs) (at_ : StepAt make t m out) : StepAt make' t m out := by
  obtain ⟨p, kind, rows⟩ := at_
  refine ⟨p, kind.imp id ?_, rows⟩
  rintro ⟨fs, made, rest⟩
  exact ⟨fs, h _ _ made, rest⟩

/-- Exactly one of the two families makes the code for a call. -/
def Make.either (A B : CallTarget → Prop) (make make' : Make) : Make := fun source t p fs =>
  (A t ∧ make source t p fs) ∨ (B t ∧ make' source t p fs)

def HelperInstalled.union {A B : CallTarget → Prop} {make make' : Make}
    (x : HelperInstalled A make) (y : HelperInstalled B make') :
    HelperInstalled (fun t => A t ∨ B t) (Make.either A B make make') where
  Names source ss m := x.Names source ss m ∧ y.Names source ss m
  Real source ss m := x.Real source ss m ∧ y.Real source ss m
  names source := (x.names source).and (y.names source)
  real source := RunInvariant.and (x.real source) (y.real source)
  start ok install front :=
    have a := x.start ok install front
    have b := y.start ok install front
    ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩
  batch source t own {xs ss m out} whole ready run := by
    rcases own with own | own
    · exact (x.batch source t own whole ready.1 run).imp fun _ _ made => .inl ⟨own, made⟩
    · exact (y.batch source t own whole ready.2 run).imp fun _ _ made => .inr ⟨own, made⟩
  finish source t p fs z _ made ready there := by
    rcases made with ⟨own, made⟩ | ⟨own, made⟩
    · exact x.finish source t p fs z own made ready.1 there
    · exact y.finish source t p fs z own made ready.2 there

open Classical in
noncomputable def HelperEntry.union {prims : Primitives} {host : TableHost}
    (x y : HelperEntry prims host) (apart : ∀ t, x.owns t → ¬ y.owns t) : HelperEntry prims host where
  covers m t := x.covers m t ∨ y.covers m t
  owns t := x.owns t ∨ y.owns t
  owned h := h.imp x.owned y.owned
  make := Make.either x.owns y.owns x.make y.make
  scratch t := if x.owns t then x.scratch t else y.scratch t
  reserved {t v} mem := by
    split at mem
    · exact x.reserved mem
    · exact y.reserved mem
  names h := h.elim x.names y.names
  ordinary h := h.elim x.ordinary y.ordinary
  free h := h.elim (fun h => x.free h.2) (fun h => y.free h.2)
  falls h := h.elim (fun h => x.falls h.2) (fun h => y.falls h.2)
  served := {
    total := fun w p h => h.elim (x.served.total w p) (y.served.total w p)
    related := fun p h => h.elim (x.served.related p) (y.served.related p) }
  installed := x.installed.union y.installed
  operates := by
    intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
      covered fs made moved clean n T start tables j q hit V R view full cut ends env' store mode
    rcases made with ⟨own, made⟩ | ⟨own, made⟩
    · refine x.operates site orig at_ ?_ made moved ?_ hit store mode
      · exact covered.resolve_right fun h => apart _ own (y.owned h)
      · intro f mem call
        have := clean f mem call
        simp only [own, ite_true] at this
        exact this
    · have other : ¬ x.owns t := fun h => apart _ h own
      refine y.operates site orig at_ ?_ made moved ?_ hit store mode
      · exact covered.resolve_left fun h => other (x.owned h)
      · intro f mem call
        have := clean f mem call
        simp only [other, ite_false] at this
        exact this

/-- The table without helpers. -/
def HelperEntry.empty (prims : Primitives) (host : TableHost) : HelperEntry prims host where
  covers _ _ := False
  owns _ := False
  owned h := h
  make _ _ _ _ := False
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names h := h.elim
  ordinary h := h.elim
  free h := h.elim
  falls h := h.elim
  served := ⟨fun _ _ h => h.elim, fun _ h => h.elim⟩
  installed := {
    Names := fun _ _ _ => True
    Real := fun _ _ _ => True
    names := fun _ => .any
    real := fun _ => .any
    start := fun _ _ _ => ⟨trivial, trivial⟩
    batch := fun _ _ h => h.elim
    finish := fun _ _ _ _ _ h => h.elim }
  operates := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim

end FirTalos.Linking.Joint
