import FirTalos.Binary.JointContract

/-!
# The application in progress beside the store relation

The closure operations share two globals of the linked module. So the operations of a module with closures hold
for the store relation together with `AppState`: no application is in progress, or `ClosureEntry.Active` says
which one. A module without closures has no such globals, and there `AppState` says nothing.

The host answers an ordinary call during an application, but no ordinary helper is right then. A compiled program
never makes such a call. `idleEnv` refuses it, and `HostedIdle` is the statement that no hosted run notices.

* `AppCells`: where the two globals are. `AppState.start`, `AppState.globalSet`: the state holds at the start, and
  the program keeps it when it writes a global of its own.
* `JointOperations`: every operation of one linked module, for the run that observes and for the bounded run.
* `HostedIdle`: the open fact about hosted runs. Only a module with closures needs it, in `JointApplication`.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.GenericTargetMachine FirTalos.ExecSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.BinaryPureBridge FirTalos.Binary.Endless
open FirTalos.Resident.Reuse Headroom
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open private binaryInitialStore_eq_of_blocks from FirTalos.Binary.HostedStoreStart

variable {host : Spec.Module → TargetOracle}

/-! ## 1. Ordinary calls during an application -/

/-- The host function `f`, but it refuses a call while an application is in progress. The refusal is not for lack
of memory. -/
def idleFn (f : HostFn Host) : HostFn Host :=
  { f with invoke := fun a args =>
      if a.host.closureRemaining = 0 then f.invoke a args else .Trap (refused a) "ordinary call during an application" }

open Classical in
/-- `env` with `idleFn` at the imports in `ordinary`. -/
noncomputable def idleEnv (ordinary : Nat → Prop) (env : HostEnv Host) : HostEnv Host :=
  { env with funcs := env.funcs.mapIdx fun l f => if ordinary l then idleFn f else f }

theorem idleEnv_ordinary {ordinary : Nat → Prop} {env : HostEnv Host} {l : Nat} {f : HostFn Host}
    (at_ : env.funcs[l]? = some f) (own : ordinary l) : (idleEnv ordinary env).funcs[l]? = some (idleFn f) := by
  simp [idleEnv, List.getElem?_mapIdx, at_, own]

theorem idleEnv_other {ordinary : Nat → Prop} {env : HostEnv Host} {l : Nat} {f : HostFn Host}
    (at_ : env.funcs[l]? = some f) (other : ¬ ordinary l) : (idleEnv ordinary env).funcs[l]? = some f := by
  simp [idleEnv, List.getElem?_mapIdx, at_, other]

/-- The calls of an ordinary import are as `Operation.ofIdle` asks. -/
theorem idleCalls {ordinary : Nat → Prop} {m : Wasm.Module} {env : HostEnv Host} {l : Nat}
    {imp : Wasm.ImportDecl} {f : HostFn Host} {ends : Store Host → Prop} (refusal : ∀ a, ¬ ends (refused a))
    (imported : m.imports[l]? = some imp) (at_ : env.funcs[l]? = some f) (own : ordinary l) :
    IdleCalls m env (idleEnv ordinary env) l ends where
  returns {a a' s s' fuel} run := by
    have there := idleEnv_ordinary at_ own
    by_cases zero : a.host.closureRemaining = 0
    · refine ⟨zero, ?_⟩
      cases fuel with
      | zero => rw [execOne.eq_def] at run; cases run
      | succ fuel =>
        rw [execOne_call_eq] at run ⊢
        simpa only [Wasm.run, imported, at_, there, idleFn, zero, ↓reduceIte] using run
    · obtain ⟨vs, invoked, _⟩ := execOne_host imported there run
      simp [idleFn, zero] at invoked
  traps {a a' s fuel msg} run ended := by
    have there := idleEnv_ordinary at_ own
    by_cases zero : a.host.closureRemaining = 0
    · refine ⟨zero, ?_⟩
      cases fuel with
      | zero => rw [execOne.eq_def] at run; cases run
      | succ fuel =>
        rw [execOne_call_eq] at run ⊢
        simpa only [Wasm.run, imported, at_, there, idleFn, zero, ↓reduceIte] using run
    · have invoked := execOne_host_trap imported there run
      simp only [idleFn, zero, ↓reduceIte] at invoked
      cases invoked
      exact absurd ended (refusal a)

/-- The refusals do not change what a mode asks. -/
theorem Mode.idle {n : Wasm.Module} {env env' : HostEnv Host} {g : Nat} {R : Store Host → Store Unit → Prop}
    {cut : Store Unit → Prop} {ends : Store Host → Prop} (ordinary : Nat → Prop) (refusal : ∀ a, ¬ ends (refused a))
    (mode : Mode n env env' g R cut ends) : Mode n env (idleEnv ordinary env') g R cut ends where
  row {k hf} at_ := by
    obtain ⟨hf', there, returns, traps⟩ := mode.row at_
    by_cases own : ordinary k
    · refine ⟨_, idleEnv_ordinary there own, fun {a a' b args vs} rel run => ?_, fun {a a' b args msg} rel run ended => ?_⟩
      all_goals
        simp only [idleFn] at run
        split at run
      · exact returns rel run
      · cases run
      · exact traps rel run ended
      · cases run; exact absurd ended (refusal a)
    · exact ⟨_, idleEnv_other there own, returns, traps⟩

/-! ## 2. The state -/

/-- What the store relation says about the application. `cells` is `none` in a module without closures. -/
def AppState (K : ClosureEntry host) (linked : FwModule) (T : Table) (g : Nat) :
    Option (Nat × Nat) → Store Host → Store Unit → Prop
  | none, _, _ => True
  | some (obj, rem), a, b => Idle T g obj rem a b ∨ (CellsApart T g obj rem a b ∧ K.Active linked obj rem a b)

/-- The environment for `AppState`. -/
noncomputable def appEnv (ordinary : Nat → Prop) (env : HostEnv Host) : Option (Nat × Nat) → HostEnv Host
  | none => env
  | some _ => idleEnv ordinary env

/-- Where the two globals are: exactly when the program has a closure operation, apart from the frontier and from the
`count` globals of the program, and both 0 at the start. -/
def AppCells (K : ClosureEntry host) (linked : FwModule) (n : Wasm.Module) (ρ : Nat → Nat) (count g : Nat) :
    Option (Nat × Nat) → Prop
  | none => True
  | some (obj, rem) => K.Cells linked obj rem ∧ obj ≠ rem ∧ obj ≠ g ∧ rem ≠ g ∧
      (∀ i, i < count → ρ i ≠ obj ∧ ρ i ≠ rem) ∧
      (n.initialStore : Store Unit).globals.globals[obj]? = some (.i32 0) ∧
      (n.initialStore : Store Unit).globals.globals[rem]? = some (.i32 0)

/-- A write of the program to its own global keeps the state. -/
theorem AppState.globalSet {K : ClosureEntry host} {linked : FwModule} {T : Table} {g : Nat}
    {cells : Option (Nat × Nat)} {a : Store Host} {b : Store Unit} {i : Nat} (v : Wasm.Value)
    (alive : T.live i) (inside : i < a.globals.globals.length) (state : AppState K linked T g cells a b) :
    AppState K linked T g cells { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } } := by
  obtain _ | ⟨obj, rem⟩ := cells
  · trivial
  have apart (h : CellsApart T g obj rem a b) :
      CellsApart T g obj rem { a with globals := { globals := a.globals.globals.set i v } }
        { b with globals := { globals := b.globals.globals.set (T.global i) v } } :=
    ⟨by simpa using h.objIn, by simpa using h.remIn, h.objFront, h.remFront, h.distinct,
      fun j live lt => h.program j live (by simpa using lt)⟩
  rcases state with idle | ⟨split, active⟩
  · refine .inl ⟨apart idle.toCellsApart, idle.host, ?_⟩
    exact (List.getElem?_set_ne (idle.program i alive inside).1).trans idle.cell
  · refine .inr ⟨apart split, K.keeps active rfl rfl ?_ ?_⟩
    · exact List.getElem?_set_ne (split.program i alive inside).1
    · exact List.getElem?_set_ne (split.program i alive inside).2

/-- No application is in progress at the start. `initializeInstance_closures`, on the branch of the simulation,
gives `fresh`. -/
theorem AppState.start {K : ClosureEntry host} {art : BinaryArtifact} {hosted : HostedArtifact} {T : Table}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g count : Nat} {cells : Option (Nat × Nat)}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {am : AddrMap} {init input : TargetInit}
    {externals : ConcreteExternalImpl} {names : List Name}
    (fit : AppCells K art.linked (translated art.linked rows) T.global count g cells)
    (d : Decoded art.linked art.bytes rows decoded) (setter : FrontierSetter art.linked rows g)
    (data : art.linked.dataSegments = #[]) (related : BinaryBlocks art blocks h init.state.mem am)
    (places : SlotPlaces T names (binarySlots art))
    (fresh : (initializeInstance hosted input externals).host.closureRemaining = 0)
    (size : (initializeInstance hosted input externals).globals.globals.length = count)
    (declared : 2 * names.length ≤ count) :
    AppState K art.linked T g cells (initializeInstance hosted input externals)
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init) := by
  obtain _ | ⟨obj, rem⟩ := cells
  · trivial
  obtain ⟨_, distinct, objFront, remFront, own, objAt, remAt⟩ := fit
  have base (x : Nat) (front : x ≠ g) (slots : ∀ i, i < count → T.global i ≠ x) :
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init).globals.globals[x]? =
        ((translated art.linked rows).initialStore : Store Unit).globals.globals[x]? := by
    rw [binaryInitialStore_global _ _ _ ?_, binaryInitialStore_eq_of_blocks d setter data related]
    · exact List.getElem?_set_ne front.symm
    · refine Nat.le_of_not_lt fun small => ?_
      have half : x / 2 < (binarySlots art).length := by omega
      obtain ⟨i, at_, _, _, flag, value⟩ := places.slot (List.getElem?_eq_getElem half)
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rcases Nat.mod_two_eq_zero_or_one x with even | odd
      · exact slots (2 * i) (by omega) (by omega)
      · exact slots (2 * i + 1) (by omega) (by omega)
  have one := (base obj objFront fun i lt => (own i lt).1).trans objAt
  have two := (base rem remFront fun i lt => (own i lt).2).trans remAt
  exact .inl ⟨⟨(List.getElem?_eq_some_iff.mp one).1, (List.getElem?_eq_some_iff.mp two).1, objFront, remFront, distinct,
    fun i _ lt => own i (size ▸ lt)⟩, fresh, one⟩

/-! ## 3. The operations of one linked module -/

/-- The imports of the hosted module that the closure entry does not cover. -/
def Ordinary (K : ClosureEntry host) (art : BinaryArtifact) (hosted : HostedArtifact) (l : Nat) : Prop :=
  ∀ row, hosted.symbolic.imports[l]? = some row → ¬ K.covers (targetOf art.source row)

/-- Every operation of the linking table, for the store relation `R` together with `AppState`. -/
def OperationsAt {V : Type} (K : ClosureEntry host) (before : FwModule) (art : BinaryArtifact)
    (hosted : HostedArtifact) (c : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function) (g : Nat)
    (cells : Option (Nat × Nat)) (env : HostEnv Host) (tgt : TargetOracle)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V) (full : Store Unit → Prop)
    (ends : Store Host → Prop) : Prop :=
  let T := Linker.table before art.linked c ρ
  ∀ j l imp q, T.code j l q → hosted.adapted.wasmModule.imports[l]? = some imp →
    Operation hosted.adapted.wasmModule (translated art.linked rows)
      (appEnv (Ordinary K art hosted) env cells)
      (fun a b => Pinned (hostedServices.externals tgt) R a b ∧ AppState K art.linked T g cells a b)
      view full ends (T.shape j) l q

/-- The operations of one linked module, for the run that observes and for the run within the headroom bound. -/
def JointOperations (K : ClosureEntry host) (before : FwModule) (art : BinaryArtifact)
    (hosted : HostedArtifact) (c : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (tgt : TargetOracle) (init : TargetInit) (slots : List Name) (g : Nat)
    (cells : Option (Nat × Nat)) : Prop :=
  let n := translated art.linked rows
  let T := Linker.table before art.linked c ρ
  let start := linkedReportFinish art.linked
  let count := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
  let count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size
  OperationsAt K before art hosted c ρ rows g cells hosts.env tgt
      (Sized (HostedStoreRel n T start g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt))) count count')
      (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted ∧
    OperationsAt K before art hosted c ρ rows g cells (boundedEnv hosts.env) tgt
      (Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
        (closureDescriptors hosted.symbolic)) count count')
      (shows (observer n slots init)) (fun _ => False) (fun _ => False)

/-- Without closures the state is gone, and these are the operations of `ExternalWarmPinned`. -/
theorem JointOperations.plain {K : ClosureEntry host} {before : FwModule} {art : BinaryArtifact}
    {hosted : HostedArtifact} {c : Linker.Code} {ρ : Nat → Nat} {rows : List Wasm.Function}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit} {slots : List Name}
    (all : ∀ g, Linker.HeapStart art.linked g →
      JointOperations K before art hosted c ρ rows hosts tgt init slots g none) :
    PinnedInstanceOperationsAt before art hosted c ρ rows hosts tgt init slots ∧
      PinnedRoomOperationsWarmAt before art hosted c ρ rows hosts tgt init slots := by
  refine ⟨fun g heap _ _ _ j l imp q hit imported => ?_, fun g heap _ _ _ j l imp q hit imported => ?_⟩
  · have op := (all g heap).1 j l imp q hit imported
    exact ⟨fun rel more run => (op.returns ⟨rel, trivial⟩ more run).imp_left
      fun ⟨b, t, after, rest⟩ => ⟨b, t, after.1, rest⟩, fun rel => op.traps ⟨rel, trivial⟩⟩
  · have op := (all g heap).2 j l imp q hit imported
    exact ⟨fun rel more run => (op.returns ⟨rel, trivial⟩ more run).imp_left
      fun ⟨b, t, after, rest⟩ => ⟨b, t, after.1, rest⟩, fun rel => op.traps ⟨rel, trivial⟩⟩

/-! ## 4. The fact about hosted runs -/

/-- **Not proved.** A hosted run of an accepted program calls an import other than the match and the projections of a
closure only when no application is in progress. `s` is any state that the run reaches, and `l` is the import that
it calls next.

The lowering puts all projections directly behind the match, and the match counts them, so this should hold for
every legal start. `Accepted` admits no closure, so here the statement says nothing yet. It is needed for the wide
ownership check (`WideAccepted`, on the branch of the simulation), and the proof for that check replaces this
definition. The laws of the source host are there for a proof by the simulation. A proof from the shape of the
code can ignore them. -/
def HostedIdle : Prop :=
  ∀ {mod : Spec.Module} {entries : Array Name} {entry : Name} {src : Spec.ExternalOracle .bits32}
    {tgt : TargetOracle} (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry),
    Accepted mod entry → entry ∈ entries → Spec.ExternalOracle.Admissible mod src →
    let rel := MemRel true (ClosureTables.ofModule h.artifact.symbolic)
    OracleRel mod rel src tgt →
    ∀ {input : SourceInput} {init : TargetInit},
    LegalInput mod entry (instanceSlots h.artifact) src rel HostedAbiMatches h.abi input →
    RelatedStart rel h input init →
    ∀ {hosts : FirTalos.Concrete.ResolvedHosts} {f : Wasm.Function},
    resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hosts →
    h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some f →
    ∀ {i : Nat} {s : StructuredWasmState Host} {t : Locals} {l : Nat} {rest : Wasm.Program} {row : Fir.Wasm.Import},
    atTime (returnMachine (readInstance h.artifact init) (hostedServices.trap tgt) h.artifact.adapted.wasmModule
        hosts.env)
      (entryFrame (initializeInstance h.artifact init (hostedServices.externals tgt)) f init) i = .inr s →
    s.control = .running t (.call l :: rest) →
    h.artifact.symbolic.imports[l]? = some row →
    (∀ op, row.key = .runtime op → ¬ FirTalos.Binary.HelperStays.ClosureOps op) →
    s.store.host.closureRemaining = 0

end FirTalos.Linking.Joint
