module

public import FirTalos.Binary.ClosureAppState
public import FirTalos.Binary.ClosurePlacement
public import FirTalos.Binary.JointHelpers

/-!
# The closure operations beside the table

The match and the projections of a closure share state. The lowering puts all
projections directly behind the match. So an ordinary helper runs only when no
application is in progress, and it has to keep nothing else.

`HelperStore.idle` and `Operation.ofIdle` let ordinary helpers assume that
the application is idle. `ClosureEntry` gives the obligations for the two
operations that change the application. `closurePairCells` locates their
globals even with cached constants.

`ClosureEntry.pair` in `ClosureEntry.lean` supplies the two operations for
both execution modes. It uses `closurePair_take_operation` for misses and
persistent, exclusive and shared hits. It uses `closurePair_project_operation`
through the last projection, including recycling an exclusive closure.
The whole-program composition in `JointContract.lean` remains open.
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
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)


/-- The two globals of the application in progress, apart from the frontier
and from the globals of the program. -/
structure CellsApart (T : Table) (g obj rem : Nat) (a : Store Host) (b : Store Unit) : Prop where
  objIn : obj < b.globals.globals.length
  remIn : rem < b.globals.globals.length
  objFront : obj ≠ g
  remFront : rem ≠ g
  distinct : obj ≠ rem
  program : ∀ i, T.live i → i < a.globals.globals.length → T.global i ≠ obj ∧ T.global i ≠ rem

structure Idle (T : Table) (g obj rem : Nat) (a : Store Host) (b : Store Unit) : Prop
    extends CellsApart T g obj rem a b where
  host : a.host.closureRemaining = 0
  cell : b.globals.globals[obj]? = some (.i32 0)

/-- No step of an ordinary helper can leave the idle state: it keeps the globals
other than the frontier and the application of the host. -/
theorem Idle.next {T : Table} {g obj rem : Nat} {a a' : Store Host} {b b' : Store Unit}
    (idle : Idle T g obj rem a b) (host : a'.host.closureRemaining = a.host.closureRemaining)
    (program : a'.globals = a.globals)
    (len : b'.globals.globals.length = b.globals.globals.length)
    (same : ∀ j, j ≠ g → b'.globals.globals[j]? = b.globals.globals[j]?) :
    Idle T g obj rem a' b' where
  objIn := len ▸ idle.objIn
  remIn := len ▸ idle.remIn
  objFront := idle.objFront
  remFront := idle.remFront
  distinct := idle.distinct
  program i alive lt := idle.program i alive (by rw [← program]; exact lt)
  host := host.trans idle.host
  cell := (same obj idle.objFront).trans idle.cell

/-- The free frame: every capability for `R` is one for `R` in the idle state. -/
theorem HelperStore.idle {V : Type} {tgt : TargetOracle} {n : Wasm.Module} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop} (T : Table) (obj rem : Nat)
    (store : HelperStore tgt n start g dispatch descriptors R view full ends) :
    HelperStore tgt n start g dispatch descriptors
      (fun a b => R a b ∧ Idle T g obj rem a b) view full ends where
  pinned r := store.pinned r.1
  clean r := store.clean r.1
  dispatched r := store.dispatched r.1
  exhausted := store.exhausted
  silent r h := ⟨store.silent r.1 h, r.2.next rfl rfl rfl fun _ _ => rfl⟩
  reading := {
    store := fun r => store.reading.store r.1
    clear := fun r => ⟨store.reading.clear r.1, r.2.next rfl rfl rfl fun _ _ => rfl⟩
    refusal := store.reading.refusal }
  writing := {
    store := fun r => store.writing.store r.1
    clear := fun r => ⟨store.writing.clear r.1, r.2.next rfl rfl rfl fun _ _ => rfl⟩
    refusal := store.writing.refusal
    base := store.writing.base
    replace := fun r quiet after =>
      ⟨store.writing.replace r.1 quiet after, r.2.next rfl rfl rfl fun _ _ => rfl⟩ }
  allocating := {
    store := fun r => store.allocating.store r.1
    startBase := store.allocating.startBase
    startLe := fun r => store.allocating.startLe r.1
    releasedAbove := fun r => store.allocating.releasedAbove r.1
    frontier := fun r => store.allocating.frontier r.1
    pageAlign := fun r => store.allocating.pageAlign r.1
    zeroTail := fun r => store.allocating.zeroTail r.1
    cap := fun r => store.allocating.cap r.1
    clear := fun r => ⟨store.allocating.clear r.1, r.2.next rfl rfl rfl fun _ _ => rfl⟩
    keep := fun r h1 h2 h3 h4 h5 h6 h7 h8 len same low =>
      ⟨store.allocating.keep r.1 h1 h2 h3 h4 h5 h6 h7 h8 len same low, r.2.next rfl rfl len same⟩
    oom := fun r => store.allocating.oom r.1
    endsIsOom := store.allocating.endsIsOom }
  viewLow := store.viewLow
  viewGrow r := store.viewGrow r.1

/-- `env'` is `env` with a trap at the calls of `k` during an application. This
trap is not for lack of memory. The runs of a compiled program never see it. -/
structure IdleCalls (m : Wasm.Module) (env env' : HostEnv Host) (k : Nat) (ends : Store Host → Prop) : Prop where
  returns : ∀ {a a' s s' fuel}, execOne fuel m a s (.call k) env' = .Fallthrough a' s' →
    a.host.closureRemaining = 0 ∧ execOne fuel m a s (.call k) env = .Fallthrough a' s'
  traps : ∀ {a a' s fuel msg}, execOne fuel m a s (.call k) env' = .Trap a' msg → ends a' →
    a.host.closureRemaining = 0 ∧ execOne fuel m a s (.call k) env = .Trap a' msg

/-- An operation that is right in the idle state is right in every state. -/
theorem Operation.ofIdle {V : Type} {m n : Wasm.Module} {env env' : HostEnv Host}
    {R I A : Store Host → Store Unit → Prop} {view : Store Unit → V} {full : Store Unit → Prop}
    {ends : Store Host → Prop} {z : Shape} {k : Nat} {q : Program}
    (calls : IdleCalls m env env' k ends)
    (active : ∀ {a b}, A a b → a.host.closureRemaining ≠ 0)
    (op : Operation m n env (fun a b => R a b ∧ I a b) view full ends z k q) :
    Operation m n env' (fun a b => R a b ∧ (I a b ∨ A a b)) view full ends z k q where
  returns rel more run := by
    obtain ⟨zero, run⟩ := calls.returns run
    have idle := rel.2.resolve_right fun busy => active busy zero
    rcases op.returns ⟨rel.1, idle⟩ more run with ⟨b', t', after, more', walk⟩ | out
    · exact .inl ⟨b', t', ⟨after.1, .inl after.2⟩, more', walk⟩
    · exact .inr out
  traps rel more run ended := by
    obtain ⟨zero, run⟩ := calls.traps run ended
    exact op.traps ⟨rel.1, rel.2.resolve_right fun busy => active busy zero⟩ more run ended

/-- The entry of the closure operations. There is one for both, since the match
makes the state that the projections use. A projection can also release.

`make` lists the helper only. The function that starts an application retains
captures by runtime operations, which a later step of the linker rewrites. So
`operates` has to find it in `art.linked`, from `Site.compiled`. -/
structure ClosureEntry (host : TableHost) where
  covers : CallTarget → Prop
  runtime : ∀ {t}, covers t → ∃ op, t = .runtime op ∧ ¬ (NonAllocatingOps op ∨ AllocatingOps op) ∧ ¬ IsCacheSet op
  make : Make
  free : ∀ {source t p fs}, make source t p fs → ∀ f ∈ fs, Linker.Free f.name
  falls : ∀ {source t p fs}, make source t p fs → Linker.Falls p ∧ p ≠ []
  installed : HelperInstalled covers make
  /-- The places of the two globals in a linked module. -/
  Cells : FwModule → Nat → Nat → Prop
  /-- An application in progress: the snapshot of the host, both globals, and
  the captures that the projections still read. -/
  Active : FwModule → Nat → Nat → Store Host → Store Unit → Prop
  busy : ∀ {linked obj rem a b}, Active linked obj rem a b → a.host.closureRemaining ≠ 0
  /-- The program can only write its own globals in between. -/
  keeps : ∀ {linked obj rem a a' b b'}, Active linked obj rem a b → a'.host = a.host → b'.mem = b.mem →
    b'.globals.globals[obj]? = b.globals.globals[obj]? →
    b'.globals.globals[rem]? = b.globals.globals[rem]? → Active linked obj rem a' b'
  /-- Where the linker puts the two globals. -/
  cells : ∀ {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts},
    Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts →
    (∃ row ∈ art.source.imports, covers (targetOf art.source row)) →
    ∃ obj rem, Cells art.linked obj rem ∧ obj ≠ rem ∧ obj ≠ g ∧ rem ≠ g ∧
      (∀ i, i < art.source.cacheGlobalCount → ρ i ≠ obj ∧ ρ i ≠ rem) ∧
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[obj]? = some (.i32 0) ∧
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[rem]? = some (.i32 0)
  /-- Both operations, each from every state. In the wrong state the host traps. -/
  operates : ∀ {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts},
    Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts →
    ∀ {l : Nat} {row : Fir.Wasm.Import} {imp : Wasm.ImportDecl},
      hosted.symbolic.imports[l]? = some row → hosted.adapted.wasmModule.imports[l]? = some imp →
      let t := targetOf art.source row
      covers t →
      ∀ {fs : List FwFunction}, make (prepare art.source) t (c t) fs →
        (∀ u ∈ fs, (∃ h ∈ art.linked.functions, h.name = u.name) →
          ∃ h ∈ art.linked.functions, Moved ρ u h) →
      let n := translated art.linked rows
      let T := Linker.table before art.linked c ρ
      let tables := ClosureTables.ofModule hosted.symbolic
      ∀ {j q}, T.code j l q → ∀ {obj rem : Nat}, Cells art.linked obj rem →
      ∀ {V : Type} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
        {full cut : Store Unit → Prop} {ends : Store Host → Prop} {env' : HostEnv Host},
        HelperStore (typedTarget mod tables (host tables.descriptors mod)) n (linkedReportFinish art.linked) g
          (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) R view full ends →
        (∀ {a b} app left globals, R a b → CellsApart T g obj rem a b →
          globals.length = b.globals.globals.length →
          (∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) →
          R { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
            { b with globals := { globals := globals } }) →
        let State := fun a b => R a b ∧ (Idle T g obj rem a b ∨
          (CellsApart T g obj rem a b ∧ Active art.linked obj rem a b))
        Mode n hosts.env env' g State cut ends →
        Operation hosted.adapted.wasmModule n env' State view cut ends (T.shape j) l q

def ClosureEntry.none (host : TableHost) : ClosureEntry host where
  covers _ := False
  Cells _ _ _ := False
  runtime h := h.elim
  make _ _ _ _ := False
  free h := h.elim
  falls h := h.elim
  installed := (HelperEntry.empty tablePrimitives host).installed
  Active _ _ _ _ _ := False
  busy h := h.elim
  keeps h := h.elim
  cells := fun _ ⟨_, _, h⟩ => h.elim
  operates := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim

/-! ## The parts that are proved -/

section Known
open Fir.Wasm.Emit.BinaryNames (reference)
open FirTalos.Binary.HelperStays

/-- The calls that the closure entry owns. -/
def ClosureCall (t : CallTarget) : Prop := ∃ op, t = .runtime op ∧ ClosureOps op

def closureMake : Make := fun source t p fs =>
  ∃ op f gs, t = .runtime op ∧ ClosureMaker source op p f ∧ gs = [] ∧ fs = f :: gs

private theorem start_of_order {policy : ResidentLinker.Policy} {source p s : FwModule}
    {d : ResidentPanicReport.Descriptor} {config : ResidentPanicReport.Config} (order : AllocatorOrder policy)
    (install : ResidentPanicReport.installFunctions config source = .ok (p, d))
    (front : Linker.Front { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s) :
    AllocReady source policy.steps.toList s :=
  allocReady_start (policy := policy) order.before install front

theorem closure_start {entries : Array Name} {art : BinaryArtifact} {p s : FwModule}
    {d : ResidentPanicReport.Descriptor}
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes } (prepare art.source) = .ok (p, d))
    (front : Linker.Front (Linker.artifactFrontPolicy art entries) p s) :
    AllocReady (prepare art.source) (Linker.artifactFrontPolicy art entries).steps.toList s := by
  have h := start_of_order
    (closed_before_allocator (prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)) install front
  exact h

/-- **The placement of both operations fills `installed`.** -/
def closureInstalled : HelperInstalled ClosureCall closureMake :=
  .of_known (G := ClosureMaker) (D := ClosureOps) (I := AllocReady) (fun _ gs => gs = [])
    allocReady_invariant
    (fun _ install front => closure_start install front)
    (fun source s _ => closureOps_knownUnder source s)
    (fun _ => ⟨[], rfl⟩) (by rintro _ _ _ rfl _ _ mem; cases mem)

theorem closureMake_free {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (own : ClosureCall t) (made : closureMake source t p fs) : ∀ f ∈ fs, Linker.Free f.name := by
  obtain ⟨op, rfl, cls⟩ := own
  obtain ⟨_, f, _, eq, made, rfl, rfl⟩ := made
  cases eq
  intro g mem
  cases List.mem_singleton.mp mem
  exact closureOps_free op p f cls made

theorem closureMake_falls {source : FwModule} {t : CallTarget} {p : List Ins} {fs : List FwFunction}
    (made : closureMake source t p fs) : Linker.Falls p ∧ p ≠ [] := by
  obtain ⟨op, f, _, _, made, _, _⟩ := made
  have : p = [.call (.declaration f.name)] := made.elim closureProj_calls closureMatch_calls
  subst this
  simp [Linker.Falls, Linker.flows, Linker.flowsOne]

/-- The hosted relation has the capability that `operates` asks for. -/
theorem hostedStoreRel_application {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {low : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {obj rem : Nat}
    {a : Store Host} {b : Store Unit} (app : Option ClosureApplication) (left : Nat) (globals : List Value)
    (rel : HostedStoreRel n T start g world0 dispatch descriptors low a b)
    (cells : CellsApart T g obj rem a b)
    (same : ∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) :
    HostedStoreRel n T start g world0 dispatch descriptors low
      { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
      { b with globals := { globals := globals } } := by
  have step := hostedStoreRel_setClosureGlobals rel (same g cells.objFront.symm cells.remFront.symm)
    fun i alive lt => same _ (cells.program i alive lt).1 (cells.program i alive lt).2
  exact { step with
    store := ⟨step.store.memory, step.store.lists, step.store.frontier⟩
    noFailure := rel.noFailure }

/-- `Active` for a persistent closure. Both sides count the projections that are still to come. -/
def PersistentActive (_ : FwModule) (obj rem : Nat) (a : Store Host) (b : Store Unit) : Prop :=
  ActivePersistentClosureApp obj rem a b ∧ a.host.closureRemaining ≠ 0 ∧
    b.globals.globals[rem]? = some (.i32 (UInt32.ofNat a.host.closureRemaining))

theorem PersistentActive.keeps {linked : FwModule} {obj rem : Nat} {a a' : Store Host} {b b' : Store Unit}
    (h : PersistentActive linked obj rem a b) (host : a'.host = a.host)
    (one : b'.globals.globals[obj]? = b.globals.globals[obj]?)
    (two : b'.globals.globals[rem]? = b.globals.globals[rem]?) : PersistentActive linked obj rem a' b' := by
  obtain ⟨⟨app, bits, left, md, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, busy, count⟩ := h
  unfold PersistentActive ActivePersistentClosureApp ClosureJustified ClosureFine at *
  rw [host, one, two]
  exact ⟨⟨app, bits, left, md, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, busy, count⟩

end Known

end FirTalos.Linking.Joint
