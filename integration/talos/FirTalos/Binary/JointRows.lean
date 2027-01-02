module

public import FirTalos.Binary.JointState
public import FirTalos.Binary.JointReserved
public import FirTalos.Binary.ExternalWarmPlaced
import all FirTalos.Binary.ExternalImport
import all FirTalos.Binary.ExternalWarmRuns
import all FirTalos.Binary.HostedStoreStart

/-!
# The operations of a whole table

`table_placed` gives one placement of a compiled binary for the core operations, the caches, the helpers of an
entry `E` and the closure operations of an entry `K`. `jointOperations` gives every operation for that placement.

A call that both entries cover belongs to `K`. Every other call is ordinary, so its operation is needed only when
no application is in progress. The floor of the caches starts with another value than the two globals of the
application, so it is not one of them (`AppCells`).

`Runs` has what the operations need from a store relation. Both runs give it: `runs_observing` and `runs_bounded`.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.GenericTargetMachine FirTalos.ExecSteps
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.Endless
open FirTalos.Resident.Reuse Headroom
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Symbol (binaryName)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentLinker (callSiteRewritesForStep)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction)
open private target_of_external_slot from FirTalos.Binary.ExternalImport
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart
open private Reading.pinned Writing.pinned Allocating.pinned from FirTalos.Binary.ExternalWarmRuns

variable {prims : Primitives} {host : TableHost}

/-! ## 1. One family out of the two entries -/

/-- The same family for fewer calls. -/
def HelperInstalled.restrict {A B : CallTarget → Prop} {make : Make} (x : HelperInstalled A make)
    (less : ∀ t, B t → A t) : HelperInstalled B make :=
  { x with
    batch := fun source t own => x.batch source t (less t own)
    finish := fun source t p fs z own => x.finish source t p fs z (less t own) }

/-- The calls of `E` that are left: those of `K` and the writes of the caches have their own code. -/
def Rest (E : HelperEntry prims host) (K : ClosureEntry host) (t : CallTarget) : Prop :=
  E.owns t ∧ ¬ K.covers t ∧ ∀ op, t = .runtime op → ResidentCache.isCacheSet op = false

/-- The calls whose code the table gives. -/
def TableOwn (E : HelperEntry prims host) (K : ClosureEntry host) (t : CallTarget) : Prop :=
  K.covers t ∨ Rest E K t

def tableMake (E : HelperEntry prims host) (K : ClosureEntry host) : Make :=
  Make.either K.covers (Rest E K) K.make E.make

def tableInstalled (E : HelperEntry prims host) (K : ClosureEntry host) :
    HelperInstalled (TableOwn E K) (tableMake E K) :=
  K.installed.union (E.installed.restrict fun _ h => h.1)

theorem cacheSet_iff {op : RuntimeOp} : ResidentCache.isCacheSet op = true ↔ IsCacheSet op := by
  constructor
  · intro h; cases op <;> first | exact ⟨_, _, rfl⟩ | cases h
  · rintro ⟨_, _, rfl⟩; rfl

variable {mod : Spec.Module} {entries : Array Name} {entry : Name} {art : BinaryArtifact} {hosted : HostedArtifact}
  {before p s : FwModule} {d : ResidentPanicReport.Descriptor} {c : Linker.Code} {ρ : Nat → Nat} {g₀ g : Nat}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
  {E : HelperEntry prims host} {K : ClosureEntry host}

/-- Core, caches and the whole table at one placement. -/
theorem table_placed (E : HelperEntry prims host) (K : ClosureEntry host) {program : ImpureProgram}
    (compiled : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g ∧
      TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ ∧ FloorStarts art.linked c := by
  refine compiled_table (tableInstalled E K) ?_ ?_ compiled
  · rintro op (own | own)
    · obtain ⟨_, eq, _, other⟩ := K.runtime own
      cases eq
      exact Bool.eq_false_iff.mpr fun h => other (cacheSet_iff.mp h)
    · exact own.2.2 op rfl
  · rintro source t p fs _ (⟨_, made⟩ | ⟨_, made⟩)
    · exact K.free made
    · exact E.free made

theorem TablePlaced.falls (table : TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ)
    {t : CallTarget} (own : TableOwn E K t) : Linker.Falls (c t) ∧ c t ≠ [] := by
  rcases table t own with same | ⟨fs, ⟨_, made⟩ | ⟨_, made⟩, _⟩
  · rw [same]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
  · exact K.falls made
  · exact E.falls made

/-! ## 2. The rows of the imports -/

/-- Core operations and writes of a cache, as `ImportsCovered` has them. -/
abbrev CoreRow (row : Fir.Wasm.Import) : Prop := ∃ op, row.key = .runtime op ∧ WarmFamily op

theorem row_target {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (base : before.imports = (prepare art.source).imports) {l : Nat} {row : Fir.Wasm.Import}
    (at_ : art.source.imports[l]? = some row) {t : CallTarget} (index : FirTalos.callIndex? before t = some l) :
    t = targetOf art.source row := by
  unfold targetOf
  cases key : row.key with
  | external n =>
    refine target_of_external_slot (m := before) ?_ index
    have := compiled_prepared_external_import_index compiled at_ key
    unfold FirTalos.findImportTarget? at this ⊢
    rw [base]; exact this
  | runtime op =>
    refine target_operation ?_ index
    simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, base]
    exact compiled_prepared_runtime_import_index compiled at_ key

/-- A row that is neither core nor a call of `K` belongs to the rest of the table. -/
theorem rest_of_row {row : Fir.Wasm.Import} (covered : E.covers mod (targetOf art.source row))
    (core : ¬ CoreRow row) (other : ¬ K.covers (targetOf art.source row)) : Rest E K (targetOf art.source row) := by
  refine ⟨E.owned covered, other, fun op eq => Bool.eq_false_iff.mpr fun h => core ?_⟩
  unfold targetOf at eq
  split at eq
  · cases eq
  · next op' key =>
    refine ⟨op', key, .inr ?_⟩
    cases eq
    cases op' <;> first | exact ⟨_, _, rfl⟩ | cases h

/-- What the imports of a covered program give. -/
theorem import_kinds (imports : RowsCovered (fun m t => E.covers m t ∨ K.covers t) mod before art.source)
    {row : Fir.Wasm.Import} (mem : row ∈ art.source.imports) (called : Called before art.source row) :
    K.covers (targetOf art.source row) ∨ ¬ K.covers (targetOf art.source row) ∧
      (CoreRow row ∨ ¬ CoreRow row ∧ E.covers mod (targetOf art.source row)) := by
  by_cases closure : K.covers (targetOf art.source row)
  · exact .inl closure
  refine .inr ⟨closure, ?_⟩
  by_cases core : CoreRow row
  · exact .inl core
  exact .inr ⟨core, (imports row mem called).elim (fun h => absurd h core) (·.resolve_right closure)⟩

theorem table_falls {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (base : before.imports = (prepare art.source).imports)
    (imports : RowsCovered (fun m t => E.covers m t ∨ K.covers t) mod before art.source)
    (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (table : TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ) :
    ∀ f ∈ before.functions, ∀ t ∈ Linker.targets f.body, ∀ k, FirTalos.callIndex? before t = some k → k < before.imports.size → Linker.Falls (c t) ∧ c t ≠ [] := by
  intro f inF t called k index inside
  have small : k < art.source.imports.size := by
    rw [base, Renaming.prepare_eq, Renaming.renMod_eq] at inside
    simpa using inside
  have at_ := Array.getElem?_eq_getElem small
  obtain rfl := row_target compiled base at_ index
  rcases import_kinds imports (Array.getElem_mem small) ⟨f, inF, called⟩ with own | ⟨other, ⟨op, key, one⟩ | ⟨core, covered⟩⟩
  · exact table.falls (.inl own)
  · have eq : targetOf art.source art.source.imports[k] = .runtime (Renaming.renOp (reference art.source) op) := by
      simp only [targetOf, key]
    rw [eq]
    rcases one.rename (reference art.source) with core | cache
    · exact placed.falls _ core
    rcases placed.caches _ cache with same | ⟨f, ⟨_, _, _, _, _, _, _, code⟩, _⟩
    · rw [same]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
    · rw [code]; exact ⟨by simp [Linker.Falls, Linker.flows, Linker.flowsOne], by simp⟩
  · exact table.falls (.inr (rest_of_row covered core other))

/-- The linked module has no import, so a call that the linked code still makes is not the call of an import. -/
theorem not_kept {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (dec : Decoded art.linked art.bytes rows decoded) (base : before.imports = (prepare art.source).imports)
    {j l : Nat} {q : Wasm.Program} {row : Fir.Wasm.Import} (at_ : art.source.imports[l]? = some row)
    (absent : ∀ n, row.key = .external n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (hit : (Linker.table before art.linked c ρ).code j l q) :
    c (targetOf art.source row) ≠ [.call (targetOf art.source row)] := by
  intro same
  cases key : row.key with
  | external n =>
    simp only [targetOf, key] at same
    obtain ⟨i, _, index⟩ := compiled_prepared_external_call_hit_at compiled base at_ key hit same
    obtain ⟨_, _, _, mem, name, _⟩ := decoded_func_of_callIndex dec index
    exact absent n key _ mem name
  | runtime op =>
    simp only [targetOf, key] at same
    have index : FirTalos.callIndex? before (.runtime (Renaming.renOp (reference art.source) op)) = some l := by
      simp only [FirTalos.callIndex?, FirTalos.findImportTarget?, base]
      exact compiled_prepared_runtime_import_index compiled at_ key
    obtain ⟨_, _, _, _, bad, _⟩ := operation_hit (G := fun _ _ _ => False)
      (D := fun op' => op' = Renaming.renOp (reference art.source) op) (decoded_rows dec) dec.closed
      (fun _ eq => .inl (by rw [eq]; exact same)) rfl (fun _ _ h => h.elim) index hit
    exact bad

/-- The callers of a call of `E` do not have its scratch locals. -/
theorem table_callers {R : FwModule} (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (routed : CachedExport.route (prepare art.source) (entries.map binaryName) = .ok R)
    (kept : KeepsRouted art entries R) {row : Fir.Wasm.Import} (mem : row ∈ art.source.imports)
    (core : ¬ CoreRow row)
    (notPanic : ∀ n, row.key = .external n → ResidentPanicReport.isPanicImport row = false) :
    ∀ f ∈ R.functions, targetOf art.source row ∈ Linker.targets f.body →
      LocalsApart (E.scratch (targetOf art.source row)) f := by
  intro f inside calls
  have one {v : FVarId} (scratch : v ∈ E.scratch (targetOf art.source row)) :
      (∀ e ∈ f.params, e.1 ≠ v) ∧ ∀ e ∈ f.locals, e.1 ≠ v := by
    obtain ⟨st, step, r, rw_, target, local_⟩ := E.reserved scratch art entries
    cases key : row.key with
    | external n =>
      simp only [targetOf, key] at target calls
      exact callers_apart compiled routed kept ⟨row, mem, key, notPanic n key⟩ step rw_ target local_ inside calls
    | runtime op =>
      simp only [targetOf, key] at target
      rcases rewrite_late step rw_ with tag | ⟨_, _, late, _⟩
      · refine absurd ⟨op, key, .inl (.inl ?_)⟩ core
        rw [target] at tag
        cases op <;> cases tag
        exact .inl (.inl rfl)
      · rw [target] at late; cases late
  exact ⟨fun e at_ bad => (one bad).1 e at_ rfl, fun e at_ bad => (one bad).2 e at_ rfl⟩

/-! ## 3. What a run gives -/

/-- The start of the global `x`, if it is a floor. -/
def Marked (n : Wasm.Module) (x : Nat) : Prop :=
  ∃ v : UInt32, v ≠ 0 ∧ (n.initialStore : Store Unit).globals.globals[x]? = some (.i32 v)

theorem FloorStarts.marked (starts : FloorStarts art.linked c) {h : FwFunction} {name : Name} {kind : AbiKind}
    {x ordinal : Nat} (mem : h ∈ art.linked.functions)
    (made : cacheSetFunction ordinal (.cacheSet name kind) (some x) = .ok h)
    (calls : c (.runtime (.cacheSet name kind)) = [.call (.declaration h.name)]) :
    Marked (translated art.linked rows) x := by
  obtain ⟨v, ne, le, at_⟩ := starts mem made calls
  refine ⟨v, ne, ?_⟩
  rw [← Array.getElem?_toList] at at_
  simp only [Wasm.Module.initialStore, translated, globalDecls, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simpa using le)]
  simp [List.getElem?_map, at_, globalValue]

/-- The ordinary operations need this of the relation `Q`. -/
structure Kit {V : Type} (mod : Spec.Module) (host : TableHost) (art : BinaryArtifact)
    (hosted : HostedArtifact) (ρ : Nat → Nat) (rows : List Wasm.Function) (g : Nat) (env env' : HostEnv Host)
    (Q : Store Host → Store Unit → Prop) (view : Store Unit → V) (full cut : Store Unit → Prop)
    (ends : Store Host → Prop) : Prop where
  store : HelperStore (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)) (translated art.linked rows)
    (linkedReportFinish art.linked) g (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) Q view full ends
  mode : Mode (translated art.linked rows) env env' g Q cut ends
  callbacks : AllocOpCallbacks { art with source := hosted.symbolic } hosted.adapted.wasmModule (translated art.linked rows)
    env env' Q view cut ends (linkedReportFinish art.linked) g
  lift : ∀ {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env Q view cut ends z k q →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends z k q
  cacheLift : ∀ {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env Q view cut HostedExhausted z k q →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends z k q
  recording : Recording Q
  floating : ∀ x, x < art.linked.cacheGlobalKinds.size + art.linked.globals.size → x ≠ g →
    (∀ i, i < (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length → ρ i ≠ x) →
    Marked (translated art.linked rows) x → Floating Q (some x)
  low : ∀ {a b}, Q a b → heapBase ≤ a.host.runtime.heap.heapCursor

/-- One of the two runs. The laws of the run hold for every relation that is stronger than `P`. -/
structure Runs {V : Type} (mod : Spec.Module) (host : TableHost) (art : BinaryArtifact)
    (hosted : HostedArtifact) (ρ : Nat → Nat) (rows : List Wasm.Function) (g : Nat) (T : Table) (env env' : HostEnv Host)
    (P : Store Host → Store Unit → Prop) (view : Store Unit → V) (full cut : Store Unit → Prop)
    (ends : Store Host → Prop) : Prop extends Kit mod host art hosted ρ rows g env env' P view full cut ends where
  stronger : ∀ {Q : Store Host → Store Unit → Prop}, (∀ {a b}, Q a b → P a b) →
    Allocating (translated art.linked rows) Q view full ends (linkedReportFinish art.linked) g →
    AllocOpCallbacks { art with source := hosted.symbolic } hosted.adapted.wasmModule (translated art.linked rows)
      env env' Q view cut ends (linkedReportFinish art.linked) g
  lifts : ∀ {Q : Store Host → Store Unit → Prop} {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env Q view cut ends z k q →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends z k q
  cacheLifts : ∀ {Q : Store Host → Store Unit → Prop} {z k imp q}, hosted.adapted.wasmModule.imports[k]? = some imp →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env Q view cut HostedExhausted z k q →
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends z k q
  application : ∀ {obj rem a b} app left globals, P a b → CellsApart T g obj rem a b →
    globals.length = b.globals.globals.length →
    (∀ x, x ≠ obj → x ≠ rem → globals[x]? = b.globals.globals[x]?) →
    P { a with host := { a.host with closureApplication? := app, closureRemaining := left } }
      { b with globals := { globals := globals } }

theorem Mode.mono {n : Wasm.Module} {env env' : HostEnv Host} {R Q : Store Host → Store Unit → Prop}
    {cut : Store Unit → Prop} {ends : Store Host → Prop} (mode : Mode n env env' g R cut ends)
    (less : ∀ {a b}, Q a b → R a b) : Mode n env env' g Q cut ends where
  row at_ := by
    obtain ⟨hf, there, returns, traps⟩ := mode.row at_
    exact ⟨hf, there, fun rel => returns (less rel), fun rel => traps (less rel)⟩
  cutOom r r' := mode.cutOom (less r) (less r')

section
variable {V : Type} {T : Table} {env env' : HostEnv Host} {P Q : Store Host → Store Unit → Prop}
  {view : Store Unit → V} {full cut : Store Unit → Prop} {ends : Store Host → Prop}

/-- The capabilities stay in the idle state. The floor is not the global of the object, since they start with
different values. -/
theorem Runs.idle (runs : Runs mod host art hosted ρ rows g T env env' P view full cut ends) {obj rem : Nat}
    (cell : ((translated art.linked rows).initialStore : Store Unit).globals.globals[obj]? = some (.i32 0)) :
    Kit mod host art hosted ρ rows g env env' (fun a b => P a b ∧ Idle T g obj rem a b) view full cut ends where
  store := runs.store.idle T obj rem
  mode := runs.mode.mono (·.1)
  callbacks := runs.stronger (·.1) (runs.store.idle T obj rem).allocating
  lift := runs.lifts
  cacheLift := runs.cacheLifts
  recording record r := ⟨runs.recording record r.1, r.2.next rfl rfl rfl fun _ _ => rfl⟩
  floating x inside front slots marked := by
    have base := runs.floating x inside front slots marked
    refine ⟨fun y is _ _ r => base.1 y is r.1, fun {a b} v r => ⟨base.2 v r.1, ?_⟩⟩
    have ne : x ≠ obj := by
      rintro rfl
      obtain ⟨w, nonzero, start⟩ := marked
      rw [cell] at start
      cases start; exact nonzero rfl
    exact {
      objIn := by simpa [withFloor] using r.2.objIn
      remIn := by simpa [withFloor] using r.2.remIn
      objFront := r.2.objFront
      remFront := r.2.remFront
      distinct := r.2.distinct
      program := r.2.program
      host := r.2.host
      cell := (List.getElem?_set_ne ne).trans r.2.cell }
  low r := runs.low r.1

/-! ## 4. One row -/

/-- A core operation or a write of a cache. This is `runtime_operationAt`, where the floor may also use its start. -/
theorem core_row (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (clean : Linker.GetTagCallersClean before) (starts : FloorStarts art.linked c)
    (kit : Kit mod host art hosted ρ rows g hosts.env env' Q view full cut ends) {j l : Nat} {imp : Wasm.ImportDecl}
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp) {row : Fir.Wasm.Import}
    (at_ : hosted.symbolic.imports[l]? = some row) {op : RuntimeOp} (key : row.key = .runtime op) (one : WarmFamily op) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends
      ((Linker.table before art.linked c ρ).shape j) l q := by
  have target := site.imports.index site.compiled at_ key
  rcases one with core | ⟨name, kind, rfl⟩
  · have spec := ExternalResolve.runtimeCoreSpecAt site.compiled site.placed.non site.placed.alloc core hit target clean
    have valid := FirTalos.DecrementPass.valid_of_adapt hosted.adaptedFromSource
    have exports := CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ site.compiled
    have setter : ResidentAllocator.setFrontierName ∈ art.linked.exports := by
      rw [exports.2.2.1]
      simp [ResidentLinker.allocatorExports]
    exact operation_of_coreOpSpec_poly (art := { art with source := hosted.symbolic }) (hosted := hosted)
      (d := site.bytes) (hSame := rfl) (hTables := site.imports.tables) (resolved := site.resolved)
      (hStart := site.frontier) (hExported := setter)
      (hShipped := by rw [site.imports.descriptors]; exact compiled_ships site.compiled)
      (hBase := by show heapBase ≤ linkedReportFinish art.linked; rw [site.frontier.finish]; decide)
      kit.store.reading kit.store.writing (fun r => (kit.store.dispatched r).1) (fun r => (kit.store.dispatched r).2)
      kit.lift kit.callbacks imported at_ key
      (coreOpSpec_routed valid at_ key site.imports.dispatch site.imports.descriptors site.imports.agree spec)
  · obtain ⟨hf, reuse, at', _, results, _⟩ := host_runtime_at_strict site.resolved imported at_ key
    obtain rfl : hf = cacheSetFn name kind := by
      simp only [reusingFn?, hostFn?, reuseStep?] at reuse
      split at reuse
      · simpa using reuse.symm
      · cases reuse
    have single : imp.results.length = 1 := by simpa [RuntimeOp.signature] using results
    apply kit.cacheLift imported
    cases object : kind.isObjectLike with
    | false =>
      exact operation_cacheSet_scalar_placed site.bytes site.placed.caches object kit.recording target hit imported single at'
    | true =>
      have writing : Writing Q HostedExhausted (linkedReportFinish art.linked) g :=
        { store := kit.store.writing.store
          clear := kit.store.writing.clear
          refusal := hostedExhausted_not_refused
          base := kit.store.writing.base
          replace := kit.store.writing.replace }
      refine operation_cacheSet_object_placed site.compiled site.bytes site.placed.caches site.placed.marker object
        site.frontier writing kit.recording kit.low (fun r => (kit.store.dispatched r).2.trans site.imports.descriptors) ?_
        target hit imported single at'
      intro x ordinal h mem made calls
      obtain ⟨front, inside, slots⟩ := floor_free site.placed.floor site.frontier mem made calls
      exact kit.floating x inside front (fun i lt => slots i (Nat.lt_of_lt_of_le lt
        (Nat.le_trans site.imports.small (Nat.le_of_eq (prepare_count _).symm)))) (starts.marked mem made calls)

/-- An ordinary row: core, cache or a helper of `E`. -/
theorem ordinary_row (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (clean : Linker.GetTagCallersClean before) (starts : FloorStarts art.linked c)
    (table : TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ)
    (apart : ∀ row ∈ art.source.imports, ¬ CoreRow row →
      (∀ n, row.key = .external n → ResidentPanicReport.isPanicImport row = false) →
      ∀ f ∈ before.functions, targetOf art.source row ∈ Linker.targets f.body →
        LocalsApart (E.scratch (targetOf art.source row)) f)
    (kit : Kit mod host art hosted ρ rows g hosts.env env' Q view full cut ends) {j l : Nat} {imp : Wasm.ImportDecl}
    {q : Wasm.Program} (hit : (Linker.table before art.linked c ρ).code j l q)
    (imported : hosted.adapted.wasmModule.imports[l]? = some imp) {row : Fir.Wasm.Import}
    (at_ : hosted.symbolic.imports[l]? = some row) (other : ¬ K.covers (targetOf art.source row))
    (kind : CoreRow row ∨ ¬ CoreRow row ∧ E.covers mod (targetOf art.source row)) :
    Operation hosted.adapted.wasmModule (translated art.linked rows) env' Q view cut ends
      ((Linker.table before art.linked c ρ).shape j) l q := by
  rcases kind with ⟨op, key, one⟩ | ⟨core, covered⟩
  · exact core_row site clean starts kit hit imported at_ key one
  have orig : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact at_
  have notPanic : ∀ n, row.key = .external n → ResidentPanicReport.isPanicImport row = false := by
    intro n key
    have covDecl : E.covers mod (.declaration n) := by
      simpa [targetOf, key] using covered
    obtain ⟨decl, attr, found, ext, emitted⟩ :=
      sourceExternal_of_key site.program.accepted site.compiled (Array.mem_of_getElem? orig) key
    have dName : decl.name = n := by simpa [Program.findDecl?] using Array.find?_some found
    exact isPanicImport_false_of_externalImport ext emitted
      (dName ▸ E.ordinary covDecl found ext)
  rcases table _ (.inr (rest_of_row covered core other)) with same | ⟨fs, ⟨own, _⟩ | ⟨_, made⟩, moved⟩
  · refine absurd same (not_kept site.compiled site.bytes site.imports.base orig ?_ hit)
    intro n key
    obtain ⟨d, attr, found, ext, _⟩ := sourceExternal_of_key site.program.accepted site.compiled
      (Array.mem_of_getElem? orig) key
    have dName : d.name = n := by simpa [Program.findDecl?] using Array.find?_some found
    simp only [targetOf, key] at covered
    exact ExternalNames.hierarchical_absent (m := mod) site.compiled (ExternalNames.closed_steps _ _)
      found ext (E.names covered) (dName ▸ E.ordinary (dName ▸ covered) (dName ▸ found) ext)
  · exact absurd own other
  · exact E.operates site at_ imported covered made moved
      (apart row (Array.mem_of_getElem? orig) core notPanic) hit kit.store kit.mode

theorem ends_not_refused (runs : Runs mod host art hosted ρ rows g T env env' P view full cut ends) (a : Store Host) :
    ¬ ends (refused a) := runs.store.reading.refusal a

/-- **Every operation of the module, for one run.** With the two cells it holds in every state of the application. -/
theorem table_operations (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    (clean : Linker.GetTagCallersClean before) (starts : FloorStarts art.linked c)
    (table : TablePlaced (tableMake E K) (prepare art.source) (TableOwn E K) art.linked c ρ)
    (absent : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n →
      ResidentPanicReport.isPanicImport i = false → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (apart : ∀ row ∈ art.source.imports, ¬ CoreRow row →
      (∀ n, row.key = .external n → ResidentPanicReport.isPanicImport row = false) →
      ∀ f ∈ before.functions, targetOf art.source row ∈ Linker.targets f.body →
        LocalsApart (E.scratch (targetOf art.source row)) f)
    (imports : RowsCovered (fun m t => E.covers m t ∨ K.covers t) mod before art.source)
    {cells : Option (Nat × Nat)}
    (used : cells.isSome = true ↔ ∃ row ∈ art.source.imports, K.covers (targetOf art.source row))
    (fit : AppCells K art.linked (translated art.linked rows) ρ art.source.cacheGlobalCount g cells)
    {R : Store Host → Store Unit → Prop}
    (runs : Runs mod host art hosted ρ rows g (Linker.table before art.linked c ρ) hosts.env env'
      (Pinned (hostedServices.externals (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod))) R)
      view full cut ends) :
    OperationsAt K before art hosted c ρ rows g cells env'
      (typedTarget mod (ClosureTables.ofModule hosted.symbolic) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)) R view cut ends := by
  unfold OperationsAt
  intro T j l imp q hit imported
  obtain ⟨row, at_, _⟩ := import_of_adapted_at imported
  have orig : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact at_
  have mem := Array.mem_of_getElem? orig
  have called : Called before art.source row := by
    obtain ⟨f, _, t, _, atF, _, _, index, calls, _⟩ := hit
    obtain rfl := row_target site.compiled site.imports.base orig index
    exact ⟨f, Array.mem_of_getElem? atF, calls⟩
  have kinds := import_kinds imports mem called
  obtain _ | ⟨obj, rem⟩ := cells
  · have other : ¬ K.covers (targetOf art.source row) := fun own => by cases used.mpr ⟨row, mem, own⟩
    have op := ordinary_row site clean starts table apart runs.toKit hit imported at_ other
      (kinds.resolve_left other).2
    exact ⟨fun rel more run => (op.returns rel.1 more run).imp_left
      fun ⟨b, t, after, rest⟩ => ⟨b, t, ⟨after, trivial⟩, rest⟩, fun rel => op.traps rel.1⟩
  obtain ⟨places, _, _, _, _, cell, _⟩ := fit
  rcases kinds with own | ⟨other, kind⟩
  · rcases table _ (.inl own) with same | ⟨fs, ⟨_, made⟩ | ⟨rest, _⟩, moved⟩
    · have notPanicK : ∀ n, row.key = .external n → ResidentPanicReport.isPanicImport row = false := by
        intro n key
        obtain ⟨op, hEq, _⟩ := K.runtime own
        simp [targetOf, key] at hEq
      exact absurd same (not_kept site.compiled site.bytes site.imports.base orig (fun n key => absent row mem n key (notPanicK n key)) hit)
    · exact K.operates site at_ imported own made moved hit places runs.store
        (fun app left globals r cells len same => runs.application app left globals r cells len same)
        ((runs.mode.mono (·.1)).idle (Ordinary K art hosted) runs.store.reading.refusal)
    · exact absurd own rest.2.1
  · have op := ordinary_row site clean starts table apart (runs.idle (rem := rem) cell) hit imported at_ other kind
    obtain ⟨f, there⟩ : ∃ f, hosts.env.funcs[l]? = some f := by
      cases key : row.key with
      | external n =>
        obtain ⟨_, _, hostRow, _, _, _, hostAt, _⟩ := Concrete.resolveHostsIn_external_at site.resolved at_ key
        exact ⟨_, by simp [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt]; rfl⟩
      | runtime op =>
        obtain ⟨_, _, at', _⟩ := host_runtime_at_strict site.resolved imported at_ key
        exact ⟨_, at'⟩
    obtain ⟨_, there', _⟩ := runs.mode.row there
    refine Operation.ofIdle (idleCalls runs.store.reading.refusal imported there' ?_) (fun h => K.busy h.2) op
    intro row' at'
    cases Option.some.inj (at_.symm.trans at')
    exact other

end

/-! ## 5. The two runs -/

section
variable {world : Nat} {tgt : TargetOracle}

private theorem recording_pinned {ext : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop}
    (recording : Recording R) : Recording (Pinned ext R) := fun record r => ⟨recording record r.1, r.2⟩

private theorem floating_pinned {ext : ConcreteExternalImpl} {R : Store Host → Store Unit → Prop} {floor : Option Nat}
    (floating : Floating R floor) : Floating (Pinned ext R) floor :=
  ⟨fun x is _ _ r => floating.1 x is r.1, fun v r => ⟨floating.2 v r.1, r.2⟩⟩

variable {start count count' : Nat} {T : Table}

/-- The capabilities of a pinned store relation of known size. -/
private theorem helperStore_pinned {V : Type} {n : Wasm.Module} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} (reading : Reading R ends start g)
    (writing : Writing R ends start g) (allocating : Allocating n R view full ends start g)
    (clean : ∀ {a b}, R a b → a.host.failure? = none)
    (dispatched : ∀ {a b}, R a b → a.host.closureDispatch = dispatch ∧ a.host.closureDescriptors = descriptors)
    (exhausted : ∀ a, ends a → HostedExhausted a)
    (silent : ScalarStore tgt start g (Pinned (hostedServices.externals tgt) R) ends)
    (viewLow : ∀ {b b'}, b'.mem.pages = b.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b)
    (viewGrow : ∀ {a b b'}, R a b → b.mem.pages ≤ b'.mem.pages →
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) → view b' = view b) :
    HelperStore tgt n start g dispatch descriptors (Pinned (hostedServices.externals tgt) R) view full ends where
  pinned r := r.2
  clean r := clean r.1
  dispatched r := dispatched r.1
  exhausted := exhausted
  silent r h := silent.silent r h
  reading := Reading.pinned reading
  writing := Writing.pinned writing
  allocating := Allocating.pinned allocating
  viewLow := viewLow
  viewGrow r := viewGrow r.1

private theorem shows_observer_viewLow {n : Wasm.Module} {slots : List Name} {init : TargetInit}
    {start : Nat} (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start) (fits : start ≤ UInt32.size)
    {b b' : Store Unit} (pages : b'.mem.pages = b.mem.pages)
    (same : ∀ i, heapBase ≤ i → i < start → b'.mem.bytes i = b.mem.bytes i) :
    shows (observer n slots init) b' = shows (observer n slots init) b := by
  have hEq : readPanicReports b'.mem (reportDescriptor n) = readPanicReports b.mem (reportDescriptor n) :=
    Binary.PanicReportProof.readPanicReports_congr pages (high.trans fits)
      fun i lo hi => same i (low.trans lo) (lt_of_lt_of_le hi high)
  simp [shows, observer, hEq]

private theorem shows_observer_viewGrow {n : Wasm.Module} {slots : List Name} {init : TargetInit}
    {start : Nat} {R : Store Host → Store Unit → Prop}
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start) (fits : start ≤ UInt32.size)
    (hasPages : ∀ {a b}, R a b → start ≤ b.mem.pages * wasmPageBytes)
    {a : Store Host} {b b' : Store Unit} (rel : R a b) (pages : b.mem.pages ≤ b'.mem.pages)
    (same : ∀ i, heapBase ≤ i → i < start → b'.mem.bytes i = b.mem.bytes i) :
    shows (observer n slots init) b' = shows (observer n slots init) b := by
  have hInB : (reportDescriptor n).finish ≤ b.mem.pages * wasmPageBytes :=
    Nat.le_trans high (hasPages rel)
  have hInB' : (reportDescriptor n).finish ≤ b'.mem.pages * wasmPageBytes :=
    Nat.le_trans hInB (Nat.mul_le_mul_right wasmPageBytes pages)
  let mMid : Wasm.Mem := { b'.mem with pages := b.mem.pages }
  have hStep1 : readPanicReports b'.mem (reportDescriptor n) =
      readPanicReports mMid (reportDescriptor n) := by
    unfold readPanicReports
    have hMidPages : mMid.pages = b.mem.pages := rfl
    simp only [hMidPages, hInB', hInB, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
    have hRdEq : ∀ addr, mMid.read32 addr = b'.mem.read32 addr := fun _ => rfl
    simp only [hRdEq]
    by_cases hValid :
        (decide (ResidentPanicReport.reportHeaderBytes +
          (b'.mem.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat ≤ (reportDescriptor n).byteLength) &&
         decide ((b'.mem.read32 (UInt32.ofNat ((reportDescriptor n).start + ResidentPanicReport.overflowOffset))).toNat ≤ 1)) = true
    · rw [ite_eq_left hValid, ite_eq_left hValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hValid
      have hDec := Binary.PanicReportProof.decodeReportRecords_congr (m₁ := b'.mem) (m₂ := mMid)
        (rangeStart := (reportDescriptor n).start)
        (endOffset := ResidentPanicReport.reportHeaderBytes +
          (b'.mem.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat)
        (offset := ResidentPanicReport.reportHeaderBytes) (acc := #[])
        (by omega)
        (by have hF := high.trans fits; unfold ResidentPanicReport.Descriptor.finish at hF; omega)
        (fun _ _ _ => rfl)
      rw [hDec]
    · rw [ite_eq_right hValid, ite_eq_right hValid]
  have hStep2 : readPanicReports mMid (reportDescriptor n) =
      readPanicReports b.mem (reportDescriptor n) :=
    Binary.PanicReportProof.readPanicReports_congr rfl (high.trans fits)
      fun i lo hi => same i (low.trans lo) (lt_of_lt_of_le hi high)
  simp [shows, observer, hStep1.trans hStep2]

/-- Where the report lies in a linked module. -/
private structure Laid (n : Wasm.Module) (start : Nat) : Prop where
  base : heapBase ≤ start
  low : heapBase ≤ (reportDescriptor n).start
  high : (reportDescriptor n).finish ≤ start
  header : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength
  fits : start ≤ UInt32.size

private theorem laid {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (dec : Decoded art.linked art.bytes rows decoded) (heap : Linker.HeapStart art.linked g) :
    Laid (translated art.linked rows) (linkedReportFinish art.linked) := by
  obtain ⟨_, _, base⟩ := Linker.compiled_frontierSetter compiled dec
  have same : reportDescriptor decoded = reportDescriptor (translated art.linked rows) := (binary_transport_step dec).2.1
  refine ⟨linkedReportFinish_ge_heapBase art.linked, ?_, ?_, ?_, ?_⟩
  · rw [← same, (reportDescriptor_eq_linked dec).1]; exact linkedReportStart_ge_heapBase _
  · rw [← same, (reportDescriptor_eq_linked dec).2]
  · rw [(reportDescriptor_translated_eq dec base.data).2.1]; decide
  · rw [heap.finish]; decide

/-- **The run that observes.** -/
theorem runs_observing {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (dec : Decoded art.linked art.bytes rows decoded) (heap : Linker.HeapStart art.linked g) (T : Table)
    (same : T.global = ρ) (init : TargetInit) (slots : List Name) (env : HostEnv Host) :
    let tgt := typedTarget mod (ClosureTables.ofModule hosted.symbolic) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)
    let n := translated art.linked rows
    Runs mod host art hosted ρ rows g T env env
      (Pinned (hostedServices.externals tgt) (Sized (HostedStoreRel n T (linkedReportFinish art.linked) g init.world
        (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic) (ReportImage n (hostedServices.observe tgt)))
        (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size)))
      (shows (observer n slots init)) (ReadableMarked n g) (ReadableMarked n g) HostedExhausted := by
  intro tgt n
  have at_ := laid compiled dec heap
  have store := helperStore_pinned (tgt := tgt) (dispatch := closureDispatch hosted.symbolic)
    (descriptors := closureDescriptors hosted.symbolic)
    (hostedStoreRel_reading (n := n) (T := T) (start := linkedReportFinish art.linked) (g := g) (world0 := init.world)
      (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
      (lowInv := ReportImage n (hostedServices.observe tgt))
      |>.sized (count := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length)
        (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size))
    (hostedStoreRel_writing at_.base (reportImage_lowCongr at_.low at_.high at_.fits)).sized
    (hostedStoreRel_allocating_observer (slots := slots) at_.base at_.low at_.high at_.fits).sized
    (fun r => r.rel.noFailure) (fun r => ⟨r.rel.dispatchEq, r.rel.descriptorsEq⟩) (fun _ h => h)
    (.sized scalarStore_resident) (shows_observer_viewLow at_.low at_.high at_.fits)
    (shows_observer_viewGrow at_.low at_.high at_.fits fun r => by
      obtain ⟨t, hRel, hMir⟩ := r.rel.store.memory
      rw [← hRel.size_eq]
      exact Nat.le_trans r.rel.startLe (hMir.cursor ▸ hMir.frontier.cursorInBounds))
  exact {
    store
    mode := .observing store.allocating
    callbacks := allocOpCallbacks_of_allocating store.allocating
    lift := fun _ o => o
    cacheLift := fun _ o => o
    recording := recording_pinned (Recording.sized hostedStoreRel_recording)
    floating := fun x inside front own _ => floating_pinned (hostedStoreRel_floating (fun _ is => by cases is; exact inside)
      (fun _ is => by cases is; exact front) (fun _ is i _ lt => by cases is; rw [same]; exact own i lt))
    low := fun r => Nat.le_trans r.1.rel.startBase r.1.rel.startLe
    stronger := fun _ alloc => allocOpCallbacks_of_allocating alloc
    lifts := fun _ o => o
    cacheLifts := fun _ o => o
    application := fun app left globals r cells len other =>
      ⟨⟨hostedStoreRel_application app left globals r.1.rel cells other, r.1.size, len.trans r.1.size'⟩, r.2⟩ }

/-- **The run within the headroom bound.** -/
theorem runs_bounded {program : ImpureProgram} (compiled : compileBinaryArtifact program entries = .ok art)
    (dec : Decoded art.linked art.bytes rows decoded) (heap : Linker.HeapStart art.linked g) (T : Table)
    (same : T.global = ρ) (init : TargetInit) (slots : List Name) (env : HostEnv Host) :
    let tgt := typedTarget mod (ClosureTables.ofModule hosted.symbolic) (host (ClosureTables.ofModule hosted.symbolic).descriptors mod)
    let n := translated art.linked rows
    Runs mod host art hosted ρ rows g T env (boundedEnv env)
      (Pinned (hostedServices.externals tgt) (Sized (RoomStore n T (linkedReportFinish art.linked) g init.world
        (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic))
        (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size)))
      (shows (observer n slots init)) (fun _ => True) (fun _ => False) (fun _ => False) := by
  intro tgt n
  have at_ := laid compiled dec heap
  have store := helperStore_pinned (tgt := tgt) (dispatch := closureDispatch hosted.symbolic)
    (descriptors := closureDescriptors hosted.symbolic)
    (roomReading (n := n) (T := T) (start := linkedReportFinish art.linked) (g := g) (world0 := init.world)
      (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
      |>.sized (count := (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length)
        (count' := art.linked.cacheGlobalKinds.size + art.linked.globals.size))
    (roomWriting at_.base at_.low at_.header at_.high at_.fits).sized
    (roomAllocating_slots (init := init) (slots := slots) at_.base at_.low at_.header at_.high at_.fits).sized
    (fun r => r.rel.1.noFailure) (fun r => ⟨r.rel.1.dispatchEq, r.rel.1.descriptorsEq⟩) (fun _ h => h.elim)
    (.sized scalarStore_room) (shows_observer_viewLow at_.low at_.high at_.fits)
    (shows_observer_viewGrow at_.low at_.high at_.fits fun r => by
      obtain ⟨t, hRel, hMir⟩ := r.rel.1.store.memory
      rw [← hRel.size_eq]
      exact Nat.le_trans r.rel.1.startLe (hMir.cursor ▸ hMir.frontier.cursorInBounds))
  exact {
    store
    mode := .bounded fun r => r.1.rel.2
    callbacks := room_callbacks store.allocating fun r => r.1.rel.2
    lift := fun i o => bounded_operation i o
    cacheLift := fun i o => Operation.forRoom i o
    recording := recording_pinned (Recording.sized roomStore_recording)
    floating := fun x inside front own _ => floating_pinned (roomStore_floating (fun _ is => by cases is; exact inside)
      (fun _ is => by cases is; exact front) (fun _ is i _ lt => by cases is; rw [same]; exact own i lt))
    low := fun r => Nat.le_trans r.1.rel.1.startBase r.1.rel.1.startLe
    stronger := fun less alloc => room_callbacks alloc fun r => (less r).1.rel.2
    lifts := fun i o => bounded_operation i o
    cacheLifts := fun i o => Operation.forRoom i o
    application := fun app left globals r cells len other =>
      ⟨⟨⟨hostedStoreRel_application app left globals r.1.rel.1 cells other, r.1.rel.2⟩, r.1.size,
        len.trans r.1.size'⟩, r.2⟩ }

end

end FirTalos.Linking.Joint
