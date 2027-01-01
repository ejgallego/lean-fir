module

public import FirTalos.ExportRoutingRefinementCache
public import FirTalos.ExportRoutingRefinementExecution
public import FirTalos.ExportRoutingRefinementRoute
public import FirTalos.ExportRoutingRefinementPath

/-!
# From the routing request to execution of a cache slot

Look up the public function and the private evaluator in the actual
definition table. Even when a request is repeated, every intermediate
guard and the evaluator at the end of the chain have the same nullary
signature. The execution lemmas start at a hosted entry frame.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport


open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace

variable {m n : Fir.Wasm.Module} {pre post : Wasm.Module}
  {entries : Array Name} {name : Name} {i slot : Nat} {s : Slot}

/-- Both rows needed for an actual call. The argument and result facts
refer to the evaluator found at the private index. -/
structure Installed (m n : Fir.Wasm.Module) (entries : Array Name)
    (post : Wasm.Module) (i : Nat) (s : Slot) : Prop where
  entry : ForEntry m entries.toList i s
  privateIndex : m.functions.size ≤ s.evaluator
  call : callIndex? n (.runtime (.cacheSet s.name s.kind)) = some s.mark
  publicRow : post.funcs[i]? = some (s.entry post.imports.length)
  evaluator : ∃ f, post.funcs[s.evaluator]? = some f ∧ f.params = [] ∧
    f.results = [abiKind s.kind]

private theorem evaluator_signature
    (before : Tables m pre) (available : Available m entries.toList)
    (d : Dispatch (plan m entries) pre post)
    (entry : ForEntry m entries.toList i s)
    (path : Path m entries.toList (plan m entries) i ((plan m entries).row s.evaluator)) :
    ∃ f, post.funcs[s.evaluator]? = some f ∧ f.params = [] ∧
      f.results = [abiKind s.kind] := by
  rw [d.lookup, Plan.lookup]
  generalize (plan m entries).row s.evaluator = r at path ⊢
  cases path with
  | original =>
    obtain ⟨f,atIndex,ok⟩ := before.atIndex (selected entry.selected).1
    obtain ⟨params,_,results⟩ := function_preserves_signature ok
    have args := (valid_initializer before.valid entry.initializer entry.selected).1
    obtain ⟨kind,mark,one,_⟩ := available s.name entry.requested s.slot i
      entry.valid.slot entry.selected
    have same := entry.kind
    rw [one] at same
    have eq : kind = s.kind := Option.some.inj same
    exact ⟨f,atIndex,by simp [params,args],by simp [results,one,eq]⟩
  | @cached t _ other =>
    exact ⟨_,rfl,rfl,by rw [(entry.unique other).2.2.1]; rfl⟩

/-- A requested initializer whose body does not already have a guard
gets the advertised cache slot. The call and signature evidence are
derived from successful routing and the input tables. -/
theorem Dispatch.installed (d : Dispatch (plan m entries) pre post)
    (before : Tables m pre) (routed : route m entries = .ok n)
    (request : name ∈ entries)
    (init : m.initializers.findIdx? (· == name) = some slot)
    (found : m.functions.findIdx? (·.name == name) = some i)
    (fresh : ∀ kind, m.functions[i]!.results = #[kind] →
      hasGuard name slot kind m.functions[i]!.body = false) :
    ∃ s, Installed m n entries post i s ∧ s.name = name ∧ s.slot = slot := by
  obtain ⟨img,available⟩ := route_image before.valid routed
  obtain ⟨kind,mark,one,call⟩ :=
    available name (Array.mem_toList_iff.mpr request) slot i init found
  have hi := (selected found).1
  have needed : NeedsGuard m i name :=
    ⟨slot,kind,mark,init,found,by rw [one]; rfl,call,fresh kind one⟩
  have path := plan_path m entries hi
  generalize row : (plan m entries).row i = r at path
  cases path with
  | original => exact ((plan_original_iff hi).mp row name request needed).elim
  | @cached s privateName entry idx _ rest =>
    have same := entry.name_eq.symm.trans (beq_iff_eq.mp (selected found).2.1)
    have equal := entry.valid.slot
    rw [same,init] at equal
    refine ⟨s, ⟨entry,idx,(img.stable.call _ _ entry.valid.mark).1,
      ?_,evaluator_signature before available d entry rest⟩,same,(Option.some.inj equal).symm⟩
    rw [d.lookup, Plan.lookup, row, d.imports]



variable {art : HostedArtifact} {symbol : HostedExport} {hosts : FirTalos.Concrete.ResolvedHosts}
  {store : Wasm.Store Host} {value : Wasm.Value}

/-- A successful top-level physical return determines the complete observable
run, including the supplied cache reader and filtered host trace. -/
private theorem rawAt_of_return
    {f : Wasm.Function} (services : HostServices) (oracle : TargetOracle)
    (init : TargetInit) (cache : CacheProjection)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (row : art.adapted.wasmModule.funcs[symbol.sourceIndex]? = some f)
    {time : Nat} {finish : Wasm.Store Host}
    (returned : atTime (returnMachine cache (services.trap oracle) art.adapted.wasmModule hosts.env)
      (entryFrame store f init) time = .inr ⟨finish, .returning [value], []⟩)
    (raw : RawTargetBehavior) :
    rawAt services oracle art symbol init store cache raw ↔
      raw = filterMapEvents (services.observe oracle) init.world (readReturn cache finish [value]) := by
  have actual : rawAt services oracle art symbol init store cache
      (filterMapEvents (services.observe oracle) init.world (readReturn cache finish [value])) := by
    simp only [rawAt,rawAtIn,resolved,row]
    refine ⟨_,TraceRuns.finite (n := time + 1 + 1) ?_,rfl⟩
    rw [atTime_succ,atTime_succ,returned]
    rfl
  exact ⟨fun h => rawAt_unique h actual,fun h => h.symm ▸ actual⟩

/-- On a hit, the hosted run returns the cached lane with exactly the
original store. No evaluator or runtime import can contribute an event. -/
theorem Installed.hit
    (h : Installed m art.symbolic entries art.adapted.wasmModule symbol.sourceIndex s)
    (services : HostServices) (oracle : TargetOracle) (init : TargetInit) (cache : CacheProjection)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    {flag : UInt32} (nonzero : flag ≠ 0)
    (ready : store.globals.globals[2 * s.slot]? = some (.i32 flag))
    (present : store.globals.globals[2 * s.slot + 1]? = some value)
    (raw : RawTargetBehavior) :
    rawAt services oracle art symbol init store cache raw ↔
      raw = filterMapEvents (services.observe oracle) init.world (readReturn cache store [value]) := by
  let f := s.entry art.adapted.wasmModule.imports.length
  refine rawAt_of_return (time := 5) services oracle init cache resolved h.publicRow ?_ raw
  exact s.entry_hit cache (services.trap oracle) art.adapted.wasmModule hosts.env
    (time := 0) (frames := []) (rest := []) (locals := entryLocals f init)
    rfl nonzero ready present rfl

/-- On a miss the hosted entry enters the actual private evaluator.
The remaining frames first publish its result and then read the slot.
No totality or termination assumption is made on the evaluator. -/
theorem Installed.miss
    (h : Installed m n entries post i s)
    (cache : CacheProjection) (trap : Nat → Wasm.Store Host → HostedOutcome)
    (env : Wasm.HostEnv Host) (init : TargetInit)
    (empty : store.globals.globals[2 * s.slot]? = some (.i32 0)) :
    ∃ guard f, post.funcs[i]? = some guard ∧ post.funcs[s.evaluator]? = some f ∧
      atTime (returnMachine cache trap post env) (entryFrame store guard init) 3 =
        .inr ⟨store,.running (f.toLocals []) f.body,
          [.call 1 [] (entryLocals guard init) s.publish, .label 0 [] s.read]⟩ := by
  obtain ⟨f,row,params,results⟩ := h.evaluator
  refine ⟨_,f,h.publicRow,row,?_⟩
  have start := s.entry_miss_to_evaluator cache trap post env
    (start := entryFrame store (s.entry post.imports.length) init)
    (time := 0) (frames := []) (rest := [])
    (locals := entryLocals (s.entry post.imports.length) init) row params results empty rfl
  exact start


/-- The evaluator may take arbitrarily long. If it eventually returns on
the miss continuation, its result goes through the real persistence call,
the value cell and then the initialized flag before the observable return. -/
theorem Installed.publish
    (h : Installed m art.symbolic entries art.adapted.wasmModule symbol.sourceIndex s)
    (services : HostServices) (oracle : TargetOracle) (init : TargetInit) (cache : CacheProjection)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    {time : Nat} {returned committed : Wasm.Store Host} {old flag : Wasm.Value}
    (valueCell : returned.globals.globals[2 * s.slot + 1]? = some old)
    (flagCell : returned.globals.globals[2 * s.slot]? = some flag)
    (operation : cacheSetStep s.name s.kind returned [value] = .Return [value] committed)
    (reached : let guard := s.entry art.adapted.wasmModule.imports.length
      atTime (returnMachine cache (services.trap oracle) art.adapted.wasmModule hosts.env)
        (entryFrame store guard init) time =
        .inr ⟨returned,.returning [value],
          [.call 1 [] (entryLocals guard init) s.publish, .label 0 [] s.read]⟩)
    (raw : RawTargetBehavior) :
    rawAt services oracle art symbol init store cache raw ↔
      raw = filterMapEvents (services.observe oracle) init.world
        (readReturn cache
          (writeWasmGlobal (writeWasmGlobal committed (2 * s.slot + 1) value)
            (2 * s.slot) (.i32 1)) [value]) := by
  refine rawAt_of_return (time := time + 8) services oracle init cache resolved h.publicRow ?_ raw
  exact s.publish_after_evaluator_return cache (services.trap oracle)
    art.adaptedFromSource resolved h.call (time := time) (frames := []) (rest := [])
    (locals := entryLocals (s.entry art.adapted.wasmModule.imports.length) init)
    valueCell flagCell operation reached

end FirTalos.ExportRoutingRefinement
