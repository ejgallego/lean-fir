import FirTalos.Binary.SlotsKept
import FirTalos.Binary.LinkerStart

/-!
# The cache slots at the start of a compiled binary

A call starts from the module's own store, with the memory of the caller. The exported frontier setter runs, and then
the filled caches of the caller go to their slots. The setter writes at most the frontier global, for every argument:
it either sets that global or traps, and a trap leaves the store as it was. So before the installation every slot of a
compiled binary has flag 0, and after it slot `j` has flag 1 and the caller's value exactly when the caches have its
name. Reading back right after the start therefore gives the caches of the caller.
-/

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Concrete (ConcreteValue heapBase target)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact TargetInit)
open FirTalos.Binary.CompiledTransport (translated)
open FirTalos.Linker (HeapStart compiled_frontierSetter)
open FirTalos.Concrete (physicalOfLane LazyCacheTableLayout)
open FirTalos.Binary.CompiledDecode (Decoded)
open FirTalos.Binary.BinaryPureBridge
open FirTalos.Binary.BinaryModel
open private setFrontierWasmBody adapted_setFrontierFunction from FirTalos.Binary.BinaryPureBridge

/-! ## The frontier setter at the start -/

theorem exec_unreachable {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α} {s : Wasm.Locals}
    {rest : Wasm.Program} {env : Wasm.HostEnv α} :
    Wasm.exec (fuel + 1) m st s (.unreachable :: rest) env = .Trap st "unreachable" := by
  rw [Wasm.exec.eq_def]
  dsimp only
  rw [Wasm.execOne.eq_def]

/-- A failed check of an emitted helper traps. -/
theorem exec_iff_trap {α : Type} {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store α} {s : Wasm.Locals} {c : UInt32}
    {vs : List Wasm.Value} {rest : Wasm.Program} {env : Wasm.HostEnv α} (hVs : s.values = .i32 c :: vs) (ne : c ≠ 0) :
    ∃ st' msg, Wasm.exec (fuel + 2) m st s (.iff 0 0 [.unreachable] [] :: rest) env = .Trap st' msg := by
  refine ⟨st, "unreachable", ?_⟩
  rw [Wasm.exec.eq_def]
  dsimp only
  rw [Wasm.execOne.eq_def]
  simp only [hVs]
  rw [ite_eq_left ne, exec_unreachable]

/-- The frontier setter either sets the frontier global and nothing else, or traps. -/
theorem setFrontier_outcome (tm : Wasm.Module) (st : Wasm.Store Unit) {k : Nat} {w v : UInt32}
    (h32 : tm.memIs64 = false) (hG0 : st.globals.globals[k]? = some (.i32 w)) :
    Wasm.exec 64 tm st
        (({ params := [.i32], results := [], locals := [.i32, .i32, .i32],
            body := setFrontierWasmBody k } : Wasm.Function).toLocals [.i32 v]) (setFrontierWasmBody k) {} =
      .Return { st with globals := { globals := st.globals.globals.set k (.i32 v) } } [] ∨
    ∃ st' msg, Wasm.exec 64 tm st
        (({ params := [.i32], results := [], locals := [.i32, .i32, .i32],
            body := setFrontierWasmBody k } : Wasm.Function).toLocals [.i32 v]) (setFrontierWasmBody k) {} = .Trap st' msg := by
  dsimp only [setFrontierWasmBody, Wasm.Function.toLocals, Wasm.ValueType.zero, List.map_cons, List.map_nil]
  rw [exec_globalGet hG0, exec_localSet rfl rfl, exec_localGet rfl, exec_localGet rfl, exec_ltU rfl]
  by_cases c1 : v < w
  · exact .inr (exec_iff_trap rfl (by simp [c1]))
  simp only [c1, ↓reduceIte]
  rw [exec_iff_zero_nil rfl, exec_localGet rfl, exec_const, exec_ltU rfl]
  by_cases c2 : v < UInt32.ofNat heapBase
  · exact .inr (exec_iff_trap rfl (by simp [c2]))
  simp only [c2, ↓reduceIte]
  rw [exec_iff_zero_nil rfl, exec_localGet rfl, exec_const, exec_and rfl]
  by_cases c3 : (UInt32.ofNat (target.heapAlignment - 1) &&& v) = 0
  swap
  · exact .inr (exec_iff_trap rfl c3)
  rw [c3, exec_iff_zero_nil rfl, exec_localGet rfl, exec_const, exec_sub rfl, exec_const, exec_shrU rfl, exec_const,
    exec_add rfl, exec_localSet rfl rfl, exec_memorySize_32 h32, exec_localSet rfl rfl, exec_localGet rfl,
    exec_localGet rfl, exec_ltU rfl]
  by_cases c4 : UInt32.ofNat st.mem.pages < (1 : UInt32) + ((v - 1) >>> (16 % 32))
  · exact .inr (exec_iff_trap rfl (by simp only [c4, ↓reduceIte]; decide))
  simp only [c4, ↓reduceIte]
  rw [exec_iff_zero_nil rfl, exec_localGet rfl, exec_globalSet rfl hG0, exec_ret]
  exact .inl rfl

/-- Setting the frontier at the start changes at most the frontier global. -/
theorem syncInitialFrontier_globals {source : Fir.Wasm.Module} {rows : List Wasm.Function} {k : Nat}
    (closed : source.imports = #[]) (setter : FrontierSetter source rows k) (st : Wasm.Store Unit)
    (same : st.globals = ((translated source rows).initialStore : Wasm.Store Unit).globals) (cursor : Nat) :
    (syncInitialFrontier (translated source rows) st cursor).globals.globals = st.globals.globals ∨
    (syncInitialFrontier (translated source rows) st cursor).globals.globals =
      st.globals.globals.set k (.i32 (UInt32.ofNat cursor)) := by
  obtain ⟨index, row, found, adapted, at_⟩ := setter.resolved
  rw [adapted_setFrontierFunction] at adapted
  cases adapted
  have imports : (translated source rows).imports = [] := by simp [translated, closed]
  have funcs : (translated source rows).funcs = rows := rfl
  unfold syncInitialFrontier
  rw [found]
  unfold Wasm.run
  simp only [imports, funcs, List.getElem?_nil, List.length_nil, Nat.sub_zero, at_,
    Wasm.Function.numParams, List.length_cons, List.drop_succ_cons,
    List.drop_zero, List.take_succ_cons, List.take_zero, List.reverse_singleton]
  rcases setFrontier_outcome (v := UInt32.ofNat cursor) (translated source rows) st setter.narrow (same ▸ setter.start) with
    run | ⟨st', msg, run⟩
  · rw [run]
    exact .inr rfl
  · rw [run]
    exact .inl rfl

/-- The globals at the start without slots are those of the module, except the frontier global. -/
theorem start_globals {source : Fir.Wasm.Module} {rows : List Wasm.Function} {k : Nat}
    (closed : source.imports = #[]) (setter : FrontierSetter source rows k) (init : TargetInit) :
    (binaryInitialStore (translated source rows) [] init).globals.globals.length =
      ((translated source rows).initialStore : Wasm.Store Unit).globals.globals.length ∧
    ∀ j, j ≠ k → (binaryInitialStore (translated source rows) [] init).globals.globals[j]? =
      ((translated source rows).initialStore : Wasm.Store Unit).globals.globals[j]? := by
  rw [binaryInitialStore_nil]
  rcases syncInitialFrontier_globals closed setter { ((translated source rows).initialStore : Wasm.Store Unit) with
      mem := resetReportHeader (loadMemory ((translated source rows).initialStore : Wasm.Store Unit).mem init.state.mem)
        (reportDescriptor (translated source rows)) } rfl init.state.mem.heapCursor with same | same
  · rw [same]
    exact ⟨rfl, fun _ _ => rfl⟩
  · rw [same]
    exact ⟨List.length_set, fun j ne => List.getElem?_set_ne (Ne.symm ne)⟩

/-- The cache globals of a module start at the zero of their kinds. -/
theorem initial_cache_global (source : Fir.Wasm.Module) (rows : List Wasm.Function) {i : Nat} {kind : AbiKind}
    (at_ : source.cacheGlobalKinds[i]? = some kind) :
    ((translated source rows).initialStore : Wasm.Store Unit).globals.globals[i]? = some (FirTalos.zeroValue kind) := by
  have lt : i < source.cacheGlobalKinds.size := (Array.getElem?_eq_some_iff.mp at_).1
  simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls, List.map_append, List.map_map]
  rw [List.getElem?_append_left (by simpa [Array.length_toList] using lt)]
  simp [at_]

theorem initial_globals_length (source : Fir.Wasm.Module) (rows : List Wasm.Function) :
    ((translated source rows).initialStore : Wasm.Store Unit).globals.globals.length =
      source.cacheGlobalKinds.size + source.globals.size := by
  simp [Wasm.Module.initialStore, translated, FirTalos.globalDecls]

/-! ## The slots at the start of a compiled binary -/

/-- The globals of slot `j` after the installation: flag 1 and the value for a name with a cache, and no change
otherwise. -/
theorem installSlots_at {caches : List (Name × ConcreteValue)} {slots : List Name} {index : Nat} {globals : List Wasm.Value}
    {j : Nat} {name : Name} (at_ : slots[j]? = some name) (range : 2 * (index + slots.length) ≤ globals.length) :
    (∀ value, caches.lookup name = some value →
      (installSlots caches slots index globals)[2 * (index + j)]? = some (.i32 1) ∧
      (installSlots caches slots index globals)[2 * (index + j) + 1]? = some (physicalOfLane value.toLaneValue)) ∧
    (caches.lookup name = none →
      (installSlots caches slots index globals)[2 * (index + j)]? = globals[2 * (index + j)]? ∧
      (installSlots caches slots index globals)[2 * (index + j) + 1]? = globals[2 * (index + j) + 1]?) := by
  induction slots generalizing index globals j with
  | nil => simp at at_
  | cons first rest ih =>
    simp only [List.length_cons] at range
    rw [installSlots]
    cases j with
    | zero =>
      cases (by simpa using at_ : first = name)
      rw [installSlots_other _ _ _ _ (.inl (by omega)), installSlots_other _ _ _ _ (.inl (by omega))]
      simp only [Nat.add_zero]
      refine ⟨fun value found => ?_, fun found => ?_⟩
      · simp only [found]
        rw [List.getElem?_set_self (by simp only [List.length_set]; omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_self (by omega)]
        exact ⟨rfl, rfl⟩
      · simp only [found, and_self]
    | succ j =>
      have next : index + (j + 1) = index + 1 + j := by omega
      rw [next]
      have rest_ : rest[j]? = some name := by simpa using at_
      cases hit : caches.lookup first with
      | none =>
        dsimp only
        exact ih (index := index + 1) rest_ (by omega)
      | some other =>
        dsimp only
        obtain ⟨warm, cold⟩ := ih (index := index + 1)
          (globals := (globals.set (2 * index + 1) (physicalOfLane other.toLaneValue)).set (2 * index) (.i32 1))
          rest_ (by simp only [List.length_set]; omega)
        refine ⟨warm, fun found => ?_⟩
        obtain ⟨flag, value⟩ := cold found
        rw [flag, value, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
          List.getElem?_set_ne (by omega)]
        exact ⟨rfl, rfl⟩

/-- Slot `j` of a compiled binary is constant `j` of the linked module, with the prepared name. -/
theorem compiled_slot_constant {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) {j : Nat} {name : Name}
    (at_ : (binarySlots art)[j]? = some name) :
    art.linked.initializers[j]? = some (BinaryNames.reference art.source name) := by
  rw [← Array.getElem?_toList, binarySlots_kept success, List.getElem?_map, at_]
  rfl

/-- **The slots of every compiled binary start empty.** Before the caches of the caller are installed, slot `j` has
flag 0 and the zero of the kind of its constant. The frontier setter runs before, and it writes at most the frontier
global, which is not a cache global. There is no condition on the start state. -/
theorem compiled_slot_start {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) {j : Nat} {name : Name}
    (at_ : (binarySlots art)[j]? = some name) :
    ∃ kind, (art.linked.callSignature? (.declaration (BinaryNames.reference art.source name))).bind (·.results[0]?) = some kind ∧
      (binaryInitialStore (translated art.linked rows) [] init).globals.globals[2 * j]? = some (.i32 0) ∧
      (binaryInitialStore (translated art.linked rows) [] init).globals.globals[2 * j + 1]? = some (FirTalos.zeroValue kind) := by
  obtain ⟨kind, signature, flag, value⟩ :=
    (FirTalos.Concrete.lazyCacheValidatorSound d.valid).layout.slot (compiled_slot_constant success at_)
  obtain ⟨k, setter, start⟩ := compiled_frontierSetter success d
  have own := start.own
  have lt := (Array.getElem?_eq_some_iff.mp value).1
  obtain ⟨_, other⟩ := start_globals d.closed setter init
  refine ⟨kind, signature, ?_, ?_⟩
  · rw [other _ (by omega), initial_cache_global _ _ flag]
    rfl
  · rw [other _ (by omega), initial_cache_global _ _ value]

/-- **The slots of every compiled binary are globals of its start.** -/
theorem compiled_start_range {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    2 * (binarySlots art).length ≤ (binaryInitialStore (translated art.linked rows) [] init).globals.globals.length := by
  obtain ⟨k, setter, _⟩ := compiled_frontierSetter success d
  rw [(start_globals d.closed setter init).1, initial_globals_length, cacheGlobalKinds_size d.valid]
  have same := congrArg List.length (binarySlots_kept success)
  simp only [List.length_map, Array.length_toList] at same
  omega

/-- The slots of a compiled binary are distinct. -/
theorem compiled_slots_nodup {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) : (binarySlots art).Nodup := by
  rw [binarySlots_eq success]
  exact (valid_initializers (compiled_valid success).1).filter _

/-- The flag of a slot is clear before the installation. -/
theorem compiled_start_clear {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    ∀ j < (binarySlots art).length,
      (binaryInitialStore (translated art.linked rows) [] init).globals.globals[2 * j]? ≠ some (.i32 1) := by
  intro j lt
  obtain ⟨_, _, flag, _⟩ := compiled_slot_start success d init (List.getElem?_eq_getElem lt)
  rw [flag]
  decide

/-- **Reading back right after the start of a compiled binary** gives the caches of the caller that have a slot, in slot
order, then those without a slot. There is no condition on the start state. -/
theorem compiled_returnedCaches_start {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    returnedCaches (binarySlots art) init (binaryInitialStore (translated art.linked rows) (binarySlots art) init) =
      ((binarySlots art).filterMap fun name => (init.state.caches.lookup name).map fun value => (name, value)) ++
        init.state.caches.filter fun cache => decide (cache.1 ∉ binarySlots art) :=
  returnedCaches_start (compiled_start_range success d init) (compiled_start_clear success d init)

/-- **The round trip in every compiled binary**: with one cache per name and all names slots, reading back right after
the start gives the caches of the caller, up to order. -/
theorem compiled_returnedCaches_perm {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) {init : TargetInit}
    (single : (init.state.caches.map Prod.fst).Nodup) (named : ∀ c ∈ init.state.caches, c.1 ∈ binarySlots art) :
    (returnedCaches (binarySlots art) init (binaryInitialStore (translated art.linked rows) (binarySlots art) init)).Perm
      init.state.caches :=
  returnedCaches_start_perm (compiled_start_range success d init) (compiled_start_clear success d init) single named
    (compiled_slots_nodup success)

/-- The round trip for the decoded module, which is the one that the model runs. -/
theorem compiled_returnedCaches_decoded {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) {init : TargetInit}
    (single : (init.state.caches.map Prod.fst).Nodup) (named : ∀ c ∈ init.state.caches, c.1 ∈ binarySlots art) :
    (returnedCaches (binarySlots art) init (binaryInitialStore decoded (binarySlots art) init)).Perm init.state.caches := by
  rw [(binary_transport_step d).2.2.1]
  exact compiled_returnedCaches_perm success d single named

/-- **The start of a compiled binary, read by position.** After the caches of the caller are installed, slot `j` has
flag 1 and the caller's value if the caches have its name, and otherwise flag 0 and the zero of its kind. -/
theorem compiled_slot_installed {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) {j : Nat} {name : Name}
    (at_ : (binarySlots art)[j]? = some name) :
    (∀ value, init.state.caches.lookup name = some value →
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init).globals.globals[2 * j]? = some (.i32 1) ∧
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init).globals.globals[2 * j + 1]? =
        some (physicalOfLane value.toLaneValue)) ∧
    (init.state.caches.lookup name = none → ∃ kind,
      (art.linked.callSignature? (.declaration (BinaryNames.reference art.source name))).bind (·.results[0]?) = some kind ∧
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init).globals.globals[2 * j]? = some (.i32 0) ∧
      (binaryInitialStore (translated art.linked rows) (binarySlots art) init).globals.globals[2 * j + 1]? =
        some (FirTalos.zeroValue kind)) := by
  obtain ⟨warm, cold⟩ := installSlots_at (caches := init.state.caches) (index := 0) at_
    (by simpa using compiled_start_range success d init)
  simp only [Nat.zero_add] at warm cold
  refine ⟨warm, fun found => ?_⟩
  obtain ⟨kind, signature, flag, value⟩ := compiled_slot_start success d init at_
  obtain ⟨same, same'⟩ := cold found
  exact ⟨kind, signature, same.trans flag, same'.trans value⟩

end FirTalos.Binary.HelperStays
