import FirTalos.Binary.ExternalWarmBound
import FirTalos.Binary.JointClosure

/-!
# A closure projection is not right for every pair of related stores

The linked projection reads two globals of its own, which hold the application in progress. The store relation
of the two runs says nothing about them. So it also holds after these globals are cleared, and then the linked
projection traps while the host still answers.

`rawProjection_false` shows this for one operation, and `roomOperations_no_projection` for all operations of the
bounded run together: `PinnedRoomOperationsWarmAt` fails for a module as soon as one projection can return. The
operations of closures need `Idle` or `ClosureEntry.Active` in the relation. `JointPlaced` adds them, as `AppState`.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Joint

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.BinaryPureBridge FirTalos.Resident.Reuse
open Fir.Wasm.Emit.ResidentPanicReport Headroom
open private ClosureApplicationGlobals ClosureApplicationGlobals.mk closureProjectionFunction
  from Fir.Wasm.Emit.ResidentRuntime
open private closureProjLinked_adapted closureProjectionFunction_fields closureProjLinkedProgram
  from FirTalos.Binary.LinkerClosureRead
open private traps_of_wp_body_at wp_trap_if_zero from FirTalos.Binary.LinkerUnbox
open private reportDescriptor_translated_eq from FirTalos.Binary.HostedStoreStart

/-- The linked projection traps when its argument is not the object in progress. -/
theorem projection_traps {sm : FwModule} {n : Wasm.Module} {obj rem index i : Nat} {result : AbiKind}
    {recycle : Bool} {f : FwFunction} {g : Wasm.Function} {b : Store Unit} {bits other : UInt32} {tail : List Value}
    (made : closureProjectionFunction (ClosureApplicationGlobals.mk obj rem) true index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok g) (closed : n.imports = []) (found : n.funcs[i]? = some g)
    (current : b.globals.globals[obj]? = some (.i32 other)) (ne : other ≠ bits) :
    ∃ fuel, Wasm.run fuel n i b (.i32 bits :: tail) {} = .Trap b "unreachable" := by
  obtain ⟨_, release, body⟩ := closureProjLinked_adapted made adapted
  obtain ⟨_, _, params, _, _, _⟩ := closureProjectionFunction_fields made
  have one : g.params.length = 1 := by
    rw [(FirTalos.Correctness.function_preserves_signature adapted).1, params]; rfl
  obtain ⟨N, runs⟩ := traps_of_wp_body_at (env := {}) (st := b) (args := .i32 bits :: tail)
    (by rw [closed]; rfl) (by rw [closed]; exact found) (by
      rw [body]
      simp only [Wasm.Function.numParams, one, Wasm.Function.toLocals, List.take_succ_cons, List.take_zero,
        List.reverse_cons, List.reverse_nil, List.nil_append, closureProjLinkedProgram, List.cons_append,
        Wasm.wp_globalGet_cons, current, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
        Nat.zero_lt_one, ite_true, List.getElem?_cons_zero, Wasm.wp_eq_cons, ne, ite_false]
      exact wp_trap_if_zero (locals := ⟨[.i32 bits], List.map ValueType.zero g.locals, []⟩) (vs := []))
  exact ⟨N, runs N (Nat.le_refl _)⟩

/-- A call that traps does not come back. -/
theorem no_walk_of_trap {n : Wasm.Module} {i fuel : Nat} {b b' st : Store Unit} {t t' : Locals} {msg : String}
    {new old : StructuredWasmState Unit → Prop} (closed : n.imports = []) (emitted : Emitted n)
    (runs : Wasm.run fuel n i b t.values {} = .Trap st msg) :
    ¬ Walk n new old ⟨b, .running t [.call i], []⟩ ⟨b', .running t' [], []⟩ := by
  intro walk
  let o : Observer Unit Unit :=
    { world := 0, events := fun _ => #[], full := fun _ => True, witness := fun _ => ⟨.heapMemory, "", 0, 1, 0, by decide⟩
      returned := fun _ _ => .goesWrong #[], trapped := fun _ _ => .silentDiverges #[] 0 }
  have fit : Fits (⟨b, .running t [.call i], []⟩ : StructuredWasmState Unit) := ⟨trivial, rfl⟩
  obtain ⟨len, _, back, _⟩ := walk.times (o := o) emitted (k := 0) rfl fit
  have done : atTime (o.step n) ⟨b, .running t [.call i], []⟩ (0 + len + 2) = .inl (.goesWrong #[]) := by
    rw [atTime_succ, atTime_succ, back]; rfl
  obtain ⟨last, path, trap⟩ := run_traps (rest := []) (frames := []) emitted runs
  obtain ⟨j, _, stop, _⟩ := Exhausts.ends (o := o) (view := fun _ => ()) (full := fun _ => True) (before := b)
    emitted closed ⟨last, st, msg, path, trap, trivial, rfl⟩ (k := 0) rfl fit
  have x := stopped done (Nat.le_max_left _ j)
  have y := stopped stop (Nat.le_max_right (0 + len + 2) j)
  rw [x] at y
  cases y

/-- **A projection is not an operation for a relation that leaves its globals open.** The host may return at one
pair of related stores. Then the relation also holds with `obj` cleared, and there the linked code traps. -/
theorem rawProjection_false {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V} {ends : Store Host → Prop} {z : Shape}
    {k i obj rem index fuel : Nat} {sm : FwModule} {result : AbiKind} {recycle : Bool} {f : FwFunction}
    {g : Wasm.Function} {a a' : Store Host} {b : Store Unit} {s s' t : Locals} {bits : UInt32} {tail : List Value}
    (closed : n.imports = []) (emitted : Emitted n)
    (made : closureProjectionFunction (ClosureApplicationGlobals.mk obj rem) true index result recycle = .ok f)
    (adapted : FirTalos.function sm f = .ok g) (found : n.funcs[i]? = some g)
    (inside : obj < b.globals.globals.length)
    (cleared : R a { b with globals := { globals := b.globals.globals.set obj (.i32 0) } })
    (more : More z s t) (stack : s.values = .i32 bits :: tail) (heap : bits ≠ 0)
    (ran : execOne fuel m a s (.call k) env = .Fallthrough a' s') :
    ¬ Operation m n env R view (fun _ => False) ends z k [.call i] := by
  intro op
  rcases op.returns cleared more ran with ⟨b', t', _, _, walk⟩ | out
  · obtain ⟨N, runs⟩ := projection_traps (b := { b with globals := { globals := b.globals.globals.set obj (.i32 0) } })
      (tail := tail) (bits := bits) made adapted closed found (List.getElem?_set_self inside) heap.symm
    exact no_walk_of_trap closed emitted (by rw [more.values, stack]; exact runs) (walk [] [])
  · obtain ⟨_, _, _, _, _, bad, _⟩ := out [] []
    exact bad

/-- **The bounded run cannot have all its operations as soon as a projection can return.** A run that applies
a closure with a captured value goes through such stores, so `JointPlaced` cannot ask for these operations.
No concrete program is run here: `rel`, `apart` and `ran` are premises. -/
theorem roomOperations_no_projection {before : FwModule} {art : BinaryArtifact} {hosted : HostedArtifact}
    {program : ImpureProgram} {entries : Array Name} {c : Linker.Code} {ρ : Nat → Nat} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle} {init : TargetInit}
    {slots : List Name} {g₀ j k i obj rem index fuel : Nat} {imp : Wasm.ImportDecl} {result : AbiKind}
    {recycle : Bool} {f : FwFunction} {g : Wasm.Function} {a a' : Store Host} {b : Store Unit} {s s' t : Locals}
    {bits : UInt32} {tail : List Value}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded) (heapStart : Linker.HeapStart art.linked g₀)
    (hit : (Linker.table before art.linked c ρ).code j k [.call i])
    (imported : hosted.adapted.wasmModule.imports[k]? = some imp)
    (made : closureProjectionFunction (ClosureApplicationGlobals.mk obj rem) true index result recycle = .ok f)
    (adapted : FirTalos.function art.linked f = .ok g) (found : (translated art.linked rows).funcs[i]? = some g)
    (rel : Pinned (hostedServices.externals tgt)
      (Sized (RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
          (linkedReportFinish art.linked) g₀ init.world (closureDispatch hosted.symbolic)
          (closureDescriptors hosted.symbolic))
        (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length
        (art.linked.cacheGlobalKinds.size + art.linked.globals.size)) a b)
    (apart : CellsApart (Linker.table before art.linked c ρ) g₀ obj rem a b)
    (more : More ((Linker.table before art.linked c ρ).shape j) s t)
    (stack : s.values = .i32 bits :: tail) (heap : bits ≠ 0)
    (ran : execOne fuel hosted.adapted.wasmModule a s (.call k) (boundedEnv hosts.env) = .Fallthrough a' s') :
    ¬ PinnedRoomOperationsWarmAt before art hosted c ρ rows hosts tgt init slots := by
  intro ops
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  have store := rel.1.rel.1
  have fits : linkedReportFinish art.linked ≤ UInt32.size :=
    store.startLe.trans (Nat.le_of_lt store.store.lists.fits)
  have desc : reportDescriptor decoded = reportDescriptor (translated art.linked rows) :=
    (binary_transport_step d).2.1
  have first : Fir.Wasm.Concrete.heapBase ≤ (reportDescriptor (translated art.linked rows)).start := by
    rw [← desc, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase _
  have last : (reportDescriptor (translated art.linked rows)).finish ≤ linkedReportFinish art.linked := by
    rw [← desc, (reportDescriptor_eq_linked d).2]
  have header : reportHeaderBytes ≤ (reportDescriptor (translated art.linked rows)).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  refine rawProjection_false (by simp [translated, d.closed]) (translated_emitted d) made adapted found apart.objIn
    ⟨⟨⟨?_, rel.1.rel.2⟩, rel.1.size, (List.length_set ..).trans rel.1.size'⟩, rel.2⟩ more stack heap ran
    (ops g₀ heapStart roomReading.sized (roomWriting store.startBase first header last fits).sized
      (roomAllocating_slots store.startBase first header last fits).sized j k imp _ hit imported)
  have off (x : Nat) (ne : x ≠ obj) :
      (b.globals.globals.set obj (.i32 0))[x]? = b.globals.globals[x]? := List.getElem?_set_ne ne.symm
  exact hostedStoreRel_application a.host.closureApplication? a.host.closureRemaining _ store apart
    fun x ne _ => off x ne

end FirTalos.Linking.Joint
