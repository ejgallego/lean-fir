module

public import FirTalos.Binary.CacheShips
public import FirTalos.Binary.CachePlaced
public import FirTalos.Binary.FrontierSlots
public import FirTalos.Binary.HostedSized
import all Fir.Wasm.Emit.BinaryNames
import all Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentArray
import all Fir.Wasm.Emit.ResidentPanicReport
import all Fir.Wasm.Emit.ResidentRuntime
import all FirTalos.Binary.LinkerCacheSet

/-!
# The floor of the cache helpers in a compiled binary

The helper that the linker puts in the place of the cache operation of an object moves a global of its own, the floor of the
persistent objects. The step that makes the helper puts this global behind all globals that are there, and the frontier of
the allocator is there (`SlotsReady`). So the floor is above the frontier, which is the first global behind the slots
(`FrontierAt`), and pruning keeps this order. In the output the floor is therefore not the frontier and not a slot of the
program, which is what the store relation asks of a global that the cache operation may move (`Floating`).
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.CoreHelperStays
open FirTalos.Linker (Code Front Free Placed Moves regl reglOne HeapStart globalsOf globalsOne code_globals find_name reserveRange_names reserveRange_keeps
  installBounds_names installBounds_keeps reserveRange_reserved)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction objectParam markPersistentName)
open private cacheSetFunction_fields from FirTalos.Binary.LinkerCacheSet
open private trapWhenTrue requireAligned from Fir.Wasm.Emit.ResidentAllocator

/-! ## The cache helpers with their floor -/

/-- `CacheSets`, and the floor of the helper is above the frontier, which is the global `K`. -/
def FloorSets (K : Nat) : Maker := fun op p f => ∃ ordinal floor initializer kind, op = .cacheSet initializer kind ∧
  (floor ≠ none → kind.isObjectLike = true) ∧ (∀ x, floor = some x → K < x) ∧
  cacheSetFunction ordinal op floor = .ok f ∧ p = [.call (.declaration f.name)]

theorem FloorSets.cacheSets {K : Nat} {op : RuntimeOp} {p : List Instruction} {f : Function} (made : FloorSets K op p f) :
    CacheSets op p f :=
  let ⟨ordinal, floor, initializer, kind, eq, floors, _, made, code⟩ := made
  ⟨ordinal, floor, initializer, kind, eq, floors, made, code⟩

/-- When the step for the caches runs, the frontier is there, so the global that the step adds is above it. -/
theorem floorSets_own (source : Fir.Wasm.Module) {ss : List ResidentLinker.Step} (m : Fir.Wasm.Module)
    (ready : SlotsReady source (.cacheSets :: ss) m) : CachesAt (FloorSets source.cacheGlobalCount) IsCacheSet m := by
  rintro _ ⟨initializer, kind, rfl⟩ _ k floor f floors index made
  refine ⟨k, floor, initializer, kind, rfl, floors, fun x is => ?_, made, rfl⟩
  have at_ := index x is
  have count := ready.count
  rcases ready.2 with some_ | ⟨_, ahead⟩
  · omega
  · rw [FrontierAhead] at ahead
    rcases ahead with is | ahead
    · cases is
    · exact absurd rfl ahead.2.2.1

theorem floorSets_known (K : Nat) (s : ResidentLinker.Step) (other : s ≠ .cacheSets) : Known (FloorSets K) IsCacheSet s := by
  intro plain op one
  refine .other plain ?_
  obtain ⟨initializer, kind, rfl⟩ := one
  cases s <;> first | rfl | exact absurd rfl other

/-- The order of the steps of a policy. A structure, so that no proof unfolds the list of the steps. -/
structure FrontierOrder (policy : ResidentLinker.Policy) : Prop where
  ahead : FrontierAhead policy.steps.toList

/-- What the linker gives for the floor: the helpers with their floor above the frontier, and the module `x` behind the
steps, which has the allocator of the first global behind the slots of the source. -/
def FloorLinked (source out : Fir.Wasm.Module) (d : ResidentPanicReport.Descriptor) (c : Code) (ρ : Nat → Nat) : Prop :=
  Resolved (FloorSets source.cacheGlobalCount) IsCacheSet out c ρ ∧ ∃ x, FrontierAt source [] x ∧ Ends x out d ρ

/-- `link_counts_caches_marked` with the floor, for the same code and the same places. The linker starts without globals of
the runtime, and its allocator comes first. -/
theorem link_counts_caches_floor {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false) (order : FrontierOrder policy)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      s.initializers = m.initializers ∧ s.globals = #[])
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, FirTalos.Linker.Placed c ρ f g)) ∧
        Resolved Increments IsIncrement out c ρ ∧ Resolved Decrements IsDecrement out c ρ ∧ Resolved CacheSets IsCacheSet out c ρ ∧
        MarkerResolved out c ∧ FloorLinked m out d c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, all, ⟨x, _, at_, ends⟩, marker⟩ := link_code_run (slotsReady_invariant m) (frontierAt_run m)
    (G := (Increments.or Decrements).or (FloorSets m.cacheGlobalCount)) (D := fun op => (IsIncrement op ∨ IsDecrement op) ∨ IsCacheSet op)
    (fun {_} x ready => by
      rintro op ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | one) set k floor f floors index made
      · cases set
      · cases set
      · exact .inr (floorSets_own m x ready op one set k floor f floors index made))
    (by
      rintro _ _ f _ ((⟨_, _, _, _, made, _⟩ | ⟨k, _, _, _, made, _⟩) | made)
      · exact increment_free made
      · rw [wrapper_name made]; exact release_free k
      · exact cacheSets_free made.cacheSets)
    planned (fun s _ other => (((increments_known s).or (decrements_known s)).or (floorSets_known _ s other)).under)
    (fun p s first front => ⟨⟨(start p s first front).1, .inr ⟨(start p s first front).2, order.ahead⟩⟩,
      ⟨(start p s first front).1, .inr ⟨(start p s first front).2, order.ahead⟩⟩⟩) ok
  have floor : Resolved (FloorSets m.cacheGlobalCount) IsCacheSet out c ρ := all.pick (fun _ => .inr) (by
    rintro _ _ _ ⟨_, _, rfl⟩ ((⟨_, _, _, eq, _⟩ | ⟨_, _, _, eq, _⟩) | made)
    · cases eq
    · cases eq
    · exact made)
  refine ⟨p, s, first, front, c, ρ, shape, all.pick (fun _ h => .inl (.inl h)) ?_, all.pick (fun _ h => .inl (.inr h)) ?_,
    floor.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets), marker, floor, x, at_, ends⟩
  · rintro _ _ _ ⟨_, _, rfl⟩ ((made | ⟨_, _, _, eq, _⟩) | ⟨_, _, _, _, eq, _⟩)
    · exact made
    · cases eq
    · cases eq
  · rintro _ _ _ ⟨_, _, rfl⟩ ((⟨_, _, _, eq, _⟩ | made) | ⟨_, _, _, _, eq, _⟩)
    · cases eq
    · exact made
    · cases eq

/-! ## The frontier and the floor in the output -/

theorem allocate_free : Free ResidentAllocator.allocateName :=
  Under.free (pre := "fir_heap_alloc") (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide_names)

/-- The allocator reads its global. -/
theorem allocate_index {ρ : Nat → Nat} {a b : Nat}
    (same : regl ρ (ResidentAllocator.allocateFunction a).body = (ResidentAllocator.allocateFunction b).body) : ρ a = b := by
  have head := congrArg (fun p => (globalsOf p).head?) same
  simpa [ResidentAllocator.allocateFunction, trapWhenTrue, requireAligned, regl, reglOne, globalsOf, globalsOne] using head

/-- A valid module has one function of each name. -/
theorem valid_unique {m : Fir.Wasm.Module} (valid : validateModule m = .ok ()) {a b : Function} (one : a ∈ m.functions)
    (two : b ∈ m.functions) (same : a.name = b.name) : a = b := by
  obtain ⟨_, _, _, first⟩ := find_name valid one
  obtain ⟨_, _, _, second⟩ := find_name valid two
  rw [same, second] at first
  exact (Option.some.inj first).symm

theorem bounds_rest (d : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds d m).initializers = m.initializers ∧
      (ResidentPanicReport.installBounds d m).globals = m.globals := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-- The only global in the helper of a cache operation is its floor. -/
theorem cacheSet_globals {k : Nat} {name : Name} {kind : AbiKind} {floor : Option Nat} {f : Function}
    (made : cacheSetFunction k (.cacheSet name kind) floor = .ok f) : globalsOf f.body = floor.toList := by
  rw [(cacheSetFunction_fields made).2.2.2.2]
  cases floor <;> cases kind.isObjectLike <;> simp [globalsOf, globalsOne]

/-- A function of the module behind the steps that is still in the output. -/
theorem ends_moved {x out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {ρ : Nat → Nat} (ends : Ends x out d ρ)
    {f g : Function} (mem : f ∈ x.functions) (free : Free f.name) (there : g ∈ out.functions) (same : g.name = f.name) :
    g = { f with body := regl ρ f.body } := by
  obtain ⟨l, last, _, moves, _⟩ := ends
  obtain ⟨k, reserved⟩ := reserveRange_reserved last
  obtain ⟨h, memH, eq⟩ := reserveRange_names last there
  have inL : ∃ k ∈ l.functions, k.name = f.name := by
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have at_ := moves f mem inL
  exact valid_unique reserved.valid.2 there (reserveRange_keeps last (installBounds_keeps _ _ at_ free) free.1) same

/-- **The frontier of the output is the place of the first global behind the slots of the source.** -/
theorem frontier_place {source x out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {ρ : Nat → Nat} {g : Nat}
    (at_ : FrontierAt source [] x) (ends : Ends x out d ρ) (heap : HeapStart out g) : ρ source.cacheGlobalCount = g := by
  rcases at_.2 with ⟨_, has⟩ | ⟨empty, _⟩
  · obtain ⟨f, mem, same⟩ := has _ (List.mem_singleton_self _)
    have name : f.name = ResidentAllocator.allocateName := same.name
    have eq := ends_moved ends mem (name ▸ allocate_free) heap.allocator name.symm
    have body := congrArg Function.body eq
    dsimp only at body
    rw [same.body] at body
    exact allocate_index body.symm
  · obtain ⟨l, last, _, _, places⟩ := ends
    obtain ⟨k, reserved⟩ := reserveRange_reserved last
    have size := reserved.globals
    rw [(bounds_rest d l).2, places.globals, empty] at size
    have := (Array.getElem?_eq_some_iff.mp heap.start).1
    rw [size] at this
    exact absurd this (Nat.not_lt_zero _)

/-- **The floor of the cache helper that the code calls** is not the frontier, it is a global of the output, and no slot
of the source has its place. -/
theorem floor_free {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat} {g : Nat}
    (linked : FloorLinked source out d c ρ) (heap : HeapStart out g) {name : Name} {kind : AbiKind} {y ordinal : Nat} {h : Function}
    (mem : h ∈ out.functions) (made : cacheSetFunction ordinal (.cacheSet name kind) (some y) = .ok h)
    (calls : c (.runtime (.cacheSet name kind)) = [.call (.declaration h.name)]) :
    y ≠ g ∧ y < out.cacheGlobalKinds.size + out.globals.size ∧ ∀ i, i < source.cacheGlobalCount → ρ i ≠ y := by
  obtain ⟨resolved, x, at_, ends⟩ := linked
  have front := frontier_place at_ ends heap
  obtain ⟨l, last, validL, moves, places⟩ := ends
  obtain ⟨k0, reserved⟩ := reserveRange_reserved last
  have valid := reserved.valid.2
  have inits : out.initializers = l.initializers :=
    (congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1
  have globals : out.globals.size = l.globals.size := reserved.globals.trans (congrArg Array.size (bounds_rest d l).2)
  have kinds : out.cacheGlobalKinds.size = l.cacheGlobalCount := by
    rw [Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule valid]
    unfold Fir.Wasm.Module.cacheGlobalCount; rw [inits]
  have kindsL := Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule validL
  have inside : y < out.cacheGlobalKinds.size + out.globals.size :=
    code_globals valid mem y (by rw [cacheSet_globals made]; simp)
  have count : x.cacheGlobalCount = source.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount; rw [at_.1]
  rcases resolved _ ⟨name, kind, rfl⟩ with same | ⟨f, ⟨k, floor, _, _, eq, _, above, built, code⟩, _, there⟩
  · rw [same] at calls; cases calls
  · cases eq
    have named : h.name = f.name := by
      rw [code] at calls
      injection calls with head _
      injection head with target
      injection target with same
      exact same.symm
    obtain ⟨g', mem', moved⟩ := there ⟨h, mem, named⟩
    have one : g' = h := valid_unique valid mem' mem (moved.name.trans named.symm)
    subst one
    have floors := (cacheSet_globals (FirTalos.Linking.cacheSet_moved moved built)).symm.trans (cacheSet_globals made)
    cases floor with
    | none => cases floors
    | some x₀ =>
      have is : ρ x₀ = y := by simpa using floors
      have high := above x₀ rfl
      have floorAt := places.runtime x₀ (by omega)
      have frontAt := places.runtime source.cacheGlobalCount (by omega)
      refine ⟨by omega, inside, fun i small => ?_⟩
      by_cases alive : ρ i < l.cacheGlobalKinds.size + l.globals.size
      · obtain ⟨k, name, _, at_n, eq⟩ := places.slot i (by omega) alive
        have small' : k < l.initializers.size := (Array.getElem?_eq_some_iff.mp at_n).1
        have : l.cacheGlobalCount = 2 * l.initializers.size := rfl
        omega
      · omega

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Code Front HeapStart)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private installPanic_facts from Fir.Wasm.Emit.ResidentPanicReport
open Fir.Wasm.Emit.ResidentPanicReport (installPanic)
open FirTalos.HostedSteps (boundOk)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open Fir.Wasm.Emit.BinaryNames (rewrite)

/-! ## The start of the linker in a compiled binary -/

theorem routeOne_rest {m out : Fir.Wasm.Module} {n : Name} (ok : routeOne m n = .ok out) :
    out.initializers = m.initializers ∧ out.globals = m.globals := by
  unfold routeOne at ok
  peel ok
  all_goals (cases ok; exact ⟨rfl, rfl⟩)

theorem route_rest {m out : Fir.Wasm.Module} {exports : Array Name} (ok : CachedExport.route m exports = .ok out) :
    out.initializers = m.initializers ∧ out.globals = m.globals := by
  unfold CachedExport.route at ok
  rw [← Array.foldlM_toList] at ok
  generalize exports.toList = names at ok
  induction names generalizing m with
  | nil => cases ok; exact ⟨rfl, rfl⟩
  | cons n ns ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid, first, ok⟩ := boundOk ok
    exact ⟨(ih ok).1.trans (routeOne_rest first).1, (ih ok).2.trans (routeOne_rest first).2⟩

/-- The front of the linker changes code only. -/
theorem front_rest {policy : ResidentLinker.Policy} {p s : Fir.Wasm.Module} (front : Front policy p s) :
    s.initializers = p.initializers ∧ s.globals = p.globals := by
  obtain ⟨routed, route, tails, _⟩ := front
  have rt : routed.initializers = p.initializers ∧ routed.globals = p.globals := by
    split at route
    · rw [route]; exact ⟨rfl, rfl⟩
    · exact route_rest route
  have mid : ∀ x : Fir.Wasm.Module, s = x ∨ s = { x with functions := x.functions.map fun f => (TailCall.rewriteFunction f).1 } →
      s.initializers = x.initializers ∧ s.globals = x.globals := by
    rintro x (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  obtain ⟨one, two⟩ := mid _ (ResidentLinker.sourceTailCalls_ok tails)
  refine ⟨one.trans ?_, two.trans ?_⟩ <;> split <;> first | exact rt.1 | exact rt.2

theorem install_rest {config : ResidentPanicReport.Config} {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : ResidentPanicReport.installFunctions config m = .ok (out, d)) :
    out.initializers = m.initializers ∧ out.globals = m.globals := by
  unfold ResidentPanicReport.installFunctions at ok
  peel ok
  all_goals
    cases ok
    have panics := ‹installPanic _ = .ok _›
    obtain ⟨rfl, _⟩ := FirTalos.Binary.CompiledAbi.output_same ‹_›
    have hF := installPanic_facts panics
    exact ⟨hF.2.1, hF.2.2.1⟩

/-- In the policy of the binary compiler the allocator comes before the steps for closures and caches. -/
theorem closed_frontier_ahead (m : Fir.Wasm.Module) (exports : Array Name) :
    FrontierOrder (ResidentLinker.closedApplicationAvailablePolicy m exports) := by
  constructor
  simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : m.runtimeOperations.contains .getTag <;>
    cases shared : m.runtimeOperations.contains .isShared <;>
      simp [List.filter, FrontierAhead]

/-- Preparing the names keeps the number of slots. -/
theorem prepare_count (m : Fir.Wasm.Module) : (BinaryNames.prepare m).cacheGlobalCount = m.cacheGlobalCount := by
  unfold BinaryNames.prepare Fir.Wasm.Module.cacheGlobalCount
  dsimp only
  split
  · rfl
  · simp [BinaryNames.rewrite]

/-- **Every compiled binary**: `compiled_marker_resolved`, and for the same code and places the floor of each cache helper
is above the frontier. -/
theorem compiled_floor {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ (c : Code) (ρ : Nat → Nat) (d : ResidentPanicReport.Descriptor), Resolved CacheSets IsCacheSet art.linked c ρ ∧
      MarkerResolved art.linked c ∧ FloorLinked (BinaryNames.prepare art.source) art.linked d c ρ := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  have lowered := Fir.Compiler.Contract.compileBinaryArtifact_source success
  have storage := (lowerWithTailCalls_empty_storage lowered).2.1
  have empty : (BinaryNames.prepare art.source).globals = #[] :=
    (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans storage
  have order := closed_frontier_ahead (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)
  obtain ⟨_, _, _, _, c, ρ, _, _, _, caches, marker, floor⟩ := link_counts_caches_floor (m := BinaryNames.prepare art.source)
    (policy := ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName))
    (config := { capacity := Fir.Compiler.Contract.floorReportBytes }) (out := art.linked) (d := d) rfl order
    (fun p s first front => ⟨(front_rest front).1.trans (install_rest first).1,
      (front_rest front).2.trans ((install_rest first).2.trans empty)⟩) link
  exact ⟨c, ρ, d, caches, marker, floor⟩

end FirTalos.Binary.HelperStays

namespace FirTalos.Linking
open Fir.LeanIR
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator FirTalos.ExecSteps FirTalos.ResidentMark
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays (Resolved CacheSets IsCacheSet Moved Same Ship MarkerShips MarkerResolved)
open Fir.Wasm.Emit (TailCall.rewriteFunction)
open FirTalos.MarkerLoop (rewritten_same emitted_name mark_loop_kinds loop_runs resets_of_words)
open FirTalos.TailCallRefinement (wasmLocalInits wasmZeroValue)
open Fir.Wasm.Emit.TailCall (containsDirectSelfTailCall)
open FirTalos.Linker (regl reglOne Rows HeapStart targets targetsOne targets_found defined_target instructions_cons)
open Fir.Wasm.Emit.ResidentAllocator (frontierName frontierFunction oomFrontierMark)
open Fir.Wasm.Emit.ResidentCache (cacheSetFunction markPersistentFunction markPersistentName
  objectParam)
open private adapted_body_eq cacheSetFunction_fields cacheSetFunction_body_object_adapted cacheSetFunction_body_object_floor_adapted
  from FirTalos.Binary.LinkerCacheSet


section
variable {n : Wasm.Module} {world0 : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
  {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}

/-- **The cache operation of every compiled binary, for a constant that is an object, with no premise on the floor and none on
the marker.** There is one code of the linker and one placing of the globals, with the frontier `g` of the binary, for which
the operation holds under the store relation of the linking table. `count` is the number of globals of the program; all of
them are slots. -/
theorem compiled_cacheSet_object {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rs : List Wasm.Function} {decoded : Wasm.Module} (success : compileBinaryArtifact program entries = .ok art)
    (d : FirTalos.Binary.CompiledDecode.Decoded art.linked art.bytes rs decoded) :
    ∃ (c : FirTalos.Linker.Code) (ρ : Nat → Nat) (g : Nat), HeapStart art.linked g ∧ Resolved CacheSets IsCacheSet art.linked c ρ ∧
      ∀ {V : Type} {m : Wasm.Module} {env : HostEnv Host} {view : Store Unit → V} {full : Store Unit → Prop} {z : Shape}
        {s : Fir.Wasm.Module} {j k start count : Nat} {imp : ImportDecl} {name name' : Name} {kind : AbiKind} {q : Wasm.Program}
        {R : Store Host → Store Unit → Prop},
        R = Sized (HostedStoreRel n (FirTalos.Linker.table s art.linked c ρ) start g world0 dispatch descriptors lowInv) count
          (art.linked.cacheGlobalKinds.size + art.linked.globals.size) →
        count ≤ art.source.cacheGlobalCount → kind.isObjectLike = true →
        Writing R HostedExhausted start g → Recording R →
        (∀ {a b}, R a b → heapBase ≤ a.host.runtime.heap.heapCursor) →
        (∀ {a b}, R a b → a.host.closureDescriptors = art.source.closureDescriptors) →
        FirTalos.callIndex? s (.runtime (.cacheSet name' kind)) = some k →
        (FirTalos.Linker.table s art.linked c ρ).code j k q →
        m.imports[k]? = some imp → imp.results.length = 1 →
        env.funcs[k]? = some (CallGuard.strict.wrap (.cacheSet name kind) (cacheSetFn name kind)) →
        Operation m (FirTalos.Binary.CompiledTransport.translated art.linked rs) env R view full HostedExhausted z k q := by
  obtain ⟨c, ρ, _, resolved, marked, linked⟩ := FirTalos.Binary.HelperStays.compiled_floor success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  refine ⟨c, ρ, g, heap, resolved, ?_⟩
  intro V m env view full z s j k start count imp name name' kind q R is small object writing recording low table target hit imported one host
  subst is
  refine operation_cacheSet_object_placed success d resolved marked object heap writing recording low table ?_ target hit imported one host
  intro x ordinal h mem made calls
  obtain ⟨front, inside, slots⟩ := FirTalos.Binary.HelperStays.floor_free linked heap mem made calls
  exact hostedStoreRel_floating (fun _ is => by cases is; exact inside) (fun _ is => by cases is; exact front)
    (fun _ is i _ lt => by cases is; exact slots i (Nat.lt_of_lt_of_le lt (Nat.le_trans small (Nat.le_of_eq (FirTalos.Binary.HelperStays.prepare_count _).symm))))
end

end FirTalos.Linking
