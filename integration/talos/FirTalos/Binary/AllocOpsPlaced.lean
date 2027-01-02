module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.GroundContract
public import FirTalos.Binary.DecrementHeadroom
public import FirTalos.Binary.DecrementHeadroomOperations
public import FirTalos.Binary.CoreHelperStays
public import FirTalos.Binary.NonAllocatingCoreContract
import all Fir.Wasm.Emit.BinaryNames
import all Fir.Wasm.Emit.ResidentAllocator
import all Fir.Wasm.Emit.ResidentClosureAllocation
import all Fir.Wasm.Emit.ResidentConstructor
import all Fir.Wasm.Emit.ResidentFloat
import all Fir.Wasm.Emit.ResidentLiteral
import all Fir.Wasm.Emit.ResidentRuntime
import all Fir.Wasm.Emit.ResidentScalarBox
import all FirTalos.Binary.HelperStays

/-!
# Placement and binary refinement of allocating operations

Constructor and literal imports lower to calls. Scalar and floating-point
boxes can call the allocator, so the placement proof follows the allocator
and recycling helper through the linker plan. A partial application also
carries two immediate arguments and uses both closure tables.

`binaryMeetsContract_regular_or_ground_placed` derives one layout and all
installed operations for regular and simple ground entries with empty
initializer tables. Both entry kinds can use `NonAllocatingOps` and
`AllocatingOps`. Linking establishes scratch-local disjointness at inline
tag calls. This theorem requires unchanged checked decrements.

`binary_regular_placed_front` uses the actual import indices after decrement
specialization and the optional second tail pass. It gives headroom for
all regular entries and composes with the nonvoid refinement bridge.
The prepared-source theorem remains available with its original signature.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Front probeModule)
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep applyPersistentPlan helperTailCalls)

/-! ## The allocator and the closure tables at each linker step -/

open FirTalos.Binary.CoreHelperStays
open FirTalos.Linker (persistentPlan bind_ok)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName recycleName recycleFunction)
open Fir.Wasm.Emit.ResidentLinker (applySteps)

/-- The group witnesses the calls made by a helper across persistent plans.
A probe can keep just the name and an empty body. -/
def Installed (m : Fir.Wasm.Module) (name : Name) : Prop :=
  ∃ fs, Group fs ∧ Has m.functions fs ∧ ∃ f ∈ fs, f.name = name

private theorem Installed.named {m : Fir.Wasm.Module} {n : Name} (h : Installed m n) :
    Named m n := by
  obtain ⟨fs, group, has, f, mem, eq⟩ := h
  obtain ⟨g, at_, same⟩ := has f mem
  exact ⟨g, at_, same.name.trans eq, same.settled (group _ mem).1⟩

private theorem Installed.probe {m : Fir.Wasm.Module} {n : Name} (h : Installed m n) :
    Installed (probeModule m) n := by
  obtain ⟨f, mem, eq, settled⟩ := h.named
  let g := { f with body := [] }
  refine ⟨[g], ?_, has_singleton ?_, g, List.mem_singleton_self _, eq⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨⟨settled.name, by rw [Calls]; trivial, Fine.nil.2⟩, by rw [Calls]; trivial⟩
  · exact Array.mem_push_of_mem _ (Array.mem_map.mpr ⟨f, mem, rfl⟩)

private theorem Installed.keep {m out : Fir.Wasm.Module} {n : Name} (h : Installed m n)
    (keep : ∀ {fs}, Group fs → Has m.functions fs → Has out.functions fs) :
    Installed out n := by
  obtain ⟨fs, group, has, mem⟩ := h
  exact ⟨fs, group, keep group has, mem⟩

def HasAllocator (m : Fir.Wasm.Module) : Prop :=
  Installed m allocateName ∧ Installed m recycleName

private theorem HasAllocator.keep {m out : Fir.Wasm.Module} (h : HasAllocator m)
    (keep : ∀ {fs}, Group fs → Has m.functions fs → Has out.functions fs) :
    HasAllocator out := ⟨h.1.keep keep, h.2.keep keep⟩

/-- Until the allocator is installed, a step requiring it cannot come next. -/
def BeforeAllocator : List ResidentLinker.Step → Prop
  | [] => True
  | s :: ss => s = .allocator ∨ (s ≠ .scalarBoxesAvailable ∧ s ≠ .floatStrict ∧
      s ≠ .floatAvailable ∧ s ≠ .releases ∧ BeforeAllocator ss)

private theorem BeforeAllocator.drop {xs ys : List ResidentLinker.Step}
    (before : BeforeAllocator (xs ++ ys)) (absent : .allocator ∉ xs) : BeforeAllocator ys := by
  induction xs with
  | nil => exact before
  | cons x xs ih =>
    rw [List.cons_append, BeforeAllocator] at before
    simp only [List.mem_cons, not_or] at absent
    exact ih (before.resolve_left (Ne.symm absent.1)).2.2.2.2
      absent.2

/-- Closure allocation uses the exact dispatch and descriptor indices computed
from the prepared module. Box helpers have a call to the resident allocator. -/
def AllocReady (source : Fir.Wasm.Module) (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  ClosureTables.tables m = ClosureTables.tables source ∧ (HasAllocator m ∨ BeforeAllocator ss)

private theorem AllocReady.boxes {s : ResidentLinker.Step} {ss : List ResidentLinker.Step}
    {source m : Fir.Wasm.Module} (h : AllocReady source (s :: ss) m)
    (needed : s = .scalarBoxesAvailable ∨ s = .floatStrict ∨ s = .floatAvailable) :
    ∃ g ∈ m.functions, g.name = ResidentAllocator.allocateName := by
  rcases h.2 with has | before
  · obtain ⟨f, mem, eq, _⟩ := has.1.named
    exact ⟨f, mem, eq⟩
  rcases needed with rfl | rfl | rfl <;> simp [BeforeAllocator] at before

theorem AllocReady.releases {ss : List ResidentLinker.Step} {source m : Fir.Wasm.Module}
    (h : AllocReady source (.releases :: ss) m) : Named m recycleName := by
  rcases h.2 with has | before
  · exact has.2.named
  · simp [BeforeAllocator] at before

private theorem AllocReady.probe {source m : Fir.Wasm.Module} {ss : List ResidentLinker.Step}
    (h : AllocReady source ss m) : AllocReady source ss (probeModule m) :=
  ⟨h.1, h.2.imp_left (fun has => ⟨has.1.probe, has.2.probe⟩)⟩

private theorem allocator_installed {m out : Fir.Wasm.Module}
    (ok : applyStep false .allocator m = .ok out) : HasAllocator out := by
  obtain ⟨g, mem⟩ := alloc_step_has_alloc ok
  obtain ⟨k, pair⟩ := alloc_step ok
  exact ⟨⟨_, allocateFunction_group g, has_singleton mem, _, List.mem_singleton_self _, rfl⟩,
    ⟨_, recycle_group k, has_two pair, _, List.mem_cons_self .., rfl⟩⟩

private theorem steps_have_allocator :
    ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module), .allocator ∈ xs →
      applySteps false xs m = .ok out → ∃ g, Has out.functions [allocateFunction g]
  | [], _, _, mem, _ => by cases mem
  | s :: xs, m, out, mem, ok => by
    rw [applySteps] at ok
    obtain ⟨a, first, later⟩ := bind_ok ok
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨g, at_⟩ := alloc_step_has_alloc first
      exact ⟨g, (has_singleton at_).stay (allocateFunction_group g) (steps xs a out later)⟩
    · exact steps_have_allocator xs a out mem later

private theorem allocator_planned {xs : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (mem : .allocator ∈ xs.toList) (ok : applyPersistentPlan xs m = .ok out) :
    HasAllocator out := by
  rcases persistentPlan xs m out ok with ⟨none, _⟩ | ⟨p, plan, r⟩
  · have : xs.toList = [] := by simpa using none
    simp [this] at mem
  obtain ⟨g, has⟩ := steps_have_allocator xs.toList (probeModule m) p mem r.steps
  have final := plan_new r has (fun f h => by
    rw [List.mem_singleton.mp h]
    exact allocateFunction_real g)
  obtain ⟨pre, mid, eq⟩ := List.append_of_mem mem
  obtain ⟨k, pair, _⟩ := plan_allocator eq ok
  exact ⟨⟨_, allocateFunction_group g, final, _, List.mem_singleton_self _, rfl⟩,
    ⟨_, recycle_group k, pair, _, List.mem_cons_self .., rfl⟩⟩

theorem allocReady_invariant (source : Fir.Wasm.Module) :
    PlanInvariant (AllocReady source) where
  probe h := h.probe
  step := by
    intro s ss m out _plain h ok
    refine ⟨(ClosureTables.step s m out ok).trans h.1, ?_⟩
    rcases h.2 with has | before
    · exact .inl (has.keep fun group has => has.stay group (step s m out ok))
    rw [BeforeAllocator] at before
    rcases before with rfl | before
    · exact .inl (allocator_installed ok)
    · exact .inr before.2.2.2.2
  tails := by
    intro s ss m n tail h
    refine ⟨h.1, ?_⟩
    rcases h.2 with has | before
    · exact .inl (has.keep fun group has => has.stay group (tails_stay n m))
    rw [BeforeAllocator] at before
    rcases before with rfl | before
    · cases tail
    · exact .inr before.2.2.2.2
  plan := by
    intro xs ss m out _plain h ok
    refine ⟨(ClosureTables.persistent _ _ _ ok).trans h.1, ?_⟩
    by_cases mem : .allocator ∈ xs.toList
    · exact .inl (allocator_planned mem ok)
    rcases h.2 with has | before
    · exact .inl (has.keep fun group has => plan_keeps ok group has)
    · exact .inr (before.drop mem)

/-- Keep the step order abstract while applying the placement theorem. -/
structure AllocatorOrder (policy : ResidentLinker.Policy) : Prop where
  before : BeforeAllocator policy.steps.toList

theorem closed_before_allocator (m : Fir.Wasm.Module) (exports : Array Name) :
    AllocatorOrder (ResidentLinker.closedApplicationAvailablePolicy m exports) := by
  constructor
  simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
    ResidentLinker.commonSteps, Array.toList_append, Array.toList_filter]
  cases getTag : m.runtimeOperations.contains .getTag <;>
    cases shared : m.runtimeOperations.contains .isShared <;>
      simp [List.filter, BeforeAllocator]

private theorem front_tables {policy : ResidentLinker.Policy} {p s : Fir.Wasm.Module}
    (front : Front policy p s) : ClosureTables.tables s = ClosureTables.tables p := by
  obtain ⟨routed, route, tails, _⟩ := front
  have rt : ClosureTables.tables routed = ClosureTables.tables p := by
    split at route
    · rw [route]
    · exact ClosureTables.route route
  refine (ClosureTables.sourceTails tails).trans ?_
  split <;> exact rt

theorem allocReady_start {config : ResidentPanicReport.Config} {source p s : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (order : BeforeAllocator policy.steps.toList)
    (install : ResidentPanicReport.installFunctions config source = .ok (p, d))
    (front : Front { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s) :
    AllocReady source policy.steps.toList s :=
  ⟨(front_tables front).trans (ClosureTables.installFunctions install), .inr order⟩

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete FirTalos.Linking
open FirTalos.Binary.CoreHelperStays

/-! ## Operation domains and the exact code installed for each family -/

def IsCtorAlloc (op : RuntimeOp) : Prop := ∃ info fields result, op = .allocCtor info fields result

def CtorAllocs : Maker := fun op p f => ∃ ordinal info fields result,
  op = .allocCtor info fields result ∧
  ResidentConstructor.constructorFunction ordinal op = .ok f ∧
  p = [.call (.declaration f.name)]

def IsLiteralAlloc (op : RuntimeOp) : Prop :=
  ∃ value result, op = .literal value result

def LiteralAllocs : Maker := fun op p f =>
  ∃ ordinal value result, op = .literal value result ∧
    ResidentLiteral.literalFunction ordinal (.literal value result) = .ok f ∧
    p = [.call (.declaration f.name)]

def IsBoxAlloc (op : RuntimeOp) : Prop := ∃ scalar result, op = .box scalar result

/-- The exact helper call installed for a supported box operation. -/
def BoxAllocs : Maker := fun op p f =>
  ∃ kind result, op = .box kind.abiKind result ∧ BoxFunctionSpec kind result f ∧
    p = [.call (.declaration f.name)]

/-- The exact array folds used by the closure emitter. -/
def papTargetIndices (dispatch : Array Name) : Std.HashMap Name Nat :=
  dispatch.mapIdx (fun index name => (name, index))
    |>.foldl (init := Std.HashMap.emptyWithCapacity dispatch.size)
      fun indices entry => indices.insert entry.1 entry.2

def papDescriptorIndices (descriptors : Array (Array AbiKind)) : Std.HashMap (Array AbiKind) Nat :=
  descriptors.mapIdx (fun index descriptor => (descriptor, index))
    |>.foldl (init := Std.HashMap.emptyWithCapacity descriptors.size)
      fun indices entry => indices.insert entry.1 entry.2

def PapAllocs (dispatch : Array Name) (descriptors : Array (Array AbiKind)) : Maker :=
  fun op p f => ∃ fn arity fixed fields result targetId descriptorId ordinal,
    op = .partialApply fn arity fixed fields result ∧
    (papTargetIndices dispatch).get? fn = some targetId ∧ targetId < UInt32.size ∧
    (papDescriptorIndices descriptors).get? fields = some descriptorId ∧
    Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunction
      (papDescriptorIndices descriptors) ordinal fields result = .ok f ∧
    p = [.i32Const .uint32 (UInt32.ofNat targetId),
      .i32Const .uint32 (UInt32.ofNat arity),
      .call (.declaration f.name)]

def IsPapAlloc (op : RuntimeOp) : Prop :=
  ∃ fn arity fixed fields result, op = .partialApply fn arity fixed fields result

def IsDirectAlloc (op : RuntimeOp) : Prop :=
  IsCtorAlloc op ∨ IsLiteralAlloc op ∨ IsBoxAlloc op

def DirectAllocs : Maker := CtorAllocs.or (LiteralAllocs.or BoxAllocs)

/-- The three single-call families and the closure call with two immediate arguments. -/
def AllocatingOps (op : RuntimeOp) : Prop := IsDirectAlloc op ∨ IsPapAlloc op

def AllocatingMaker (source : Fir.Wasm.Module) : Maker :=
  DirectAllocs.or (PapAllocs source.closureDispatch source.closureDescriptors)

private theorem box_core_of_spec {kind : BoxedScalarKind} {result : AbiKind} {f : Function}
    (spec : BoxFunctionSpec kind result f) : CoreHelper f := by
  cases spec with
  | uint8 => exact boxUInt8Function_pure.toCoreHelper (by decide_names)
  | uint16 => exact boxUInt16Function_pure.toCoreHelper (by decide_names)
  | uint16Tagged => exact boxUInt16TaggedFunction_pure.toCoreHelper (by decide_names)
  | uint32 => exact boxUInt32Function_core
  | uint64 => exact boxUInt64Function_core
  | uint64Object => exact boxUInt64ObjectFunction_core
  | usize => exact boxUSizeFunction_core
  | float32 => exact float32BoxFunction_core
  | float => exact floatBoxFunction_core

theorem alloc_rooted {a : Array Function} {f : Function} (core : CoreHelper f)
    (mem : f ∈ a) (alloc : ∃ g ∈ a, g.name = ResidentAllocator.allocateName) : Rooted a f where
  here := ⟨f, mem, .refl _⟩
  settled := core.settled
  calls := core.calls.imp (fun _ eq => eq.symm ▸ alloc) _
  helper := core.helper
  real := core.nonempty

theorem allocating_core {source : Fir.Wasm.Module} {op : RuntimeOp} {p : List Instruction}
    {f : Function} (made : AllocatingMaker source op p f) : CoreHelper f := by
  rcases made with ((⟨_, _, _, _, _, ctor, _⟩ | ⟨_, _, _, _, lit, _⟩ | ⟨_, _, _, box, _⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, pap, _⟩)
  · exact constructorFunction_core ctor
  · exact literalFunction_core lit
  · exact box_core_of_spec box
  · exact partialApplicationFunction_core pap

theorem allocating_not_cache : ∀ op, AllocatingOps op → ResidentCache.isCacheSet op = false := by
  rintro _ ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, _, rfl⟩) <;> rfl

theorem direct_calls {op : RuntimeOp} {p : List Instruction} {f : Function}
    (made : DirectAllocs op p f) : p = [.call (.declaration f.name)] := by
  rcases made with ⟨_, _, _, _, _, _, call⟩ | ⟨_, _, _, _, _, call⟩ | ⟨_, _, _, _, call⟩ <;> exact call

/-- The only code paths are an untouched symbolic call, a call to a helper,
or the two constants and a call that implement partial application. -/
theorem allocating_falls {source out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    (resolved : Resolved (AllocatingMaker source) AllocatingOps out c ρ)
    {op : RuntimeOp} (one : AllocatingOps op) :
    Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op one with same | ⟨f, made, _⟩
  · rw [same]; simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  rcases made with direct | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩
  · rw [direct_calls direct]; simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  · rw [call]; simp [Linker.Falls, Linker.flows, Linker.flowsOne]

theorem Resolved.directAlloc {source out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    (resolved : Resolved (AllocatingMaker source) AllocatingOps out c ρ) :
    Resolved DirectAllocs IsDirectAlloc out c ρ := by
  refine resolved.pick (fun _ => Or.inl) ?_
  rintro op p f one (made | ⟨_, _, _, _, _, _, _, _, rfl, _⟩)
  · exact made
  rcases one with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e

theorem Resolved.papAlloc {source out : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat}
    (resolved : Resolved (AllocatingMaker source) AllocatingOps out c ρ) :
    Resolved (PapAllocs source.closureDispatch source.closureDescriptors) IsPapAlloc out c ρ := by
  refine resolved.pick (fun _ => Or.inr) ?_
  rintro op p f ⟨_, _, _, _, _, rfl⟩ (made | made)
  · rcases made with ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩ | ⟨_, _, e, _⟩ <;> cases e
  · exact made

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.Compiler.Contract

/-! ## The emitter's closure indices agree with the validated tables -/

private theorem inserted_pair {α β δ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {op : β → α} {name : β → δ} {n : Nat} {bs : Array β} {o : α} {d : δ}
    (found : (bs.foldl (fun t b => t.insert (op b) (name b)) (Std.HashMap.emptyWithCapacity n)).get? o = some d) :
    ∃ b ∈ bs, op b = o ∧ name b = d := by
  rw [← Array.foldl_toList] at found
  have key : ∀ (xs : List β) (t : Std.HashMap α δ),
      (xs.foldl (fun t b => t.insert (op b) (name b)) t).get? o = some d →
      (∃ b ∈ xs, op b = o ∧ name b = d) ∨ t.get? o = some d := by
    intro xs
    induction xs with
    | nil => intro t h; exact .inr h
    | cons x xs ih =>
      intro t h
      rcases ih _ h with ⟨b, mem, eq⟩ | h
      · exact .inl ⟨b, by simp [mem], eq⟩
      · simp only [Std.HashMap.get?_eq_getElem?] at h ⊢
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · next same => exact .inl ⟨x, by simp, beq_iff_eq.mp same, Option.some.inj h⟩
        · exact .inr h
  rcases key _ _ found with ⟨b, mem, eq⟩ | h
  · exact ⟨b, by simpa using mem, eq⟩
  · simp at h

private theorem index_lookup {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {xs : Array α} {key : α} {i : Nat} (unique : xs.toList.Nodup)
    (lookup : ((xs.mapIdx fun j a => (a, j)).foldl
      (init := Std.HashMap.emptyWithCapacity xs.size)
      fun indices pair => indices.insert pair.1 pair.2).get? key = some i) :
    xs.findIdx? (fun a => a == key) = some i := by
  obtain ⟨pair, mem, fst, snd⟩ := inserted_pair (op := Prod.fst) (name := Prod.snd) lookup
  obtain ⟨j, hj, rfl⟩ := Array.exists_of_mem_mapIdx mem
  change xs[j] = key at fst
  change j = i at snd
  subst i key
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨hj, by simp, ?_⟩
  intro l lt same
  have eq := List.nodup_iff_eq_of_getElem_eq.mp unique l j
    (by simpa using Nat.lt_trans lt hj) (by simpa using hj)
    (by simpa using beq_iff_eq.mp same)
  exact lt.ne eq

theorem compiled_prepared_tables_nodup
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art) :
    (BinaryNames.prepare art.source).closureDispatch.toList.Nodup ∧
    (BinaryNames.prepare art.source).closureDescriptors.toList.Nodup := by
  obtain ⟨source, lowered, valid, _separate⟩ := FirTalos.Renaming.compiled_separate ok
  have sourceEq : source = art.source := by
    apply Except.ok.inj
    exact lowered.symm.trans (Fir.Compiler.Contract.compileBinaryArtifact_source ok)
  subst source
  rcases (FirTalos.Renaming.names_iff (BinaryNames.prepare art.source)).mp
      (FirTalos.Renaming.valid_shape valid).1 with
    ⟨_defined, dispatchNodup, descriptorsUnique, _operationsListed⟩
  exact ⟨dispatchNodup,
    (FirTalos.Renaming.noDuplicate (BinaryNames.prepare art.source).closureDescriptors).mp
      descriptorsUnique⟩

end FirTalos.Binary.HelperStays

/-! ## Binding loops, constructors and literals -/

namespace FirTalos.Binary.HelperStays

open Fir.Wasm
open FirTalos.Linker (bind_ok)

/-- A successful binding loop keeps the functions it started with and installs
each helper, whether by appending it or by finding an identical definition. -/
private theorem installed_bindings {ε β : Type} (fn : β → Function)
    {step : Array Function → β → Except ε (Array Function)}
    (adds : ∀ {a b x}, step a x = .ok b → fn x ∈ b ∧ ∀ f ∈ a, f ∈ b)
    {xs : Array β} {a b : Array Function} (ok : xs.foldlM step a = .ok b) :
    (∀ x ∈ xs, fn x ∈ b) ∧ ∀ f ∈ a, f ∈ b := by
  rw [← Array.foldlM_toList] at ok
  have loop : ∀ (ys : List β) (z : Array Function), ys.foldlM step z = .ok b →
      (∀ x ∈ ys, fn x ∈ b) ∧ ∀ f ∈ z, f ∈ b := by
    intro ys
    induction ys with
    | nil => intro z h; cases h; exact ⟨(fun _ h => nomatch h), fun _ h => h⟩
    | cons y ys ih =>
      intro z h
      rw [List.foldlM_cons] at h
      obtain ⟨mid, first, rest⟩ := bind_ok h
      obtain ⟨here, keep⟩ := adds first
      obtain ⟨later, kept⟩ := ih mid rest
      refine ⟨fun x mem => ?_, fun f hf => kept f (keep f hf)⟩
      rcases List.mem_cons.mp mem with rfl | tail
      · exact kept _ here
      · exact later _ tail
  simpa only [Array.mem_toList_iff] using loop xs.toList a ok

open Fir.Wasm.Emit
open FirTalos.Binary.CoreHelperStays

private theorem rooted_binding {ε β : Type} (fn : β → Function)
    {step : Array Function → β → Except ε (Array Function)}
    (adds : ∀ {a b x}, step a x = .ok b → fn x ∈ b ∧ ∀ f ∈ a, f ∈ b)
    {bs : Array β} {a out : Array Function} {b : β} {rewrite : Function → Function}
    (names : ∀ f, (rewrite f).name = f.name)
    (has : a.any (·.name == ResidentAllocator.allocateName) = true)
    (ok : bs.foldlM step (a.map rewrite) = .ok out)
    (mem : b ∈ bs) (core : CoreHelper (fn b)) : Rooted out (fn b) := by
  obtain ⟨added, kept⟩ := installed_bindings fn adds ok
  obtain ⟨source, sourceMem, sourceName⟩ := Array.any_eq_true'.mp has
  have baseMem : rewrite source ∈ a.map rewrite := Array.mem_map.mpr ⟨source, sourceMem, rfl⟩
  exact alloc_rooted core (added b mem)
    ⟨_, kept _ baseMem, (names source).trans (beq_iff_eq.mp sourceName)⟩

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (bind_ok)
open FirTalos.Binary.CoreHelperStays
open Fir.Wasm.Emit.ResidentLinker (applyStep)
open Fir.Wasm.Emit.ResidentConstructor
open private rewriteInstruction from Fir.Wasm.Emit.ResidentConstructor
open Fir.Wasm.Emit.ResidentConstructor (Binding Binding.operation Binding.name Binding.function
  installBinding rewriteFunction)

private theorem constructorFunction_name {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (made : constructorFunction ordinal op = .ok f) :
    f.name = constructorName ordinal := by
  cases op with
  | allocCtor info fields result =>
    unfold constructorFunction at made
    dsimp only at made
    simp only [Bind.bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at made
    split at made
    · split at made
      · split at made
        · obtain ⟨_, _, made⟩ := bind_ok made
          cases made
          rfl
        · cases made
      · obtain ⟨_, _, made⟩ := bind_ok made
        obtain ⟨_, _, made⟩ := bind_ok made
        obtain ⟨_, _, made⟩ := bind_ok made
        obtain ⟨_, _, made⟩ := bind_ok made
        obtain ⟨_, _, made⟩ := bind_ok made
        cases made
        rfl
    · cases made
  | _ => unfold constructorFunction at made; cases made

private theorem constructors_puts {op : RuntimeOp}
    (one : IsCtorAlloc op) (m : Fir.Wasm.Module) :
    Post (fun out => Puts CtorAllocs op m.functions out.functions)
      (ResidentConstructor.internalizeConstructors m false) := by
  obtain ⟨info, fields, result, rfl⟩ := one
  unfold ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i allocatorPresent memoryCompatible bindings made fs loop
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    (fun names b => names.insert (Binding.operation b) (Binding.name b))
  let base := m.functions.map (rewriteFunction names)
  have installed : bindings.foldlM installBinding base = .ok fs := loop
  have track : Track (· = .allocCtor info fields result) base fs :=
    Track.foldlM (fun _ _ _ h => ResidentConstructor_installs h) installed
  refine Puts.map (φ := rewriteInstruction _) (Rewriter.mapCalls _ _) ?_ track
  rw [rewriteInstruction, Instruction.mapCalls]
  split
  · next name found =>
    obtain ⟨b, mem, same, eq⟩ := entry_of found
    have good := mapM_every (Q := fun b =>
      Binding.operation b = .allocCtor info fields result →
        ∃ k, ResidentConstructor.constructorFunction k (.allocCtor info fields result) = .ok (Binding.function b) ∧
          Binding.name b = (Binding.function b).name) made (fun x _ => ?_) b mem same
    · obtain ⟨k, made, named⟩ := good
      have root : Rooted fs (Binding.function b) := by
        refine rooted_binding Binding.function (rewrite := rewriteFunction names) ?_
          (fun _ => rfl) allocatorPresent installed mem (constructorFunction_core made)
        intro a g x run
        unfold installBinding at run
        split at run
        · cases run
        · cases run
          exact ⟨Array.mem_push.mpr (.inr rfl), fun _ h => Array.mem_push.mpr (.inl h)⟩
      rw [← eq, named]
      exact .inr ⟨_, ⟨k, info, fields, result, rfl, made, rfl⟩, root, by simp [Calls, CallsOne]⟩
    · obtain ⟨candidate, k⟩ := x
      post
      rename_i f made'
      intro e
      change candidate = _ at e
      subst candidate
      exact ⟨k, made', (constructorFunction_name made').symm⟩
  · exact .inl rfl

theorem constructors_known (s : ResidentLinker.Step) : Known CtorAllocs IsCtorAlloc s := by
  intro plain op one
  by_cases ct : s = .constructors
  · subst s
    refine Puts.does fun m => ?_
    unfold applyStep
    exact HelperExports.transform_post (constructors_puts one m)
  obtain ⟨_, _, _, rfl⟩ := one
  refine Does.other plain ?_
  cases s <;> first | rfl | exact absurd rfl ct

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (bind_ok)
open FirTalos.Binary.CoreHelperStays
open Fir.Wasm.Emit.ResidentLinker (applyStep)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentLiteral
open Fir.Wasm.Emit.ResidentLiteral (naturalFunction stringFunction)
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching operationName rewriteFunction
  installBinding Binding Binding.operation Binding.name Binding.function)

private theorem literalFunction_name {ordinal : Nat} {op : RuntimeOp} {f : Function}
    (ok : ResidentLiteral.literalFunction ordinal op = .ok f) :
    f.name = operationName ordinal op := by
  unfold ResidentLiteral.literalFunction at ok
  simp only [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases op with
    | literal lit res =>
      cases lit with
      | nat val =>
        unfold naturalFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
        split at ok
        · split at ok
          · obtain ⟨_, _, ok⟩ := bind_ok ok
            cases ok
            rfl
          · obtain ⟨_, _, ok⟩ := bind_ok ok
            obtain ⟨_, _, ok⟩ := bind_ok ok
            cases ok
            rfl
        · cases ok
      | str val =>
        unfold stringFunction at ok
        simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
        split at ok
        · obtain ⟨_, _, ok⟩ := bind_ok ok
          obtain ⟨_, _, ok⟩ := bind_ok ok
          cases ok
          rfl
        · cases ok
      | _ => cases ok
    | _ => cases ok
  · cases ok

private theorem literal_puts {p : RuntimeOp → Bool} {op : RuntimeOp}
    (one : IsLiteralAlloc op) (m : Fir.Wasm.Module) :
    Post (fun out => Puts LiteralAllocs op m.functions out.functions)
      (internalizeMatching p m false) := by
  obtain ⟨value, result, rfl⟩ := one
  unfold internalizeMatching
  simp only [Bool.false_eq_true, ite_false]
  post
  rename_i allocatorPresent memoryCompatible bindings made fs loop
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    (fun names b => names.insert (Binding.operation b) (Binding.name b))
  let base := m.functions.map (rewriteFunction names)
  have installed : bindings.foldlM installBinding base = .ok fs := loop
  have track : Track (· = .literal value result) base fs :=
    Track.foldlM (fun _ _ _ h => ResidentLiteral_installs h) installed
  refine Puts.map (φ := rewriteInstruction _) (Rewriter.mapCalls _ _) ?_ track
  rw [rewriteInstruction, Instruction.mapCalls]
  split
  · next name found =>
    obtain ⟨b, mem, same, eq⟩ := entry_of found
    have good := mapM_every (Q := fun b =>
      Binding.operation b = .literal value result →
        ∃ k, ResidentLiteral.literalFunction k (.literal value result) = .ok (Binding.function b) ∧
          Binding.name b = (Binding.function b).name) made (fun x _ => ?_) b mem same
    · obtain ⟨k, made, named⟩ := good
      have root : Rooted fs (Binding.function b) := by
        refine rooted_binding Binding.function (rewrite := rewriteFunction names) ?_
          (fun _ => rfl) allocatorPresent installed mem (literalFunction_core made)
        intro a g x run
        unfold installBinding at run
        split at run
        · cases run
        · cases run
          exact ⟨Array.mem_push.mpr (.inr rfl), fun _ h => Array.mem_push.mpr (.inl h)⟩
      rw [← eq, named]
      exact .inr ⟨_, ⟨k, value, result, rfl, made, rfl⟩, root, by simp [Calls, CallsOne]⟩
    · obtain ⟨candidate, k⟩ := x
      post
      rename_i f made'
      intro e
      change candidate = _ at e
      subst candidate
      exact ⟨k, made', (literalFunction_name made').symm⟩
  · exact .inl rfl

theorem literalAllocs_known
    (s : ResidentLinker.Step) : Known LiteralAllocs IsLiteralAlloc s := by
  intro plain op one
  by_cases natural : s = .immediateNaturals
  · rw [natural]
    refine Puts.does fun m => ?_
    unfold applyStep
    exact HelperExports.transform_post
      (literal_puts (p := ResidentLiteral.isNaturalLiteral) one m)
  by_cases string : s = .stringLiterals
  · rw [string]
    refine Puts.does fun m => ?_
    unfold applyStep
    exact HelperExports.transform_post
      (literal_puts (p := ResidentLiteral.isStringLiteral) one m)
  refine .other plain ?_
  obtain ⟨value, result, rfl⟩ := one
  cases s <;> first | rfl | exact absurd rfl natural | exact absurd rfl string

end FirTalos.Binary.HelperStays

/-! ## Scalar and floating-point boxes -/

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete
open FirTalos.Binary.CoreHelperStays
open FirTalos.Linking
open Fir.Wasm.Emit.ResidentAllocator (allocateName)
open Fir.Wasm.Emit.ResidentLinker (applyStep)

private theorem box_rooted {a : Array Function} {kind : BoxedScalarKind} {result : AbiKind} {f : Function}
    (spec : BoxFunctionSpec kind result f) (mem : f ∈ a)
    (alloc : ∃ g ∈ a, g.name = allocateName) : Rooted a f :=
  alloc_rooted (box_core_of_spec spec) mem alloc

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays
open private box_rewrites floatExternal_rewrites from FirTalos.Binary.HelperStays
open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit FirTalos.Linking
open FirTalos.Binary.HelperExports (Post)
open Fir.Wasm.Emit.ResidentAllocator (allocateName)
open Fir.Wasm.Emit.ResidentLinker (applyStep)

open private rewriteInstruction from Fir.Wasm.Emit.ResidentScalarBox
open Fir.Wasm.Emit.ResidentScalarBox (runtimeName? runtimeFunction installBinding Binding
  Binding.operation Binding.name Binding.function)

private theorem supported_box_spec {op : RuntimeOp} (isbox : IsBoxAlloc op) (supported : isBox op = true) :
    ∃ kind result f, op = .box kind.abiKind result ∧ BoxFunctionSpec kind result f ∧
      runtimeName? op = some f.name ∧ runtimeFunction op = .ok f := by
  rcases isbox with ⟨scalar, result, rfl⟩
  cases scalar <;> cases result <;> simp [isBox, runtimeName?] at supported
  all_goals
    first
    | exact ⟨.uint8, .tagged, ResidentScalarBox.boxUInt8Function, rfl, .uint8, rfl, rfl⟩
    | exact ⟨.uint16, .tobject, ResidentScalarBox.boxUInt16Function, rfl, .uint16, rfl, rfl⟩
    | exact ⟨.uint16, .tagged, ResidentScalarBox.boxUInt16TaggedFunction, rfl, .uint16Tagged, rfl, rfl⟩
    | exact ⟨.uint32, .tobject, ResidentScalarBox.boxUInt32Function, rfl, .uint32, rfl, rfl⟩
    | exact ⟨.uint64, .tobject, ResidentScalarBox.boxUInt64Function, rfl, .uint64, rfl, rfl⟩
    | exact ⟨.uint64, .object, ResidentScalarBox.boxUInt64ObjectFunction, rfl, .uint64Object, rfl, rfl⟩
    | exact ⟨.usize, .tobject, ResidentScalarBox.boxUSizeFunction, rfl, .usize, rfl, rfl⟩

private theorem box_install {a b : Array Function} {x : Binding}
    (run : installBinding a x = .ok b) :
    Binding.function x ∈ b ∧ ∀ f ∈ a, f ∈ b := by
  unfold installBinding at run
  split at run
  · cases run
    exact ⟨Array.mem_push.mpr (.inr rfl), fun _ mem => Array.mem_push.mpr (.inl mem)⟩
  · rename_i existing found
    split at run
    · rename_i same
      cases run
      have eq : existing = Binding.function x := beq_iff_eq.mp same
      exact ⟨eq ▸ Array.mem_of_find?_eq_some found, fun _ mem => mem⟩
    · cases run

private theorem scalarBoxesAvailable_puts
    (m : Module) (alloc : ∃ g ∈ m.functions, g.name = allocateName)
    {op : RuntimeOp} (isbox : IsBoxAlloc op) :
    Post (fun out => Puts BoxAllocs op m.functions out.functions)
      (applyStep false .scalarBoxesAvailable m) := by
  unfold applyStep
  dsimp only
  refine HelperExports.transform_post ?_
  unfold ResidentScalarBox.internalizeAvailable
  unfold ResidentScalarBox.internalizeOperations
  simp only [Bool.false_eq_true, ↓reduceIte]
  post
  all_goals
    rename_i bindings made functions installed ext
    have eachBinding : ∀ b ∈ bindings,
        ∃ x ∈ (m.runtimeOperations.filter (fun x => (runtimeName? x).isSome)),
          Binding.operation b = x ∧
            (∀ box : IsBoxAlloc x, ∃ kind result f,
              x = .box kind.abiKind result ∧ BoxFunctionSpec kind result f ∧
                Binding.name b = f.name ∧ Binding.function b = f) := by
      refine mapM_every (Q := fun b => ∃ x ∈ (m.runtimeOperations.filter (fun x => (runtimeName? x).isSome)),
        Binding.operation b = x ∧
          (∀ box : IsBoxAlloc x, ∃ kind result f,
            x = .box kind.abiKind result ∧ BoxFunctionSpec kind result f ∧
              Binding.name b = f.name ∧ Binding.function b = f)) made ?_
      intro x mem
      post
      rename_i _ generatedName generatedNameEq _ generatedFunction generatedFunctionEq
      refine ⟨x, mem, rfl, ?_⟩
      intro box
      have hbox : isBox x = true := (Array.mem_filter.mp mem).2
      obtain ⟨kind, result, f, opEq, spec, nameEq, functionEq⟩ := supported_box_spec box hbox
      have nameSame : generatedName = f.name := Option.some.inj (generatedNameEq.symm.trans nameEq)
      have functionSame : generatedFunction = f := Except.ok.inj (generatedFunctionEq.symm.trans functionEq)
      exact ⟨kind, result, f, opEq, spec, nameSame, functionSame⟩
    rcases alloc with ⟨allocFn, allocMem, allocNameEq⟩
    let mapped := m.functions.map fun fn => { fn with body := fn.body.map (rewriteInstruction bindings) }
    have foldTrack : Track (· = op) mapped functions :=
      Track.foldlM (fun _ _ _ run => ResidentScalarBox_installs (W := (· = op)) run) installed
    suffices result : Puts BoxAllocs op m.functions functions by
      first
      | exact result
      | exact result.next ((Track.refl (W := (· = op)) functions).push
          ResidentScalarBox.uint32DecEqFunction)
    cases found : bindings.find? (fun b => Binding.operation b == op) with
    | none =>
      have rewrites : Track (· = op) m.functions mapped :=
        Track.map (box_rewrites (r := bindings) (W := (· = op)) (by
          intro q same
          cases same
          exact found))
      exact (rewrites.trans foldTrack).puts
    | some b =>
      have bMem : b ∈ bindings := Array.mem_of_find?_eq_some found
      obtain ⟨x, _, bOp, xBox⟩ := eachBinding b bMem
      have selected : Binding.operation b == op := by
        simpa using (Array.find?_eq_some_iff_getElem.mp found).1
      have bOpEq : Binding.operation b = op := beq_iff_eq.mp selected
      have xEq : x = op := bOp.symm.trans bOpEq
      have xIsBox : IsBoxAlloc x := by rw [xEq]; exact isbox
      obtain ⟨kind, result, f, helperOpEq, spec, nameEq, functionEq⟩ := xBox xIsBox
      have opEq : op = .box kind.abiKind result := xEq.symm.trans helperOpEq
      have fMemBase : f ∈ functions := by
        rw [← functionEq]
        exact (installed_bindings Binding.function box_install installed).1 b bMem
      have allocMapped : ({allocFn with body := allocFn.body.map (rewriteInstruction bindings)}) ∈ mapped := by
        exact Array.mem_map.mpr ⟨allocFn, allocMem, rfl⟩
      have allocBase : ∃ g ∈ functions, g.name = allocateName := by
        obtain ⟨g, gMem, gName⟩ := foldTrack.names _ allocMapped
        exact ⟨g, gMem, gName.trans allocNameEq⟩
      have rooted : Rooted functions f := box_rooted spec fMemBase allocBase
      have maker : BoxAllocs op [.call (.declaration f.name)] f := ⟨kind, result, opEq, spec, rfl⟩
      have stands : Stands BoxAllocs functions op [rewriteInstruction bindings (.call (.runtime op))] := by
        have rewriteCall : rewriteInstruction bindings (.call (.runtime op)) = .call (.declaration f.name) := by
          unfold rewriteInstruction Instruction.mapCalls
          simp only [found, Option.map_some, nameEq]
        rw [rewriteCall]
        refine .inr ⟨f, maker, rooted, ?_⟩
        simp [Calls, CallsOne]
      have rew : Rewriter (rewriteInstruction bindings) := Rewriter.mapCalls _ _
      exact Puts.map rew stands foldTrack

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays

open private box_rewrites floatExternal_rewrites from FirTalos.Binary.HelperStays
open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete FirTalos.Concrete
open FirTalos.Linking
open Fir.Wasm.Emit.ResidentAllocator (allocateName)
open private rewriteRuntimeFunction rewriteExternalInstruction from Fir.Wasm.Emit.ResidentFloat
open Fir.Wasm.Emit.ResidentFloat (runtimeName? runtimeFunction internalizeRuntime
  internalizeRuntimeOne rewriteRuntimeInstruction)
open Fir.Wasm.Emit.ResidentLinker (applyStep)

private theorem runtimeOne_functions
    {m out : Fir.Wasm.Module} {op : RuntimeOp} {name : Name} {helper : Function}
    (nameEq : runtimeName? op = some name)
    (helperEq : runtimeFunction op = .ok helper)
    (run : internalizeRuntimeOne m op = .ok out) :
    out.functions = (m.functions.map (rewriteRuntimeFunction op name)).push helper := by
  unfold internalizeRuntimeOne at run
  simp only [nameEq, helperEq] at run
  split at run
  · cases run
  · cases run
    rfl

private theorem runtimeOne_decomp
    {m out : Fir.Wasm.Module} {op : RuntimeOp}
    (run : internalizeRuntimeOne m op = .ok out) :
    ∃ name helper, runtimeName? op = some name ∧
      runtimeFunction op = .ok helper ∧
      out.functions = (m.functions.map (rewriteRuntimeFunction op name)).push helper := by
  unfold internalizeRuntimeOne at run
  cases runtimeNameEq : runtimeName? op with
  | none => simp [runtimeNameEq] at run
  | some runtimeName =>
    cases helperEq : runtimeFunction op with
    | error failure =>
      simp only [runtimeNameEq, helperEq] at run
      split at run <;> cases run
    | ok f =>
      simp only [runtimeNameEq, helperEq] at run
      split at run
      · cases run
      · cases run
        exact ⟨runtimeName, f, rfl, rfl, rfl⟩

private theorem runtimeOne_allocator
    {m out : Fir.Wasm.Module} {op : RuntimeOp}
    (run : internalizeRuntimeOne m op = .ok out)
    (alloc : ∃ g ∈ m.functions, g.name = allocateName) :
    ∃ g ∈ out.functions, g.name = allocateName := by
  obtain ⟨name, helper, _, _, functions⟩ := runtimeOne_decomp run
  obtain ⟨g, member, named⟩ := alloc
  refine ⟨{ g with body := g.body.map (rewriteRuntimeInstruction op name) }, ?_, ?_⟩
  · rw [functions]
    apply Array.mem_push.mpr
    exact Or.inl (Array.mem_map.mpr ⟨g, member, rfl⟩)
  · exact named

private theorem runtimeOne_track_other
    {m out : Fir.Wasm.Module} {target op : RuntimeOp}
    (different : op ≠ target)
    (run : internalizeRuntimeOne m op = .ok out) :
    Track (· = target) m.functions out.functions := by
  obtain ⟨name, helper, _, _, functions⟩ := runtimeOne_decomp run
  rw [functions]
  apply Track.push
  apply Track.map
  intro f
  exact float_rewrites (W := fun candidate => candidate = target)
    (fun equal => different equal) name f

private theorem runtimeOne_preservesName
    {m out : Fir.Wasm.Module} {op : RuntimeOp} {name : Name}
    (run : internalizeRuntimeOne m op = .ok out)
    (member : ∃ g ∈ m.functions, g.name = name) :
    ∃ g ∈ out.functions, g.name = name := by
  obtain ⟨runtimeName, helper, _, _, functions⟩ := runtimeOne_decomp run
  obtain ⟨g, member, named⟩ := member
  refine ⟨{ g with body := g.body.map (rewriteRuntimeInstruction op runtimeName) }, ?_, ?_⟩
  · rw [functions]
    apply Array.mem_push.mpr
    exact Or.inl (Array.mem_map.mpr ⟨g, member, rfl⟩)
  · exact named

private theorem runtimeOne_fails_of_name
    {m out : Fir.Wasm.Module} {op : RuntimeOp} {f : Function}
    (nameEq : runtimeName? op = some f.name)
    (member : f ∈ m.functions)
    (run : internalizeRuntimeOne m op = .ok out) : False := by
  unfold internalizeRuntimeOne at run
  have present : m.functions.any (fun g => g.name == f.name) = true := by
    apply Array.any_eq_true'.mpr
    exact ⟨f, member, by simp⟩
  simp [nameEq, present, Bind.bind, Except.bind] at run

private theorem runtimeFold_track_other
    {target : RuntimeOp} {ops : List RuntimeOp} {m out : Fir.Wasm.Module}
    (different : ∀ op ∈ ops, op ≠ target)
    (run : ops.foldlM (init := m) internalizeRuntimeOne = .ok out) :
    Track (· = target) m.functions out.functions := by
  induction ops generalizing m out with
  | nil => cases run; exact Track.refl _
  | cons op rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨middle, first, restRun⟩ := FirTalos.Linker.bind_ok run
    have firstTrack := runtimeOne_track_other
      (target := target) (different op (by simp)) first
    have tailTrack := ih (m := middle) (out := out)
      (fun next member => different next (by simp [member])) restRun
    exact Track.trans firstTrack tailTrack

private theorem runtimeFold_noTarget
    {target : RuntimeOp} {ops : List RuntimeOp} {m out : Fir.Wasm.Module}
    {name : Name}
    (nameEq : runtimeName? target = some name)
    (nameMem : ∃ g ∈ m.functions, g.name = name)
    (run : ops.foldlM (init := m) internalizeRuntimeOne = .ok out) :
    ∀ op ∈ ops, op ≠ target := by
  induction ops generalizing m out with
  | nil => intro op member; cases member
  | cons op rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨middle, first, restRun⟩ := FirTalos.Linker.bind_ok run
    intro next member
    rcases List.mem_cons.mp member with head | tail
    · subst next
      intro same
      subst op
      obtain ⟨g, gMem, gName⟩ := nameMem
      have gNameEq : runtimeName? target = some g.name := by rw [gName]; exact nameEq
      exact runtimeOne_fails_of_name gNameEq gMem first
    · have nameMid := runtimeOne_preservesName first nameMem
      exact ih nameMid restRun next tail

private theorem puts_refl (op : RuntimeOp) (functions : Array Function) :
    Puts BoxAllocs op functions functions := by
  refine ⟨[.call (.runtime op)], .inl rfl, ?_⟩
  intro i f at_ cells
  refine ⟨f, at_, cells, ?_⟩
  intro j l block
  exact block

private theorem boxOne_puts
    {m out : Fir.Wasm.Module} {kind : BoxedScalarKind} {result : AbiKind}
    {f : Function} (spec : BoxFunctionSpec kind result f)
    (nameEq : runtimeName? (.box kind.abiKind result) = some f.name)
    (functionEq : runtimeFunction (.box kind.abiKind result) = .ok f)
    (alloc : ∃ g ∈ m.functions, g.name = allocateName)
    (run : internalizeRuntimeOne m (.box kind.abiKind result) = .ok out) :
    Puts BoxAllocs (.box kind.abiKind result) m.functions out.functions := by
  let op : RuntimeOp := .box kind.abiKind result
  let φ : Instruction → Instruction := rewriteRuntimeInstruction op f.name
  have functionsEq := runtimeOne_functions nameEq functionEq run
  have allocOut := runtimeOne_allocator run alloc
  have helperMem : f ∈ out.functions := by
    rw [functionsEq]
    exact Array.mem_push.mpr (.inr rfl)
  have rootedOut := box_rooted spec helperMem allocOut
  have rewritesCall : φ (.call (.runtime op)) = .call (.declaration f.name) := by
    simp [φ, rewriteRuntimeInstruction, Instruction.mapCalls]
  have stands : Stands BoxAllocs out.functions op [φ (.call (.runtime op))] := by
    rw [rewritesCall]
    refine .inr ⟨f, ?_, rootedOut, ?_⟩
    · exact ⟨kind, result, rfl, spec, rfl⟩
    · simp [Calls, CallsOne]
  have rewriter : Rewriter φ := by
    dsimp [φ]
    exact Rewriter.mapCalls _ _
  have rest : Track (· = op)
      (m.functions.map fun g => { g with body := g.body.map φ }) out.functions := by
    rw [functionsEq]
    exact Track.push f (Track.refl _)
  exact Puts.map rewriter stands rest

private theorem runtimeFold_puts
    {target : RuntimeOp} {kind : BoxedScalarKind} {result : AbiKind}
    {helper : Function} (spec : BoxFunctionSpec kind result helper)
    (targetEq : target = .box kind.abiKind result)
    (nameEq : runtimeName? target = some helper.name)
    (functionEq : runtimeFunction target = .ok helper)
    {ops : List RuntimeOp} {m out : Fir.Wasm.Module}
    (alloc : ∃ g ∈ m.functions, g.name = allocateName)
    (run : ops.foldlM (init := m) internalizeRuntimeOne = .ok out) :
    Puts BoxAllocs target m.functions out.functions := by
  subst target
  induction ops generalizing m out with
  | nil => cases run; exact puts_refl (.box kind.abiKind result) m.functions
  | cons op rest ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨middle, first, restRun⟩ := FirTalos.Linker.bind_ok run
    by_cases targetStep : op = .box kind.abiKind result
    · cases targetStep
      have firstPuts := boxOne_puts spec nameEq functionEq alloc first
      have helperMem : helper ∈ middle.functions := by
        have functionsEq := runtimeOne_functions nameEq functionEq first
        rw [functionsEq]
        exact Array.mem_push.mpr (.inr rfl)
      have nameMem : ∃ g ∈ middle.functions, g.name = helper.name :=
        ⟨helper, helperMem, rfl⟩
      have restOther := runtimeFold_noTarget nameEq nameMem restRun
      exact Puts.next firstPuts (runtimeFold_track_other restOther restRun)
    · have firstTrack := runtimeOne_track_other targetStep first
      have allocMiddle := runtimeOne_allocator first alloc
      exact Puts.first firstTrack (ih allocMiddle restRun)

private theorem float_runtime_puts {op : RuntimeOp} (box : IsBoxAlloc op)
    (touch : isFloat op = true) {m out : Fir.Wasm.Module}
    (alloc : ∃ g ∈ m.functions, g.name = allocateName)
    (ok : internalizeRuntime m = .ok out) : Puts BoxAllocs op m.functions out.functions := by
  have good : ∃ kind result f, BoxFunctionSpec kind result f ∧ op = .box kind.abiKind result ∧
      runtimeName? op = some f.name ∧ runtimeFunction op = .ok f := by
    obtain ⟨scalar, result, rfl⟩ := box
    cases scalar <;> cases result <;> simp [isFloat, runtimeName?] at touch
    all_goals first
      | exact ⟨_, _, _, .float32, rfl, rfl, rfl⟩
      | exact ⟨_, _, _, .float, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, spec, eq, name, emit⟩ := good
  unfold internalizeRuntime at ok
  rw [← Array.foldlM_toList] at ok
  exact runtimeFold_puts spec eq name emit alloc ok

private theorem puts_at {G : Maker} {op : RuntimeOp} {s : ResidentLinker.Step} {m : Fir.Wasm.Module}
    (post : HelperExports.Post (fun out => Puts G op m.functions out.functions)
      (applyStep false s m)) : DoesAt G op s m := by
  intro out ok
  obtain ⟨p, stands, blocks⟩ := post out ok
  refine ⟨p, stands, fun i f at_ cells => ?_⟩
  obtain ⟨g, there, _, placed⟩ := blocks i f at_ cells
  exact ⟨g, there, placed⟩

private theorem float_strict_placed {op : RuntimeOp} (box : IsBoxAlloc op)
    {m : Fir.Wasm.Module} (alloc : ∃ g ∈ m.functions, g.name = allocateName) :
    DoesAt BoxAllocs op .floatStrict m := by
  cases touch : isFloat op with
  | false => exact Does.other (step := .floatStrict) rfl touch m
  | true =>
    apply puts_at
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentFloat.internalize
    simp only [Bool.false_eq_true, ite_false]
    post
    exact (float_runtime_puts box touch alloc (by assumption)).next
      (Track.append _ (Track.map (floatExternal_rewrites Float_none)))

private theorem float_available_placed {op : RuntimeOp} (box : IsBoxAlloc op)
    {m : Fir.Wasm.Module} (alloc : ∃ g ∈ m.functions, g.name = allocateName) :
    DoesAt BoxAllocs op .floatAvailable m := by
  cases touch : isFloat op with
  | false => exact Does.other (step := .floatAvailable) rfl touch m
  | true =>
    apply puts_at
    unfold applyStep
    refine HelperExports.transform_post ?_
    unfold ResidentFloat.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals first
      | exact (Track.refl m.functions).puts
      | exact (float_runtime_puts box touch alloc (by assumption)).next
          (Track.append _ (Track.map (floatExternal_rewrites (absent_filter Float_none _))))

end FirTalos.Binary.HelperStays

/-! ## Partial applications and shared closure helpers -/

namespace FirTalos.Binary.HelperStays

open Lean Fir.Wasm Fir.Wasm.Emit
open private rewriteInstructions rewriteInstruction from Fir.Wasm.Emit.ResidentClosureAllocation
open Fir.Wasm.Emit.ResidentClosureAllocation (Binding RewriteBinding)
open private helperKey? collectHelperKeys checkedWord from Fir.Wasm.Emit.ResidentClosureAllocation
open Fir.Wasm.Emit.ResidentClosureAllocation (HelperKey HelperKey.fields HelperKey.result
  HelperKey.mk Binding.key Binding.name Binding.function Binding.mk RewriteBinding.name
  RewriteBinding.targetId RewriteBinding.arity RewriteBinding.mk)
open FirTalos.Linker (bind_ok)

open FirTalos.Binary.CoreHelperStays
open Fir.Wasm.Emit.ResidentLinker (applyStep)

private theorem inserted_by {ε β : Type} {ops : Array RuntimeOp} {n : Nat}
    {step : Std.HashMap RuntimeOp β → RuntimeOp → Except ε (Std.HashMap RuntimeOp β)}
    {table : Std.HashMap RuntimeOp β} {op : RuntimeOp} {value : β}
    (built : ops.foldlM step (Std.HashMap.emptyWithCapacity n) = .ok table)
    (found : table.get? op = some value)
    (P : RuntimeOp → β → Prop)
    (writes : ∀ t x u, step t x = .ok u → ∃ b, u = t.insert x b ∧ P x b) :
    P op value := by
  have loop : ∀ (xs : List RuntimeOp) (t : Std.HashMap RuntimeOp β),
      xs.foldlM step t = .ok table →
      t.get? op = some value ∨ P op value := by
    intro xs
    induction xs with
    | nil =>
      intro t h
      cases h
      exact .inl found
    | cons x xs ih =>
      intro t h
      rw [List.foldlM_cons] at h
      obtain ⟨u, first, rest⟩ := bind_ok h
      rcases ih u rest with hit | later
      · obtain ⟨b, rfl, good⟩ := writes t x u first
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hit
        split at hit
        · rename_i eq
          cases eq_of_beq eq
          cases hit
          exact .inr good
        · exact .inl hit
      · exact .inr later
  rw [← Array.foldlM_toList] at built
  exact (loop _ _ built).resolve_left (by simp)

private theorem pap_blocks {r : Std.HashMap RuntimeOp RewriteBinding}
    {a extra : Array Fir.Wasm.Function} {op : RuntimeOp} :
    ∀ (i : Nat) (f : Fir.Wasm.Function), a[i]? = some f → Cells f →
      ∃ g : Fir.Wasm.Function,
        (a.map (fun fn => { fn with body := rewriteInstructions r fn.body }) ++ extra)[i]? = some g ∧
        ∀ (j : Nat) l, f.body[j]? = some (.block l [.call (.runtime op)]) →
          g.body[j]? = some (.block l (rewriteInstructions r [.call (.runtime op)])) := by
  intro i f at_ cells
  have lt := (Array.getElem?_eq_some_iff.mp at_).1
  refine ⟨{ f with body := rewriteInstructions r f.body }, ?_, ?_⟩
  · rw [Array.getElem?_append_left (by simpa using lt), Array.getElem?_map, at_]; rfl
  intro j l block
  have key : ∀ p : List Instruction, (∀ i ∈ p, ∃ l b, i = .block l b) →
      p.flatMap (rewriteInstruction r) = p.map fun i => (rewriteInstruction r i).headD i := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons i p ih =>
      intro all
      obtain ⟨lbl, b, rfl⟩ := all i (by simp)
      rw [List.flatMap_cons, List.map_cons, ih fun k h => all k (by simp [h]), rewriteInstruction]
      rfl
  change (rewriteInstructions r f.body)[j]? = _
  rw [rewriteInstructions, key _ cells.blocks, List.getElem?_map, block]
  simp only [Option.map_some, rewriteInstruction]
  rfl

private def papOperations (m : Fir.Wasm.Module) : Array RuntimeOp :=
  m.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication

private def papKeys (m : Fir.Wasm.Module) : Array HelperKey :=
  collectHelperKeys (papOperations m)

private def papBindingStep (m : Fir.Wasm.Module) (ordinal : Nat) (key : HelperKey) :
    Except ResidentClosureAllocation.LinkError Binding := do
  let name := ResidentClosureAllocation.partialApplicationName ordinal
  if (m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.imports.size) fun declarations import_ =>
      match import_.declaration? with
      | some declaration => declarations.insert declaration
      | none => declarations).contains name ||
      (m.functions.foldl (init := Std.HashSet.emptyWithCapacity (m.functions.size + (papOperations m).size))
        fun names function => names.insert function.name).contains name ||
      (m.exports.foldl (init := Std.HashSet.emptyWithCapacity (m.exports.size + (papOperations m).size))
        fun names exportName => names.insert exportName).contains name then
    throw (.reservedDeclaration name)
  let function ← ResidentClosureAllocation.partialApplicationFunction
    (papDescriptorIndices m.closureDescriptors) ordinal (HelperKey.fields key) (HelperKey.result key)
  return Binding.mk key name function

private def papBindings (m : Fir.Wasm.Module) : Except ResidentClosureAllocation.LinkError (Array Binding) :=
  (papKeys m).mapIdxM (papBindingStep m)

private def papHelperNames (bindings : Array Binding) : Std.HashMap HelperKey Name :=
  bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun names binding =>
    names.insert (Binding.key binding) (Binding.name binding)

private def papRewriteStep (m : Fir.Wasm.Module) (bindings : Array Binding)
    (rewrites : Std.HashMap RuntimeOp RewriteBinding) (operation : RuntimeOp) :
    Except ResidentClosureAllocation.LinkError (Std.HashMap RuntimeOp RewriteBinding) := do
  let .partialApply targetName arity _fixed _fields _result := operation |
    throw .unsupportedOperation
  unless operation.abiWellFormed do
    throw .unsupportedOperation
  let some targetIndex := (papTargetIndices m.closureDispatch).get? targetName |
    throw (.missingClosureTarget targetName)
  let some key := helperKey? operation | throw .unsupportedOperation
  let some name := (papHelperNames bindings).get? key | throw .unsupportedOperation
  let targetId ← checkedWord .targetIndex targetIndex
  let arity ← checkedWord .closureArity arity
  return rewrites.insert operation (RewriteBinding.mk name targetId arity)

private def papRewrites (m : Fir.Wasm.Module) (bindings : Array Binding) :
    Except ResidentClosureAllocation.LinkError (Std.HashMap RuntimeOp RewriteBinding) :=
  (papOperations m).foldlM (papRewriteStep m bindings)
    (Std.HashMap.emptyWithCapacity (papOperations m).size)

private def PapEntry (m : Fir.Wasm.Module) (bindings : Array Binding)
    (op : RuntimeOp) (v : RewriteBinding) : Prop :=
  ∃ fn arity fixed fields result tid,
    op = .partialApply fn arity fixed fields result ∧
    (papTargetIndices m.closureDispatch).get? fn = some tid ∧
    tid < UInt32.size ∧
    (papHelperNames bindings).get? (HelperKey.mk fields result) = some (RewriteBinding.name v) ∧
    RewriteBinding.targetId v = UInt32.ofNat tid ∧
    RewriteBinding.arity v = UInt32.ofNat arity

private theorem checkedWord_entry {label : Fir.Wasm.Emit.ResidentClosureAllocation.Field} {value : Nat} {word : UInt32}
    (h : checkedWord label value = .ok word) :
    value < UInt32.size ∧ word = UInt32.ofNat value := by
  by_cases hbound : value < UInt32.size
  · have h' := h
    simp only [checkedWord, hbound, ↓reduceIte, pure, Except.pure] at h'
    cases h'
    exact ⟨hbound, rfl⟩
  · simp [checkedWord, hbound] at h

private theorem papRewriteStep_entry {m : Fir.Wasm.Module} {bindings : Array Binding}
    {t u : Std.HashMap RuntimeOp RewriteBinding} {x : RuntimeOp}
    (ok : papRewriteStep m bindings t x = .ok u) :
    ∃ b, u = t.insert x b ∧ PapEntry m bindings x b := by
  unfold papRewriteStep at ok
  cases x with
  | partialApply fn arity fixed fields result =>
    simp only [helperKey?] at ok
    split at ok
    · split at ok
      · rename_i tid dispatch
        split at ok
        · rename_i name lookup
          obtain ⟨t, ht, ok⟩ := bind_ok ok
          obtain ⟨a, ha, ok⟩ := bind_ok ok
          cases ok
          exact ⟨_, rfl, fn, arity, fixed, fields, result, tid, rfl, dispatch,
            (checkedWord_entry ht).1, lookup, (checkedWord_entry ht).2, (checkedWord_entry ha).2⟩
        · cases ok
      · cases ok
    · cases ok
  | _ => cases ok

private theorem pap_success {m out : Fir.Wasm.Module}
    (h : Fir.Wasm.Emit.ResidentClosureAllocation.internalizePartialApplications m false = .ok out) :
    ∃ bindings : Array Binding, ∃ rewrites : Std.HashMap RuntimeOp RewriteBinding,
      papBindings m = .ok bindings ∧ papRewrites m bindings = .ok rewrites ∧
      (m.functions.any (·.name == ResidentAllocator.allocateName)) = true ∧
      out.functions = m.functions.map
        (fun function => { function with body := rewriteInstructions rewrites function.body }) ++
          bindings.map Binding.function := by
  unfold Fir.Wasm.Emit.ResidentClosureAllocation.internalizePartialApplications at h
  simp only [Bool.false_eq_true, ite_false] at h
  cases allocator : (m.functions.any (·.name == ResidentAllocator.allocateName)) with
  | false =>
    simp only [allocator, Bool.false_eq_true, ite_false, throw] at h
    cases h
  | true =>
    cases memory : (m.memory == some ResidentRuntime.residentMemory) with
    | false =>
      simp only [allocator, memory, Bool.false_eq_true, ite_true, ite_false, throw] at h
      cases h
    | true =>
      simp only [allocator, memory, ite_true] at h
      obtain ⟨bindings, hBindings, hRest⟩ := FirTalos.Linker.bind_ok h
      obtain ⟨rewrites, hRewrites, hFinal⟩ := FirTalos.Linker.bind_ok hRest
      cases hFinal
      exact ⟨bindings, rewrites, hBindings, hRewrites, rfl, rfl⟩

section HelperKeyMap
local instance : LawfulBEq HelperKey where
  eq_of_beq := by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    change (a == a' && b == b') = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rfl := by
    rintro ⟨a,b⟩
    change (a == a && b == b) = true
    simp

private theorem helper_key_of {bs : Array Binding} {key : HelperKey} {n : Name}
    (found : (papHelperNames bs).get? key = some n) :
    ∃ b ∈ bs, Binding.key b = key ∧ Binding.name b = n :=
  inserted_pair (op := Binding.key) (name := Binding.name) found

end HelperKeyMap

open private partialApplicationFunctionForKey from Fir.Wasm.Emit.ResidentClosureAllocation

private theorem partialApplicationFunction_metadata
    {descriptorIndices : Std.HashMap (Array AbiKind) Nat} {ordinal : Nat}
    {fields : Array AbiKind} {result : AbiKind} {f : Function}
    (ok : ResidentClosureAllocation.partialApplicationFunction descriptorIndices ordinal fields result = .ok f) :
    (∃ desc, descriptorIndices.get? fields = some desc) ∧
      f.name = ResidentClosureAllocation.partialApplicationName ordinal := by
  unfold ResidentClosureAllocation.partialApplicationFunction partialApplicationFunctionForKey at ok
  dsimp only at ok
  split at ok
  · cases hDesc : descriptorIndices.get? fields with
    | none => rw [hDesc] at ok; cases ok
    | some descIdx =>
      rw [hDesc] at ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      obtain ⟨_, _, ok⟩ := bind_ok ok
      cases ok
      exact ⟨⟨_, rfl⟩, rfl⟩
  · cases ok

private theorem papBinding_metadata {m : Fir.Wasm.Module} {bs : Array Binding} {b : Binding}
    (built : papBindings m = .ok bs) (mem : b ∈ bs) :
    ∃ ordinal desc,
      (papDescriptorIndices m.closureDescriptors).get? (HelperKey.fields (Binding.key b)) = some desc ∧
      ResidentClosureAllocation.partialApplicationFunction (papDescriptorIndices m.closureDescriptors)
        ordinal (HelperKey.fields (Binding.key b)) (HelperKey.result (Binding.key b)) =
          .ok (Binding.function b) ∧
      (Binding.function b).name = Binding.name b := by
  unfold papBindings at built
  obtain ⟨ord, key, _, ok⟩ := (array_mapIdxM_mem built).2 b mem
  unfold papBindingStep at ok
  dsimp only at ok
  split at ok
  · cases ok
  · obtain ⟨f, made, ok⟩ := bind_ok ok
    cases ok
    obtain ⟨⟨desc, h⟩, eq⟩ := partialApplicationFunction_metadata made
    exact ⟨ord, desc, h, made, eq⟩

private theorem partialApplications_placed
    (m : Fir.Wasm.Module) (fn : Name) (arity fixed : Nat)
    (fields : Array AbiKind) (result : AbiKind) :
    DoesAt (PapAllocs m.closureDispatch m.closureDescriptors)
      (.partialApply fn arity fixed fields result) .partialApplications m := by
  intro out ok
  unfold applyStep at ok
  obtain ⟨bs, rewrites, built, table, alloc, functions⟩ := pap_success (CompiledAbi.transform_ok ok)
  let op := RuntimeOp.partialApply fn arity fixed fields result
  refine ⟨rewriteInstructions rewrites [.call (.runtime op)], ?_, ?_⟩
  · simp only [rewriteInstructions, List.flatMap_cons, List.flatMap_nil, List.append_nil, rewriteInstruction]
    cases lookup : rewrites.get? op with
    | none => exact .inl rfl
    | some v =>
      unfold papRewrites at table
      have entry := inserted_by table lookup (PapEntry m bs) (fun _ _ _ => papRewriteStep_entry)
      obtain ⟨fn', arity', fixed', fields', result', tid, eq, target, fits, name, id, ar⟩ := entry
      dsimp only [op] at eq
      cases eq
      obtain ⟨b, mem, key, named⟩ := helper_key_of name
      obtain ⟨ord, desc, descriptor, emit, same⟩ := papBinding_metadata built mem
      rw [key] at descriptor emit
      have here : Binding.function b ∈ out.functions := by
        rw [functions]
        exact Array.mem_append_right _ (Array.mem_map.mpr ⟨b, mem, rfl⟩)
      obtain ⟨g, at_, geq⟩ := Array.any_eq_true'.mp alloc
      have present : ∃ f ∈ out.functions, f.name = ResidentAllocator.allocateName := by
        rw [functions]
        exact ⟨_, Array.mem_append_left _ (Array.mem_map.mpr ⟨g, at_, rfl⟩), beq_iff_eq.mp geq⟩
      have root := alloc_rooted (partialApplicationFunction_core emit) here present
      have call : RewriteBinding.name v = (Binding.function b).name := named.symm.trans same.symm
      simp only [id, ar, call]
      exact .inr ⟨_, ⟨fn, arity, fixed, fields, result, tid, desc, ord, rfl,
        target, fits, descriptor, emit, rfl⟩, root, by simp [Calls, CallsOne]⟩
  · rw [functions]
    exact pap_blocks

end FirTalos.Binary.HelperStays

namespace FirTalos.Binary.HelperStays

open Fir.Wasm Fir.Wasm.Emit

theorem box_known (source : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (AllocReady source) BoxAllocs IsBoxAlloc s := by
  intro plain op one ss m ready
  by_cases scalars : s = .scalarBoxesAvailable
  · subst s
    exact puts_at (scalarBoxesAvailable_puts m (ready.boxes (.inl rfl)) one)
  by_cases strict : s = .floatStrict
  · subst s
    exact float_strict_placed one (ready.boxes (.inr (.inl rfl)))
  by_cases available : s = .floatAvailable
  · subst s
    exact float_available_placed one (ready.boxes (.inr (.inr rfl)))
  obtain ⟨_, _, rfl⟩ := one
  refine Does.other plain ?_ m
  cases s <;> first | rfl | exact absurd rfl scalars | exact absurd rfl strict | exact absurd rfl available

theorem pap_known (source : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (AllocReady source) (PapAllocs source.closureDispatch source.closureDescriptors)
      IsPapAlloc s := by
  intro plain op one ss m ready
  obtain ⟨fn, arity, fixed, fields, result, rfl⟩ := one
  by_cases pap : s = .partialApplications
  · subst s
    have dispatch : m.closureDispatch = source.closureDispatch := congrArg Prod.fst ready.1
    have descriptors : m.closureDescriptors = source.closureDescriptors := congrArg Prod.snd ready.1
    rw [← dispatch, ← descriptors]
    exact partialApplications_placed m fn arity fixed fields result
  refine Does.other plain ?_ m
  cases s <;> first | rfl | exact absurd rfl pap

/-- Each step either leaves the allocating call alone or puts the corresponding
helper in place. Only boxes and partial applications need the plan invariant. -/
theorem allocating_known (source : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (AllocReady source) (AllocatingMaker source) AllocatingOps s :=
  ((constructors_known s).under.or
    ((literalAllocs_known s).under.or (box_known source s))).or (pap_known source s)

end FirTalos.Binary.HelperStays

/-! ## From emitted calls to decoded operation specifications -/

namespace FirTalos.Linking

open Lean Wasm
open Fir.Wasm
open FirTalos.Binary.HelperStays (Maker Resolved Moved)
open FirTalos.Linker (Rows find_name defined_target regl reglOne instructions_cons)

private theorem instructions_partialApply_shape {m : Fir.Wasm.Module} {g : Fir.Wasm.Function}
    {L : LabelContext} {targetId arity : Nat} {name : Name} {q : Wasm.Program}
    (code : instructions m g L
      [.i32Const .uint32 (UInt32.ofNat targetId),
       .i32Const .uint32 (UInt32.ofNat arity), .call (.declaration name)] = .ok q) :
    ∃ i, q = [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] ∧
      FirTalos.callIndex? m (.declaration name) = some i := by
  obtain ⟨x, xs, hx, hxs, rfl⟩ := instructions_cons code
  have hx' : x = .const (UInt32.ofNat targetId) := by
    simp only [FirTalos.instruction] at hx
    cases hx
    rfl
  subst x
  obtain ⟨y, ys, hy, hys, rfl⟩ := instructions_cons hxs
  have hy' : y = .const (UInt32.ofNat arity) := by
    simp only [FirTalos.instruction] at hy
    cases hy
    rfl
  subst y
  obtain ⟨z, zs, hz, hzs, qEq⟩ := instructions_cons hys
  have hzs' : zs = [] := by
    simp only [instructions] at hzs
    cases hzs
    rfl
  cases hIndex : FirTalos.callIndex? m (.declaration name) with
  | none =>
      simp only [FirTalos.instruction, hIndex] at hz
      cases hz
  | some i =>
      refine ⟨i, ?_, rfl⟩
      have hz' : z = .call i := by
        simp only [FirTalos.instruction, hIndex] at hz
        cases hz
        rfl
      subst z
      subst zs
      simpa using qEq

/-- The code at a partial-application import is its two immediates and the
linked call to the generated helper. The maker's symbolic immediates are
preserved exactly by the adapter. -/
theorem operation_hit_partialApply {s out : Fir.Wasm.Module} {w : Wasm.Module}
    {c : FirTalos.Linker.Code} {ρ : Nat → Nat}
    (r : Rows out w) (closed : out.imports = #[])
    {G : Maker} {D : RuntimeOp → Prop}
    (resolved : Resolved G D out c ρ) {op : RuntimeOp} (one : D op)
    (calls : ∀ p f, G op p f → ∃ targetId arity : Nat,
      p = [.i32Const .uint32 (UInt32.ofNat targetId),
        .i32Const .uint32 (UInt32.ofNat arity), .call (.declaration f.name)])
    {j k : Nat} {q : Wasm.Program}
    (target : FirTalos.callIndex? s (.runtime op) = some k)
    (hit : (FirTalos.Linker.table s out c ρ).code j k q) :
    ∃ i f h targetId arity,
      q = [.const (UInt32.ofNat targetId), .const (UInt32.ofNat arity), .call i] ∧
      G op [.i32Const .uint32 (UInt32.ofNat targetId),
        .i32Const .uint32 (UInt32.ofNat arity), .call (.declaration f.name)] f ∧
      out.functions[i]? = some h ∧ Moved ρ f h := by
  obtain ⟨_, g, t, L, _, _, _, index, _, code⟩ := hit
  cases target_operation target index
  have single : ∀ t {q' : Wasm.Program}, instructions out g L (regl ρ [.call t]) = .ok q' →
      ∃ i, q' = [.call i] ∧ FirTalos.callIndex? out t = some i := by
    intro t q' code
    simp only [regl, reglOne] at code
    obtain ⟨a, as, one, none_, rfl⟩ := instructions_cons code
    rw [FirTalos.instructions] at none_
    cases none_
    rw [FirTalos.instruction] at one
    split at one
    · next i there => cases one; exact ⟨i, rfl, there⟩
    · cases one
  rcases resolved _ one with same | ⟨f, made, _, there⟩
  · rw [same] at code
    obtain ⟨i, _, found⟩ := single _ code
    simp [FirTalos.callIndex?, FirTalos.findImportTarget?, closed] at found
  · obtain ⟨targetId, arity, shape⟩ := calls _ _ made
    rw [shape] at code made
    simp only [regl, reglOne] at code
    obtain ⟨i, qEq, found⟩ := instructions_partialApply_shape code
    obtain ⟨j, lt, eq, index⟩ := defined_target found (by simp [closed])
    rw [closed] at index
    have index : i = j := by simpa using index
    subst index
    injection eq with name
    obtain ⟨h, mem, moved⟩ := there ⟨_, Array.getElem_mem lt, name.symm⟩
    obtain ⟨_, _, _, one⟩ := find_name r.valid mem
    obtain ⟨_, _, _, two⟩ := find_name r.valid (Array.getElem_mem lt)
    rw [moved.name, name, two] at one
    exact ⟨i, f, h, targetId, arity, qEq, made,
      by rw [Array.getElem?_eq_getElem lt, Option.some.inj one], moved⟩

end FirTalos.Linking

namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Renaming

/-- Import slots survive preparation, including the renaming of a closure target. -/
theorem compiled_prepared_runtime_import_index
    {p : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact} {op : RuntimeOp}
    {srcImp : Fir.Wasm.Import} {l : Nat}
    (compiled : Fir.Compiler.Contract.compileBinaryArtifact p entries = .ok art)
    (found : art.source.imports[l]? = some srcImp)
    (key : srcImp.key = .runtime op) :
    FirTalos.callIndex? (Fir.Wasm.Emit.BinaryNames.prepare art.source)
      (.runtime (FirTalos.Renaming.renOp (Fir.Wasm.Emit.BinaryNames.reference art.source) op)) = some l := by
  have sourceValid : Fir.Wasm.validateModule art.source = .ok () :=
    Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
      (Fir.Compiler.Contract.compileBinaryArtifact_source compiled)
  have original := Headroom.source_runtime_index_of_import sourceValid found key
  obtain ⟨m, lower, _, separate⟩ := FirTalos.Renaming.compiled_separate compiled
  have same : m = art.source := Except.ok.inj
    (lower.symm.trans (Fir.Compiler.Contract.compileBinaryArtifact_source compiled))
  cases same
  have prepared := FirTalos.Renaming.callIndex_ren separate.toApart original
  simpa [FirTalos.Renaming.prepare_eq, FirTalos.Renaming.renTarget,
    FirTalos.Renaming.renOp] using prepared

end FirTalos.Linking

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Binary.HelperStays FirTalos.Binary.CompiledDecode
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Renaming (renOp)

private theorem helperAt_of_allocating {art : BinaryArtifact} {ρ : Nat → Nat}
    {f h : Fir.Wasm.Function} {i : Nat} {op : RuntimeOp} {p : List Fir.Wasm.Instruction}
    (made : AllocatingMaker (prepare art.source) op p f)
    (at_ : art.linked.functions[i]? = some h) (moved : Moved ρ f h) :
    HelperAt art.linked f i :=
  ⟨h, at_, moved.name, moved.params, moved.results, moved.locals,
    moved.body.trans ((allocating_core made).still ρ)⟩

/-- The four installed allocation cases of the polymorphic dispatcher. The
partial application row must preserve the actual constants supplied to the helper. -/
theorem allocating_coreOpSpec_at
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j k : Nat} {q : Wasm.Program} {z : Shape}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ)
    (one : AllocatingOps op)
    (target : FirTalos.callIndex? before (.runtime (renOp (reference art.source) op)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    CoreOpSpec art z op q := by
  obtain ⟨rows, decoded, d⟩ := FirTalos.Binary.BinaryModel.compileBinaryArtifact_decodes compiled
  have r := decoded_rows d
  rcases one with direct | ⟨fn, arity, fixed, fields, result, rfl⟩
  · have unrenamed : renOp (reference art.source) op = op := by
      rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    rw [unrenamed] at target
    obtain ⟨i, f, h, rfl, made, at_, moved⟩ :=
      operation_hit r d.closed resolved.directAlloc direct (fun _ _ => direct_calls) target hit
    have helper := helperAt_of_allocating (art := art) (op := op)
      (p := [.call (.declaration f.name)]) (.inl made) at_ moved
    rcases made with ⟨_, _, _, _, rfl, emit, _⟩ | ⟨_, _, _, rfl, emit, _⟩ | ⟨_, _, rfl, spec, _⟩
    · exact .allocCtor emit helper
    · exact .literal emit helper
    · exact .box spec helper
  · change FirTalos.callIndex? before
      (.runtime (.partialApply (reference art.source fn) arity fixed fields result)) = some k at target
    obtain ⟨i, f, h, tid, ar, rfl, made, at_, moved⟩ :=
      operation_hit_partialApply r d.closed resolved.papAlloc
        ⟨reference art.source fn, arity, fixed, fields, result, rfl⟩
        (by
          rintro _ _ ⟨_, a, _, _, _, t, _, _, _, _, _, _, _, call⟩
          exact ⟨t, a, call⟩) target hit
    have helper := helperAt_of_allocating (art := art)
      (op := .partialApply (reference art.source fn) arity fixed fields result)
      (p := [.i32Const .uint32 (UInt32.ofNat tid), .i32Const .uint32 (UInt32.ofNat ar),
        .call (.declaration f.name)]) (.inr made) at_ moved
    obtain ⟨_, _, _, _, _, t, desc, ordinal, eq, dispatch, fits, descriptor, emit, call⟩ := made
    cases eq
    have ids := (Fir.Wasm.Instruction.i32Const.inj (List.cons.inj call).1).2
    have ars := (Fir.Wasm.Instruction.i32Const.inj (List.cons.inj (List.cons.inj call).2).1).2
    rw [ids, ars]
    obtain ⟨targets, descriptors⟩ := compiled_prepared_tables_nodup compiled
    exact .partialApply (index_lookup targets dispatch) fits
      (index_lookup descriptors descriptor) descriptor emit helper

/-- Before specialization the prepared import index suffices. -/
theorem allocating_coreOpSpec
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {srcImp : Fir.Wasm.Import}
    {c : Linker.Code} {ρ : Nat → Nat} {op : RuntimeOp}
    {j k : Nat} {q : Wasm.Program} {z : Shape}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (resolved : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ)
    (one : AllocatingOps op)
    (found : art.source.imports[k]? = some srcImp) (key : srcImp.key = .runtime op)
    (hit : (Linker.table (prepare art.source) art.linked c ρ).code j k q) :
    CoreOpSpec art z op q :=
  allocating_coreOpSpec_at compiled resolved one
    (compiled_prepared_runtime_import_index compiled found key) hit

end FirTalos.Linking

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Free Front Placed Code)

/-! ## One layout for allocating and nonallocating operations -/

open FirTalos.Binary.NonAllocatingCoreContract

private theorem KnownRecycled.underReady {G : Maker} {D : RuntimeOp → Prop}
    (known : KnownRecycled G D) (source : Fir.Wasm.Module)
    {s : ResidentLinker.Step} (nc : s ≠ .cacheSets) :
    KnownUnder (AllocReady source) G D s := by
  by_cases rel : s = .releases
  · subst s
    intro _ op one ss m ready out ok
    exact known.releases op one m out ready.releases ok
  · exact (known.other s nc rel).under

private def Guarded (G : Maker) (D : RuntimeOp → Prop) : Maker :=
  fun op p f => D op ∧ G op p f

private theorem KnownUnder.guarded {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    {G : Maker} {D : RuntimeOp → Prop} {s : ResidentLinker.Step}
    (known : KnownUnder I G D s) : KnownUnder I (Guarded G D) D s := by
  intro plain op h ss m ready
  exact (known plain op h m ready).mono (fun _ _ made => ⟨h, made⟩)

private theorem alloc_disjoint {op : RuntimeOp}
    (a : AllocatingOps op) (b : NonAllocatingOps op) : False := by
  rcases a with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, _, rfl⟩ <;>
    simp [NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
      IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
      IsDecrement, IsUSizeProj, IsUSizeSet] at b

/-- Both operation classes are resolved for the same emitted code, with the
same global renaming. This also supplies the fallthrough facts used by layout. -/
theorem link_all_core {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
          Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := (Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
    (Guarded (AllocatingMaker source) AllocatingOps)
  let D := fun op => NonAllocatingOps op ∨ AllocatingOps op
  have noCache : Caches G D := .none fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have free : ∀ op p f, D op → G op p f → Free f.name := by
    rintro op p f _ (⟨non, made⟩ | ⟨_, made⟩)
    · exact nonAllocatingRecycled_free _ _ _ non made
    · exact (allocating_core made).free
  have all : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source) G D s := fun s nc =>
    (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc).guarded.or
      (allocating_known source s).guarded
  have start := fun p s install front =>
    allocReady_start (config := config) (source := source) (policy := policy)
      (p := p) (s := s) (d := d) order.before install front
  obtain ⟨p, s, install, front, c, ρ, shape, resolved⟩ :=
    link_code_under (allocReady_invariant source) noCache free (policy := policy)
      plain (fun s _ => all s) start ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine resolved.pick (fun _ => Or.inl) ?_
    rintro op p f b (⟨_, made⟩ | ⟨a, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine resolved.pick (fun _ => Or.inr) ?_
    rintro op p f a (⟨b, _⟩ | ⟨_, made⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
  exact ⟨p, s, install, front, c, ρ, shape, non, alloc,
    fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩

end FirTalos.Binary.HelperStays

namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (RuntimeOp)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrementFunction)
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linker (Falls Layout)
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)
open Fir.Wasm.Emit.BinaryNames (rewrite operation)

private theorem prepare_placed_ops {m : Fir.Wasm.Module}
    (h : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op)) :
    ∀ i ∈ (prepare m).imports, ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op) := by
  unfold prepare
  dsimp only
  split
  · exact h
  intro i mem
  simp only [rewrite] at mem
  obtain ⟨j, memJ, rfl⟩ := Array.mem_map.mp mem
  obtain ⟨op, key, one⟩ := h j memJ
  rw [key]
  refine ⟨_, rfl, ?_⟩
  rcases one with non | direct | ⟨fn, ar, fixed, fields, result, rfl⟩
  · have fixed : ∀ ren, operation ren op = op := fun ren => nonAllocating_operation_fixed ren non
    rw [fixed]
    exact .inl non
  · right
    left
    rcases direct with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> first
      | exact .inl ⟨_, _, _, rfl⟩
      | exact .inr (.inl ⟨_, _, rfl⟩)
      | exact .inr (.inr ⟨_, _, rfl⟩)
  · exact .inr (.inr ⟨_, _, _, _, _, rfl⟩)

/-- A single placement supplies both the layout and every installed operation
for a regular or ground entry, including one with an empty result signature.
Deletion uses the recycling wrapper. The decrement case is the one-step operation. -/
theorem binaryMeetsContract_regular_or_ground_placed
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (kind : (mod.metaOf entry).initClass = .regular ∨ (mod.metaOf entry).initClass = .simpleGround) :
    MeetsContract binaryModel artifact src tgt := by
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have rt : RuntimeOnly artifact.artifact.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape, non, alloc, falls⟩ :=
    link_all_core rfl (closed_before_allocator _ _) hLinked
  have rtPrep : RuntimeOnly (prepare artifact.artifact.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have hUnchRef : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction
        (ResidentCallSite.refineFunctionLocals
          (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f) =
      ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (FirTalos.Linker.artifactFrontPolicy artifact.artifact entries).steps pMod) f := by
    intro f memF
    rw [Binary.RuntimeDecrementBridge.refineFunctionLocals_eq_self_of_no_refinement _
      (Binary.RuntimeDecrementBridge.availableCallSiteRewrites_no_refinement_of_runtimeOnly rtP _)]
    exact unchanged f memF
  have hFalls : ∀ op, (∃ i ∈ (prepare artifact.artifact.source).imports, i.key = .runtime op) →
      Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
    rintro op ⟨imp, hImpMem, hKey⟩
    obtain ⟨op', hKey', placed⟩ := prepare_placed_ops ops imp hImpMem
    rw [hKey] at hKey'
    cases hKey'
    exact falls op placed
  have layout : Layout (prepare artifact.artifact.source) artifact.artifact.linked c ρ :=
    FirTalos.Linker.layout_of_runtime_shape ok empty rt install front shape hUnchRef hFalls
  obtain ⟨rows, decoded, hDec⟩ := compileBinaryArtifact_decodes ok
  have installed : ∀ j l srcImp op q,
      (Linker.table (prepare artifact.artifact.source) artifact.artifact.linked c ρ).code j l q →
      artifact.artifact.source.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec artifact.artifact
        ((Linker.table (prepare artifact.artifact.source) artifact.artifact.linked c ρ).shape j)
        op q := by
    intro j l srcImp op q hit found key
    obtain ⟨op', key', one⟩ := ops srcImp (Array.mem_of_getElem? found)
    rw [key] at key'
    cases key'
    rcases one with plain | allocating
    · exact coreOpSpec_of_nonAllocating_hit hDec rt non hit found key plain
        (FirTalos.Linker.getTagCallersClean_of_compiled ok empty rt)
    · exact allocating_coreOpSpec ok alloc allocating found key hit
  rcases kind with regular | ground
  · exact binaryMeetsContract_regular_core artifact h accepted empty rt layout regular installed
  · exact binaryMeetsContract_simpleGround_core artifact h accepted empty rt layout ground installed

/-- Regular specialization of the placement theorem. -/
theorem binaryMeetsContract_regular_placed
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (unchanged : ∀ f ∈ (prepare artifact.artifact.source).functions,
      specializeCheckedDecrementFunction f = f)
    (regular : (mod.metaOf entry).initClass = .regular) :
    MeetsContract binaryModel artifact src tgt :=
  binaryMeetsContract_regular_or_ground_placed artifact h accepted empty ops unchanged (.inl regular)

open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open FirTalos.Binary.RuntimeDecrementBridge FirTalos.DecrementPass
open FirTalos.HostedSteps FirTalos.HostedTrace
open Headroom

private theorem front_clean {m : Fir.Wasm.Module} {policy : ResidentLinker.Policy}
    {rewritten : Bool} (runtime : RuntimeOnly m)
    (sep : Renaming.Separate m (reference m)) (valid : Fir.Wasm.validateModule m = .ok ())
    (clean : Linker.GetTagCallersClean (prepare m)) :
    Linker.GetTagCallersClean (postBefore policy m rewritten) := by
  have base : Renaming.renMod (srcFrontBase policy m) (reference m) =
      srcFrontBase policy (prepare m) := by
    rw [Renaming.prepare_eq]
    unfold srcFrontBase
    split
    · exact (specializeCheckedDecrements_renMod runtime sep valid).symm
    · rfl
  have first : Linker.GetTagCallersClean (srcFrontBase policy (prepare m)) := by
    unfold srcFrontBase
    split
    · exact Linker.getTagCallersClean_afterSpecialize clean
    · exact clean
  unfold postBefore
  rw [base]
  cases rewritten
  · exact first
  · exact Linker.getTagCallersClean_afterTailCall first

private theorem placed_front_falls {m p : Fir.Wasm.Module} {policy : ResidentLinker.Policy}
    {code : Linker.Code} (rtP : RuntimeOnly p) (runtime : RuntimeOnly m)
    (sep : Renaming.Separate m (reference m)) (valid : Fir.Wasm.validateModule m = .ok ())
    (ops : ∀ i ∈ m.imports, ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (falls : ∀ op, NonAllocatingOps op ∨ AllocatingOps op →
      Falls (code (.runtime op)) ∧ code (.runtime op) ≠ []) :
    ∀ op, (∃ i ∈ (Linker.frontUserBase policy p (prepare m)).imports, i.key = .runtime op) →
      Falls (code (.runtime op)) ∧ code (.runtime op) ≠ [] := by
  have ok : Fir.Wasm.validateModule (prepare m) = .ok () := by
    rw [Renaming.prepare_eq]
    exact Renaming.valid_ren sep valid
  rw [frontUserBase_of_runtimeOnly rtP]
  rintro op ⟨i, mem, key⟩
  obtain ⟨j, old, key'⟩ := postSource_runtime_import_sub (policy := policy) (rewritten := false)
    (Linker.prepare_runtimeOnly runtime) ok mem key
  obtain ⟨op', eq, one⟩ := prepare_placed_ops ops j old
  rw [key'] at eq
  cases eq
  exact falls op one

/-- The placed code implements the surviving imports at their new indices.
The source operations and the renamed operations agree on the closure tables
even if the decrement pass has dropped an import. -/
theorem placed_front_operations
    {program : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {policy : ResidentLinker.Policy} {code : Linker.Code} {ρ : Nat → Nat}
    {tgt : TargetOracle}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (runtime : RuntimeOnly art.source)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      (NonAllocatingOps op ∨ AllocatingOps op))
    (non : Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked code ρ)
    (alloc : Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked code ρ)
    (validBase : Fir.Wasm.validateModule (srcFrontBase policy art.source) = .ok ())
    (rewritten : Bool) (hosted : HostedArtifact) (hosts : FirTalos.Concrete.ResolvedHosts)
    (same : hosted.symbolic = postSource policy art.source rewritten)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (rows : List Wasm.Function) (decoded : Wasm.Module)
    (dec : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    let before := postBefore policy art.source rewritten
    ResidentOperationsAt before art hosted code ρ rows hosts tgt init ∧
      RoomOperationsAt before art hosted code ρ rows hosts init := by
  intro before
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source compiled)
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate compiled
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source compiled))
  subst low
  have clean : Linker.GetTagCallersClean before := front_clean runtime sep valid
    (Linker.getTagCallersClean_of_compiled compiled empty runtime)
  have installed : ∀ j l srcImp op q,
      (Linker.table before art.linked code ρ).code j l q →
      hosted.symbolic.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table before art.linked code ρ).shape j) op q := by
    intro j l imp op q hit found key
    rw [same] at found
    obtain ⟨i, mem, old⟩ := postSource_runtime_import_sub runtime valid
      (Array.mem_of_getElem? found) key
    obtain ⟨op', eq, one⟩ := ops i mem
    rw [old] at eq
    cases eq
    have target := postBefore_runtime_import_index runtime sep valid validBase found key
    rcases one with plain | allocating
    · have fixed : Renaming.renOp (reference art.source) op = op :=
        nonAllocating_operation_fixed _ plain
      rw [fixed] at target
      exact coreOpSpec_of_nonAllocating_hit_at dec non hit target plain clean
    · exact allocating_coreOpSpec_at compiled alloc allocating target hit
  have rt : RuntimeOnly hosted.symbolic := by rw [same]; exact postSource_runtimeOnly runtime
  have ok := valid_of_adapt hosted.adaptedFromSource
  have separate : Renaming.Separate hosted.symbolic (reference art.source) := by
    rw [same]
    exact postSource_separate runtime sep valid
  have metadata := postSource_metadata (policy := policy) (m := art.source) (rewritten := rewritten)
  rw [← same] at metadata
  have names := congrArg Array.toList metadata.1
  simp only [Array.toList_map] at names
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have setter : setFrontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [ResidentLinker.allocatorExports]
  exact ⟨residentOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed,
    roomOperationsAt_of_core dec rt resolved ok names metadata.2.1 metadata.2.2
      separate setter (compiled_ships compiled) installed⟩

/-- Placement establishes headroom for every regular entry after decrement
specialization. Refinement handles valued and void results. Both conclusions
use the same installed operations. -/
theorem binary_regular_placed_front
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    (artifact : CompiledArtifact typedBinaryBackend mod.program entries entry)
    (h : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry)
    (empty : artifact.artifact.source.initializers = #[])
    (ops : ∀ i ∈ artifact.artifact.source.imports,
      ∃ op, i.key = .runtime op ∧ (NonAllocatingOps op ∨ AllocatingOps op))
    (regular : (mod.metaOf entry).initClass = .regular) :
    let art := artifact.artifact
    let policy := Linker.artifactFrontPolicy art entries
    let srcBase := srcFrontBase policy art.source
    let legal := LegalInput mod entry (binarySlots art) src (binaryHeapRel art) HostedAbiMatches
    let starts := RelatedStart (binaryHeapRel art) artifact
    (∃ aBase, FirTalos.adapt srcBase Fir.Wasm.Symbol.spelling = .ok aBase) →
    (∀ rewritten : Bool,
      ∃ a, FirTalos.adapt (postSource policy art.source rewritten) Fir.Wasm.Symbol.spelling = .ok a) →
    (policy.steps.contains .releases = true →
      ∀ (hostsSrc : FirTalos.Concrete.ResolvedHosts),
        resolveHostsIn (.lists CallGuard.strict) h.artifact.symbolic = .ok hostsSrc →
        ∀ rows decoded, Decoded art.linked art.bytes rows decoded →
        ∀ input init, legal artifact.abi input → starts input init →
        ∀ blocks, RelatedStart (BinaryBlocks art blocks) artifact input init →
        let initial := binaryHostedInit art rows blocks init
        ∀ f w, h.artifact.symbolic.functions[h.exportSymbol.sourceIndex]? = some f →
          h.artifact.adapted.wasmModule.funcs[h.exportSymbol.sourceIndex]? = some w →
          TaggedKinds id h.artifact.symbolic h.artifact.adapted.wasmModule
            (returnMachine (readInstance h.artifact initial)
              (fun _ a => .goesWrong a.host.runtime.trace)
              h.artifact.adapted.wasmModule hostsSrc.env)
            (entryFrame (entryStore h.artifact initial (hostedServices.externals tgt)) w initial) f) →
    NoExhaustionWithinHeadroom artifact legal (RelatedStart (binaryHeapRel art))
      (binaryModel.FitsHeadroom art src tgt mod entry) (binaryModel.Behaves tgt) ∧
    MeetsContract binaryModel artifact src tgt := by
  intro art policy base legal starts adaptBase adaptPost tagged
  have ok := (Binary.CompilerImports.binaryBackend_compile_ok_decomp typedExportLookup artifact.compiled).1
  have rt : RuntimeOnly artifact.artifact.source := fun i hi =>
    let ⟨op, hKey, _⟩ := ops i hi
    ⟨op, hKey⟩
  obtain ⟨dRep, hLinked⟩ := FirTalos.Linker.compiled_link ok
  obtain ⟨pMod, s, install, front, c, ρ, shape, non, alloc, falls⟩ :=
    link_all_core rfl (closed_before_allocator _ _) hLinked
  have rtPrep : RuntimeOnly (prepare artifact.artifact.source) :=
    FirTalos.Linker.prepare_runtimeOnly rt
  have ⟨_, _, _, rtP⟩ := FirTalos.Linker.installed_of_runtimeOnly rtPrep install
  have valid := Fir.Compiler.Coverage.validateModule_of_lowerWithTailCalls_success
    (compileBinaryArtifact_source ok)
  obtain ⟨low, hLow, _, sep⟩ := Renaming.compiled_separate ok
  have eq : low = art.source := Except.ok.inj (hLow.symm.trans (compileBinaryArtifact_source ok))
  subst low
  have hFalls := placed_front_falls (policy := policy) rtP rt sep valid ops falls
  obtain ⟨aBase, adapted⟩ := adaptBase
  have operations := placed_front_operations (policy := policy) (tgt := tgt)
    ok empty rt ops non alloc (valid_of_adapt adapted)
  have room := runtime_headroom_front (src := src) (tgt := tgt)
    artifact h accepted empty rt install front shape hFalls regular
    ⟨aBase, adapted⟩ adaptPost tagged (by
      intro rewritten hosted hosts same _ resolved rows decoded dec input init _ _
      exact (operations rewritten hosted hosts same resolved rows decoded dec init).2)
  refine ⟨room, ?_, room, binaryModel_validCutIsReal artifact src tgt⟩
  refine binaryArtifactRefines_regular_runtime_front (src := src) (tgt := tgt)
    artifact h accepted empty rt install front shape hFalls regular
    ⟨aBase, adapted⟩ adaptPost tagged ?_
  intro rewritten hosted hosts base' source' before same _ resolved rows decoded dec input init _ _
  exact (operations rewritten hosted hosts same resolved rows decoded dec init).1

end FirTalos.Linking
