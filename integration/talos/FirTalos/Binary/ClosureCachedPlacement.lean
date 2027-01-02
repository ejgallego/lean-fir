module

public import FirTalos.Binary.ClosurePlacedHits
public import FirTalos.Binary.ClosurePlacement
public import FirTalos.Binary.ClosureSlots
import all FirTalos.Binary.AllocOpsPlaced
import all FirTalos.Binary.ClosurePlacement
import all FirTalos.Binary.HostedClosureStart

/-! Placement of closure helpers when pruning can change the number of cache slots. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Binary.HelperStays
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (Front)
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)
open private projection_known_at from FirTalos.Binary.ClosurePlacement
open private HasAllocator.keep Installed.probe Installed.named allocator_installed
  allocator_planned
  from FirTalos.Binary.AllocOpsPlaced
open FirTalos.Binary.HelperStays (Installed)
open FirTalos.Binary.HelperStays (HasAllocator)
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep helperTailCalls)
open private availableClosedApp_split from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (postCacheSteps)
open FirTalos.Linking (midPreCacheSteps)
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact compileBinaryArtifact_source floorReportBytes)

/-- The linker inserts the pair after the input cache slots and allocator. -/
def AppSlots (source : Fir.Wasm.Module) (obj rem : Nat) : Prop :=
  obj = source.cacheGlobalCount + 1 ∧ rem = source.cacheGlobalCount + 2

def ClosureProjsWithPair (source : Fir.Wasm.Module) : Maker :=
  ClosureProjsWith (fun obj rem recycle => AppSlots source obj rem ∧ recycle = true)

def ClosurePairMaker (source : Fir.Wasm.Module) : Maker :=
  (ClosureProjsWithPair source).or (ClosureMatches source.closureDispatch)

/-- No allocator step remains after any pending closure projection pass. -/
@[irreducible] def AllocatorBeforeProjection : List ResidentLinker.Step → Prop
  | [] => True
  | .closureProjections :: ss => .allocator ∉ ss
  | _ :: ss => AllocatorBeforeProjection ss

private theorem allocatorBeforeProjection_of_noAllocator {ss : List ResidentLinker.Step}
    (noAllocator : .allocator ∉ ss) : AllocatorBeforeProjection ss := by
  induction ss with
  | nil => simp [AllocatorBeforeProjection]
  | cons s ss ih =>
      have noAllocatorTail : .allocator ∉ ss := by
        intro mem
        exact noAllocator (List.mem_cons_of_mem _ mem)
      cases s <;> simp [AllocatorBeforeProjection, ih noAllocatorTail, noAllocatorTail]

private theorem allocatorBeforeProjection_tail {s : ResidentLinker.Step}
    {ss : List ResidentLinker.Step} (ordered : AllocatorBeforeProjection (s :: ss)) :
    AllocatorBeforeProjection ss := by
  cases s with
  | closureProjections =>
      exact allocatorBeforeProjection_of_noAllocator (by simpa [AllocatorBeforeProjection] using ordered)
  | _ => simpa [AllocatorBeforeProjection] using ordered

private theorem allocatorBeforeProjection_drop {xs ss : List ResidentLinker.Step}
    (ordered : AllocatorBeforeProjection (xs ++ ss)) : AllocatorBeforeProjection ss := by
  induction xs with
  | nil => exact ordered
  | cons s xs ih =>
      rw [List.cons_append] at ordered
      exact ih (allocatorBeforeProjection_tail ordered)

private theorem allocatorBeforeProjection_append_prefix {xs ss : List ResidentLinker.Step}
    (noProjection : ∀ s ∈ xs, s ≠ .closureProjections)
    (ordered : AllocatorBeforeProjection ss) : AllocatorBeforeProjection (xs ++ ss) := by
  induction xs with
  | nil => exact ordered
  | cons s xs ih =>
      have noHead := noProjection s (by simp)
      cases s with
      | closureProjections => exact (noHead rfl).elim
      | _ =>
          simpa [AllocatorBeforeProjection] using
            ih (fun t mem => noProjection t (List.mem_cons_of_mem _ mem))

def AllocatorPassed (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  .allocator ∉ ss → HasAllocator m

private theorem allocatorPassed_invariant :
    PlanInvariant AllocatorPassed := by
  constructor
  · intro ss m has noAllocator
    have installed := has noAllocator
    exact ⟨Installed.probe installed.1, Installed.probe installed.2⟩
  · intro s ss m out _ has ok noAllocator
    by_cases allocatorHere : s = .allocator
    · subst s
      exact allocator_installed ok
    · have notAllocator : .allocator ≠ s := Ne.symm allocatorHere
      have before := has (by simp [notAllocator, noAllocator])
      exact HasAllocator.keep before
        (fun group found => found.stay group (FirTalos.Binary.HelperStays.step s m out ok))
  · intro s ss m n tail has noAllocator
    have notAllocator : s ≠ .allocator := by
      intro eq
      subst s
      simp [isTailCallStep] at tail
    have allocatorNotHead : .allocator ≠ s := Ne.symm notAllocator
    have before := has (by simp [allocatorNotHead, noAllocator])
    exact HasAllocator.keep before
      (fun group found => found.stay group (FirTalos.Binary.HelperStays.tails_stay n m))
  · intro xs ss m out _ has ok noAllocator
    by_cases inPlan : .allocator ∈ xs.toList
    · exact allocator_planned inPlan ok
    · have before := has (by simp [List.mem_append, inPlan, noAllocator])
      exact HasAllocator.keep before (fun group found => plan_keeps ok group found)

def ClosurePairReady (source : Fir.Wasm.Module) (ss : List ResidentLinker.Step)
    (m : Fir.Wasm.Module) : Prop :=
  AllocReady source ss m ∧ ClosureSlotReadyAt source.initializers ss m ∧
    AllocatorBeforeProjection ss ∧ AllocatorPassed ss m

private theorem allocatorBeforeProjection_invariant :
    PlanInvariant (fun ss (_ : Fir.Wasm.Module) => AllocatorBeforeProjection ss) where
  probe ordered := ordered
  step _ ordered _ := allocatorBeforeProjection_tail ordered
  tails _ _ ordered := allocatorBeforeProjection_tail ordered
  plan _ ordered _ := allocatorBeforeProjection_drop ordered

theorem closurePairInvariant (src : Fir.Wasm.Module) : PlanInvariant (ClosurePairReady src) := by
  exact (allocReady_invariant src).and
    ((closureSlotReadyAt_invariant src.initializers).and
      (allocatorBeforeProjection_invariant.and allocatorPassed_invariant))

private theorem artifactFrontPolicy_steps (art : BinaryArtifact) (entries : Array Lean.Name) :
    (FirTalos.Linker.artifactFrontPolicy art entries).steps =
      (ResidentLinker.closedApplicationAvailablePolicy
        (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)).steps := rfl

private theorem ClosurePairReady.hasRecycleAt {source : Fir.Wasm.Module}
    {ss : List ResidentLinker.Step} {m : Fir.Wasm.Module}
    (ready : ClosurePairReady source (.closureProjections :: ss) m) :
    m.functions.any (·.name == ResidentAllocator.recycleName) = true := by
  have noAllocatorTail : .allocator ∉ ss := by
    simpa [AllocatorBeforeProjection] using ready.2.2.1
  have noAllocator : .allocator ∉ (.closureProjections :: ss) := by
    intro mem
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
    · exact noAllocatorTail tail
  have installed := ready.2.2.2 noAllocator
  obtain ⟨f, mem, name, _⟩ := Installed.named installed.2
  have nameB : (f.name == ResidentAllocator.recycleName) = true := by simp [name]
  exact Array.any_eq_true'.mpr ⟨f, mem, nameB⟩

theorem closurePairKnown (src : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (ClosurePairReady src) (ClosurePairMaker src) ClosureOps s := by
  refine KnownUnder.or ?_ ((closureMatch_knownUnder src s).weaken (fun _ _ h => h.1))
  intro plain op hOp
  by_cases own : s = .closureProjections
  · subst s
    intro m ready
    have slots : AppSlots src (m.cacheGlobalCount + m.globals.size)
        (m.cacheGlobalCount + m.globals.size + 1) := by
      have eq := ready.2.1.here
      unfold AppSlots Fir.Wasm.Module.cacheGlobalCount
      unfold Fir.Wasm.Module.cacheGlobalCount at eq
      omega
    have recycle : m.functions.any (·.name == Fir.Wasm.Emit.ResidentRuntime.releasedBlockRecyclerName) = true := by
      simpa [ResidentAllocator.recycleName] using ready.hasRecycleAt
    exact closureProj_does_with (P := fun obj rem rec => AppSlots src obj rem ∧ rec = true)
      hOp m ⟨slots, recycle⟩
  · refine (Does.other plain ?_).under
    obtain ⟨_, _, _, _, _, rfl, _⟩ := isClosureProj_iff.mp hOp
    cases s <;> first | rfl | exact absurd rfl own

private theorem pair_start_of_order {policy : ResidentLinker.Policy} {source p s : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {config : ResidentPanicReport.Config} (order : AllocatorOrder policy)
    (install : ResidentPanicReport.installFunctions config source = .ok (p, d))
    (front : Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s) :
    AllocReady source policy.steps.toList s :=
  allocReady_start (policy := policy) order.before install front

theorem closurePairStart {program : Fir.LeanIR.ImpureProgram} {entries : Array Lean.Name}
    {art : BinaryArtifact} {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (ok : compileBinaryArtifact program entries = .ok art)
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (FirTalos.Linker.artifactFrontPolicy art entries) p s) :
    ClosurePairReady (BinaryNames.prepare art.source)
      (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList s := by
  have empty := (lowerWithTailCalls_empty_storage (compileBinaryArtifact_source ok)).2.1
  have globals := (FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source).2.1.trans empty
  have order := closed_before_allocator (BinaryNames.prepare art.source) (entries.map Fir.Wasm.Symbol.binaryName)
  have ready := pair_start_of_order order install front
  obtain ⟨pre, allowed, split⟩ := availableClosedApp_split (BinaryNames.prepare art.source)
  have policySteps : (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList =
      (ResidentLinker.availableCommonSteps (BinaryNames.prepare art.source) ++
        ResidentLinker.closedApplicationFamilySteps).toList := by
    rw [artifactFrontPolicy_steps]
    rfl
  have noProjectionAfterAllocator : AllocatorBeforeProjection
      (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList := by
    have suffix : AllocatorBeforeProjection
        ([.allocator, .closureProjections, .closureMatches] ++ midPreCacheSteps ++
          (.cacheSets :: (postCacheSteps ++ [.directSelfTailCallsAvailable]))) := by
      simp [AllocatorBeforeProjection, midPreCacheSteps, postCacheSteps]
    have noProjection : ∀ s ∈ pre, s ≠ .closureProjections := by
      intro step mem eq
      subst step
      rcases allowed .closureProjections mem with h | h | h | h <;> cases h
    rw [policySteps]
    rw [split]
    simpa [List.append_assoc] using allocatorBeforeProjection_append_prefix noProjection suffix
  have allocatorPassed : AllocatorPassed
      ((FirTalos.Linker.artifactFrontPolicy art entries).steps.toList) s := by
    intro absent
    have allocatorIn : .allocator ∈ (FirTalos.Linker.artifactFrontPolicy art entries).steps.toList := by
      rw [policySteps]
      rw [split]
      simp
    exact (absent allocatorIn).elim
  exact ⟨ready, closureSlotReadyAt_start
    (BinaryNames.prepare art.source) ((front_rest front).1.trans (install_rest install).1)
    ((front_rest front).2.trans ((install_rest install).2.trans globals)),
    noProjectionAfterAllocator, allocatorPassed⟩

open FirTalos.Linker (Code HeapStart reserveRange_reserved)

/-- Runtime globals keep their offsets after pruning. No source cache
slot maps to an in-bounds runtime global. -/
theorem FloorLinked.runtime_slots {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat} {g : Nat}
    (linked : FloorLinked source out d c ρ) (heap : HeapStart out g) :
    g = out.cacheGlobalCount ∧
    (∀ k, ρ (source.cacheGlobalCount + k) = out.cacheGlobalCount + k) ∧
    (∀ k, k < out.globals.size → ∀ i, i < source.cacheGlobalCount →
      ρ i ≠ out.cacheGlobalCount + k) := by
  obtain ⟨_, x, at_, ends⟩ := linked
  have front := frontier_place at_ ends heap
  obtain ⟨l, last, valid, _, places⟩ := ends
  obtain ⟨_, reserved⟩ := reserveRange_reserved last
  have inits : out.initializers = l.initializers :=
    (congrArg Fir.Wasm.Module.initializers reserved.rest).trans (bounds_rest d l).1
  have globals : out.globals.size = l.globals.size :=
    reserved.globals.trans (congrArg Array.size (bounds_rest d l).2)
  have old : x.cacheGlobalCount = source.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [at_.1]
  have new : out.cacheGlobalCount = l.cacheGlobalCount := by
    unfold Fir.Wasm.Module.cacheGlobalCount
    rw [inits]
  have move : ∀ k, ρ (source.cacheGlobalCount + k) = out.cacheGlobalCount + k := by
    intro k
    rw [places.runtime _ (by omega), new, old, Nat.add_sub_cancel_left]
  refine ⟨front.symm.trans (move 0), move, ?_⟩
  intro k hk i hi eq
  have size := Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule valid
  obtain ⟨j, _, _, live, pos⟩ := places.slot i (by omega) (by omega)
  have lt : j < l.initializers.size := (Array.getElem?_eq_some_iff.mp live).1
  have count : l.cacheGlobalCount = 2 * l.initializers.size := rfl
  omega

open Fir.Compiler.Contract FirTalos.Binary.CompiledTransport FirTalos.Linking
open FirTalos.Binary.CompiledDecode FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.BinaryNames (prepare)

private theorem zero_slot {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    {i : Nat} {kind : AbiKind} (decl : art.linked.globals[i]? = some ⟨kind, .i32 0⟩) :
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[
      art.linked.cacheGlobalCount + i]? = some (.i32 0) := by
  have count := Fir.Wasm.Module.cacheGlobalKinds_size_of_validateModule d.valid
  simp only [Wasm.Module.initialStore, translated, FirTalos.globalDecls, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simp [count])]
  simp [count, decl, FirTalos.globalValue]

theorem closure_cells_at {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} {report : ResidentPanicReport.Descriptor}
    {c : Code} {ρ : Nat → Nat} {g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (floor : FloorLinked (prepare art.source) art.linked report c ρ)
    (heap : HeapStart art.linked g)
    (obj : art.linked.globals[1]? = some ⟨.tobject, .i32 0⟩)
    (rem : art.linked.globals[2]? = some ⟨.uint32, .i32 0⟩) :
    let a := art.linked.cacheGlobalCount + 1
    let r := art.linked.cacheGlobalCount + 2
    a ≠ r ∧ a ≠ g ∧ r ≠ g ∧
    (∀ i, i < art.source.cacheGlobalCount → ρ i ≠ a ∧ ρ i ≠ r) ∧
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[a]? = some (.i32 0) ∧
    ((translated art.linked rows).initialStore : Wasm.Store Unit).globals.globals[r]? = some (.i32 0) := by
  obtain ⟨eq, _, disjoint⟩ := floor.runtime_slots heap
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, zero_slot d obj, zero_slot d rem⟩
  intro i hi
  rw [prepare_count] at disjoint
  exact ⟨disjoint 1 (Array.getElem?_eq_some_iff.mp obj).1 i hi,
    disjoint 2 (Array.getElem?_eq_some_iff.mp rem).1 i hi⟩

end FirTalos.Binary.HelperStays
namespace FirTalos.Linking

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  closureProjectionFunction)

/-- A placed projection uses the same post-pruning slots as the initial cells. -/
theorem closureProj_cache_hit {art : BinaryArtifact} {before : Fir.Wasm.Module}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {c : Linker.Code} {ρ : Nat → Nat} {frontier : Nat}
    {report : ResidentPanicReport.Descriptor}
    {fn : Name} {arity fixed index j k : Nat} {result : AbiKind} {q : Wasm.Program}
    {u : Fir.Wasm.Function}
    (d : Decoded art.linked art.bytes rows decoded)
    (floor : FloorLinked (prepare art.source) art.linked report c ρ)
    (heap : Linker.HeapStart art.linked frontier)
    (made : ClosurePairMaker (prepare art.source) (.closureProj fn arity fixed index result)
      (c (.runtime (.closureProj fn arity fixed index result))) u)
    (there : (∃ h ∈ art.linked.functions, h.name = u.name) →
      ∃ h ∈ art.linked.functions, Moved ρ u h)
    (target : FirTalos.callIndex? before (.runtime (.closureProj fn arity fixed index result)) = some k)
    (hit : (Linker.table before art.linked c ρ).code j k q) :
    ∃ i f' g,
      q = [.call i] ∧
      closureProjectionFunction (ClosureApplicationGlobals.mk (art.linked.cacheGlobalCount + 1)
        (art.linked.cacheGlobalCount + 2)) true index result true = .ok f' ∧
      FirTalos.function art.linked f' = .ok g ∧
      (translated art.linked rows).funcs[i]? = some g := by
  have move := (floor.runtime_slots heap).2.1
  let op := RuntimeOp.closureProj fn arity fixed index result
  have resolved : Resolved (ClosureProjsWithPair (prepare art.source)) (· = op)
      art.linked c ρ := by
    rintro _ rfl
    rcases made with proj | ⟨_, _, _, eq, _⟩
    · refine .inr ⟨u, proj, ?_, there⟩
      change Calls _ (c (.runtime (.closureProj fn arity fixed index result)))
      rw [closureProjsWith_calls proj, Calls, CallsOne, Calls]
      exact ⟨rfl, trivial⟩
    · cases eq
  have slots : ∀ {obj rem recycle},
      (AppSlots (prepare art.source) obj rem ∧ recycle = true) →
        obj = (prepare art.source).cacheGlobalCount + 1 ∧
          rem = (prepare art.source).cacheGlobalCount + 2 ∧ recycle = true := by
    intro obj rem recycle hSlots
    change (obj = _ ∧ rem = _) ∧ recycle = true at hSlots
    exact ⟨hSlots.1.1, hSlots.1.2, hSlots.2⟩
  have row := closureProj_hit_with_at
    (P := fun obj rem recycle => AppSlots (prepare art.source) obj rem ∧ recycle = true)
    (obj := (prepare art.source).cacheGlobalCount + 1)
    (rem := (prepare art.source).cacheGlobalCount + 2)
    d resolved slots (show op = op from rfl) target hit
  rw [move, move] at row
  exact row

end FirTalos.Linking
