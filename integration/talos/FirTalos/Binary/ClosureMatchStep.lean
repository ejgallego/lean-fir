module

public import FirTalos.Binary.ClosureJointProjection
public import FirTalos.Binary.ClosureMatchWalk
public import FirTalos.Binary.ClosureOrdinaryRuns
public import FirTalos.Binary.ClosureSharedBegin
public import FirTalos.Binary.ClosureTakeCalls
import all FirTalos.Binary.LinkerClosureRead

/-! Termination of a strict closure matcher with its two application globals.
A successful test may use a persistent, exclusive or shared closure. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.HelperStays FirTalos.Resident.Reuse
open FirTalos.Binary.CoreHelperStays (CallsRuntime)
open Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals ClosureApplicationGlobals.mk
  closureMatchFunction takeClosureApplicationName takeClosureApplicationFunction)
open private closureMetadata_facts from FirTalos.Binary.LinkerClosureRead

theorem closureMatch_return
    {n : Wasm.Module} {T : Table} {start g obj rem : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {i takeIdx arity fixed : Nat} {fn : Lean.Name}
    {sm : Fir.Wasm.Module} {f tf : Fir.Wasm.Function} {wf wt : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (nodup : dispatch.toList.Nodup)
    (closed : n.imports = []) (installed : ClosureRecycler sm n g)
    (function : closureMatchFunction dispatch true (.closureMatches fn arity fixed) = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (takeIndex : FirTalos.callIndex? sm (.declaration takeClosureApplicationName) = some takeIdx)
    (take : takeClosureApplicationFunction descriptors
      (ClosureApplicationGlobals.mk obj rem) true = .ok tf)
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction} (rewrite : Rewriter φ)
    (recycle : φ (.call (.declaration ResidentAllocator.recycleName)) =
      .call (.declaration ResidentAllocator.recycleName))
    (adaptedTake : FirTalos.function sm { tf with body := tf.body.map φ } = .ok wt)
    (found : n.funcs[i]? = some wf)
    (foundTake : n.funcs[takeIdx]? = some wt)
    (increment : CallsRuntime (.inc 1 true) tf.body → ClosureIncrementInstalled sm n φ)
    (writing : Writing R ends start g) (update : SetApplication T g obj rem R)
    (pre : AppState sm T g obj rem R a b)
    (dispatchEq : a.host.closureDispatch = dispatch)
    (descriptorsEq : a.host.closureDescriptors = descriptors)
    (ran : (CallGuard.strict.wrap (.closureMatches fn arity fixed)
      { closureMatchesFn fn arity fixed with invoke := closureMatchesReuse fn arity fixed }).invoke a args =
        .Return vs a') :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧ AppState sm T g obj rem R a' b') := by
  obtain ⟨just, raw⟩ := strict_return ran
  change closureMatchesReuse fn arity fixed a args = .Return vs a' at raw
  have empty : a.host.closureRemaining = 0 := by
    obtain ⟨_, _, _, _, hIdle, _, _, _⟩ := just.closure
    exact hIdle
  have idle := pre.2.resolve_right fun busy => busy.2.busy empty
  have cells := ((closureState_iff (eligible := fun hdr => hdr.persistent = true)
    (linked := sm)).mp (.inl idle)).sep.toIdle idle.cell
  by_cases persistent : ∀ bits md,
      args = [.i32 bits] → vs = [.i32 1] →
      readClosureMetadata a.host.runtime.heap a.host.closureDispatch
        a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md →
      md.header.persistent = true
  · have advance := fun app left globals => update app left globals (writing.clear pre.1)
      (idle.toCellsApart.change rfl rfl)
    obtain ⟨N, runs⟩ := closureMatches_state_return (n := n) (i := i) (tail := tail) (R := R)
      nodup closed function adapted takeIndex take rewrite adaptedTake found foundTake
      (writing.store pre.1) dispatchEq descriptorsEq (writing.clear pre.1) advance cells ran persistent
    refine ⟨N, fun fuel enough => ?_⟩
    obtain ⟨out, st, run, result, post, state⟩ := runs fuel enough
    refine ⟨out, st, run, result, post, ?_⟩
    exact ((closureState_iff (linked := sm)).mpr state).imp_right
      fun active => ⟨active.1, active.2.pending⟩
  push Not at persistent
  obtain ⟨bits, md, rfl, rfl, read, ordinary⟩ := persistent
  have pers : md.header.persistent = false := Bool.eq_false_iff.mpr ordinary
  have live := closureJustified_of_justified just
  obtain ⟨t, mirror, _, source⟩ := liveClosure_mirrors (writing.store pre.1) live read
  rw [dispatchEq, descriptorsEq] at source
  let count := UInt32.ofNat (projectedCaptureCount md.captureKinds)
  have execution :
      (md.function == fn && md.arity == arity && md.fixed == fixed) = true ∧
      md.header.refCount ≠ 0 ∧
      ∃ mem, (md.header.refCount = 1 → count = 0 → ClosureRecycleCall sm n g b bits mem) ∧
        (md.header.refCount = 1 → count ≠ 0 →
          mem = b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) 0) ∧
        (md.header.refCount ≠ 1 → ∀ gs : List Wasm.Value, ClosureRetainPlan sm n φ bits mem
          md.captureKinds.toList 0
            (closureSharedCountStore { b with globals := { globals := gs } } bits md.header.refCount)) ∧
        AppState sm T g obj rem R a'
          (if count == 0 then
            { b with globals := { globals := (b.globals.globals.set obj (.i32 0)).set rem (.i32 0) }, mem := mem }
          else
            { b with globals := { globals := (b.globals.globals.set obj (.i32 bits)).set rem (.i32 count) }, mem := mem }) := by
    by_cases one : md.header.refCount = 1
    · obtain ⟨hit, mem, released, written, post⟩ :=
        exclusive_begin closed installed writing update pre.1 idle live read raw pers one
      exact ⟨hit, by simp [one], mem, fun _ => released, fun _ => written,
        fun ne => (ne one).elim, post⟩
    · have calls : (∃ k ∈ md.captureKinds.toList, k.isObjectField = true) →
          ClosureIncrementInstalled sm n φ := by
        rintro ⟨kind, slot, owned⟩
        have lookup := (closureMetadata_facts source).2.2.1
        exact increment (take_has_increment take
          ⟨md.captureKinds, Array.mem_of_getElem? lookup, kind, by simpa using slot, owned⟩)
      obtain ⟨hit, nz, mem, plan, post⟩ :=
        shared_begin closed writing update pre.1 idle just read raw pers one calls
      exact ⟨hit, nz, mem, fun eq => (one eq).elim, fun eq => (one eq).elim, fun _ => plan, post⟩
  obtain ⟨hit, nz, mem, release, write, shared, post⟩ := execution
  obtain ⟨N, runs⟩ := closureMatches_linked_ordinary_match_runs_rewritten
    (n := n) (idx := i) (takeIdx := takeIdx) (tail := tail) (mem := mem)
    nodup mirror function adapted takeIndex take rewrite adaptedTake
    (by rw [closed]; rfl) (by rw [closed]; exact found)
    (by rw [closed]; rfl) (by rw [closed]; exact foundTake)
    source hit pers nz cells.objZero cells.remInBounds cells.objNeRem
    cells.objNeFront cells.remNeFront recycle release write shared
  refine ⟨N, fun fuel enough => ?_⟩
  obtain ⟨out, st, run, rfl, result⟩ := runs fuel enough
  exact ⟨out, _, run, result, post⟩

end FirTalos.Linking.Joint
