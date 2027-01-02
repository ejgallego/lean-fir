module

public import FirTalos.Binary.ClosureAdvance
public import FirTalos.Binary.ClosureProjReleaseRuns
public import FirTalos.Binary.ClosureReleaseRun
import all FirTalos.Binary.ClosureProjWalk
import all FirTalos.Binary.LinkerClosureRead

/-! Strict projection of the current application, including the final read
from a live, zero-count exclusive closure. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentRuntime FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRuntime (ClosureApplicationGlobals.mk closureProjectionFunction)
open private projected_lane from FirTalos.Binary.ClosureProjWalk
open private closureHeader_facts from FirTalos.Binary.LinkerClosureRead

/-- All projections share the same state transition except for releasing the
closure on a last projection with no remaining owner. -/
theorem closureProject_return
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g obj rem : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {i arity fixed index : Nat} {fn : Name} {result : AbiKind}
    {f : Fir.Wasm.Function} {wf : Wasm.Function}
    {a a' : Store Host} {b : Store Unit} {args vs tail : List Value}
    (closed : n.imports = []) (installed : ClosureRecycler sm n g)
    (emitted : closureProjectionFunction (ClosureApplicationGlobals.mk obj rem) true
      index result true = .ok f)
    (adapted : FirTalos.function sm f = .ok wf)
    (found : n.funcs[i]? = some wf)
    (writing : Writing R ends start g) (update : SetApplication T g obj rem R)
    (pre : AppState sm T g obj rem R a b)
    (ran : (CallGuard.strict.wrap (.closureProj fn arity fixed index result)
      { closureProjFn fn arity fixed index result with
        invoke := closureProjReuse fn arity fixed index result }).invoke a args = .Return vs a') :
    TerminatesWith {} n i b (args.reverse ++ tail)
      (fun b' out => out = vs ++ tail ∧ AppState sm T g obj rem R a' b') := by
  obtain ⟨just, raw⟩ := strict_return ran
  obtain ⟨app, lane, current, arg, busy, ready, proj⟩ := just.projection
  obtain ⟨rel, state⟩ := pre
  obtain ⟨parts, app', bits, count, hdr, other, one, two, pos, num, word, size, region⟩ :=
    state.resolve_left (fun idle => busy idle.host)
  cases current.symm.trans other
  have same : args = [.i32 bits] := by simpa [objectArg, word, Word32.ofUInt32] using arg
  subst same
  rw [word] at proj
  obtain ⟨_, kind, atKind, refines, atLane⟩ := projected_lane word proj
  obtain ⟨t, memory, mirrors⟩ := (writing.store rel).memory
  obtain ⟨head, slot⟩ := region.project mirrors ready size atKind atLane
  rw [word] at head slot region
  have read : readClosureHeader a.host.runtime.heap (Word32.ofUInt32 bits) = .ok hdr := by
    obtain ⟨_, h, _⟩ := ready
    rw [word] at h
    cases region.read.symm.trans (closureHeader_facts h).2.2.2.1
    exact h
  obtain ⟨left, remaining⟩ := Nat.exists_eq_succ_of_ne_zero busy
  rw [remaining] at num
  have sub : (count - 1).toNat = left := by
    rw [UInt32.toNat_sub_of_le count 1 (by
      rw [UInt32.le_iff_toNat_le]; change 1 ≤ count.toNat; omega)]
    change count.toNat - 1 = left
    omega
  change closureProjReuse fn arity fixed index result a [.i32 bits] = .Return vs a' at raw
  simp only [closureProjReuse, clearFailure, current, remaining, proj] at raw
  by_cases survives : left = 0 → SurvivesProjection hdr
  · have eq : vs = [physicalOfLane lane] ∧
        a' = { clearFailure a with host := { (clearFailure a).host with closureRemaining := left } } := by
      split at raw
      · next zero =>
        have finish := finishApplicationIn_shared (bs := a.host.runtime.heap.released)
          region.read (survives zero)
        simp only [finish, setHeap, replaceHeap, Wasm.HostResult.Return.injEq] at raw
        exact ⟨raw.1.symm, by simpa [clearFailure, current] using raw.2.symm⟩
      · simp only [Wasm.HostResult.Return.injEq] at raw
        exact ⟨raw.1.symm, by simpa [clearFailure, current] using raw.2.symm⟩
    obtain ⟨rfl, rfl⟩ := eq
    obtain ⟨N, runs⟩ := closureProj_linked_nonReleasing_runs (n := n) (idx := i) (tail := tail)
      memory emitted adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
      parts.distinct one two pos head (fun done => survives (by rw [done] at sub; exact sub.symm))
      refines slot
    refine ⟨N, fun fuel enough => ?_⟩
    obtain ⟨out, st, run, rfl, resultEq⟩ := runs fuel enough
    refine ⟨out, _, run, resultEq, update.project (writing.clear rel)
      (parts.change rfl rfl) sub (fun _ => ⟨app, bits, hdr, current, one, word, size, ?_⟩)⟩
    rw [word]; exact region
  · obtain ⟨rfl, last⟩ := not_imp.mp survives
    have pers : hdr.persistent = false := Bool.eq_false_iff.mpr (fun p => last (.inl p))
    have zero : hdr.refCount = 0 := Classical.byContradiction fun h => last (.inr h)
    have countOne : count = 1 := UInt32.toNat_inj.mp num
    subst count
    obtain ⟨s', wrote, deleted⟩ := region.delete read
    have finish : finishApplicationIn (a.host.runtime.heap, a.host.runtime.heap.released)
        (Word32.ofUInt32 bits) = .ok
          (s', ReleasedBlockIndex.free a.host.runtime.heap.released (Word32.ofUInt32 bits) hdr) := by
      simp only [finishApplicationIn, liftMemory, region.read, bind, Except.bind, pers, zero]
      exact deleted
    simp only [↓reduceIte, finish, Wasm.HostResult.Return.injEq] at raw
    obtain ⟨rfl, rfl⟩ := raw
    obtain ⟨_, _, adaptedRelease, _⟩ := closureProjLinked_adapted emitted adapted
    obtain ⟨idx, target⟩ := closureRelease_index adaptedRelease
    have call := region.recycle (writing.store rel) writing.base wrote closed installed
      target (b.globals.globals.set rem (.i32 0)) (List.getElem?_set_ne parts.remFront)
    rw [show UInt32.ofNat (Word32.ofUInt32 bits).value = bits by simp] at call
    obtain ⟨N, runs⟩ := closureProj_linked_releasing_runs (n := n) (idx := i) (tail := tail)
      memory emitted adapted (by rw [closed]; rfl) (by rw [closed]; exact found)
      parts.distinct one two head pers zero refines slot target call
    refine ⟨N, fun fuel enough => ?_⟩
    obtain ⟨out, st, run, rfl, resultEq⟩ := runs fuel enough
    have post := update.project (sm := sm) (region.release writing rel wrote)
      (parts.change rfl rfl) sub (fun impossible => (impossible rfl).elim)
    exact ⟨out, _, run, resultEq, by simpa [setHeap, replaceHeap, clearFailure, current] using post⟩

end FirTalos.Linking.Joint
