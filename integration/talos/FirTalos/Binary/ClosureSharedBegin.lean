module

public import FirTalos.Binary.ClosureRetainFold
public import FirTalos.Binary.ClosureSharedCount
public import FirTalos.Binary.ClosureSharedFinish
import all Fir.Compiler.HeapClosureCall
import all FirTalos.Binary.LinkerClosureRead

/-! A shared match decrements the parent before retaining the children.
The source transfers ownership in the opposite order. The strict guard
supplies the fact that no child is the parent. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Primitives FirTalos.Concrete FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open private closureHeader_facts closureMetadata_facts from FirTalos.Binary.LinkerClosureRead
open private count_cases transfer_order release_shared from Fir.Compiler.HeapClosureCall

private theorem parent_live_after_shared_release
    {h first : Spec.Heap .bits32} {l : Spec.Location} {cell : Spec.HeapCell .bits32}
    (alive : Spec.live h l = .ok cell)
    (many : (cell.persistent || cell.frozen) = true ∨ 1 < cell.rc)
    (dropped : Spec.release h (.object (.heap l)) = .ok first) :
    ∃ c, Spec.live first l = .ok c := by
  rw [release_shared alive many] at dropped
  cases dropped
  split
  · exact ⟨cell, alive⟩
  · obtain ⟨found, on⟩ := spec_live_iff.mp alive
    exact ⟨{ cell with rc := cell.rc - 1 }, spec_live_iff.mpr
      ⟨array_getElem?_setIfInBounds_same _ _ (Array.getElem?_eq_some_iff.mp found).1, on⟩⟩

theorem shared_begin {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {φ : Fir.Wasm.Instruction → Fir.Wasm.Instruction}
    {T : Table} {start g obj rem : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {a a' : Store Host} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {fn : Name} {arity fixed : Nat}
    (closed : n.imports = [])
    (writing : Writing R ends start g) (update : SetApplication T g obj rem R)
    (rel : R a b) (idle : Idle T g obj rem a b)
    (just : Justified (.closureMatches fn arity fixed) a [.i32 bits])
    (read : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md)
    (ran : closureMatchesReuse fn arity fixed a [.i32 bits] = .Return [.i32 1] a')
    (pers : md.header.persistent = false) (ne : md.header.refCount ≠ 1)
    (inc : (∃ k ∈ md.captureKinds.toList, k.isObjectField = true) →
      ClosureIncrementInstalled sm n φ) :
    let count := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    (md.function == fn && md.arity == arity && md.fixed == fixed) = true ∧
    md.header.refCount ≠ 0 ∧
    ∃ mem, (∀ gs : List Wasm.Value, ClosureRetainPlan sm n φ bits mem
      md.captureKinds.toList 0
      (closureSharedCountStore { b with globals := { globals := gs } } bits md.header.refCount)) ∧
      AppState sm T g obj rem R a'
        (if count == 0 then
          { b with globals := { globals := (b.globals.globals.set obj (.i32 0)).set rem (.i32 0) }, mem := mem }
        else
          { b with globals := { globals := (b.globals.globals.set obj (.i32 bits)).set rem (.i32 count) }, mem := mem }) := by
  intro count
  have hit := (match_hit idle.host read ran).1
  have good := closureJustified_of_justified just
  obtain ⟨tables, h, am, memRel, _, dispatch, descriptors, w, l, cell, f, ar, xs,
    arg, val, alive, shape, size, away, h', transfer⟩ := just
  have eq : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at arg
    rw [arg, Word32.ofUInt32_ofNat_value]
  have mapped : am l = some w := by cases val; assumption
  subst w
  obtain ⟨md', view⟩ := memRel.1.read_closure val alive shape size
  have read' := read
  rw [dispatch, descriptors] at read'
  cases read'.symm.trans view.read
  obtain ⟨head, _, _, _, _, _, _, capSize⟩ := closureMetadata_facts read
  obtain ⟨_, _, _, _, _, _, extent, _⟩ := closureHeader_facts head
  rcases count_cases view.rc (spec_live_iff.mp alive).2 with
    ⟨_, persistent, _⟩ | ⟨_, nz, ⟨_, one⟩ | ⟨shared, _, many⟩⟩
  · rw [pers] at persistent
    contradiction
  · exact (ne one).elim
  unfold Transferred at transfer
  rw [ite_eq_right (by simp [shared])] at transfer
  obtain ⟨mid, retained, released⟩ := transfer
  obtain ⟨first, dropped, ordered⟩ := transfer_order alive many away retained released
  obtain ⟨current, currentLive⟩ := parent_live_after_shared_release alive many dropped
  have startStable : Untouched a.host.runtime.heap md.header l (Word32.ofUInt32 bits)
      h a.host.runtime.heap := fun _ _ _ => ⟨⟨_, view.header, rfl⟩, fun _ _ _ => rfl⟩
  have objRel : SpecObjectRel am (Word32.ofUInt32 bits) (.object (.heap l)) :=
    val.toObjectRel (by simp)
  obtain ⟨u, decr, _, image, free, untouched, same⟩ :=
    memRel.1.dec_with (closureRetain_stable (tables := tables)
      (s₀ := a.host.runtime.heap) (hdr := md.header) mapped) ⟨memRel.2, startStable, rfl⟩ objRel dropped
  have countMany : 1 < md.header.refCount := by
    rw [UInt32.lt_iff_toNat_lt]
    have hnz : md.header.refCount.toNat ≠ 0 := fun eq => nz (UInt32.toNat_inj.mp eq)
    have hne : md.header.refCount.toNat ≠ 1 := fun eq => ne (UInt32.toNat_inj.mp eq)
    change 1 < md.header.refCount.toNat
    omega
  have counted := (closureShared_count good view.header pers countMany decr writing rel).1
  have inside : headerBytes + captureSlotBytes * (0 + md.captureKinds.toList.length) ≤
      md.header.allocationBytes.toNat := by
    rw [Nat.zero_add, Array.length_toList, capSize]
    exact (align8_ge _).trans extent
  obtain ⟨words, t, mem, owned, held, rel', final, alive', stable', same', plan⟩ :=
    closureRetain_fold (xs := xs.toList) writing counted ⟨image, free⟩ mapped currentLive
      untouched same (by simpa using view.count) inside away (by
        intro i k v hk hv
        simpa only [Nat.zero_add] using view.slot i k v (by simpa using hk) (by simpa using hv))
      ordered closed inc
  obtain ⟨lanes, snap, _⟩ := view.snapshot
  have took : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) =
        .ok (t, ⟨Word32.ofUInt32 bits, md.function, md.arity, md.captureKinds, lanes.toArray⟩) := by
    simp [takeClosureApplication, dispatch, descriptors, read', snap, pers, nz, ne,
      owned, decr, held, bind, Except.bind, pure, Except.pure]
  refine ⟨hit, nz, mem, ?_, ?_⟩
  · intro gs
    by_cases sticky : stickyRefCountThresholdU32 < md.header.refCount <;>
      simpa only [closureSharedCountStore, sticky, ↓reduceIte] using plan gs
  · have post : R (replaceHeap a t) { b with mem := mem } := by
      unfold closureSharedCountStore at rel'
      split at rel' <;> exact rel'
    exact shared_finish update idle read ran ne took post final mapped alive' stable' same'

end FirTalos.Linking.Joint
