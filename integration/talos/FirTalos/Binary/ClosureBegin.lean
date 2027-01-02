module

public import FirTalos.Binary.ClosureAdvance
public import FirTalos.Binary.ClosureCount
public import FirTalos.Binary.ClosureReleaseRun
import all FirTalos.Binary.LinkerClosureRead

/-! Exclusive application on the reusing heap. Zero projected captures
release immediately, even when the descriptor has erased slots. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.Joint
open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open Fir.Wasm.Emit.ResidentRuntime (projectedCaptureCount)
open private closureHeader_facts closureMetadata_facts from FirTalos.Binary.LinkerClosureRead

/-- The selected metadata row and the successful take are determined by a
successful host match. This covers all reference counts. -/
theorem match_hit {a a' : Store Host} {fn : Name} {arity fixed : Nat}
    {bits : UInt32} {md : ClosureMetadata}
    (idle : a.host.closureRemaining = 0)
    (read : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md)
    (ran : closureMatchesReuse fn arity fixed a [.i32 bits] = .Return [.i32 1] a') :
    (md.function == fn && md.arity == arity && md.fixed == fixed) = true ∧
    ∃ t app, takeClosureApplication a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok (t, app) ∧
      app.object = Word32.ofUInt32 bits ∧ app.captureKinds = md.captureKinds ∧
      ∀ heap blocks left, beginApplicationIn (a.host.runtime.heap, a.host.runtime.heap.released)
        a.host.closureDispatch a.host.closureDescriptors (Word32.ofUInt32 bits) =
          .ok ((heap, blocks), app, left) →
        let u := setHeap a heap blocks
        a' = { u with host := { u.host with closureApplication? := some app, closureRemaining := left } } := by
  simp only [closureMatchesReuse, clearFailure, closureMatches, read, bind, Except.bind,
    pure, Except.pure] at ran
  by_cases hit : (md.function == fn && md.arity == arity && md.fixed == fixed) = true
  swap
  · simp [hit] at ran
  simp only [hit, ↓reduceIte, show ((1 : UInt32) == 0) = false from rfl, Bool.false_eq_true,
    idle, ne_eq, not_true_eq_false] at ran
  cases take : takeClosureApplication a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) with
  | error e => simp [beginApplicationIn, read, take, bind, Except.bind, trap] at ran
  | ok pair =>
    obtain ⟨t, app⟩ := pair
    have facts : app.object = Word32.ofUInt32 bits ∧ app.captureKinds = md.captureKinds := by
      simp only [takeClosureApplication, read, bind, Except.bind, pure, Except.pure] at take
      repeat' split at take
      all_goals cases take
      all_goals exact ⟨rfl, rfl⟩
    refine ⟨hit, t, app, rfl, facts.1, facts.2, ?_⟩
    intro heap blocks left began
    rw [began] at ran
    cases ran
    rfl

theorem exclusive_begin {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {start g obj rem : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {a a' : Store Host} {b : Store Unit} {bits : UInt32} {md : ClosureMetadata}
    {fn : Name} {arity fixed : Nat}
    (closed : n.imports = []) (installed : ClosureRecycler sm n g)
    (writing : Writing R ends start g) (update : SetApplication T g obj rem R)
    (rel : R a b) (idle : Idle T g obj rem a b)
    (just : ClosureJustified a [.i32 bits])
    (read : readClosureMetadata a.host.runtime.heap a.host.closureDispatch
      a.host.closureDescriptors (Word32.ofUInt32 bits) = .ok md)
    (ran : closureMatchesReuse fn arity fixed a [.i32 bits] = .Return [.i32 1] a')
    (pers : md.header.persistent = false) (one : md.header.refCount = 1) :
    let count := UInt32.ofNat (projectedCaptureCount md.captureKinds)
    (md.function == fn && md.arity == arity && md.fixed == fixed) = true ∧
    ∃ mem, (count = 0 → ClosureRecycleCall sm n g b bits mem) ∧
      (count ≠ 0 → mem = b.mem.write32 (bits + UInt32.ofNat headerRefCountOffset) 0) ∧
      AppState sm T g obj rem R a'
        (if count == 0 then
          { b with globals := { globals := (b.globals.globals.set obj (.i32 0)).set rem (.i32 0) }, mem := mem }
        else
          { b with globals := { globals := (b.globals.globals.set obj (.i32 bits)).set rem (.i32 count) }, mem := mem }) := by
  intro count
  obtain ⟨hit, t, app, took, word, kinds, after⟩ := match_hit idle.host read ran
  obtain ⟨head, _, _, _, _, _, _, size⟩ := closureMetadata_facts read
  have header := (closureHeader_facts head).2.2.2.1
  have num : count.toNat = projectedCaptures md.captureKinds := projectedCount_word size
  refine ⟨hit, ?_⟩
  by_cases no : projectedCaptures md.captureKinds = 0
  · have zero : count = 0 := UInt32.toNat_inj.mp (num.trans no)
    obtain ⟨blocks, deleted, began⟩ :=
      beginApplicationIn_exclusive_done (bs := a.host.runtime.heap.released)
        read header pers one no took
    have region := just.region header
    obtain ⟨s', wrote, delete⟩ := region.delete head
    cases deleted.symm.trans delete
    rw [after _ _ _ began]
    have call : ClosureRecycleCall sm n g b (UInt32.ofNat (Word32.ofUInt32 bits).value)
        (closureRegionReleasedMemory b.mem (Word32.ofUInt32 bits) md.header) :=
      region.recycle (writing.store rel) writing.base wrote closed installed
    rw [show UInt32.ofNat (Word32.ofUInt32 bits).value = bits by simp] at call
    refine ⟨_, fun _ => call, fun h => (h zero).elim, ?_⟩
    exact update.start (region.release writing rel wrote) (idle.toCellsApart.change rfl rfl)
      (num.trans no) word (fun h => (h zero).elim)
  · have nz : count ≠ 0 := by
      intro eq
      rw [eq] at num
      exact no num.symm
    obtain ⟨s', wrote, began, _, _⟩ :=
      beginApplicationIn_exclusive (bs := a.host.runtime.heap.released) read header pers one no took
    rw [after _ _ _ began]
    obtain ⟨rel', region⟩ := closureCount_write just header wrote writing rel
    have eq : setHeap a s' a.host.runtime.heap.released = replaceHeap a s' := by
      rw [setHeap, ← (headerWrite_fields wrote).2]
    rw [eq]
    refine ⟨_, fun h => (nz h).elim, fun _ => rfl, update.start rel'
      (idle.toCellsApart.change rfl rfl) num word (fun _ => ?_)⟩
    refine ⟨{ md.header with refCount := 0 }, ?_, ?_⟩
    · rw [kinds]; exact size
    · rw [word]; exact region

end FirTalos.Linking.Joint
