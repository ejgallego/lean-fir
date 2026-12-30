import FirTalos.Binary.ArrayCall
import FirTalos.Binary.ArrayEmptyCapacity
import FirTalos.Binary.ArrayEmptyFrame
import FirTalos.Binary.ArrayEmptyObserve

/-!
# Executing the two private empty-array constructors

An empty array has no pending slots. The same allocation frame used for
a growing push therefore already supplies the entire object. A target
page limit or an unrepresentable capacity takes the marked trap branch.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ArrayEmptyRun

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction oomTrapName oomTrapFunction
  oomFrontierMark)
open Fir.Wasm.Emit.ResidentArray (allocateEmptyName)
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayEmptyObserve
open FirTalos.Binary.ArrayPushInit FirTalos.Binary.ArrayEmptyFrame

variable {V : Type} {nm : Name} {mod : Spec.Module} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx emptyIdx : Nat} {gf gEmpty gAlloc gOom : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full cut : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit} {erased capW dst : Word32} {tail : List Wasm.Value}
    {tables : ClosureTables} {cap : Nat}

/-- The helper and all three calls used in either execution path. -/
structure Decoded (nm : Name) (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (g idx oomIdx allocIdx emptyIdx : Nat) (gf gEmpty gAlloc gOom : Wasm.Function) : Prop where
  own : nm = ``Array.mkEmpty ∨ nm = ``Array.emptyWithCapacity
  closed : n.imports = []
  mem32 : n.memIs64 = false
  oom : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  alloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  empty : FirTalos.callIndex? sm (.declaration allocateEmptyName) = some emptyIdx
  adapted : FirTalos.function sm (arrayWriteHelper nm) = .ok gf
  found : n.funcs[idx]? = some gf
  emptyAdapted : FirTalos.function sm allocateEmptyFn = .ok gEmpty
  emptyFound : n.funcs[emptyIdx]? = some gEmpty
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc
  allocFound : n.funcs[allocIdx]? = some gAlloc
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok gOom
  oomFound : n.funcs[oomIdx]? = some gOom

/-- A completed allocation is below the immediate-payload limit. The
canonical representation of a larger Nat cannot alias such an argument. -/
private theorem immediate_of_fit {s : MemoryState}
    (read : Capacity tables s capW cap) (fits : arrayAllocBytes cap < UInt32.size) :
    ∃ small : cap ≤ maxImmediatePayload,
      UInt32.ofNat capW.value = UInt32.ofNat (Word32.encodeImmediate cap small).value := by
  rcases read with ⟨eq, small⟩ | ⟨h, am, l, cell, mem, at_, live, obj, mapped⟩
  · exact ⟨small, by simpa [Word32.encodeImmediate, Nat.mul_comm] using eq⟩
  · obtain ⟨hdr, got, _⟩ := mem.1.at_live at_ live mapped
    have big := mem.2.numbers l cell capW hdr at_ live mapped got
    rw [obj] at big
    have high : 2147483647 < cap := big.1
    have raw : 32 + 4 * cap ≤ arrayAllocBytes cap := align8_ge _
    have limit : UInt32.size = 4294967296 := rfl
    omega

variable (code : Decoded nm sm n g idx oomIdx allocIdx emptyIdx gf gEmpty gAlloc gOom)
    (alloc : Allocating n R view full ends start g) (rel : R a b)

include code alloc rel

private theorem immediate_oom (small : cap ≤ maxImmediatePayload)
    (short : OutOfSpace a.host.runtime.heap (b.memoryCap n 0) cap) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat (Word32.encodeImmediate cap small).value),
          .i32 (UInt32.ofNat erased.value)] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have wrapper := code.adapted
  rcases code.own with name | name
  · rw [name] at wrapper
    exact mkEmpty_allocating_immediate_oom alloc rel code.closed code.mem32
      code.oom code.alloc code.empty wrapper code.found code.emptyAdapted code.emptyFound
      code.allocAdapted code.allocFound code.oomAdapted code.oomFound short
  · rw [name] at wrapper
    exact emptyWithCapacity_allocating_immediate_oom alloc rel code.closed code.mem32
      code.oom code.alloc code.empty wrapper code.found code.emptyAdapted code.emptyFound
      code.allocAdapted code.allocFound code.oomAdapted code.oomFound short

/-- Both forms of capacity reach the same marker and leave the same view. -/
private theorem marked
    (read : Capacity tables a.host.runtime.heap capW cap)
    (short : OutOfSpace a.host.runtime.heap (b.memoryCap n 0) cap) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat capW.value), .i32 (UInt32.ofNat erased.value)] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  rcases read with ⟨eq, small⟩ | ⟨h, am, l, cell, mem, at_, live, obj, mapped⟩
  · have word : UInt32.ofNat capW.value = UInt32.ofNat (Word32.encodeImmediate cap small).value := by
      simpa [Word32.encodeImmediate, Nat.mul_comm] using eq
    rw [word]
    exact immediate_oom code alloc rel small short
  · exact arrayEmpty_allocating_bigNat_oom code.own alloc rel mem at_ live obj mapped
      code.closed code.oom code.alloc code.empty code.adapted code.found
      code.emptyAdapted code.emptyFound code.oomAdapted code.oomFound

/-- A host allocation and the linked helper agree on the block and its
entire payload. A full Wasm allocator is only possible under the cut mode
or on actual host exhaustion. -/
theorem step (read : Capacity tables a.host.runtime.heap capW cap)
    (accepted : ∀ reason,
      execWriteHost #[] a.host.runtime.heap a.host.runtime.world (.alloc cap) ≠ .refuse reason) :
    CallStep n idx g R view cut a b
      ([.i32 (UInt32.ofNat capW.value), .i32 (UInt32.ofNat erased.value)] ++ tail) tail
      (execWriteHost #[] a.host.runtime.heap a.host.runtime.world (.alloc cap)) := by
  unfold execWriteHost place at accepted ⊢
  cases got : allocateIn (allocateResidentArray · #[] cap) a.host.runtime.heap.released
      a.host.runtime.heap with
  | ok pair =>
    obtain ⟨t, rest, addr⟩ := pair
    rcases frame_of_success alloc rel code.closed code.mem32
        code.allocAdapted code.allocFound got with ⟨b₁, stage⟩ | ⟨short, impossible⟩
    · obtain ⟨small, word⟩ := immediate_of_fit read stage.fits
      obtain ⟨b', run, after⟩ := immediate_empty_frame (tail := tail)
        (erasedW := UInt32.ofNat erased.value) code.own code.closed code.oom code.alloc code.empty
        code.adapted code.found code.emptyAdapted code.emptyFound small stage
      rw [word]
      exact .inl ⟨.word32 addr, { t with released := rest }, b', rfl, after, run⟩
    · obtain ⟨_, same, trap⟩ := marked (tail := tail) (erased := erased) code alloc rel read short
      refine .inr ⟨trap, same, ?_⟩
      intro x u w ev ok mode
      cases ok
      exact mode.resolve_left impossible
  | error err =>
    rw [got] at accepted
    dsimp only at accepted ⊢
    split
    · next lack =>
      have short : OutOfSpace a.host.runtime.heap (b.memoryCap n 0) cap :=
        outOfSpace_of_failed (Nat.zero_le _) (alloc.store rel).lists lack got
      obtain ⟨_, same, trap⟩ := marked (tail := tail) (erased := erased) code alloc rel read short
      exact .inr ⟨trap, same, by intro x u w ev ok; cases ok⟩
    · next fit =>
      rw [dite_eq_right fit] at accepted
      exact (accepted _ rfl).elim

end FirTalos.Binary.ArrayEmptyRun
