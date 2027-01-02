module

public import FirTalos.Binary.ArrayPushObserve

/-!
# The marked exhaustion path of Array.push

Host exhaustion and an earlier Wasm page limit both lead to the same trap.
Only a successful allocation within the permitted mode proceeds to copying.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushFailure

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction oomTrapName oomTrapFunction
  recycleName oomFrontierMark)
open Fir.Wasm.Emit.ResidentReferenceCount (incrementOnceName)
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.ArrayPushInit FirTalos.Binary.ArrayPushInput
open FirTalos.Binary.LinkerArrayWriteFull

variable {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf gAlloc gOom : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b : Store Unit} {erased source val : Word32} {tail : List Wasm.Value}
    {h : Spec.Heap .bits32} {am : AddrMap} {excl : Bool}

/-- The actual code needed for both ways of reaching the allocation trap. -/
structure Decoded (sm : Fir.Wasm.Module) (n : Wasm.Module)
    (g idx oomIdx allocIdx recycleIdx incIdx : Nat) (gf gAlloc gOom : Wasm.Function) : Prop where
  closed : n.imports = []
  mem32 : n.memIs64 = false
  oom : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  alloc : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  recycle : FirTalos.callIndex? sm (.declaration recycleName) = some recycleIdx
  inc : FirTalos.callIndex? sm (.declaration incrementOnceName) = some incIdx
  adapted : FirTalos.function sm pushTrustedFn = .ok gf
  found : n.funcs[idx]? = some gf
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc
  allocFound : n.funcs[allocIdx]? = some gAlloc
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok gOom
  oomFound : n.funcs[oomIdx]? = some gOom

variable (code : Decoded sm n g idx oomIdx allocIdx recycleIdx incIdx gf gAlloc gOom)
    (alloc : Allocating n R view full ends start g) (rel : R a b)

include code alloc rel

/-- An exclusive receiver that must allocate is full. This identifies the
extent used by its Wasm growth branch with the host's size-based extent. -/
theorem marked (input : Facts start g a b h am source val excl)
    (noRoom : excl = true → ¬ input.header.aux1 < input.header.aux2)
    (short : OutOfSpace a.host.runtime.heap (b.memoryCap n 0) (2 * (input.header.aux1.toNat + 1))) :
    full (setFrontierStore b g oomFrontierMark) ∧
    view (setFrontierStore b g oomFrontierMark) = view b ∧
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat val.value), .i32 (UInt32.ofNat source.value),
          .i32 (UInt32.ofNat erased.value)] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  by_cases unique : input.header.refCount = 1
  · have full := noRoom (input.plan_exclusive.trans (input.exclusive.mp unique))
    have equal : input.header.aux2.toNat = input.header.aux1.toNat := by
      have := input.size_le_capacity
      have := input.size
      have : ¬ input.header.aux1.toNat < input.header.aux2.toNat := full
      omega
    exact pushTrusted_allocating_grow_exclusive_oom alloc rel code.closed code.mem32
      code.oom code.alloc code.recycle code.inc code.adapted code.found
      code.allocAdapted code.allocFound code.oomAdapted code.oomFound input.header_at unique full
      (by rw [equal]; exact short)
  · exact pushTrusted_allocating_shared_oom alloc rel code.closed code.mem32
      code.oom code.alloc code.recycle code.inc code.adapted code.found
      code.allocAdapted code.allocFound code.oomAdapted code.oomFound input.header_at unique short

end FirTalos.Binary.ArrayPushFailure
