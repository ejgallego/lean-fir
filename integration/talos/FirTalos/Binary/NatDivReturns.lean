import FirTalos.Binary.NatDivMulti

/-! # Exact linked postcondition for the wide arm of both workers -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatAddSubAlloc (LiveNaturalBlock)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open FirTalos.Linking FirTalos.Correctness FirTalos.ExecSteps FirTalos.Linking.Joint.NatDiv
open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open private divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic

/-- A worker returns the exact tagged result or the address allocated by the
host operation. Exhaustion requires an actual failure of exact placement. -/
inductive Returns {V : Type} (n : Wasm.Module) (R : Store Host → Store Unit → Prop)
    (view : Store Unit → V) (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (z : Nat) : Continuation Unit → Prop
  | immediate (fits : z ≤ maxImmediatePayload) :
      Returns n R view full g a b z
        (.Return b [.i32 (UInt32.ofNat (Word32.encodeImmediate z fits).value)])
  | allocated (large : maxImmediatePayload < z) (heap : MemoryState)
      (rest : ReleasedBlockIndex) (addr : Word32) (next : Store Unit)
      (placed : allocateIn (allocateNatural · z) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (heap, rest, addr))
      (rel : R (setHeap (clearFailure a) heap rest) next) :
      Returns n R view full g a b z (.Return next [.i32 (UInt32.ofNat addr.value)])
  | exhausted (large : maxImmediatePayload < z)
      (miss : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) = none)
      (lack : let stop := a.host.runtime.heap.heapCursor + bytes z
              UInt32.size ≤ stop ∨ b.mem.pages < pagesFor stop ∧ b.memoryCap n 0 < pagesFor stop)
      (marked : full (setFrontierStore b g ResidentAllocator.oomFrontierMark))
      (same : view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b) :
      Returns n R view full g a b z
        (.Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat} {V : Type}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop}
  {a : Store Host} {b : Store Unit} {t : MemoryState} {u v : Word32} {x y z : Nat}

theorem returns (H : Allocators sm n g) (alloc : Allocating n R view full ends start g)
    (rel : R a b) (left : LiveNaturalBlock a.host.runtime.heap u x)
    (right : LiveNaturalBlock a.host.runtime.heap v y) :
    Outcome H a b u v x y z (Returns n R view full g a b z) :=
  outcome H alloc rel left right .immediate (.allocated ·) .exhausted

/-- Both workers, with the actual high-limb loads and wrapped shift test.
The postcondition fixes all three outcomes without assumptions on the success of the requested allocation. -/
theorem wide_returns {q : Bool} {labels : LabelContext} {code rest : Program}
    (H : Allocators sm n g) (alloc : Allocating n R view full ends start g)
    (rel : R a b) (mem : ResidentMemoryRel t b.mem)
    (left : NaturalRep t u x) (right : NaturalRep t v y)
    (liveL : LiveNaturalBlock a.host.runtime.heap u x)
    (liveR : LiveNaturalBlock a.host.runtime.heap v y) (separate : WideFrame t u v x y)
    (large : 2^64 ≤ y) (dist : 32 ≤ x.log2-y.log2)
    (ad : instructions sm (worker q) labels (divMultiLimbBody q) = .ok code)
    (s : Keep) (w : Vars) (part limb raw aux : Value) :
    wp n (code ++ rest) (Returns n R view full g a b (result q x y)) b
      (counted u v x y s w part limb raw aux) {} :=
  NatDivMulti.wide_branch H (alloc.store rel) (alloc.startBase.trans (alloc.startLe rel))
    mem left right separate large dist ad (returns H alloc rel liveL liveR)

end FirTalos.Binary.NatDivLinked
