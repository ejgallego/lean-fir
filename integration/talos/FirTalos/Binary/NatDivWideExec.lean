import FirTalos.Binary.NatDivAllocated

/-! # Execution of wide division and remainder from the linked store -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate FirTalos.Binary.NatDivOutput
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open FirTalos.Linking FirTalos.Linking.NatMulDiv FirTalos.Linking.Joint.NatDiv
open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Binary.NatDivTransfer (worker)
open private divWide from Fir.Wasm.Emit.ResidentNatArithmetic

structure Allocators (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) where
  memory32 : n.memIs64 = false
  raw : Nat
  rawFn : Wasm.Function
  rawAt : callIndex? sm (.declaration ResidentAllocator.allocateName) = some raw
  rawAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok rawFn
  rawLocal : n.imports[raw]? = none
  rawInstalled : n.funcs[raw - n.imports.length]? = some rawFn
  big : Nat
  bigFn : Wasm.Function
  bigAt : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some big
  bigAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigFn
  bigLocal : n.imports[big]? = none
  bigInstalled : n.funcs[big - n.imports.length]? = some bigFn

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat}
  {host : Store Host} {st : Store Unit} {t : MemoryState} {a b : Word32}
  {x y : Nat} {q : Bool} {Q : Assertion Unit}

/-- A continuation for the exact result. Only heap operands need to be
preserved by allocation. The raw allocator is invoked on the original store. -/
def Outcome (H : Allocators sm n g) (host : Store Host) (st : Store Unit)
    (a b : Word32) (x y z : Nat) (Q : Assertion Unit) : Prop :=
  if z < 2^31 then Q (.Return st [.i32 (UInt32.ofNat (2*z+1))])
  else
    (∃ (next : Store Unit) (out : UInt32), st.mem.pages ≤ next.mem.pages ∧
      (2^31 ≤ x → Agrees st.mem next.mem (UInt32.ofNat a.value) (limbs x) ∧
        Apart (UInt32.ofNat a.value) (limbs x) out z) ∧
      (2^31 ≤ y → Agrees st.mem next.mem (UInt32.ofNat b.value) (limbs y) ∧
        Apart (UInt32.ofNat b.value) (limbs y) out z) ∧
      out ≠ 0 ∧ out.toNat+32+8*limbs z ≤ UInt32.size ∧
      out.toNat+32+8*limbs z ≤ next.mem.pages*65536 ∧
      TerminatesWith {} n H.raw st [.i32 (UInt32.ofNat (32+8*limbs z))]
        (fun t vs => t = next ∧ vs = [.i32 out]) ∧
      Q (.Return {next with mem := writeNaturalBytes next.mem out z} [.i32 out])) ∨
    (ReleasedBlockIndex.takeExact host.host.runtime.heap.released (32+8*limbs z) = none ∧
      (let endAddr := host.host.runtime.heap.heapCursor + (32+8*limbs z)
       UInt32.size ≤ endAddr ∨
         st.mem.pages < pagesFor endAddr ∧ st.memoryCap n 0 < pagesFor endAddr) ∧
      Q (.Trap (setFrontierStore st g ResidentAllocator.oomFrontierMark) "unreachable"))

def counted (a b : Word32) (x y : Nat) (s : Keep) (w : Vars)
    (part limb raw aux : Value) : Locals :=
  ⟨[index a.value, index b.value], index (limbs x) :: index (limbs y) :: w.work.ix ::
    w.work.cmp :: part :: w.bit :: limb :: s.len :: w.high :: w.low :: raw :: s.out ::
    w.work.temps.addr :: s.rem :: w.work.temps.old :: w.work.carry :: w.work.temps.cur ::
    w.work.temps.tmp :: aux :: s.tail, []⟩

theorem wide_exec {labels : LabelContext} {code rest : Program}
    (H : Allocators sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (fit : t.memory.size ≤ UInt32.size)
    (left : NaturalRep t a x) (right : NaturalRep t b y) (separate : WideFrame t a b x y)
    (large : 2^64 ≤ y) (gap : 32 ≤ x.log2-y.log2)
    (adapt : instructions sm (worker q) labels (divWide q) = .ok code)
    (k : Outcome H host st a b x y (result q x y) Q)
    (s : Keep) (w : Vars) (part limb raw aux : Value) :
    wp n (code ++ rest) Q st (counted a b x y s w part limb raw aux) {} := by
  obtain ⟨l,la,lb,lx,ly,h⟩ := layout mem fit left right separate large gap
  have order := NatDivInputs.wide_order gap
  let r := { s with count := index (l.top+l.p.b), stack := [] }
  have eq : counted a b x y s w part limb raw aux = r.initial l part limb raw aux w := by
    unfold counted Keep.initial
    rw [lx, ly, la, lb]
    rfl
  rw [eq]
  apply NatDivWide.wide_wp adapt H.bigAt h rfl rfl
  unfold Outcome at k
  dsimp only
  split at k
  next small => rwa [ite_eq_left small]
  next big =>
    rw [ite_eq_right big]
    rcases k with ⟨next,out,pages,L,R,nz,room,cap,run,ok⟩ | ⟨noReuse,noRoom,accept⟩
    · obtain ⟨keepL,sepL⟩ := L (by omega)
      obtain ⟨keepR,sepR⟩ := R (by omega)
      apply allocated H.rawAt H.bigAdapted H.bigLocal H.bigInstalled h pages _ _ _ _ nz room cap run ok
      · rwa [la, lx]
      · rwa [lb, ly]
      · rwa [la, lx]
      · rwa [lb, ly]
    · have positive : 0 < l.left.toNat := by
        rw [la, UInt32.toNat_ofNat_of_lt' a.isLt]
        cases left with
        | immediate small => unfold maxImmediatePayload at small; omega
        | heap hdr adm => have := adm.addressBase; unfold heapBase at this; omega
      exact exhausted sv base H.rawAdapted H.rawLocal H.rawInstalled H.memory32 H.rawAt
        H.bigAdapted H.bigLocal H.bigInstalled h positive noReuse noRoom accept

end FirTalos.Binary.NatDivLinked
