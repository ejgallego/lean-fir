import FirTalos.Binary.NatDivLinked

/-! # The installed allocator at the single wide-division allocation site -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Binary.NatDivWide (Allocation args)
open FirTalos.Linking FirTalos.Linking.NatMulDiv
open Fir.Wasm.Emit

variable {l : Layout} {x y z : Nat} {m t : Mem} {out : UInt32}

def Agrees (m t : Mem) (a : UInt32) (k : Nat) : Prop :=
  ∀ j, a.toNat+32 ≤ j → j < a.toNat+32+8*k → t.bytes j = m.bytes j

def Apart (a : UInt32) (k : Nat) (out : UInt32) (z : Nat) : Prop :=
  a.toNat+32+8*k ≤ out.toNat ∨ out.toNat+(32+8*limbs z) ≤ a.toNat+32

private theorem agrees {a : UInt32} {k : Nat}
    (keep : Agrees m t a k) (sep : Apart a k out z)
    (room : out.toNat+32+8*limbs z ≤ UInt32.size)
    (sz : a.toNat+32+8*k ≤ UInt32.size)
    (words : Digits m (a.toNat+32) k x) :
    Digits (header t out z) (a.toNat+32) k x := by
  intro i hi
  let p := UInt32.ofNat (a.toNat+32+8*i)
  have eq : p.toNat = a.toNat+32+8*i := UInt32.toNat_ofNat_of_lt' (by omega)
  have bytes (j : Nat) (lo : p.toNat ≤ j) (high : j < p.toNat+8) :
      (header t out z).bytes j = m.bytes j := by
    unfold Apart at sep
    have hdr : headerBytes = 32 := rfl
    unfold header
    rw [writeHeader32_outside t (by omega) (by omega)]
    exact keep j (by omega) (by omega)
  rw [← words i hi]
  change (header t out z).read64 p = m.read64 p
  simp (disch := omega) only [Mem.read64, bytes]

theorem after_alloc (h : Inputs l x y m) (pages : m.pages ≤ t.pages)
    (left : Agrees m t l.left (l.top+l.p.b)) (right : Agrees m t l.p.rhs l.p.b)
    (sep : Apart l.left (l.top+l.p.b) out z) (sep' : Apart l.p.rhs l.p.b out z)
    (room : out.toNat+32+8*limbs z ≤ UInt32.size)
    (cap : out.toNat+32+8*limbs z ≤ t.pages*65536) :
    Inputs l x y (header t out z) ∧ Writable l out (limbs z) (header t out z) := by
  have b := h.bounds
  have eq : (header t out z).pages = t.pages := by simp [header]
  have more := Nat.mul_le_mul_right 65536 (pages.trans (Nat.le_of_eq eq.symm))
  refine ⟨⟨⟨b.xSize, b.ySize, b.xRoom.trans more, b.yRoom.trans more, b.apart⟩,
      agrees left sep room (size l b).1 h.left, agrees right sep' room b.ySize h.right,
      h.large, h.width, h.small, h.fit⟩, ?_⟩
  unfold Apart at sep sep'
  exact ⟨room, by rwa [eq], by omega, by omega⟩

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st next : Store Unit}
  {id allocId : Nat} {fn : Wasm.Function} {Q : Assertion Unit}

/-- A successful resident allocation may reuse an exact-size cell or bump
the frontier. In either case it suffices to preserve the operand payloads. -/
theorem allocated
    (alloc : callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocId)
    (big : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok fn)
    (localFn : n.imports[id]? = none) (installed : n.funcs[id-n.imports.length]? = some fn)
    (h : Inputs l x y st.mem) (pages : st.mem.pages ≤ next.mem.pages)
    (left : Agrees st.mem next.mem l.left (l.top+l.p.b))
    (right : Agrees st.mem next.mem l.p.rhs l.p.b)
    (sep : Apart l.left (l.top+l.p.b) out z) (sep' : Apart l.p.rhs l.p.b out z)
    (nonzero : out ≠ 0)
    (room : out.toNat+32+8*limbs z ≤ UInt32.size)
    (cap : out.toNat+32+8*limbs z ≤ next.mem.pages*65536)
    (run : TerminatesWith {} n allocId st [.i32 (UInt32.ofNat (32+8*limbs z))]
      (fun t vs => t = next ∧ vs = [.i32 out]))
    (k : Q (.Return {next with mem := writeNaturalBytes next.mem out z} [.i32 out])) :
    Allocation n id st l x y z Q := by
  have positive : 0 < out.toNat := by
    rw [Ne, ← UInt32.toNat_inj] at nonzero
    exact Nat.pos_of_ne_zero nonzero
  have hdr : headerBytes = 32 := rfl
  have page : wasmPageBytes = 65536 := rfl
  have u32 : UInt32.size = 2^32 := rfl
  have small : limbs z < 536870908 := by omega
  have bigRun := bigNaturalAllocate_runs_of_alloc (tail := []) alloc big localFn installed
    small run (by rw [page]; omega) (by omega)
  obtain ⟨digits,writable⟩ := after_alloc h pages left right sep sep' room cap
  refine Or.inl ⟨{next with mem := header next.mem out z}, out, bigRun, nonzero,
    digits, writable, ?_⟩
  change Q (.Return {next with mem := fill out z (header next.mem out z) (limbs z)} [.i32 out])
  rwa [fill_header _ _ _ room]

open FirTalos.Resident.Reuse (pagesFor)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

/-- The wide quotient needs at most top+1 limbs. The remainder needs
at most the divisor width. Both fit strictly below the allocator guard. -/
theorem count_safe (h : Inputs l x y m) (q : Bool) (base : 0 < l.left.toNat) :
    limbs (result q x y) < 536870908 := by
  have high := (length_fits h q).2
  have sz := (size l h.bounds).1
  have cap : UInt32.size = 2^32 := rfl
  have := h.large
  unfold limbs
  unfold width at high
  split at high <;> omega

/-- An exhaustion of the exact result budget reaches the marked trap in
the installed allocator after the measuring interval restored the store. -/
theorem exhausted {start g : Nat} {allocFn : Wasm.Function} {a : Store Host} {q : Bool}
    (sv : StoreView start g a st) (base : heapBase ≤ a.host.runtime.heap.heapCursor)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok allocFn)
    (allocLocal : n.imports[allocId]? = none)
    (allocInstalled : n.funcs[allocId - n.imports.length]? = some allocFn)
    (memory32 : n.memIs64 = false)
    (alloc : callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocId)
    (big : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok fn)
    (localFn : n.imports[id]? = none) (installed : n.funcs[id-n.imports.length]? = some fn)
    (h : Inputs l x y st.mem) (positive : 0 < l.left.toNat)
    (noReuse : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
      (32 + 8*limbs (result q x y)) = none)
    (noRoom : let endAddr := a.host.runtime.heap.heapCursor + (32 + 8*limbs (result q x y))
              UInt32.size ≤ endAddr ∨
                st.mem.pages < pagesFor endAddr ∧ st.memoryCap n 0 < pagesFor endAddr)
    (accept : Q (.Trap (setFrontierStore st g ResidentAllocator.oomFrontierMark) "unreachable")) :
    Allocation n id st l x y (result q x y) Q := by
  have trap := bigNaturalAllocate_runs_oom_alloc (tail := []) sv base allocAdapted
    allocLocal allocInstalled memory32 alloc big localFn installed (count_safe h q positive)
    noReuse noRoom
  exact Or.inr ⟨_,_,trap,accept⟩

end FirTalos.Binary.NatDivLinked
