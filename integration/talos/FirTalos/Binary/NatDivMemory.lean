import FirTalos.ConcreteResidentMemory
import FirTalos.Binary.NatDivReversible

/-! # From recovered dividend digits to equality of Talos memories -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivMemory

open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivReversible
open FirTalos.Concrete.ResidentMemoryRel

private theorem lane {m t : Mem} {a : UInt32} (eq : m.read64 a = t.read64 a)
    {i : Nat} (lo : a.toNat ≤ i) (hi : i < a.toNat + 8) :
    m.bytes i = t.bytes i := by
  have one := congrArg (fun u : Mem => u.bytes i) (write64_read64_self m a)
  have two := congrArg (fun u : Mem => u.bytes i) (write64_read64_self t a)
  rw [← one, ← two, eq]
  simp only [Mem.write64]
  split_ifs <;> first | rfl | omega

/-- Each word loaded at the given base is a digit of z. -/
def Digits (m : Mem) (base count z : Nat) : Prop :=
  ∀ i < count, m.read64 (UInt32.ofNat (base + 8*i)) = UInt64.ofNat (z / radix^i)

/-- When the undo loop has written the recovered digits, no further
invariant on the borrowed region is needed. The reference memory may
already contain a freshly written result. The argument is independent
of reference counts and applies to persistent objects too. -/
theorem restored {m t : Mem} {base x y : Nat} (large : 2^64 ≤ y) (order : y < x)
    (bound : base + 8 * (naturalLimbs x).length ≤ UInt32.size)
    (pages : m.pages = t.pages)
    (frame : ∀ i, i < base ∨ base + 8 * (naturalLimbs x).length ≤ i → m.bytes i = t.bytes i)
    (original : Digits m base (naturalLimbs x).length x)
    (undo : let n := (naturalLimbs x).length - (naturalLimbs y).length + 1
            Digits t base (naturalLimbs x).length (restore y n (scan y n x))) :
    m = t := by
  have digits : Digits t base (naturalLimbs x).length x := by
    dsimp only at undo
    rw [(wide_result large order).2.1] at undo
    exact undo
  have all : m.bytes = t.bytes := by
    funext j
    by_cases inside : base ≤ j ∧ j < base + 8 * (naturalLimbs x).length
    · let i := (j - base) / 8
      have valid : i < (naturalLimbs x).length := by unfold i; omega
      have addr : (UInt32.ofNat (base + 8*i)).toNat = base + 8*i :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      exact lane ((original i valid).trans (digits i valid).symm)
        (by rw [addr]; unfold i; omega) (by rw [addr]; unfold i; omega)
    exact frame j (by omega)
  cases m
  cases t
  exact Mem.mk.injEq .. |>.mpr ⟨pages, all⟩

end FirTalos.Binary.NatDivMemory
