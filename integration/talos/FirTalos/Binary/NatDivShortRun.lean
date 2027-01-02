import FirTalos.Binary.NatDivShortCode

/-! # Execution of the short-quotient branch of both workers -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k q : Nat} {s : Saved} {tmp cnt : Value} {out : UInt32}
  {Q : Assertion Unit} {rest : Program}

open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open Fir.Wasm.Concrete.NatShortDivision

variable {start g : Nat} {host : Store Host} {t : MemoryState} {ix c : Value}
open FirTalos.Binary.NatDivMulti (top_at test_wp flag short_iff last)
open FirTalos.Binary.NatDivGeneric (beginLoop saved work)
open FirTalos.Binary.NatDivOutput (result)
open Fir.Wasm.Concrete.NatQuotientEstimate
open private divMultiLimbBody from Fir.Wasm.Emit.ResidentNatArithmetic

variable {div : Bool}

theorem short_wp (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (large : 2^64 ≤ y) (le : y ≤ x) (short : x.log2-y.log2 < 32)
    (post : Outcome H.toAllocators host st a b x y (result div x y) Q) :
    wp n (shortCode div H.make H.big) Q st (leading div a b x y (index (last y)) 0 0 0) {} := by
  obtain ⟨_,_,_,lo,_,hi⟩ := quotient_estimate_bounds le large short
  have small : x/y < base := Nat.lt_of_le_of_lt lo hi
  have L := operand mem left (by omega)
  have R := operand mem right (by omega)
  rw [shortCode,List.append_assoc,List.append_assoc,List.append_assoc,List.singleton_append]
  apply left_wp L (by omega)
  intro i
  apply right_wp R large
  intro j
  apply divide_wp L R large le short
  intro v
  cases div
  · exact remainder_wp H sv floor mem left right large le small rfl post
  · exact quotient_wp H sv floor small post

theorem short_branch (H : Makers sm n g) (sv : StoreView start g host st)
    (floor : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem) (left : NaturalRep t a x) (right : NaturalRep t b y)
    (body : Program) (P : Assertion Unit) (large : 2^64 ≤ y) (lt : y < x)
    (short : x.log2-y.log2 < 32)
    (ad : instructions sm (worker div) [none] (divMultiLimbBody div) = .ok body)
    (post : Outcome H.toAllocators host st a b x y (result div x y) P) :
    wp n body P st (beginLoop div a b x y) {} := by
  obtain ⟨arm,wide,h,_,rfl⟩ := NatDivMulti.adapted ad
  rw [short_adapted H] at h
  cases h
  have l := top_at mem left (by omega)
  have r := top_at mem right large
  have yes := (short_iff large lt l.fits).mpr short
  rw [beginLoop,List.append_assoc,List.singleton_append]
  apply test_wp l r large lt
  apply wp_iff_cons rfl
  rw [ite_eq_left yes]
  exact short_wp H sv floor mem left right large lt.le short
    (post.weaken (fun _ _ h => h) (fun _ _ h => h))

end FirTalos.Binary.NatDivShort
