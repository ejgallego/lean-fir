import FirTalos.Binary.NatDivStore
import FirTalos.Binary.NatDivClz
import FirTalos.Binary.NatDivResult

/-! # Exact selection of the multi-limb division path -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivMulti
open Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivPreload (ptr addr_eq)
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.LinkerNatArith (NaturalRep)
open private instructions_append_inv from FirTalos.Binary.LinkerNatArith
open private load_ok from FirTalos.Binary.NatDivRead
open private divMultiLimbBody divWide divShortQuotient limbAddress leftParam rightParam
  leftCountLocal rightCountLocal indexLocal countLocal partCountLocal divRem64Local divTmp64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

def lengthCode (i j k : Nat) : Program :=
  [.localGet (i+2), .const 1, .sub, .localSet 4] ++ addr i ++
  [.load64 0, .localSet j, .localGet 4, .const 6, .shl, .const 64, .localGet j,
   .clzI64, .wrapI64, .sub, .add, .localSet k]

def test : Program :=
  lengthCode 0 17 9 ++ lengthCode 1 19 10 ++
  [.localGet 9, .localGet 10, .sub, .localSet 10, .localGet 2, .localGet 3, .sub,
   .const 2, .ltU, .localGet 10, .const 32, .ltU, .and]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem adapted {sm : Fir.Wasm.Module} {q : Bool} {labels : LabelContext} {code : Program}
    (ad : instructions sm (worker q) labels (divMultiLimbBody q) = .ok code) :
    ∃ short wide, instructions sm (worker q) (none :: labels) (divShortQuotient q) = .ok short ∧
      instructions sm (worker q) labels (divWide q) = .ok wide ∧
      code = test ++ [.iff 0 0 short []] ++ wide := by
  unfold divMultiLimbBody at ad
  obtain ⟨p,wide,h,w,rfl⟩ := instructions_append_inv ad
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have h0 : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have h1 : findFVar? loc rightParam = some 1 := by unfold loc; cases q <;> decide
  have h2 : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases q <;> decide
  have h3 : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have h4 : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have h9 : findFVar? loc countLocal = some 9 := by unfold loc; cases q <;> decide
  have h10 : findFVar? loc partCountLocal = some 10 := by unfold loc; cases q <;> decide
  have h17 : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  have h19 : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases q <;> decide
  unfold loc at h0 h1 h2 h3 h4 h9 h10 h17 h19
  generalize eq : divShortQuotient q = xs at h ⊢
  cases s : instructions sm (worker q) (none :: labels) xs <;>
    simp only [limbAddress, List.cons_append, List.nil_append, instructions, instruction,
      h0,h1,h2,h3,h4,h9,h10,h17,h19,s,Bind.bind, Except.bind, pure, Except.pure] at h
  · contradiction
  · cases h
    exact ⟨_,_,rfl,w,rfl⟩

def last (x : Nat) := limbs x - 1
def top (x : Nat) := digit x (last x)

theorem encoded {x : Nat} (nz : x ≠ 0) :
    ((64:UInt32) - UInt32.ofNat ((UInt64.ofNat (clz64 64 (top x))).toNat % 2^32)) +
      (UInt32.ofNat (last x) <<< ((6:UInt32) % 32)) = UInt32.ofNat (x.log2+1) := by
  have eq : 64*last x + (64-clz64 64 (top x)) = x.log2 + 1 := NatDivClz.bits nz
  have bound : clz64 64 (top x) ≤ 64 := by
    have aux (w : UInt64) (k : Nat) : clz64 k w ≤ 64 := by
      induction k generalizing w with
      | zero => exact Nat.le_refl _
      | succ k ih => rw [clz64]; split <;> first | omega | exact ih _
    exact aux _ _
  rw [← eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    Nat.mod_eq_of_lt (by omega), UInt32.ofNat_add, UInt32.ofNat_sub bound, UInt32.add_comm]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftLeft, Nat.shiftLeft_eq]
  change ((last x % 2^32) * 2^6) % 2^32 = (64*last x) % 2^32
  omega

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {a b : Word32} {x y : Nat}
  {st : Store Unit} {m : Mem} {t : MemoryState} {Q : Assertion Unit}
  {s : Keep} {w : Vars} {part limb raw aux : Value} {rest : Program}

structure TopAt (m : Mem) (a : Word32) (x : Nat) : Prop where
  dec : UInt32.ofNat (limbs x) - 1 = UInt32.ofNat (last x)
  fits : limbs x < UInt32.size
  address : (UInt32.ofNat (last x) <<< ((3 : UInt32) % 32)) + (32 + UInt32.ofNat a.value) =
    ptr (UInt32.ofNat a.value) (last x)
  room : ¬ ((ptr (UInt32.ofNat a.value) (last x)).toNat + (0 : UInt32).toNat + 8 >
    m.pages*65536)
  read : m.read64 (ptr (UInt32.ofNat a.value) (last x)) = top x

theorem top_at (mem : ResidentMemoryRel t m) (rep : NaturalRep t a x) (large : 2^64 ≤ x) :
    TopAt m a x := by
  cases rep with
  | immediate small => unfold maxImmediatePayload at small; omega
  | heap hdr adm =>
    obtain ⟨sz,room,d⟩ := admitted mem mem.size_le adm
    have pos : 1 ≤ limbs x := by rw [limbs, NatShortDivision.limb_count]; omega
    have lt : last x < limbs x := by unfold last; omega
    have eq := UInt32.toNat_ofNat_of_lt' a.isLt
    refine ⟨(UInt32.ofNat_sub pos).symm, by omega, addr_eq _ _ (by omega),
      load_ok (n := limbs x) (by omega) (by omega) lt, ?_⟩
    unfold ptr
    rw [eq]
    exact d _ lt

def gap (x y : Nat) := UInt32.ofNat (x.log2+1) - UInt32.ofNat (y.log2+1)

def saved (s : Keep) (x : Nat) := { s with len := index (x.log2+1) }

def measured (w : Vars) (x y : Nat) :=
  { w with high := .i32 (gap x y), work := { w.work with
      ix := index (last y), carry := .i64 (top x), temps := { w.work.temps with tmp := .i64 (top y) }}}

def flag (x y : Nat) : UInt32 :=
  (if gap x y < 32 then 1 else 0) &&&
  (if UInt32.ofNat (limbs x) - UInt32.ofNat (limbs y) < 2 then 1 else 0)

theorem short_iff (large : 2^64 ≤ y) (order : y < x) (fits : limbs x < UInt32.size) :
    flag x y ≠ 0 ↔ x.log2-y.log2 < 32 := by
  have h := NatDivResult.short_guard large order fits
  dsimp only at h
  rw [← h]
  unfold flag gap limbs
  split <;> rename_i a <;> split <;> rename_i b <;> simp only [a,b] <;> decide

set_option maxHeartbeats 600000 in
theorem test_wp (l : TopAt st.mem a x) (r : TopAt st.mem b y) (large : 2^64 ≤ y)
    (order : y < x)
    (k : wp n rest Q st {counted a b x y (saved s x) (measured w x y) part limb raw aux with
      values := [.i32 (flag x y)]} {}) :
    wp n (test ++ rest) Q st (counted a b x y s w part limb raw aux) {} := by
  have lenX := encoded (by omega : x ≠ 0)
  have lenY := encoded (by omega : y ≠ 0)
  simp (disch := omega) only [test, lengthCode, addr, counted, index, List.cons_append,
    List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
    List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
    List.set_cons_zero, wp_const_cons, wp_sub_cons, wp_add_cons, wp_shl_cons, wp_load64_cons,
    l.dec, r.dec, l.address, r.address, l.room, r.room, UInt32.add_zero, l.read, r.read,
    wp_clzI64_cons, wp_wrapI64_cons, lenX, lenY, wp_ltU_cons, wp_and_cons]
  exact k

open FirTalos.Linking FirTalos.Linking.Joint.NatDiv

theorem wide_branch {q : Bool} {start g : Nat} {host : Store Host}
    {labels : LabelContext} {code : Program}
    (H : Allocators sm n g) (sv : StoreView start g host st)
    (base : heapBase ≤ host.host.runtime.heap.heapCursor)
    (mem : ResidentMemoryRel t st.mem)
    (left : NaturalRep t a x) (right : NaturalRep t b y) (separate : WideFrame t a b x y)
    (large : 2^64 ≤ y) (dist : 32 ≤ x.log2-y.log2)
    (ad : instructions sm (worker q) labels (divMultiLimbBody q) = .ok code)
    (k : Outcome H host st a b x y (result q x y) Q) :
    wp n (code ++ rest) Q st (counted a b x y s w part limb raw aux) {} := by
  obtain ⟨short,wide,_,adWide,rfl⟩ := adapted ad
  have order := NatDivInputs.wide_order dist
  have l := top_at mem left (by omega)
  have r := top_at mem right large
  have no : ¬ flag x y ≠ 0 := mt (short_iff large order l.fits).mp (by omega)
  rw [List.append_assoc, List.append_assoc, List.singleton_append]
  apply test_wp l r large order
  apply wp_iff_cons rfl
  rw [ite_eq_right no]
  simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  exact wide_exec H sv base mem mem.size_le left right separate large dist adWide k
    (saved s x) (measured w x y) part limb raw aux

end FirTalos.Binary.NatDivMulti
