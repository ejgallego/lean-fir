import FirTalos.Binary.NatDivPass

/-! # The common digit reader of the sizing and result-copy loops -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivOutput
open Wasm FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivReversible (radix)
open private divReadResult divMeasure divCopyResult divLocal limbAddress divTopWord
  leftParam rightCountLocal indexLocal limbIndexLocal countLocal partCountLocal wordLocal
  rawLocal divOutLocal divCur64Local from Fir.Wasm.Emit.ResidentNatArithmetic

def addr (k : Nat) : Program :=
  [.localGet k, .const 32, .add, .localGet 4, .const 3, .shl, .add]

def fromMem (k : Nat) : Program := addr k ++ [.load64 0, .localSet 18]

def read (q : Bool) : Program :=
  if q then [.localGet 4, .localGet 8, .eq,
    .iff 0 0 [.localGet 10, .extendUI32, .constI64 32, .shlI64, .localGet 11,
      .extendUI32, .orI64, .localSet 18] (fromMem 0)]
  else fromMem 12

def adjust : Program :=
  [.localGet 4, .eqz, .iff 0 0 [
    .localGet 18, .constI64 2147483648, .ltUI64, .iff 0 0 [
      .localGet 18, .wrapI64, .const 1, .shl, .const 1, .or, .localSet 13] []] [
    .localGet 18, .eqzI64, .iff 0 0 [.localGet 4, .localSet 9, .br 2] []]]

def trim (q : Bool) : Program :=
  [.localGet 9, .const 1, .sub, .localSet 4] ++ (read q ++ adjust)

def measure (q : Bool) : Program :=
  (if q then [.localGet 8, .const 1, .add] else [.localGet 3]) ++
    [.localSet 9, .loop 0 0 (trim q)]

def store : Program :=
  addr 13 ++ [.localGet 18, .store64 0, .localGet 4, .const 1, .add, .localSet 4,
    .localGet 4, .localGet 9, .ltU, .iff 0 0 [.br 1] []]

def copy (q : Bool) : Program :=
  [.const 0, .localSet 4, .loop 0 0 (read q ++ store)]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels (divMeasure q) = .ok (measure q) ∧
    instructions sm (worker q) labels (divCopyResult q) = .ok (copy q) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have a : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have b : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have c : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have d : findFVar? loc limbIndexLocal = some 8 := by unfold loc; cases q <;> decide
  have e : findFVar? loc countLocal = some 9 := by unfold loc; cases q <;> decide
  have f : findFVar? loc partCountLocal = some 10 := by unfold loc; cases q <;> decide
  have g : findFVar? loc wordLocal = some 11 := by unfold loc; cases q <;> decide
  have h : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have i : findFVar? loc divOutLocal = some 13 := by unfold loc; cases q <;> decide
  have j : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  unfold loc at a b c d e f g h i j
  cases q <;>
    simp only [divMeasure, divCopyResult, divReadResult, limbAddress, divTopWord,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, instructions,
      instruction, a,b,c,d,e,f,g,h,i,j, Bind.bind, Except.bind, pure, Except.pure] <;>
    exact ⟨rfl,rfl⟩

def result (q : Bool) (x y : Nat) := if q then x/y else x%y
def width (q : Bool) (l : Layout) := if q then l.top+1 else l.p.b

def current (w : Vars) (i : Nat) (a : Value) : Vars :=
  {w with work := {w.work with ix := index i, temps := {w.work.temps with cur := a}}}

def loc (s : Keep) (l : Layout) (w : Vars) (i k : Nat) (a : Value) : Locals :=
  Keep.loc {s with len := index k} l (index 0) (current w i a)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y i k : Nat} {q : Bool} {a : Value}

theorem width_small (l : Layout) (q : Bool) {m : Mem} (b : Bounds l.p m) :
    width q l < UInt32.size := by
  have := (size l b).1
  unfold width
  split <;> omega

theorem width_fits {m : Mem} (h : Inputs l x y m) (q : Bool) :
    result q x y < radix^(width q l) := by
  have pos := Nat.zero_lt_of_lt h.small
  cases q
  · exact Nat.lt_trans (Nat.mod_lt _ pos) h.fit
  · apply (Nat.div_lt_iff_lt_mul pos).mpr
    change x < radix^(l.top+1)*y
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < radix))).mp h.small

private theorem load_ok {r : UInt32} {n : Nat} {m : Mem}
    (size : r.toNat+32+8*n ≤ UInt32.size)
    (room : r.toNat+32+8*n ≤ m.pages*65536) (lt : i < n) :
    ¬ ((ptr r i).toNat + (0 : UInt32).toNat + 8 > m.pages*65536) := by
  have eq : (ptr r i).toNat = r.toNat+32+8*i := UInt32.toNat_ofNat_of_lt' (by omega)
  rw [eq]
  change ¬ (r.toNat + 32 + 8*i + 0 + 8 > _)
  omega

theorem read_wp (h : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (lt : i < width q l)
    (post : wp n rest Q st (loc s l w i k (.i64 (digit (result q x y) i))) env) :
    wp n (read q ++ rest) Q st (loc s l w i k a) env := by
  have b := h.reg.bounds
  have cap : UInt32.size = 2^32 := rfl
  cases q
  · change i < l.p.b at lt
    have := b.xSize
    have atI := NatDivPreload.addr_eq l.p.raw i (by omega)
    have val : st.mem.read64 (ptr l.p.raw i) = digit (result false x y) i := by
      have eq : rem x y 0 = result false x y := by simp [rem,result]
      rw [← eq]; exact h.reg.left i lt
    simp (disch := omega) only [read, Bool.false_eq_true, fromMem, addr, loc, Keep.loc, Keep.fixed,
      NatDivBit.Fixed.loc, index, current, List.cons_append, List.nil_append, wp_localGet_cons,
      Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero, wp_const_cons,
      wp_add_cons, wp_shl_cons, wp_load64_cons, atI, load_ok b.xSize b.xRoom lt,
      UInt32.add_zero, val]
    exact post
  · change i < l.top+1 at lt
    have small := top_small l b
    have eq : UInt32.ofNat i = UInt32.ofNat l.top ↔ i = l.top := by
      rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' small]
    simp (disch := omega) only [read, loc, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
      index, current, List.cons_append, List.nil_append, wp_localGet_cons, Locals.get,
      List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
      ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, wp_eq_cons, eq]
    apply wp_iff_cons rfl
    by_cases same : i = l.top
    · subst i
      simp only [↓reduceIte]
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp [Held] at held
      simp (disch := omega) only [wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
        List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
        ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
        List.set_cons_zero, wp_constI64_cons, wp_shlI64_cons, wp_orI64_cons, wp_extendUI32_cons,
        wp_nil, held.1, held.2, List.take_zero, List.drop_zero, List.nil_append,
        show (32 : UInt64) % 64 = 32 from rfl, join_top]
      simp only [loc, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, current, held.1, held.2] at post
      exact post
    · have low : i < l.top := by omega
      have sz := size l b
      have atI := NatDivPreload.addr_eq l.left i (by omega)
      have val := h.digits i low
      rw [ite_eq_right (Nat.not_lt_zero _)] at val
      have ok := load_ok (i := i) sz.1 sz.2 (by omega)
      simp (disch := omega) only [same, ne_eq, not_true_eq_false, fromMem, addr, List.cons_append,
        List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?,
        List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
        ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
        List.set_cons_zero, wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, ok,
        UInt32.add_zero, atI, val, wp_nil, List.take_zero, List.drop_zero]
      exact post

end FirTalos.Binary.NatDivOutput
