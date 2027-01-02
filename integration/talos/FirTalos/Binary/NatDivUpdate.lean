import FirTalos.Binary.NatDivSubtract
import FirTalos.Binary.NatDivShiftValue

/-! # Common memory invariant of the subtraction and add-back loops -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivUpdate
open Wasm
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Concrete.ResidentMemoryRel
open private address from FirTalos.Binary.NatDivPreload
open private read_other from FirTalos.Binary.NatDivUnload

structure Area where
  raw : UInt32
  rhs : UInt32
  b : Nat

structure Bounds (p : Area) (m : Mem) : Prop where
  xSize : p.raw.toNat + 32 + 8*p.b ≤ UInt32.size
  ySize : p.rhs.toNat + 32 + 8*p.b ≤ UInt32.size
  xRoom : p.raw.toNat + 32 + 8*p.b ≤ m.pages * 65536
  yRoom : p.rhs.toNat + 32 + 8*p.b ≤ m.pages * 65536
  apart : ∀ i < p.b, let off := p.raw.toNat + 32 + 8*i
                     off + 8 ≤ p.rhs.toNat ∨ p.rhs.toNat + 32 + 8*p.b ≤ off

def digit (x i : Nat) := UInt64.ofNat (x / radix^i)

/-- During the inverse pass the low words already contain v, and the
high words still contain z. The forward pass exchanges these roles. -/
structure Progress (p : Area) (undo : Bool) (v y z : Nat) (orig m : Mem)
    (i : Nat) (c : UInt64) : Prop where
  le : i ≤ p.b
  bit : c.toNat ≤ 1
  carry : v / radix^i = y / radix^i + z / radix^i + c.toNat
  pages : m.pages = orig.pages
  other : ∀ j, j < p.raw.toNat + 32 ∨ p.raw.toNat + 32 + 8*p.b ≤ j → m.bytes j = orig.bytes j
  divisor : Digits m (p.rhs.toNat + 32) p.b y
  digits : ∀ j < p.b, m.read64 (ptr p.raw j) =
    if j < i then digit (if undo then v else z) j else digit (if undo then z else v) j

variable {p : Area} {undo : Bool} {v y z i : Nat} {orig m : Mem} {c : UInt64}

theorem start (eq : v = y + z) (dy : Digits m (p.rhs.toNat + 32) p.b y)
    (dx : Digits m (p.raw.toNat + 32) p.b (if undo then z else v)) :
    Progress p undo v y z m m 0 0 := by
  refine ⟨Nat.zero_le _, by decide, ?_, rfl, fun _ _ => rfl, dy, fun j hj => ?_⟩
  · simpa using eq
  · rw [ite_eq_right (Nat.not_lt_zero _)]
    exact dx j hj

def borrow (a d c : UInt64) : UInt64 := if a < d ∨ a - d < c then 1 else 0

theorem advance (bounds : Bounds p orig) (h : Progress p undo v y z orig m i c) (lt : i < p.b) :
    let a := digit v i
    let d := digit y i
    let u := a - d - c
    m.read64 (ptr p.raw i) = (if undo then u else a) ∧ m.read64 (ptr p.rhs i) = d ∧
    Progress p undo v y z orig (m.write64 (ptr p.raw i) (if undo then a else u))
      (i+1) (borrow a d c) := by
  intro a d u
  obtain ⟨word, bit, next⟩ := NatDivDigits.next_digit h.bit h.carry
  change u = digit z i at word
  have x := bounds.xSize
  have yb := bounds.ySize
  have ix (j : Nat) (hj : j < p.b) : (ptr p.raw j).toNat = p.raw.toNat + 32 + 8*j :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  refine ⟨?_, h.divisor i lt, lt, bit, next, h.pages, ?_, ?_, ?_⟩
  · rw [h.digits i lt, ite_eq_right (Nat.lt_irrefl _), word]
    cases undo <;> rfl
  · intro j hj
    have := ix i lt
    simp (disch := omega) only [Mem.write64, ite_eq_right]
    exact h.other j hj
  · intro j hj
    change (m.write64 _ _).read64 (ptr p.rhs j) = _
    rw [read_other]
    · exact h.divisor j hj
    · have ij : (ptr p.rhs j).toNat = p.rhs.toNat + 32 + 8*j :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have := bounds.apart i lt
      dsimp only at this
      rw [ix i lt, ij]
      omega
  · intro j hj
    by_cases same : i = j
    · subst j
      rw [read64_write64_self, ite_eq_left (Nat.lt_succ_self _), word]
      cases undo <;> rfl
    rw [read_other (by rw [ix i lt, ix j hj]; omega), h.digits j hj]
    simp only [show j < i+1 ↔ j < i by omega]

structure Finish (p : Area) (undo : Bool) (v y z : Nat) (orig m : Mem) (c : UInt64) : Prop where
  high : c.toNat = v / radix^p.b
  pages : m.pages = orig.pages
  other : ∀ j, j < p.raw.toNat + 32 ∨ p.raw.toNat + 32 + 8*p.b ≤ j → m.bytes j = orig.bytes j
  divisor : Digits m (p.rhs.toNat + 32) p.b y
  digits : Digits m (p.raw.toNat + 32) p.b (if undo then v else z)

theorem finish (h : Progress p undo v y z orig m p.b c)
    (fits : y < radix^p.b) (lt : z < y) : Finish p undo v y z orig m c := by
  have eq := h.carry
  rw [Nat.div_eq_of_lt fits, Nat.div_eq_of_lt (Nat.lt_trans lt fits), Nat.zero_add] at eq
  exact ⟨eq.symm, h.pages, h.other, h.divisor, fun i hi => (h.digits i hi).trans (ite_eq_left hi)⟩

structure Saved where
  left : Value
  count : Value
  cmp : Value
  part : Value
  bit : Value
  limb : Value
  len : Value
  low : Value
  high : Value
  out : Value
  rem : Value
  tail : List Value
  stack : List Value

structure Temps where
  addr : Value
  old : Value
  cur : Value
  tmp : Value

def Saved.init (s : Saved) (p : Area) (i : Nat) : List Value :=
  [s.count, .i32 (UInt32.ofNat p.b), .i32 (UInt32.ofNat i), s.cmp, s.part, s.bit,
   s.limb, s.len, s.low, s.high, .i32 p.raw, s.out]

def Saved.loc (s : Saved) (p : Area) (i : Nat) (c : UInt64) (t : Temps) : Locals :=
  ⟨[s.left, .i32 p.rhs], s.init p i ++
    (t.addr :: s.rem :: t.old :: .i64 c :: t.cur :: t.tmp :: s.tail), s.stack⟩

def loads : Program :=
  [.localGet 12, .const 32, .add, .localGet 4, .const 3, .shl, .add, .localSet 14,
   .localGet 14, .load64 0, .localSet 16, .localGet 1, .const 32, .add, .localGet 4,
   .const 3, .shl, .add, .load64 0]

def update (undo : Bool) : Program :=
  loads ++ (if undo then NatDivAddBack.code else [.localSet 18] ++ NatDivSubtract.code)

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {s : Saved} {t : Temps}

private theorem load_wp {a d : UInt64}
    (bounds : Bounds p st.mem) (lt : i < p.b)
    (left : st.mem.read64 (ptr p.raw i) = a) (right : st.mem.read64 (ptr p.rhs i) = d)
    (k : wp n rest Q st (NatDivAddBack.frame [s.left, .i32 p.rhs] (s.init p i)
      (ptr p.raw i) s.rem a c t.cur t.tmp s.tail (.i64 d :: s.stack)) env) :
    wp n (loads ++ rest) Q st (s.loc p i c t) env := by
  obtain ⟨sz, sz', room, room', _⟩ := bounds
  have cap : UInt32.size = 2^32 := rfl
  have atI := address p.raw i (by omega)
  have atJ := address p.rhs i (by omega)
  have ok (r : UInt32) (size : r.toNat + 32 + 8*p.b ≤ UInt32.size)
      (top : r.toNat + 32 + 8*p.b ≤ st.mem.pages * 65536) :
      ¬ ((ptr r i).toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    have eq : (ptr r i).toNat = r.toNat + 32 + 8*i := UInt32.toNat_ofNat_of_lt' (by omega)
    rw [eq]
    change ¬ (r.toNat + 32 + 8*i + 0 + 8 > st.mem.pages * 65536)
    omega
  simp (disch := omega) only [loads, Saved.loc, Saved.init, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
    wp_const_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, ok _ sz room, ok _ sz' room',
    left, right, UInt32.add_zero, ite_eq_left, atI, atJ, ↓reduceIte, Nat.reduceSub,
    Nat.reduceAdd, Nat.reduceLT, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  exact k

theorem update_wp (bounds : Bounds p orig) (h : Progress p undo v y z orig st.mem i c)
    (lt : i < p.b)
    (k : ∀ (m' : Mem) (c' : UInt64) (t' : Temps), Progress p undo v y z orig m' (i+1) c' →
      wp n rest Q {st with mem := m'} (s.loc p i c' t') env) :
    wp n (update undo ++ rest) Q st (s.loc p i c t) env := by
  obtain ⟨left, right, next⟩ := advance bounds h lt
  have here : Bounds p st.mem :=
    ⟨bounds.xSize, bounds.ySize, h.pages.symm ▸ bounds.xRoom, h.pages.symm ▸ bounds.yRoom,
      bounds.apart⟩
  have space : (ptr p.raw i).toNat + 8 ≤ st.mem.pages * 65536 := by
    have := here.xSize
    have top := here.xRoom
    have eq : (ptr p.raw i).toNat = p.raw.toNat + 32 + 8*i :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    omega
  let a := digit v i
  let d := digit y i
  let u := a - d - c
  rw [update, List.append_assoc]
  apply load_wp here lt left right
  cases undo
  · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
    simp (disch := omega) only [NatDivAddBack.frame, Saved.init, List.cons_append, List.nil_append,
      wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
      Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
    apply NatDivSubtract.subtract_digit (a := a) (b := d) (c := c) (p := ptr p.raw i)
      [s.left, .i32 p.rhs] (s.init p i) s.tail s.stack s.rem t.tmp rfl rfl space
    exact k _ _ ⟨.i32 (ptr p.raw i), .i64 a, .i64 d, .i64 (a-d)⟩ next
  · simp only [↓reduceIte]
    apply NatDivAddBack.restore_subtraction (a := a) (b := d) (c := c) (p := ptr p.raw i)
      [s.left, .i32 p.rhs] (s.init p i) s.tail s.stack s.rem t.cur t.tmp rfl rfl h.bit space
    exact k _ _ ⟨.i32 (ptr p.raw i), .i64 u, .i64 a, .i64 (d+u)⟩ next

def inc : Program := [.localGet 4, .const 1, .add, .localSet 4]

def checkMore : Program := [.localGet 4, .localGet 3, .ltU, .iff 0 0 [.br 1] []]

def subBody : Program :=
  [.localGet 4, .localGet 3, .eq, .iff 0 0 [.br 2] []] ++
    (update false ++ (inc ++ [.br 0]))

def addBody : Program := update true ++ (inc ++ checkMore)

private theorem test_wp (le : i ≤ p.b) (small : p.b < UInt32.size)
    (k : if i = p.b then Q (.Break 1 st (s.loc p i c t))
         else wp n (update false ++ (inc ++ [.br 0])) Q st (s.loc p i c t) env) :
    wp n subBody Q st (s.loc p i c t) env := by
  have eq : UInt32.ofNat i = UInt32.ofNat p.b ↔ i = p.b := by
    rw [← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' small]
  simp (disch := omega) only [subBody, List.cons_append, List.nil_append, Saved.loc, Saved.init,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_eq_cons, eq]
  apply wp_iff_cons rfl
  split at k
  next done =>
    subst i
    simp only [↓reduceIte]
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    exact k
  next more =>
    simp only [more, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero, List.drop_zero,
      List.nil_append]
    exact k

private theorem inc_wp (k : wp n rest Q st (s.loc p (i+1) c t) env) :
    wp n (inc ++ rest) Q st (s.loc p i c t) env := by
  have step : 1 + UInt32.ofNat i = UInt32.ofNat (i+1) := by
    rw [UInt32.add_comm, UInt32.ofNat_add]; rfl
  simp (disch := omega) only [inc, List.cons_append, List.nil_append, Saved.loc, Saved.init,
    wp_localGet_cons, Locals.get, wp_const_cons, wp_add_cons, step, wp_localSet_cons,
    Locals.set?, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  exact k

private theorem more_wp (le : i ≤ p.b) (small : p.b < UInt32.size)
    (k : if i < p.b then Q (.Break 0 st (s.loc p i c t))
         else Q (.Fallthrough st (s.loc p i c t))) :
    wp n checkMore Q st (s.loc p i c t) env := by
  have lt : UInt32.ofNat i < UInt32.ofNat p.b ↔ i < p.b := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' small]
  simp (disch := omega) only [checkMore, List.cons_append, List.nil_append, Saved.loc, Saved.init,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_ltU_cons, lt]
  apply wp_iff_cons rfl
  split at k
  next yes =>
    rw [ite_eq_left yes, ite_eq_left (by decide : (1 : UInt32) ≠ 0), wp_br_cons]
    exact k
  next no =>
    simp only [no, ↓reduceIte, ne_eq, not_true_eq_false, wp_nil, List.take_zero, List.drop_zero,
      List.nil_append]
    exact k

private def fuel (p : Area) (_ : Store H) (ls : Locals) :=
  match ls.locals[2]? with | some (.i32 w) => p.b - w.toNat | _ => 0

private theorem decreases {st' : Store H} {c' : UInt64} {t' : Temps}
    (lt : i < p.b) (small : p.b < UInt32.size) :
    fuel p st' (s.loc p (i+1) c' t') < fuel p st (s.loc p i c t) := by
  change p.b - (UInt32.ofNat (i+1)).toNat < p.b - (UInt32.ofNat i).toNat
  rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  exact Nat.sub_lt_sub_left lt (Nat.lt_succ_self i)

theorem sub_wp (bounds : Bounds p st.mem) (eq : v = y + z) (fits : y < radix^p.b) (lt : z < y)
    (dx : Digits st.mem (p.raw.toNat + 32) p.b v) (dy : Digits st.mem (p.rhs.toNat + 32) p.b y)
    (k : ∀ m' c' t', Finish p false v y z st.mem m' c' →
        wp n rest Q {st with mem := m'} (s.loc p p.b c' t') env) :
    wp n (.block 0 0 [.loop 0 0 subBody] :: rest) Q st (s.loc p 0 0 t) env := by
  have small : p.b < UInt32.size := by have := bounds.xSize; omega
  let inv : AssertionF H := fun cur ls => ∃ (j : Nat) (w : UInt64) (a : Temps) (m' : Mem),
    Progress p false v y z st.mem m' j w ∧ cur = {st with mem := m'} ∧ ls = s.loc p j w a
  apply wp_block_cons
  apply wp_loop_cons inv (fuel p) ⟨0, 0, t, st.mem, start eq dy dx, rfl, rfl⟩
  rintro cur ls ⟨j,w,a,m',h,rfl,rfl⟩
  apply test_wp h.le small
  split
  next done =>
    subst j
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact k m' w a (finish h fits lt)
  next more =>
    have step := Nat.lt_of_le_of_ne h.le more
    apply update_wp bounds h step
    intro m'' w' a' h'
    apply inc_wp
    rw [wp_br_cons]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact ⟨⟨j+1, w', a', m'', h', rfl, rfl⟩, decreases step small⟩

theorem add_wp (bounds : Bounds p st.mem) (pos : 0 < p.b)
    (eq : v = y + z) (fits : y < radix^p.b) (lt : z < y)
    (dx : Digits st.mem (p.raw.toNat + 32) p.b z) (dy : Digits st.mem (p.rhs.toNat + 32) p.b y)
    (k : ∀ m' c' t', Finish p true v y z st.mem m' c' →
        wp n rest Q {st with mem := m'} (s.loc p p.b c' t') env) :
    wp n (.loop 0 0 addBody :: rest) Q st (s.loc p 0 0 t) env := by
  have small : p.b < UInt32.size := by have := bounds.xSize; omega
  let inv : AssertionF H := fun cur ls => ∃ (j : Nat) (w : UInt64) (a : Temps) (m' : Mem),
    j < p.b ∧ Progress p true v y z st.mem m' j w ∧
    cur = {st with mem := m'} ∧ ls = s.loc p j w a
  apply wp_loop_cons inv (fuel p) ⟨0, 0, t, st.mem, pos, start eq dy dx, rfl, rfl⟩
  rintro cur ls ⟨j,w,a,m',step,h,rfl,rfl⟩
  apply update_wp bounds h step
  intro m'' w' a' h'
  apply inc_wp
  apply more_wp step small
  split
  next more =>
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    exact ⟨⟨j+1, w', a', m'', more, h', rfl, rfl⟩, decreases step small⟩
  next done =>
    have last : j.succ = p.b := by omega
    have eqj : j+1 = p.b := last
    rw [eqj] at h'
    simp only [List.take_zero, List.drop_zero, List.nil_append, last]
    exact k m'' w' a' (finish h' fits lt)

end FirTalos.Binary.NatDivUpdate
