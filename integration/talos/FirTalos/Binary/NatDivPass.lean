import FirTalos.Binary.NatDivPack
import FirTalos.ResidentArrayReads

/-! # The complete forward and inverse scans of the dividend -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivScan
open Wasm FirTalos.Binary.NatDivUpdate
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivBit (Frame Register Work)
open FirTalos.Binary.NatDivPreload (ptr walk)
open FirTalos.Binary.NatDivUnload (unload)
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.ResidentArrayReads (instructions_append)
open private divScan divRestore divScanWords leftParam leftCountLocal rightCountLocal indexLocal
  limbIndexLocal rawLocal divAddrLocal divAux64Local limbAddress
  from Fir.Wasm.Emit.ResidentNatArithmetic

def pre : Program :=
  [.localGet 2, .localGet 3, .sub, .localSet 8,
   .localGet 0, .localGet 8, .const 3, .shl, .add, .localSet 12,
   .localGet 12, .load64 32, .localSet 20, .const 0, .localSet 4,
   .loop 0 0 NatDivPreload.body, .localGet 14, .constI64 0, .store64 8]

def post : Program :=
  [.localGet 3, .const 1, .sub, .localSet 4, .loop 0 0 NatDivUnload.body,
   .localGet 12, .localGet 20, .store64 32]

theorem scans_adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels divScan = .ok (pre ++ scan false) ∧
    instructions sm (worker q) labels divRestore = .ok (scan true ++ post) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have a : findFVar? loc leftParam = some 0 := by unfold loc; cases q <;> decide
  have b : findFVar? loc leftCountLocal = some 2 := by unfold loc; cases q <;> decide
  have c : findFVar? loc rightCountLocal = some 3 := by unfold loc; cases q <;> decide
  have d : findFVar? loc indexLocal = some 4 := by unfold loc; cases q <;> decide
  have e : findFVar? loc limbIndexLocal = some 8 := by unfold loc; cases q <;> decide
  have f : findFVar? loc rawLocal = some 12 := by unfold loc; cases q <;> decide
  have g : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have h : findFVar? loc divAux64Local = some 20 := by unfold loc; cases q <;> decide
  unfold loc at a b c d e f g h
  constructor
  · unfold divScan
    apply instructions_append _ (adapted sm q false labels)
    simp only [limbAddress, List.cons_append, List.nil_append, instructions, instruction,
      a,b,c,d,e,f,g,h, Bind.bind, Except.bind, pure, Except.pure]
    rfl
  · unfold divRestore
    apply instructions_append (adapted sm q true labels)
    simp only [limbAddress, List.cons_append, List.nil_append, instructions, instruction,
      c,d,f,g,h, Bind.bind, Except.bind, pure, Except.pure]
    rfl

def Keep.initial (s : Keep) (l : Layout) (part limb raw aux : Value) (w : Vars) : Locals :=
  ⟨[.i32 l.left, .i32 l.p.rhs], index (l.top+l.p.b) :: index l.p.b :: w.work.ix ::
    w.work.cmp :: part :: w.bit :: limb :: s.len :: w.high :: w.low :: raw :: s.out ::
    w.work.temps.addr :: s.rem :: w.work.temps.old :: w.work.carry :: w.work.temps.cur ::
    w.work.temps.tmp :: aux :: s.tail, s.stack⟩

def Keep.copy (s : Keep) (l : Layout) (part : Value) (w : Vars) : NatDivPreload.Saved :=
  ⟨.i32 l.left, .i32 l.p.rhs, s.count, [w.work.cmp, part, w.bit, index l.top, s.len, w.high, w.low],
    s.out, s.rem :: w.work.temps.old :: w.work.carry :: w.work.temps.cur :: w.work.temps.tmp ::
      .i64 w.aux :: s.tail, s.stack⟩

def Vars.moved (w : Vars) (i : Nat) (a : UInt32) : Vars :=
  {w with work := {w.work with ix := index i, temps := {w.work.temps with addr := .i32 a}}}

def Vars.ready (l : Layout) (x : Nat) (w : Vars) :=
  {w.moved (l.p.b-1) (ptr l.p.raw (l.p.b-2)) with aux := digit x l.top}

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y : Nat} {part limb raw aux : Value}

theorem base_addr (l : Layout) (b : Bounds l.p st.mem) :
    (UInt32.ofNat l.top <<< ((3 : UInt32) % 32)) + l.left = l.p.raw := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat_of_lt' (top_small l b)]
  change ((l.top <<< 3) % 2^32 + l.left.toNat) % 2^32 = l.p.raw.toNat
  have := l.base
  have := b.xSize
  have cap : UInt32.size = 2^32 := rfl
  rw [Nat.shiftLeft_eq]
  omega

theorem at_zero (p : UInt32) : p + 32 = ptr p 0 := by
  unfold ptr
  rw [Nat.mul_zero, Nat.add_zero, UInt32.ofNat_add, UInt32.ofNat_toNat]
  rfl

private theorem base_room (b : Bounds l.p st.mem) :
    ¬ (l.p.raw.toNat + (32 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
  have := b.xRoom
  have := l.pos
  change ¬ (l.p.raw.toNat + 32 + 8 > _)
  omega

set_option maxHeartbeats 600000 in
theorem pre_wp (h : Inputs l x y st.mem) (cnt : s.count = index (l.top+l.p.b))
    (k : wp n rest Q {st with mem := pack l st.mem} (s.loc l part (w.ready l x)) env) :
    wp n (pre ++ rest) Q st (s.initial l part limb raw aux w) env := by
  have b := h.bounds
  have sub : UInt32.ofNat (l.top+l.p.b) - UInt32.ofNat l.p.b = UInt32.ofNat l.top := by
    rw [UInt32.ofNat_add, UInt32.add_sub_cancel]
  simp (disch := omega) only [pre, Keep.initial, index, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
    wp_const_cons, wp_sub_cons, wp_add_cons, wp_shl_cons, wp_load64_cons, sub, base_addr l b,
    base_room b, at_zero, displaced h]
  have countEq : s.count = .i32 (UInt32.ofNat (l.top+l.p.b)) := cnt
  rw [← countEq]
  apply NatDivPreload.preload_wp (s := s.copy l part {w with aux := digit x l.top})
    (first := w.work.temps.addr) rfl h.large b.xSize b.xRoom
  let p := ptr l.p.raw (l.p.b-2)
  have size := b.xSize
  have large := h.large
  have eq : p.toNat = l.p.raw.toNat + 32 + 8*(l.p.b-2) :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have room : ¬ (p.toNat + (8 : UInt32).toNat + 8 >
      (walk l.p.raw st.mem (l.p.b-1)).pages * 65536) := by
    rw [NatDivPreload.pages]
    change ¬ (p.toNat + 8 + 8 > _)
    have := b.xRoom
    omega
  have add : p + 8 = ptr l.p.raw (l.p.b-1) := by
    unfold p ptr
    rw [show l.p.raw.toNat + 32 + 8*(l.p.b-1) = l.p.raw.toNat + 32 + 8*(l.p.b-2) + 8 by omega,
      UInt32.ofNat_add _ 8]
    rfl
  unfold p at room add
  simp (disch := omega) only [NatDivPreload.Saved.loc, Keep.copy, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_constI64_cons, wp_store64_cons, room, add]
  exact k

theorem post_wp {m : Mem} (h : Inputs l x y m) (frame : Frame l.all m st.mem)
    (endPos : Position l x y (l.top+1) st.mem) (held : Held l x y (l.top+1) w)
    (k : wp n rest Q {st with mem := m} (s.loc l part (w.moved 0 (ptr l.p.raw 0))) env) :
    wp n (post ++ rest) Q st (s.loc l part w) env := by
  have b := endPos.reg.bounds
  have sub : UInt32.ofNat l.p.b - 1 = UInt32.ofNat (l.p.b-1) :=
    (UInt32.ofNat_sub (by have := h.large; omega : 1 ≤ l.p.b)).symm
  simp (disch := omega) only [post, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, List.cons_append,
    List.nil_append, wp_localGet_cons, Locals.get, wp_localSet_cons, Locals.set?, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero,
    wp_const_cons, wp_sub_cons, sub]
  apply NatDivUnload.unload_wp (s := s.copy l part w) (first := w.work.temps.addr)
    rfl h.large b.xSize b.xRoom
  have room : ¬ (l.p.raw.toNat + (32 : UInt32).toNat + 8 >
      (unload l.p.raw (l.p.b-1) st.mem).pages * 65536) := by
    have pages (r : Nat) (m : Mem) : (unload l.p.raw r m).pages = m.pages := by
      induction r generalizing m with
      | zero => rfl
      | succ r ih => rw [unload, ih]; rfl
    rw [pages]
    exact base_room b
  have restore : (unload l.p.raw (l.p.b-1) st.mem).write64 (ptr l.p.raw 0) w.aux = m := by
    simp only [Held, ↓reduceIte] at held
    rw [held]
    exact unpack h frame endPos
  simp (disch := omega) only [NatDivPreload.Saved.loc, Keep.copy, List.cons_append, List.nil_append,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_store64_cons, room, at_zero, restore]
  exact k

theorem forward_wp (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext)
    (h : Inputs l x y st.mem) (cnt : s.count = index (l.top+l.p.b))
    (k : ∀ m t, Frame l.all st.mem m → Position l x y 0 m → Held l x y 0 t →
      wp n rest Q {st with mem := m} (s.loc l (index 0) t) env) :
    wp n ((pre ++ scan false) ++ rest) Q st (s.initial l part limb raw aux w) env := by
  rw [List.append_assoc]
  apply pre_wp h cnt
  obtain ⟨fr,pos⟩ := packed h
  have held : Held l x y (before false l) (w.ready l x) := by
    simp [before, Held, Vars.ready]
  apply scan_wp (adapted sm q false labels) (Nat.zero_lt_of_lt h.small) h.fit pos held
  intro m t frame final high
  exact k m t (fr.trans frame) final high

theorem reverse_wp (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext)
    {m : Mem} (h : Inputs l x y m) (frame : Frame l.all m st.mem)
    (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (k : ∀ t : Vars, wp n rest Q {st with mem := m}
        (s.loc l (index l.top) (t.moved 0 (ptr l.p.raw 0))) env) :
    wp n ((scan true ++ post) ++ rest) Q st (s.loc l part w) env := by
  rw [List.append_assoc]
  apply scan_wp (adapted sm q true labels) (Nat.zero_lt_of_lt h.small) h.fit pos held
  intro m' t fr final high
  exact post_wp h (frame.trans fr) final high (k t)

end FirTalos.Binary.NatDivScan
