import FirTalos.Binary.NatDivCopy

/-! # The entire adapted interval in which the dividend is borrowed -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivOutput
open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivScan
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivBit (Frame)
open FirTalos.ResidentArrayReads (instructions_append)
open private divOutLocal from Fir.Wasm.Emit.ResidentNatArithmetic

def choose (q : Bool) : Program :=
  [.localGet 13, .eqz, .iff 0 0 (measure q) (copy q)]

def interval (q : Bool) : Program :=
  ((pre ++ scan false) ++ choose q) ++ (scan true ++ post)

theorem interval_adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels (NatDivInterval.interval q) = .ok (interval q) := by
  have out : findFVar? ((worker q).params.toList ++ (worker q).locals.toList) divOutLocal =
      some 13 := by cases q <;> decide
  obtain ⟨before, after⟩ := scans_adapted sm q labels
  obtain ⟨size, write⟩ := adapted sm q (none :: labels)
  unfold NatDivInterval.interval interval
  apply instructions_append _ after
  apply instructions_append before
  simp only [choose, instructions, instruction, out, size, write, Bind.bind, Except.bind,
    pure, Except.pure]

variable {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
  {rest : Program} {Q : Assertion H} {l : Layout} {s : Keep} {w : Vars}
  {x y i z k : Nat} {q : Bool} {out : UInt32} {m : Mem} {part limb raw aux : Value}

abbrev limbs (z : Nat) := (naturalLimbs z).length

def KeepResult (s : Keep) (k : Nat) (out : UInt32) :=
  {s with len := index k, out := .i32 out}

private theorem choose_size (h : Inputs l x y m)
    (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (k : ∀ t, Held l x y 0 t → wp n rest Q st
      ((KeepResult s (limbs (result q x y)) (tag (result q x y))).loc l (index 0) t) env) :
    wp n (choose q ++ rest) Q st (Keep.loc {s with out := .i32 0} l (index 0) w) env := by
  simp (disch := omega) only [choose, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, wp_eqz_cons]
  apply wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), ← List.append_nil (measure q)]
  apply measure_wp (s := s) h pos held
  rw [wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  let z := result q x y
  let i := limbs z - 1
  let t := current w i (.i64 (NatDivUpdate.digit z i))
  have eq : limbs z = i+1 := by
    have := (length_fits h q).1
    unfold i z limbs
    omega
  have next := k t held
  rw [show limbs (result q x y) = i+1 from eq] at next
  exact next

private theorem choose_copy (pos : Position l x y 0 st.mem) (held : Held l x y 0 w)
    (writable : Writable l out k st.mem) (positive : 0 < k) (le : k ≤ width q l)
    (nonzero : out ≠ 0)
    (next : ∀ t, Held l x y 0 t → wp n rest Q
      {st with mem := fill out (result q x y) st.mem k}
      ((KeepResult s k out).loc l (index 0) t) env) :
    wp n (choose q ++ rest) Q st ((KeepResult s k out).loc l (index 0) w) env := by
  simp (disch := omega) only [choose, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, wp_eqz_cons, nonzero]
  apply wp_iff_cons rfl
  rw [ite_eq_right (not_not.mpr rfl), ← List.append_nil (copy q)]
  apply copy_wp (s := s) pos held writable positive le
  rw [wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  exact next (current w k (.i64 (NatDivUpdate.digit (result q x y) (k-1)))) held

def exitLoc (l : Layout) (s : Keep) (z : Nat) (out : UInt32) (t : Vars) :=
  (KeepResult s (limbs z) out).loc l (index l.top) (t.moved 0 (ptr l.p.raw 0))

/-- The measuring interval leaves the entire store unchanged, including
the heap frontier, for both immediate and heap results. -/
theorem size_interval {sm : Fir.Wasm.Module} {labels : LabelContext} {code : Program}
    (adapt : instructions sm (worker q) labels (NatDivInterval.interval q) = .ok code)
    (h : Inputs l x y st.mem) (cnt : s.count = index (l.top+l.p.b))
    (k : ∀ t, wp n rest Q st (exitLoc l s (result q x y) (tag (result q x y)) t) env) :
    wp n (code ++ rest) Q st (Keep.initial {s with out := .i32 0} l part limb raw aux w) env := by
  rw [interval_adapted] at adapt
  cases adapt
  rw [interval, List.append_assoc, List.append_assoc]
  apply forward_wp (s := {s with out := .i32 0}) sm q labels h cnt
  intro m t frame pos held
  apply choose_size (s := s) h pos held
  intro a ha
  apply reverse_wp sm q labels h frame pos ha
  exact k

/-- The writing interval only changes the exact result payload. The
restoration proof compares with a reference containing that payload. -/
theorem write_interval {sm : Fir.Wasm.Module} {labels : LabelContext} {code : Program}
    (adapt : instructions sm (worker q) labels (NatDivInterval.interval q) = .ok code)
    (h : Inputs l x y st.mem) (cnt : s.count = index (l.top+l.p.b))
    (writable : Writable l out (limbs (result q x y)) st.mem) (nonzero : out ≠ 0)
    (k : ∀ t, wp n rest Q {st with mem := fill out (result q x y) st.mem (limbs (result q x y))}
      (exitLoc l s (result q x y) out t) env) :
    wp n (code ++ rest) Q st
      ((KeepResult s (limbs (result q x y)) out).initial l part limb raw aux w) env := by
  rw [interval_adapted] at adapt
  cases adapt
  rw [interval, List.append_assoc, List.append_assoc]
  apply forward_wp (s := KeepResult s (limbs (result q x y)) out) sm q labels h cnt
  intro m t frame pos held
  obtain ⟨positive, le⟩ := length_fits h q
  have cur := writable.same frame.pages
  apply choose_copy (s := s) pos held cur positive le nonzero
  intro a ha
  apply reverse_wp sm q labels (keep_inputs writable h _ (Nat.le_refl _))
    (fill_frame frame _ _ _) (keep_position cur pos _ (Nat.le_refl _)) ha
  exact k

end FirTalos.Binary.NatDivOutput
