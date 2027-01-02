import FirTalos.Binary.NatDivBorrow
import FirTalos.Binary.MarkerLoop
import FirTalos.Binary.HelperTrap
import Interpreter.Wasm.Wp.Call

/-! # The complete wide path with one exact result allocation -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivWide

open Wasm Fir.Wasm.Concrete FirTalos.Binary.NatDivScan FirTalos.Binary.NatDivOutput
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivTransfer (worker)
open Fir.Wasm.Emit.ResidentBigNumeric (allocateName)
open FirTalos.ResidentArrayReads (instructions_append)
open private divWide divOutLocal countLocal divLocal asNaturalObject allocateNaturalLimbs
  from Fir.Wasm.Emit.ResidentNatArithmetic
open private wide_shape from FirTalos.Binary.NatDivInterval

def allocate (id : Nat) : Program :=
  [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 9,
   .call id, .localSet 13, .br 1]

def check (id : Nat) : Program := [.localGet 13, .eqz, .iff 0 0 (allocate id) []]

def ret : Program := [.localGet 13, .extendUI32, .wrapI64, .ret]

def wide (q : Bool) (id : Nat) : Program :=
  [.const 0, .localSet 13, .loop 0 0 (interval q ++ check id)] ++ ret

private theorem outer (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) (id : Nat)
    (xs : List Fir.Wasm.Instruction)
    (out : findFVar? ((worker q).params.toList ++ (worker q).locals.toList) divOutLocal = some 13)
    (loop : instructions sm (worker q) (some (divLocal "wide") :: labels) xs =
      .ok (interval q ++ check id)) :
    instructions sm (worker q) labels
      ([.i32Const .uint32 0, .localSet divOutLocal, .loop (divLocal "wide") xs,
        .localGet divOutLocal] ++ asNaturalObject ++ [.ret]) = .ok (wide q id) := by
  simp only [asNaturalObject, List.cons_append, List.nil_append, instructions, instruction,
    out, loop, Bind.bind, Except.bind, pure, Except.pure]
  rfl

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) {id : Nat}
    (call : callIndex? sm (.declaration allocateName) = some id) :
    instructions sm (worker q) labels (divWide q) = .ok (wide q id) := by
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have count : findFVar? loc countLocal = some 9 := by unfold loc; cases q <;> decide
  have out : findFVar? loc divOutLocal = some 13 := by unfold loc; cases q <;> decide
  unfold loc at count out
  have loop := instructions_append (interval_adapted sm q (some (divLocal "wide") :: labels))
    (ys := [.localGet divOutLocal, .i32Eqz,
      .ifElse (allocateNaturalLimbs countLocal divOutLocal ++ [.br (divLocal "wide")]) []])
    (b := check id) (by
      simp only [allocateNaturalLimbs, List.cons_append, List.nil_append, instructions,
        instruction, count, out, call, Bind.bind, Except.bind, pure, Except.pure]
      rfl)
  rw [wide_shape]
  exact outer sm q labels id _ out loop

variable {n : Wasm.Module} {st next : Store Unit} {rest : Program} {Q : Assertion Unit}
  {l : Layout} {s : Keep} {w t : Vars} {x y z id : Nat} {q : Bool} {out : UInt32}
  {part limb raw aux : Value}

private theorem done_wp (nz : out ≠ 0)
    (k : Q (.Fallthrough st (exitLoc l s z out t))) :
    wp n (check id) Q st (exitLoc l s z out t) {} := by
  simp (disch := omega) only [check, exitLoc, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_eqz_cons, nz]
  apply wp_iff_cons rfl
  rw [ite_eq_right (not_not.mpr rfl)]
  simp only [wp_nil, List.take_zero, List.drop_zero, List.nil_append]
  exact k

private theorem ret_wp (k : Q (.Return st (.i32 out :: s.stack))) :
    wp n (ret ++ rest) Q st (exitLoc l s z out t) {} := by
  have word : UInt32.ofNat ((UInt64.ofNat out.toNat).toNat % 2^32) = out := by
    apply UInt32.toNat_inj.mp
    have := out.toNat_lt
    change out.toNat % 2^64 % 2^32 % 2^32 = out.toNat
    omega
  simp (disch := omega) only [ret, exitLoc, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    List.cons_append, List.nil_append, wp_localGet_cons, Locals.get, List.length_cons,
    List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
    List.getElem?_cons_succ, List.getElem?_cons_zero, wp_extendUI32_cons, wp_wrapI64_cons, word,
    wp_ret_cons]
  exact k

def args (z : Nat) : List Value :=
  [index (limbs z), .i32 0, .i32 bigNaturalMarker, .i32 ObjectKind.natural.code]

/-- At the allocation site the measurement pass has completely undone its
writes. The caller supplies the behavior of the installed big allocator. -/
def Allocation (n : Wasm.Module) (id : Nat) (st : Store Unit) (l : Layout)
    (x y z : Nat) (Q : Assertion Unit) : Prop :=
  (∃ next out, TerminatesWith {} n id st (args z)
      (fun t vs => t = next ∧ vs = [.i32 out]) ∧ out ≠ 0 ∧ Inputs l x y next.mem ∧
      Writable l out (limbs z) next.mem ∧
      Q (.Return {next with mem := fill out z next.mem (limbs z)} [.i32 out])) ∨
  (∃ next msg, (∃ N, ∀ fuel ≥ N, run fuel n id st (args z) {} = .Trap next msg) ∧
    Q (.Trap next msg))

private theorem call_wp (empty : s.stack = [])
    (go : (∃ next out, TerminatesWith {} n id st (args z)
        (fun t vs => t = next ∧ vs = [.i32 out]) ∧
        Q (.Break 0 next (exitLoc l s z out t))) ∨
      (∃ next msg, (∃ N, ∀ fuel ≥ N, run fuel n id st (args z) {} = .Trap next msg) ∧
        Q (.Trap next msg))) :
    wp n (check id) Q st (exitLoc l s z 0 t) {} := by
  simp (disch := omega) only [check, exitLoc, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc,
    wp_localGet_cons, Locals.get, List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
    wp_eqz_cons]
  apply wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
  simp (disch := omega) only [allocate, wp_const_cons, wp_localGet_cons, Locals.get,
    List.length_cons, List.length_nil, ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero, empty]
  rcases go with ⟨next,out,h,k⟩ | ⟨next,msg,h,k⟩
  · apply wp_call_tw h
    rintro _ _ ⟨rfl,rfl⟩
    simp (disch := omega) only [wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil,
      ite_eq_left, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte,
      List.set_cons_succ, List.set_cons_zero, wp_br_cons]
    simp only [exitLoc, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, empty] at k
    exact k
  · exact FirTalos.Linking.wp_call_trap h k

private theorem write_wp (sm : Fir.Wasm.Module) (labels : LabelContext)
    (cnt : s.count = index (l.top+l.p.b)) (empty : s.stack = [])
    (nz : out ≠ 0) (h : Inputs l x y st.mem)
    (room : Writable l out (limbs (result q x y)) st.mem)
    (k : Q (.Return {st with mem := fill out (result q x y) st.mem (limbs (result q x y))}
      [.i32 out])) :
    wp n (.loop 0 0 (interval q ++ check id) :: (ret ++ rest)) Q st
      (exitLoc l s (result q x y) out t) {} := by
  have start : exitLoc l s (result q x y) out t =
      (KeepResult s (limbs (result q x y)) out).initial l (index l.top) (index l.top)
        (.i32 l.p.raw) (.i64 t.aux) (t.moved 0 (ptr l.p.raw 0)) := by
    simp only [exitLoc, KeepResult, Keep.loc, Keep.fixed, NatDivBit.Fixed.loc, Keep.initial, cnt]
    rfl
  rw [start]
  apply FirTalos.MarkerLoop.wp_loop_round
  apply write_interval (s := s) (w := t.moved 0 (ptr l.p.raw 0)) (part := index l.top)
    (limb := index l.top) (raw := .i32 l.p.raw) (aux := .i64 t.aux)
    (interval_adapted sm q labels) h cnt room nz
  intro t'
  apply done_wp nz
  simp only [List.take_zero, List.drop_zero, List.nil_append]
  apply ret_wp (s := s) (l := l) (t := t') (z := result q x y) (out := out)
  rwa [empty]

theorem wide_wp {sm : Fir.Wasm.Module} {labels : LabelContext} {code : Program}
    (adapt : instructions sm (worker q) labels (divWide q) = .ok code)
    (call : callIndex? sm (.declaration allocateName) = some id)
    (h : Inputs l x y st.mem) (cnt : s.count = index (l.top+l.p.b)) (empty : s.stack = [])
    (k : let z := result q x y
         if z < 2^31 then Q (.Return st [.i32 (UInt32.ofNat (2*z+1))])
         else Allocation n id st l x y z Q) :
    wp n (code ++ rest) Q st (s.initial l part limb raw aux w) {} := by
  rw [adapted sm q labels call] at adapt
  cases adapt
  simp (disch := omega) only [wide, Keep.initial, List.cons_append, List.nil_append,
    wp_const_cons, wp_localSet_cons, Locals.set?, List.length_cons, List.length_nil, ite_eq_left,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
  apply FirTalos.MarkerLoop.wp_loop_round
  apply size_interval (s := s) (w := w) (part := part) (limb := limb) (raw := raw)
    (aux := aux) (interval_adapted sm q labels) h cnt
  intro t
  let z := result q x y
  dsimp only at k
  split at k
  next small =>
    have nz : tag z ≠ 0 := by
      rw [tag, ite_eq_left small, Ne, ← UInt32.toNat_inj,
        UInt32.toNat_ofNat_of_lt' (by change 2*result q x y + 1 < 2^32; omega)]
      change 2*result q x y + 1 ≠ 0
      omega
    apply done_wp nz
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    apply ret_wp (s := s) (l := l) (t := t) (z := z) (out := tag z)
    rwa [tag, ite_eq_left small, empty]
  next big =>
    rw [tag, ite_eq_right big]
    apply call_wp empty
    rcases k with ⟨next,out,run,nz,input,room,ok⟩ | ⟨next,msg,run,ok⟩
    · refine Or.inl ⟨next,out,run,?_⟩
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      exact write_wp (id := id) (t := t) (q := q) sm labels cnt empty nz input room ok
    · exact Or.inr ⟨next,msg,run,ok⟩

end FirTalos.Binary.NatDivWide
