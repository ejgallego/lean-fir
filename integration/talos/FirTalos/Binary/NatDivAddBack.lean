import FirTalos.Binary.NatDivTransfer
import FirTalos.Binary.NatDivDigits

/-! # The add-back loop from the two operand loads through carry propagation -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivAddBack

open Wasm FirTalos.Binary.NatDivTransfer
open private divUndoBit divAddrLocal divCur64Local divRem64Local divB64Local divTmp64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-- Select the add-back loop after the quotient bit test. Start after
the second operand load, end at the update to the carry register. -/
def fragment : List Fir.Wasm.Instruction :=
  match (divUndoBit[6]? : Option Fir.Wasm.Instruction) with
  | some (.ifElse _ [_, _, .loop _ body]) => (body.drop 19).take 19
  | _ => []

def code : Program :=
  [.localGet 16, .addI64, .localSet 19,
   .localGet 19, .localGet 17, .addI64, .localSet 18,
   .localGet 14, .localGet 18, .store64 0,
   .localGet 19, .localGet 16, .ltUI64,
   .localGet 18, .localGet 19, .ltUI64, .or, .extendUI32, .localSet 17]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels fragment = .ok code := by
  have shape : fragment =
      [.localGet divB64Local, .i64Add, .localSet divTmp64Local,
       .localGet divTmp64Local, .localGet divRem64Local, .i64Add, .localSet divCur64Local,
       .localGet divAddrLocal, .localGet divCur64Local, .i64Store .uint64 0,
       .localGet divTmp64Local, .localGet divB64Local, .i64LtU,
       .localGet divCur64Local, .localGet divTmp64Local, .i64LtU, .i32Or,
       .i64ExtendI32U .uint64, .localSet divRem64Local] := rfl
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have old : findFVar? loc divB64Local = some 16 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have carry : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  have tmp : findFVar? loc divTmp64Local = some 19 := by unfold loc; cases q <;> decide
  unfold loc at ad old cur carry tmp
  simp only [shape, code, instructions, instruction, ad, old, cur, carry, tmp,
    Bind.bind, Except.bind, pure, Except.pure]

def frame (params initial : List Value) (p : UInt32) (rem : Value)
    (u c : UInt64) (cur tmp : Value) (tail stack : List Value) : Locals :=
  ⟨params, initial ++ (.i32 p :: rem :: .i64 u :: .i64 c :: cur :: tmp :: tail), stack⟩

theorem restore_subtraction {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
    {rest : Program} {Q : Assertion H} {a b c : UInt64} {p : UInt32}
    (params initial tail stack : List Value) (rem cur tmp : Value)
    (hp : params.length = 2) (hl : initial.length = 12)
    (bit : c.toNat ≤ 1) (bound : p.toNat + 8 ≤ st.mem.pages * 65536) :
    let u := a - b - c
    let out := if a < b ∨ a - b < c then 1 else 0
    wp n rest Q {st with mem := st.mem.write64 p a}
      (frame params initial p rem u out (.i64 a) (.i64 (b+u)) tail stack) env →
    wp n (code ++ rest) Q st
      (frame params initial p rem u c cur tmp tail (.i64 b :: stack)) env := by
  intro u out k
  have ok : ¬ (p.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 0 + 8 > _)
    omega
  have add : b + u + c = a := (NatDivDigits.inverse_limb a b c bit).1
  have carry : UInt64.ofNat (((if b+u < u then 1 else 0 : UInt32) |||
      (if a < b+u then 1 else 0 : UInt32)).toNat) = out := by
    have eq : b + u < u ∨ a < b + u ↔ a < b ∨ a - b < c := by
      have h := (NatDivDigits.inverse_limb a b c bit).2
      change b+u < u ∨ b+u+c < b+u ↔ _ at h
      rwa [add] at h
    unfold out
    simp only [← eq]
    split_ifs <;> first | rfl | tauto
  simp (disch := omega) only [frame, code, List.cons_append, List.nil_append, wp_localGet_cons,
    Locals.get, wp_localSet_cons, Locals.set?, List.length_append, List.length_cons,
    hp, hl, wp_addI64_cons, wp_store64_cons, wp_ltUI64_cons, wp_or_cons,
    wp_extendUI32_cons, ok, UInt32.add_zero, ite_eq_left, add, carry, ↓reduceIte,
    List.getElem?_append_right, List.set_append_right,
    Nat.reduceSub, Nat.reduceLT, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  exact k

end FirTalos.Binary.NatDivAddBack
