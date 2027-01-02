import FirTalos.Binary.NatDivAddBack

/-! # Subtract with borrow on the forward remainder pass -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivSubtract

open Wasm FirTalos.Binary.NatDivTransfer
open FirTalos.Binary.NatDivAddBack (frame)
open private divMultiStep divAddrLocal divCur64Local divRem64Local divB64Local divTmp64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

def fragment : List Fir.Wasm.Instruction :=
  match (divMultiStep[13]? : Option Fir.Wasm.Instruction) with
  | some (.ifElse [_, _, _, _, .block _ [.loop _ body]] _) => (body.drop 24).take 18
  | _ => []

def code : Program :=
  [.localGet 16, .localGet 18, .subI64, .localSet 19,
   .localGet 14, .localGet 19, .localGet 17, .subI64, .store64 0,
   .localGet 16, .localGet 18, .ltUI64,
   .localGet 19, .localGet 17, .ltUI64, .or, .extendUI32, .localSet 17]

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels fragment = .ok code := by
  have shape : fragment =
      [.localGet divB64Local, .localGet divCur64Local, .i64Sub, .localSet divTmp64Local,
       .localGet divAddrLocal, .localGet divTmp64Local, .localGet divRem64Local,
       .i64Sub, .i64Store .uint64 0, .localGet divB64Local, .localGet divCur64Local,
       .i64LtU, .localGet divTmp64Local, .localGet divRem64Local, .i64LtU, .i32Or,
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

theorem subtract_digit {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
    {rest : Program} {Q : Assertion H} {a b c : UInt64} {p : UInt32}
    (params initial tail stack : List Value) (rem tmp : Value)
    (hp : params.length = 2) (hl : initial.length = 12)
    (bound : p.toNat + 8 ≤ st.mem.pages * 65536) :
    let u := a - b - c
    let out := if a < b ∨ a - b < c then 1 else 0
    wp n rest Q {st with mem := st.mem.write64 p u}
      (frame params initial p rem a out (.i64 b) (.i64 (a - b)) tail stack) env →
    wp n (code ++ rest) Q st
      (frame params initial p rem a c (.i64 b) tmp tail stack) env := by
  intro u out k
  have ok : ¬ (p.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 0 + 8 > _)
    omega
  have carry : UInt64.ofNat (((if a < b then 1 else 0 : UInt32) |||
      (if a - b < c then 1 else 0 : UInt32)).toNat) = out := by
    unfold out
    split_ifs <;> first | rfl | tauto
  simp (disch := omega) only [frame, code, List.cons_append, List.nil_append, wp_localGet_cons,
    Locals.get, wp_localSet_cons, Locals.set?, List.length_append, List.length_cons,
    hp, hl, wp_subI64_cons, wp_store64_cons, wp_ltUI64_cons, wp_or_cons,
    wp_extendUI32_cons, ok, UInt32.add_zero, ite_eq_left, carry, ↓reduceIte,
    List.getElem?_append_right, List.set_append_right,
    Nat.reduceSub, Nat.reduceLT, List.getElem?_cons_succ,
    List.getElem?_cons_zero, List.set_cons_succ, List.set_cons_zero]
  exact k

end FirTalos.Binary.NatDivSubtract
