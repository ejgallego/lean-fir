import FirTalos.Binary.NatDivTransfer
import FirTalos.Binary.NatDivDigits

/-! # The 64-bit store in the right-shift loop -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivShiftBack

open Wasm FirTalos.Binary.NatDivTransfer
open private divUndoBit divAddrLocal divCur64Local divRem64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-- After decrement, address computation and load, the loop uses the
previous register as carry. The store is the last instruction here. -/
def store : List Fir.Wasm.Instruction :=
  match (divUndoBit[9]? : Option Fir.Wasm.Instruction) with
  | some (.loop _ body) => (body.drop 15).take 9
  | _ => []

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels store = .ok [
      .localGet 14, .localGet 18, .constI64 1, .shrUI64,
      .localGet 17, .constI64 63, .shlI64, .orI64, .store64 0] := by
  have shape : store =
      [.localGet divAddrLocal, .localGet divCur64Local, .i64Const .uint64 1, .i64ShrU,
       .localGet divRem64Local, .i64Const .uint64 63, .i64Shl, .i64Or, .i64Store .uint64 0] := rfl
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have carry : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  unfold loc at ad cur carry
  simp only [shape, instructions, instruction, ad, cur, carry,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Recover exactly the original limb, even when the previous word is
retained as a full 64-bit value in local 17. -/
theorem restore_digit {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
    {rest : Program} {Q : Assertion H} {ls : Locals} {a c next : UInt64}
    {p : UInt32} {sm : Fir.Wasm.Module} {q : Bool}
    {labels : LabelContext} {body : Program}
    (adapt : instructions sm (worker q) labels store = .ok body)
    (addr : ls.get 14 = some (.i32 p))
    (current : ls.get 18 = some (.i64 ((a <<< 1) ||| c)))
    (carry : ls.get 17 = some (.i64 next))
    (bit : c.toNat ≤ 1) (link : next.toNat % 2 = (a >>> 63).toNat)
    (bound : p.toNat + 8 ≤ st.mem.pages * 65536)
    (k : wp n rest Q {st with mem := st.mem.write64 p a} ls env) :
    wp n (body ++ rest) Q st ls env := by
  rw [adapted] at adapt
  cases adapt
  have cur : (Locals.mk ls.params ls.locals (.i32 p :: ls.values)).get 18 =
      some (.i64 ((a <<< 1) ||| c)) := current
  have prev (v : UInt64) : (Locals.mk ls.params ls.locals
      (.i64 v :: .i32 p :: ls.values)).get 17 = some (.i64 next) := carry
  have ok : ¬ (p.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 0 + 8 > _)
    omega
  simp only [List.cons_append, List.nil_append, wp_localGet_cons, addr, cur,
    wp_constI64_cons, wp_shrUI64_cons, prev, wp_shlI64_cons, wp_orI64_cons,
    show (1 : UInt64) % 64 = 1 from rfl, show (63 : UInt64) % 64 = 63 from rfl,
    (NatDivDigits.inverse_shift a c next bit link).1, wp_store64_cons, ok,
    ↓reduceIte, UInt32.add_zero]
  exact k

end FirTalos.Binary.NatDivShiftBack
