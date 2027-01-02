import FirTalos.Binary.NatDivTransfer
import FirTalos.Binary.NatDivDigits

/-! # The 64-bit store in the left-shift loop -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivShift

open Wasm FirTalos.Binary.NatDivTransfer
open private divMultiStep divAddrLocal divCur64Local divRem64Local
  from Fir.Wasm.Emit.ResidentNatArithmetic

/-- Shift the next input bit into the current limb. -/
def store : List Fir.Wasm.Instruction :=
  match (divMultiStep[6]? : Option Fir.Wasm.Instruction) with
  | some (.block _ [.loop _ body]) => (body.drop 15).take 7
  | _ => []

theorem adapted (sm : Fir.Wasm.Module) (q : Bool) (labels : LabelContext) :
    instructions sm (worker q) labels store = .ok [
      .localGet 14, .localGet 18, .constI64 1, .shlI64,
      .localGet 17, .orI64, .store64 0] := by
  have shape : store =
      [.localGet divAddrLocal, .localGet divCur64Local, .i64Const .uint64 1, .i64Shl,
       .localGet divRem64Local, .i64Or, .i64Store .uint64 0] := rfl
  let loc := (worker q).params.toList ++ (worker q).locals.toList
  have ad : findFVar? loc divAddrLocal = some 14 := by unfold loc; cases q <;> decide
  have cur : findFVar? loc divCur64Local = some 18 := by unfold loc; cases q <;> decide
  have carry : findFVar? loc divRem64Local = some 17 := by unfold loc; cases q <;> decide
  unfold loc at ad cur carry
  simp only [shape, instructions, instruction, ad, cur, carry,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Execute the actual store and expose its digit equation to the rest of the loop. -/
theorem shift_digit {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
    {rest : Program} {Q : Assertion H} {ls : Locals} {a c : UInt64}
    {p : UInt32} {sm : Fir.Wasm.Module} {q : Bool}
    {labels : LabelContext} {body : Program}
    (adapt : instructions sm (worker q) labels store = .ok body)
    (addr : ls.get 14 = some (.i32 p))
    (current : ls.get 18 = some (.i64 a))
    (carry : ls.get 17 = some (.i64 c))
    (bit : c.toNat ≤ 1)
    (bound : p.toNat + 8 ≤ st.mem.pages * 65536)
    (k : ∀ d : UInt64, d.toNat + 2^64 * (a >>> 63).toNat = 2 * a.toNat + c.toNat →
       wp n rest Q {st with mem := st.mem.write64 p d} ls env) :
    wp n (body ++ rest) Q st ls env := by
  rw [adapted] at adapt
  cases adapt
  have cur : (Locals.mk ls.params ls.locals (.i32 p :: ls.values)).get 18 =
      some (.i64 a) := current
  have prev (v : UInt64) : (Locals.mk ls.params ls.locals
      (.i64 v :: .i32 p :: ls.values)).get 17 = some (.i64 c) := carry
  have ok : ¬ (p.toNat + (0 : UInt32).toNat + 8 > st.mem.pages * 65536) := by
    change ¬ (p.toNat + 0 + 8 > _)
    omega
  simp only [List.cons_append, List.nil_append, wp_localGet_cons, addr, cur,
    wp_constI64_cons, prev, wp_shlI64_cons, wp_orI64_cons,
    show (1 : UInt64) % 64 = 1 from rfl,
    wp_store64_cons, ok,
    ↓reduceIte, UInt32.add_zero]
  exact k _ (NatDivDigits.shift a c bit)

end FirTalos.Binary.NatDivShift
