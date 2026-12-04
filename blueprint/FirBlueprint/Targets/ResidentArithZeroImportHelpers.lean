import FirBlueprint.Contracts.ArithFragment
import FirTalos.Correctness.Function
import FirTalos.ConcreteResidentNat

/-! Store-preserving Wasm definitions of the six immediate arithmetic imports. -/

open FirBlueprint.Contracts.ArithFragment
open Fir.Wasm.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.ResidentArithZeroImport

def word (n : Nat) : UInt32 := UInt32.ofNat (2 * n + 1)

def resultWord (op : NatOperation) (a b : Nat) : UInt32 :=
  match op with
  | .add => word (a + b)
  | .sub => word (a - b)
  | .mul => word (a * b)
  | .eq => if a = b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0

def resultFits (op : NatOperation) (a b : Nat) : Prop :=
  match op with
  | .add => a + b ≤ maxImmediatePayload
  | .mul => a * b ≤ maxImmediatePayload
  | _ => True

private def payload (slot : Nat) : Wasm.Program :=
  [.localGet slot, .const 1, .shrU, .extendUI32]

private def wideArithmetic (op : Wasm.Instruction) : Wasm.Program :=
  payload 0 ++ payload 1 ++ [op, .localSet 2, .localGet 2, .constI64 2147483648, .ltUI64,
    .iff 0 0 [.localGet 2, .constI64 2, .mulI64, .constI64 1, .addI64, .wrapI64, .ret]
      [.unreachable]]

private def decision (op : Wasm.Instruction) : Wasm.Program :=
  [.localGet 0, .localGet 1, op, .iff 0 0 [.const 1, .ret] [.const 0, .ret]]

def helperArm : NatOperation → Wasm.Program
  | .add => wideArithmetic .addI64
  | .mul => wideArithmetic .mulI64
  | .sub => [.localGet 0, .localGet 1, .ltU,
      .iff 0 0 [.const 1, .ret]
        [.localGet 0, .localGet 1, .sub, .const 1, .add, .extendUI32, .wrapI64, .ret]]
  | .eq => decision .eq
  | .lt => decision .ltU
  | .le => decision .leU

/-- The suffix accounts for the terminal instruction emitted after a dead join. -/
def helperFunction (op : NatOperation) (typeIdx : Option Nat) (suffix : Wasm.Program) :
    Wasm.Function :=
  { params := [.i32, .i32], locals := [.i64], results := [.i32], typeIdx
    body := [.localGet 0, .const 1, .and, .localGet 1, .const 1, .and, .and,
      .iff 0 0 (helperArm op) [.unreachable]] ++ suffix }

private theorem wordNat (n : Nat) (h : n ≤ maxImmediatePayload) : (word n).toNat = 2*n+1 := by
  apply UInt32.toNat_ofNat_of_lt'
  change n ≤ 2147483647 at h
  change 2*n+1 < 4294967296
  omega

private theorem tag (n : Nat) (h : n ≤ maxImmediatePayload) : 1 &&& word n = 1 := by
  simpa only [word, Nat.mul_comm 2 n, Word32.encodeImmediate, UInt32.and_comm] using
    Word32.encodeImmediate_and_one n h

private theorem unpack (n : Nat) (h : n ≤ maxImmediatePayload) :
    (word n >>> 1).toNat = n := by
  rw [UInt32.toNat_shiftRight, wordNat n h]
  change (2*n+1) >>> 1 = n
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem difference (a b : Nat) (ha : a ≤ maxImmediatePayload)
    (hb : b ≤ maxImmediatePayload) (hle : b ≤ a) :
    1 + (word a - word b) = word (a-b) := by
  apply UInt32.toNat_inj.mp
  have raw : word b ≤ word a := by
    rw [UInt32.le_iff_toNat_le, wordNat a ha, wordNat b hb]
    omega
  rw [UInt32.toNat_add, UInt32.toNat_sub_of_le _ _ raw, wordNat a ha,
    wordNat b hb, wordNat _ (Nat.le_trans (Nat.sub_le ..) ha)]
  change (1 + (2*a+1-(2*b+1))) % 4294967296 = 2*(a-b)+1
  change a ≤ 2147483647 at ha
  omega

private theorem wideBox (n : Nat) (h : n ≤ maxImmediatePayload) :
    UInt32.ofNat (((UInt64.ofNat n * 2 + 1 : UInt64).toNat) % 2^32) = word n := by
  change n ≤ 2147483647 at h
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat',
    show (2 : UInt64).toNat = 2 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    word]
  congr 1
  omega

private theorem wideLt (n : Nat) (h : n ≤ maxImmediatePayload) :
    UInt64.ofNat n < 2147483648 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
  change n % 18446744073709551616 < 2147483648
  change n ≤ 2147483647 at h
  omega

local macro "stepHelper" : tactic => `(tactic|
  simp only [helperFunction, helperArm, wideArithmetic, payload, decision, Wasm.Function.toLocals,
    Wasm.Function.numParams, Wasm.ValueType.zero, List.map_cons, List.map_nil,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, Wasm.Locals.get,
    Wasm.Locals.set?, List.getElem?_cons_succ, List.getElem?_cons_zero, List.set_cons_succ,
    List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte,
    Wasm.wp_localGet_cons, Wasm.wp_localSet_cons, Wasm.wp_const_cons, Wasm.wp_constI64_cons,
    Wasm.wp_and_cons, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
    Wasm.wp_add_cons, Wasm.wp_sub_cons, Wasm.wp_addI64_cons, Wasm.wp_mulI64_cons,
    Wasm.wp_ltUI64_cons, Wasm.wp_ltU_cons, Wasm.wp_eq_cons, Wasm.wp_leU_cons,
    Wasm.wp_shrU_cons, show (1 % 32 : UInt32) = 1 from rfl, Wasm.wp_ret_cons,
    resultWord, FunctionBodyPost, List.drop_succ_cons, List.drop_zero, List.append_nil,
    and_self, true_and, List.cons.injEq, and_true, List.take_nil, *])

/-- Every installed row implements its natural operation on immediate operands.
The proof works at any function index and with any caller store. -/
theorem helperTerminates {host : Type} {m : Wasm.Module} {idx : Nat}
    (env : Wasm.HostEnv host) (s : Wasm.Store host) (op : NatOperation)
    {ti : Option Nat} {suffix : Wasm.Program} (closed : m.imports = [])
    (row : m.funcs[idx]? = some (helperFunction op ti suffix))
    (a b : Nat) (ha : a ≤ maxImmediatePayload) (hb : b ≤ maxImmediatePayload)
    (fits : resultFits op a b) (rest : List Wasm.Value) :
    Wasm.TerminatesWith env m idx s (.i32 (word b) :: .i32 (word a) :: rest)
      (fun final vs => final = s ∧ vs = .i32 (resultWord op a b) :: rest) := by
  have ta := tag a ha
  have tb := tag b hb
  have ua := unpack a ha
  have ub := unpack b hb
  have lt : word a < word b ↔ a < b := by
    rw [UInt32.lt_iff_toNat_lt, wordNat a ha, wordNat b hb]; omega
  have le : word a ≤ word b ↔ a ≤ b := by
    rw [UInt32.le_iff_toNat_le, wordNat a ha, wordNat b hb]; omega
  have eq : word a = word b ↔ a = b := by
    rw [← UInt32.toNat_inj, wordNat a ha, wordNat b hb]; omega
  apply terminatesWith_of_wp_body_at (by simp [closed]) (by simpa [closed] using row)
  stepHelper
  apply Wasm.wp_iff_cons (c := 1) rfl
  rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
  cases op with
  | add | mul =>
    have addOp : UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a+b) := by rw [UInt64.ofNat_add]
    have mulOp : UInt64.ofNat a * UInt64.ofNat b = UInt64.ofNat (a*b) := by rw [UInt64.ofNat_mul]
    have bounded := wideLt _ fits
    have boxed := wideBox _ fits
    stepHelper
    apply Wasm.wp_iff_cons (c := 1) rfl
    rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
    stepHelper
  | sub =>
    by_cases h : a < b
    · have zero : word (a-b) = 1 := by rw [Nat.sub_eq_zero_of_le h.le]; rfl
      stepHelper
      apply Wasm.wp_iff_cons (c := 1) rfl
      rw [ite_eq_left (show (1 : UInt32) ≠ 0 by decide)]
      stepHelper
    · have diff := difference a b ha hb (by omega)
      stepHelper
      apply Wasm.wp_iff_cons (c := 0) rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      stepHelper
      simp [UInt32.toNat_mod_size]
  | eq | lt | le =>
    stepHelper
    apply Wasm.wp_iff_cons rfl
    split <;> simp_all


end FirBlueprint.Targets.ResidentArithZeroImport
