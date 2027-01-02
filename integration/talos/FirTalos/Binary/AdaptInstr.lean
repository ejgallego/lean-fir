module

public import FirTalos.Adapter
public import FirTalos.Binary.DecideLocals

/-!
# Computing instruction bodies for resident helper proofs

A helper proof knows the indices of its callees, even when the rest of the
module is abstract. The structural recursion below lets Lean compute the
body by reflexivity with those indices as variables. The soundness proof
checks the supplied indices against the actual module. It needs no
assumption about the order, completeness or uniqueness of the call list.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.AdaptInstr

open Lean Fir.Wasm

/-- Each family keeps its original domain, including failures under a block,
loop or branch. Only the choice of instructions varies between families. -/
inductive Fragment where
  | string | bigNat | array | byteArray | bitwise | intMul | shiftLeft
  deriving BEq

def Fragment.accepts (k : Fragment) : Fir.Wasm.Instruction → Bool
  | .globalGet .. | .globalSet .. | .i32Load8U .. | .i32Store8 .. | .unreachable =>
      k != .intMul && k != .shiftLeft
  | .i32Ne | .i32GtU | .i32Load .. | .i32Store .. => k != .shiftLeft
  | .i32Mul => k == .string || k == .intMul
  | .i32WrapI64 _ | .i64ExtendI32U _ => k != .string
  | .i64Const .. => k != .bigNat
  | .i64Store .. => k != .bigNat && k != .bitwise
  | .i64Load .. => k == .byteArray || k == .intMul || k == .shiftLeft
  | .i64ShrU => k == .byteArray || k == .bitwise || k == .intMul || k == .shiftLeft
  | .i32LeU | .i32GeU | .i32Or | .i64Eq | .i64Ne => k == .bitwise || k == .intMul
  | .i32Shl | .i64Eqz | .i64Or | .i64Shl => k == .bitwise || k == .intMul || k == .shiftLeft
  | .i64LtU | .i64Sub | .i64And => k == .intMul || k == .shiftLeft
  | .i32Xor | .i64GtU | .i64Add | .i64Mul => k == .intMul
  | _ => true

mutual

def instr (k : Fragment) (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : LabelContext) (i : Fir.Wasm.Instruction) : Option Wasm.Instruction :=
  if k.accepts i then
    match i with
    | .i32Const _ v => some (.const v)
    | .i64Const _ v => some (.constI64 v)
    | .localGet fv | .localGetObject fv => (DecideNames.position fv locals).map .localGet
    | .localSet fv => (DecideNames.position fv locals).map .localSet
    | .globalGet i _ => some (.globalGet i)
    | .globalSet i _ => some (.globalSet i)
    | .call (.declaration n) => (DecideNames.lookupName n calls).map .call
    | .i32Eqz => some .eqz
    | .i32Eq => some .eq
    | .i32Ne => some .ne
    | .i32LtU => some .ltU
    | .i32GtU => some .gtU
    | .i32LeU => some .leU
    | .i32GeU => some .geU
    | .i32Add => some .add
    | .i32Sub => some .sub
    | .i32Mul => some .mul
    | .i32And => some .and
    | .i32Or => some .or
    | .i32Xor => some .xor
    | .i32Shl => some .shl
    | .i32ShrU => some .shrU
    | .i64Eqz => some .eqzI64
    | .i64Eq => some .eqI64
    | .i64Ne => some .neI64
    | .i64LtU => some .ltUI64
    | .i64GtU => some .gtUI64
    | .i64Add => some .addI64
    | .i64Sub => some .subI64
    | .i64Mul => some .mulI64
    | .i64And => some .andI64
    | .i64Or => some .orI64
    | .i64Shl => some .shlI64
    | .i64ShrU => some .shrUI64
    | .i64ExtendI32U _ => some .extendUI32
    | .i32WrapI64 _ => some .wrapI64
    | .i32Load _ off => some (.load32 off)
    | .i32Load8U _ off => some (.load8U off)
    | .i64Load _ off => some (.load64 off)
    | .i32Store _ off => some (.store32 off)
    | .i32Store8 _ off => some (.store8 off)
    | .i64Store _ off => some (.store64 off)
    | .block l body => (instrs k locals calls (some l :: labels) body).map (.block 0 0)
    | .loop l body => (instrs k locals calls (some l :: labels) body).map (.loop 0 0)
    | .ifElse t e =>
        match instrs k locals calls (none :: labels) t, instrs k locals calls (none :: labels) e with
        | some a, some b => some (.iff 0 0 a b)
        | _, _ => none
    | .br l => (DecideNames.labelPosition l labels).map .br
    | .ret => some .ret
    | .unreachable => some .unreachable
    | _ => none
  else none

def instrs (k : Fragment) (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match instr k locals calls labels i, instrs k locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none

end

variable (k : Fragment) (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
  (calls : List (Name × Nat))

mutual

theorem instr_sound (hCalls : ∀ p ∈ calls, callIndex? sm (.declaration p.1) = some p.2)
    (labels : LabelContext) (i : Fir.Wasm.Instruction) (w : Wasm.Instruction)
    (h : instr k (f.params.toList ++ f.locals.toList) calls labels i = some w) :
    instruction sm f labels i = .ok w := by
  rw [instr.eq_def] at h
  split at h
  next =>
    cases i with
    | localGet fv | localGetObject fv | localSet fv | br fv =>
      obtain ⟨idx, found, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [instruction, DecideNames.findFVar?_eq, DecideNames.findLabel?_eq, found, pure, Except.pure]
    | call t =>
      cases t with
      | runtime => cases h
      | declaration nm =>
        obtain ⟨idx, found, rfl⟩ := Option.map_eq_some_iff.mp h
        have mem : (nm, idx) ∈ calls := DecideNames.mem_of_lookupName found
        simp [instruction, hCalls _ mem, pure, Except.pure]
    | block l body | loop l body =>
      obtain ⟨out, ok, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [instruction, instrs_sound hCalls (some l :: labels) body out ok,
        Bind.bind, Except.bind, pure, Except.pure]
    | ifElse t e =>
      cases ht : instrs k (f.params.toList ++ f.locals.toList) calls (none :: labels) t <;>
        cases he : instrs k (f.params.toList ++ f.locals.toList) calls (none :: labels) e <;>
        simp [ht, he] at h
      subst w
      simp [instruction, instrs_sound hCalls (none :: labels) t _ ht,
        instrs_sound hCalls (none :: labels) e _ he,
        Bind.bind, Except.bind, pure, Except.pure]
    | _ => cases h <;> simp only [instruction, pure, Except.pure]
  next => cases h
termination_by sizeOf i

theorem instrs_sound (hCalls : ∀ p ∈ calls, callIndex? sm (.declaration p.1) = some p.2)
    (labels : LabelContext) (is : List Fir.Wasm.Instruction) (ws : Wasm.Program)
    (h : instrs k (f.params.toList ++ f.locals.toList) calls labels is = some ws) :
    instructions sm f labels is = .ok ws := by
  cases is with
  | nil => cases h; simp only [instructions, pure, Except.pure]
  | cons i is =>
    rw [instrs] at h
    cases hi : instr k (f.params.toList ++ f.locals.toList) calls labels i <;>
      cases hs : instrs k (f.params.toList ++ f.locals.toList) calls labels is <;>
      simp [hi, hs] at h
    subst ws
    simp [instructions, instr_sound hCalls labels i _ hi,
      instrs_sound hCalls labels is _ hs,
      Bind.bind, Except.bind, pure, Except.pure]
termination_by sizeOf is

end

/-- Lift a computed body to the complete function, including the validator's terminal. -/
theorem body_of_map (k : Fragment) {sm : Fir.Wasm.Module} {f : Fir.Wasm.Function} {g : Wasm.Function}
    {prog : Wasm.Program} (calls : List (Name × Nat))
    (adapted : FirTalos.function sm f = .ok g)
    (indices : ∀ p ∈ calls, callIndex? sm (.declaration p.1) = some p.2)
    (body : instrs k (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.body = prog ++ functionTerminal sm f := by
  unfold FirTalos.function at adapted
  simp only [instrs_sound k sm f calls indices [] f.body prog body,
    Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at adapted
  subst g
  rfl

end FirTalos.Binary.AdaptInstr
