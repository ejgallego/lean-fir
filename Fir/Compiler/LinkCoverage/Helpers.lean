import Fir.Compiler.LinkCoverage.Planning

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ## Part 5: Core Resident-Step Coverage & End-to-End General Stage 4 Theorems -/

/-! ### Part 5.1: Shape-Normalizing Global-Remapping Validation Toolkit -/

mutual
  /-- Zero numeric immediates and load/store byte offsets (which `checkInstruction`
  ignores) while remapping global indices through `gMap`. -/
  def normRemapInstr (gMap : Nat → Nat) : Instruction → Instruction
    | .i32Const k _ => .i32Const k 0
    | .i64Const k _ => .i64Const k 0
    | .f32Const _ => .f32Const 0
    | .f64Const _ => .f64Const 0
    | .globalGet idx k => .globalGet (gMap idx) k
    | .globalSet idx k => .globalSet (gMap idx) k
    | .i32Load k _ => .i32Load k 0
    | .i32Load8S k _ => .i32Load8S k 0
    | .i32Load8U k _ => .i32Load8U k 0
    | .i32Load16S k _ => .i32Load16S k 0
    | .i32Load16U k _ => .i32Load16U k 0
    | .i64Load k _ => .i64Load k 0
    | .i64Load8S k _ => .i64Load8S k 0
    | .i64Load8U k _ => .i64Load8U k 0
    | .i64Load16S k _ => .i64Load16S k 0
    | .i64Load16U k _ => .i64Load16U k 0
    | .i64Load32S k _ => .i64Load32S k 0
    | .i64Load32U k _ => .i64Load32U k 0
    | .f32Load _ => .f32Load 0
    | .f64Load _ => .f64Load 0
    | .i32Store8 k _ => .i32Store8 k 0
    | .i32Store16 k _ => .i32Store16 k 0
    | .i32Store k _ => .i32Store k 0
    | .i64Store8 k _ => .i64Store8 k 0
    | .i64Store16 k _ => .i64Store16 k 0
    | .i64Store32 k _ => .i64Store32 k 0
    | .i64Store k _ => .i64Store k 0
    | .f32Store _ => .f32Store 0
    | .f64Store _ => .f64Store 0
    | .block l b => .block l (normRemapInstrs gMap b)
    | .loop l b => .loop l (normRemapInstrs gMap b)
    | .ifElse t e => .ifElse (normRemapInstrs gMap t) (normRemapInstrs gMap e)
    | i => i

  def normRemapInstrs (gMap : Nat → Nat) : List Instruction → List Instruction
    | [] => []
    | i :: rest => normRemapInstr gMap i :: normRemapInstrs gMap rest
end

theorem normRemapInstrs_append (gMap : Nat → Nat) (a b : List Instruction) :
    normRemapInstrs gMap (a ++ b) = normRemapInstrs gMap a ++ normRemapInstrs gMap b := by
  induction a with
  | nil => rfl
  | cons hd tl ih => simp [normRemapInstrs, ih]

theorem collectLabels_normRemap (gMap : Nat → Nat) (xs : List Instruction) :
    collectLabels (normRemapInstrs gMap xs) = collectLabels xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => rfl
      | cons a tl =>
          simp only [normRemapInstrs, collectLabels_eq_flatMap, List.flatMap_cons]
          congr 1
          · cases a with
            | block l b =>
                simp only [normRemapInstr, collectLabelsInstruction]
                congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
            | loop l b =>
                simp only [normRemapInstr, collectLabelsInstruction]
                congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
            | ifElse t e =>
                simp only [normRemapInstr, collectLabelsInstruction]
                congr 1
                · exact ih (sizeOf t) (by simp +arith) t rfl
                · exact ih (sizeOf e) (by simp +arith) e rfl
            | _ => simp only [normRemapInstr, collectLabelsInstruction]
          · rw [← collectLabels_eq_flatMap, ← collectLabels_eq_flatMap]
            exact ih (sizeOf tl) (by simp +arith) tl rfl

theorem popKinds_name_irrel (n1 n2 : Name) (actual expected : OperandStack)
    (rem : OperandStack) (h : popKinds n1 actual expected = .ok rem) :
    popKinds n2 actual expected = .ok rem := by
  unfold popKinds at h ⊢
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
  by_cases hLt : actual.length < expected.length
  · simp [hLt] at h
  · simp only [hLt, ↓reduceIte] at h ⊢
    cases hSm : stackMatches (actual.drop (actual.length - expected.length)) expected with
    | false => simp [hSm] at h
    | true => simpa [hSm] using h

theorem mergeFallthrough_name_irrel (n1 n2 : Name) (a b out : Option OperandStack)
    (h : mergeFallthrough n1 a b = .ok out) :
    mergeFallthrough n2 a b = .ok out := by
  unfold mergeFallthrough at h ⊢
  cases a <;> cases b
  · exact h
  · exact h
  · exact h
  · simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h ⊢
    cases hEq : stackEquivalent _ _ with
    | false => simp [hEq] at h
    | true => simpa [hEq] using h

theorem checkUnaryPhysical_mono {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {vt : ValueType} {rk : AbiKind} {f : Flow}
    (h : checkUnaryPhysical ctx1 st vt rk = .ok f) :
    checkUnaryPhysical ctx2 st vt rk = .ok f := by
  unfold checkUnaryPhysical at h ⊢
  cases st with
  | none => exact h
  | some s =>
      simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        throw, throwThe, MonadExceptOf.throw] at h ⊢
      cases hE : s.isEmpty with
      | true => simp [hE] at h
      | false =>
          simp only [hE, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hL : s.getLast? with
          | none => simp [hL] at h
          | some x =>
              simp only [hL] at h ⊢
              cases hV : (x.valueType == vt) with
              | false => simp [hV] at h
              | true => simpa [hV] using h

theorem checkBinaryPhysical_mono {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {vt : ValueType} {rk : AbiKind} {f : Flow}
    (h : checkBinaryPhysical ctx1 st vt rk = .ok f) :
    checkBinaryPhysical ctx2 st vt rk = .ok f := by
  unfold checkBinaryPhysical at h ⊢
  cases st with
  | none => exact h
  | some s =>
      simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        throw, throwThe, MonadExceptOf.throw] at h ⊢
      by_cases hLt : s.length < 2
      · simp [hLt] at h
      · simp only [hLt, ↓reduceIte] at h ⊢
        cases hAll : (s.drop (s.length - 2)).all (·.valueType == vt) with
        | false => simp [hAll] at h
        | true => simpa [hAll] using h

theorem checkLoadPhysical_mono {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {rk : AbiKind} {f : Flow}
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (h : checkLoadPhysical ctx1 st rk = .ok f) :
    checkLoadPhysical ctx2 st rk = .ok f := by
  unfold checkLoadPhysical at h ⊢
  cases hM1 : ctx1.module.memory.isSome with
  | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | true =>
      rw [hM1] at h; rw [hMem hM1]
      cases st with
      | none => simpa [Bind.bind, Except.bind, pure, Except.pure] using h
      | some s =>
          simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
            throw, throwThe, MonadExceptOf.throw, ↓reduceIte] at h ⊢
          cases hE : s.isEmpty with
          | true => simp [hE] at h
          | false =>
              simp only [hE, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hL : s.getLast? with
              | none => simp [hL] at h
              | some x =>
                  simp only [hL] at h ⊢
                  cases hV : (x.valueType == .i32) with
                  | false => simp [hV] at h
                  | true => simpa [hV] using h

theorem checkStorePhysical_mono {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {vt : AbiKind} {f : Flow}
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (h : checkStorePhysical ctx1 st vt = .ok f) :
    checkStorePhysical ctx2 st vt = .ok f := by
  unfold checkStorePhysical at h ⊢
  cases hM1 : ctx1.module.memory.isSome with
  | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  | true =>
      rw [hM1] at h; rw [hMem hM1]
      cases st with
      | none => simpa [Bind.bind, Except.bind, pure, Except.pure] using h
      | some s =>
          simp only [Option.mapM, Bind.bind, Except.bind, Functor.map, Except.map, ↓reduceIte] at h ⊢
          cases hP : popKinds ctx1.function.name s [.uint32, vt] with
          | error _ => rw [hP] at h; cases h
          | ok rem =>
              rw [hP] at h
              rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
              exact h

theorem check_unless_mono {α : Type} {b : Bool} {e1 e2 : SymbolicError}
    {a1 a2 : Except SymbolicError α} {out : α}
    (hStep : b = true → a1 = Except.ok out → a2 = Except.ok out)
    (h : ((do
      unless b do throw e1
      a1) : Except SymbolicError α) = Except.ok out) :
    ((do
      unless b do throw e2
      a2) : Except SymbolicError α) = Except.ok out := by
  cases b with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | true =>
      simp only [↓reduceIte] at h ⊢
      exact hStep rfl h

theorem check_reinterpret_mono {ctx1 ctx2 : CheckContext} {st : Option OperandStack}
    {inVt : ValueType} {inRep resKind : AbiKind} {f : Flow}
    (h : ((do
      let stack? ← st.mapM fun stack => do
        if stack.isEmpty then throw (SymbolicError.stackUnderflow ctx1.function.name [inRep])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? | throw (SymbolicError.stackUnderflow ctx1.function.name [inRep])
        unless operand.valueType == inVt do throw (SymbolicError.stackMismatch ctx1.function.name [inRep] [operand])
        return remaining ++ [resKind]
      return { fallthrough := stack? : Flow }) : Except SymbolicError Flow) = Except.ok f) :
    ((do
      let stack? ← st.mapM fun stack => do
        if stack.isEmpty then throw (SymbolicError.stackUnderflow ctx2.function.name [inRep])
        let remaining := stack.take (stack.length - 1)
        let some operand := stack.getLast? | throw (SymbolicError.stackUnderflow ctx2.function.name [inRep])
        unless operand.valueType == inVt do throw (SymbolicError.stackMismatch ctx2.function.name [inRep] [operand])
        return remaining ++ [resKind]
      return { fallthrough := stack? : Flow }) : Except SymbolicError Flow) = Except.ok f := by
  cases st with
  | none => exact h
  | some s =>
      simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
        throw, throwThe, MonadExceptOf.throw] at h ⊢
      cases hE : s.isEmpty with
      | true => simp [hE] at h
      | false =>
          simp only [hE, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hL : s.getLast? with
          | none => simp [hL] at h
          | some x =>
              simp only [hL] at h ⊢
              cases hV : (x.valueType == inVt) with
              | false => simp [hV] at h
              | true => simpa [hV] using h

/-- Leaf case of `checkInstructions_normRemap_mono` for numeric/memory/conversion ops. -/
theorem checkInstruction_normRemap_num
    (gMap : Nat → Nat)
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {op : Instruction} {f : Flow}
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (h1 : checkInstruction ctx1 stack op = .ok f)
    (hNotSpecial : ∀ k v, op ≠ .i32Const k v)
    (hNotI64C : ∀ k v, op ≠ .i64Const k v)
    (hNotLocG : ∀ v, op ≠ .localGet v) (hNotLocGO : ∀ v, op ≠ .localGetObject v)
    (hNotLocS : ∀ v, op ≠ .localSet v) (hNotGlobG : ∀ i k, op ≠ .globalGet i k)
    (hNotGlobS : ∀ i k, op ≠ .globalSet i k) (hNotCall : ∀ t, op ≠ .call t)
    (hNotBlock : ∀ l b, op ≠ .block l b) (hNotLoop : ∀ l b, op ≠ .loop l b)
    (hNotIf : ∀ t e, op ≠ .ifElse t e) (hNotBr : ∀ l, op ≠ .br l)
    (hNotRet : op ≠ .ret) (hNotEq : op ≠ .i32Eq)
    (hNotMemSz : op ≠ .memorySize) (hNotMemGr : op ≠ .memoryGrow) :
    checkInstruction ctx2 stack (normRemapInstr gMap op) = .ok f := by
  cases op with
  | i32Const k v => exact absurd rfl (hNotSpecial k v)
  | i64Const k v => exact absurd rfl (hNotI64C k v)
  | localGet v => exact absurd rfl (hNotLocG v)
  | localGetObject v => exact absurd rfl (hNotLocGO v)
  | localSet v => exact absurd rfl (hNotLocS v)
  | globalGet i k => exact absurd rfl (hNotGlobG i k)
  | globalSet i k => exact absurd rfl (hNotGlobS i k)
  | call t => exact absurd rfl (hNotCall t)
  | block l b => exact absurd rfl (hNotBlock l b)
  | loop l b => exact absurd rfl (hNotLoop l b)
  | ifElse t e => exact absurd rfl (hNotIf t e)
  | br l => exact absurd rfl (hNotBr l)
  | ret => exact absurd rfl hNotRet
  | i32Eq => exact absurd rfl hNotEq
  | memorySize => exact absurd rfl hNotMemSz
  | memoryGrow => exact absurd rfl hNotMemGr
  | f32Const _ | f64Const _ | unreachable => exact h1
  | f32Load _ | f64Load _ => exact checkLoadPhysical_mono hMem h1
  | f32Store _ | f64Store _ => exact checkStorePhysical_mono hMem h1
  | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
  | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
  | i64Load32S _ _ | i64Load32U _ _ =>
      exact check_unless_mono (fun _ => checkLoadPhysical_mono hMem) h1
  | i32Store8 _ _ | i32Store16 _ _ | i32Store _ _
  | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _ | i64Store _ _ =>
      exact check_unless_mono (fun _ => checkStorePhysical_mono hMem) h1
  | i32Eqz | i32Clz | i32Ctz | i32Popcnt
  | i64Eqz | i64Clz | i64Ctz | i64Popcnt
  | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt
  | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt
  | f32ConvertI32S | f32ConvertI32U | f32ConvertI64S | f32ConvertI64U | f32DemoteF64
  | f64ConvertI32S | f64ConvertI32U | f64ConvertI64S | f64ConvertI64U | f64PromoteF32 =>
      exact checkUnaryPhysical_mono h1
  | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
  | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr
  | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU
  | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
  | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr
  | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge
  | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign
  | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge
  | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
      exact checkBinaryPhysical_mono h1
  | i32WrapI64 _ | i32Extend8S _ | i32Extend16S _
  | i32TruncF32S _ | i32TruncF32U _ | i32TruncF64S _ | i32TruncF64U _
  | i32TruncSatF32S _ | i32TruncSatF32U _ | i32TruncSatF64S _ | i32TruncSatF64U _
  | i64ExtendI32S _ | i64ExtendI32U _ | i64Extend8S _ | i64Extend16S _ | i64Extend32S _
  | i64TruncF32S _ | i64TruncF32U _ | i64TruncF64S _ | i64TruncF64U _
  | i64TruncSatF32S _ | i64TruncSatF32U _ | i64TruncSatF64S _ | i64TruncSatF64U _ =>
      exact check_unless_mono (fun _ => checkUnaryPhysical_mono) h1
  | i32ReinterpretF32 _ | i64ReinterpretF64 _ | f32ReinterpretI32 _ | f64ReinterpretI64 _ =>
      exact check_unless_mono (fun _ => check_reinterpret_mono) h1

/-- Non-control-flow leaf case of `checkInstructions_normRemap_mono`. -/
theorem checkInstruction_normRemap_leaf
    (gMap : Nat → Nat)
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {op : Instruction} {f : Flow}
    (hFnRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ∀ v k, ctx1.localKind? v = some k → ctx2.localKind? v = some k)
    (hLabels : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind),
      ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[gMap idx]? = some k)
    (hCalls : ∀ t s, ctx1.callSignature? t = some s → ctx2.callSignature? t = some s)
    (hNoBlock : ∀ l b, op ≠ .block l b)
    (hNoLoop : ∀ l b, op ≠ .loop l b)
    (hNoIf : ∀ t e, op ≠ .ifElse t e)
    (h1 : checkInstruction ctx1 stack op = .ok f) :
    checkInstruction ctx2 stack (normRemapInstr gMap op) = .ok f := by
  have hLabEq : ∀ l, ctx1.findLabel? l = ctx2.findLabel? l := by
    intro l; unfold CheckContext.findLabel?; rw [hLabels]
  cases op with
  | block l b => exact absurd rfl (hNoBlock l b)
  | loop l b => exact absurd rfl (hNoLoop l b)
  | ifElse t e => exact absurd rfl (hNoIf t e)
  | i32Const k _ => exact check_unless_mono (fun _ h => h) h1
  | i64Const k _ => exact check_unless_mono (fun _ h => h) h1
  | localGet v =>
      simp only [normRemapInstr, checkInstruction] at h1 ⊢
      cases hL : ctx1.localKind? v with
      | none => simp [hL, throw, throwThe, MonadExceptOf.throw] at h1
      | some k => rw [hL] at h1; rw [hLocs v k hL]; exact h1
  | localGetObject v =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
      cases hL : ctx1.localKind? v with
      | none => simp [hL, throw, throwThe, MonadExceptOf.throw] at h1
      | some k =>
          rw [hL] at h1; rw [hLocs v k hL]
          exact check_unless_mono (fun _ h => h) h1
  | localSet v =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
      cases hL : ctx1.localKind? v with
      | none => simp [hL, throw, throwThe, MonadExceptOf.throw] at h1
      | some k =>
          rw [hL] at h1; rw [hLocs v k hL]
          cases stack with
          | none => exact h1
          | some s =>
              simp only [Option.mapM, Functor.map, Except.map] at h1 ⊢
              cases hP : popKinds ctx1.function.name s [k] with
              | error _ => rw [hP] at h1; cases h1
              | ok rem =>
                  rw [hP] at h1
                  rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
                  exact h1
  | globalGet idx k =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
      cases hG : ctx1.globalKinds[idx]? with
      | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at h1
      | some k' =>
          rw [hG] at h1; rw [hGlobs idx k' hG]
          exact check_unless_mono (fun _ h => h) h1
  | globalSet idx k =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
      cases hG : ctx1.globalKinds[idx]? with
      | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at h1
      | some k' =>
          rw [hG] at h1; rw [hGlobs idx k' hG]
          cases hE : (k == k') with
          | false => simp [hE, throw, throwThe, MonadExceptOf.throw] at h1
          | true =>
              simp only [hE, ↓reduceIte] at h1 ⊢
              cases stack with
              | none => exact h1
              | some s =>
                  simp only [Option.mapM, Functor.map, Except.map] at h1 ⊢
                  cases hP : popKinds ctx1.function.name s [k] with
                  | error _ => rw [hP] at h1; cases h1
                  | ok rem =>
                      rw [hP] at h1
                      rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
                      exact h1
  | call t =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
      cases hS : ctx1.callSignature? t with
      | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h1
      | some sig =>
          rw [hS] at h1; rw [hCalls t sig hS]
          cases stack with
          | none => exact h1
          | some s =>
              simp only [Option.mapM, Functor.map, Except.map] at h1 ⊢
              cases hP : popKinds ctx1.function.name s sig.params.toList with
              | error _ => rw [hP] at h1; cases h1
              | ok rem =>
                  rw [hP] at h1
                  rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
                  exact h1
  | br l =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
      rw [← hLabEq l]
      cases hF : ctx1.findLabel? l with
      | none => simp [hF, throw, throwThe, MonadExceptOf.throw] at h1
      | some target =>
          rw [hF] at h1
          cases stack with
          | none => exact h1
          | some s =>
              cases hT : target.stack? with
              | none => simp [hT, throw, throwThe, MonadExceptOf.throw] at h1
              | some exp =>
                  simp only [hT] at h1 ⊢
                  exact check_unless_mono (fun _ h => h) h1
  | ret =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
      rw [← hFnRes]
      cases stack with
      | none => exact h1
      | some s => exact check_unless_mono (fun _ h => h) h1
  | i32Eq =>
      simp only [normRemapInstr, checkInstruction] at h1 ⊢
      cases stack with
      | none => exact h1
      | some s =>
          simp only [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
            throw, throwThe, MonadExceptOf.throw] at h1 ⊢
          by_cases hLt : s.length < 2
          · simp [hLt] at h1
          · simp only [hLt, ↓reduceIte] at h1 ⊢
            cases h0 : (s.drop (s.length - 2))[0]? with
            | none => simp [h0] at h1
            | some l =>
                simp only [h0] at h1 ⊢
                cases h2 : (s.drop (s.length - 2))[1]? with
                | none => simp [h2] at h1
                | some r =>
                    simp only [h2] at h1 ⊢
                    cases hC : (l.valueType == .i32 && r.valueType == .i32 && l.refines r && r.refines l) with
                    | false => simp [hC] at h1
                    | true => simpa [hC] using h1
  | memorySize =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
      cases hM1 : ctx1.module.memory.isSome with
      | false => simp [hM1, throw, throwThe, MonadExceptOf.throw] at h1
      | true => rw [hM1] at h1; rw [hMem hM1]; exact h1
  | memoryGrow =>
      simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind, pure, Except.pure] at h1 ⊢
      cases hM1 : ctx1.module.memory.isSome with
      | false => simp [hM1, throw, throwThe, MonadExceptOf.throw] at h1
      | true =>
          rw [hM1] at h1; rw [hMem hM1]
          simp only [↓reduceIte] at h1 ⊢
          cases stack with
          | none => exact h1
          | some s =>
              simp only [Option.mapM, Functor.map, Except.map] at h1 ⊢
              cases hP : popKinds ctx1.function.name s [.uint32] with
              | error _ => rw [hP] at h1; cases h1
              | ok rem =>
                  rw [hP] at h1
                  rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
                  exact h1
  | _ =>
      exact checkInstruction_normRemap_num gMap hMem h1
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (fun _ h => by cases h)
        (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun h => by cases h)

/-- `checkInstructions` ignores numeric immediates and load/store offsets while
respecting global index remapping `gMap` and monotone context extension. -/
theorem checkInstructions_normRemap_mono
    (gMap : Nat → Nat)
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {xs : List Instruction} {flow : Flow}
    (hFnRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ∀ v k, ctx1.localKind? v = some k → ctx2.localKind? v = some k)
    (hLabels : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind),
      ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[gMap idx]? = some k)
    (hCalls : ∀ t s, ctx1.callSignature? t = some s → ctx2.callSignature? t = some s)
    (hOk : checkInstructions ctx1 stack xs = .ok flow) :
    checkInstructions ctx2 stack (normRemapInstrs gMap xs) = .ok flow := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs stack flow ctx1 ctx2 with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => exact hOk
      | cons op rest =>
          rw [normRemapInstrs, checkInstructions_cons]
          rw [checkInstructions_cons] at hOk
          cases h1 : checkInstruction ctx1 stack op with
          | error _ => simp [h1, Bind.bind, Except.bind] at hOk
          | ok f =>
              simp only [h1, Bind.bind, Except.bind] at hOk
              cases h2 : checkInstructions ctx1 f.fallthrough rest with
              | error _ => simp [h2] at hOk
              | ok g =>
                  simp only [h2, pure, Except.pure, Except.ok.injEq] at hOk
                  have hOne : checkInstruction ctx2 stack (normRemapInstr gMap op) = .ok f := by
                    cases op with
                    | block l b =>
                        simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := stack } :: ctx1.labels } stack b with
                        | error _ => simp [hB] at h1
                        | ok bf =>
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              (ctx1 := { ctx1 with labels := { fvarId := l, stack? := stack } :: ctx1.labels })
                              (ctx2 := { ctx2 with labels := { fvarId := l, stack? := stack } :: ctx2.labels })
                              hFnRes hLocs (by simp [hLabels]) hMem hGlobs hCalls hB rfl
                            simp only [hB] at h1
                            rw [hB2]; dsimp only
                            cases stack <;> cases hFt : bf.fallthrough
                            · simpa [hFt] using h1
                            · simp [hFt, throw, throwThe, MonadExceptOf.throw] at h1
                            · simpa [hFt] using h1
                            · simp only [hFt] at h1 ⊢
                              cases hEq : stackEquivalent _ _ with
                              | false => simp [hEq, throw, throwThe, MonadExceptOf.throw] at h1
                              | true => simpa [hEq] using h1
                    | loop l b =>
                        simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        cases hB : checkInstructions { ctx1 with labels := { fvarId := l, stack? := stack } :: ctx1.labels } stack b with
                        | error _ => simp [hB] at h1
                        | ok bf =>
                            have hB2 := ih (sizeOf b) (by simp +arith)
                              (ctx1 := { ctx1 with labels := { fvarId := l, stack? := stack } :: ctx1.labels })
                              (ctx2 := { ctx2 with labels := { fvarId := l, stack? := stack } :: ctx2.labels })
                              hFnRes hLocs (by simp [hLabels]) hMem hGlobs hCalls hB rfl
                            simp only [hB] at h1
                            rw [hB2]; dsimp only
                            cases stack <;> cases hFt : bf.fallthrough
                            · simpa [hFt] using h1
                            · simp [hFt, throw, throwThe, MonadExceptOf.throw] at h1
                            · simpa [hFt] using h1
                            · simp only [hFt] at h1 ⊢
                              cases hEq : stackEquivalent _ _ with
                              | false => simp [hEq, throw, throwThe, MonadExceptOf.throw] at h1
                              | true => simpa [hEq] using h1
                    | ifElse t e =>
                        simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind] at h1 ⊢
                        have hRun : ∀ s',
                            ((do
                              let thenFlow ← checkInstructions ctx1 s' t
                              let elseFlow ← checkInstructions ctx1 s' e
                              let fallthrough ← mergeFallthrough ctx1.function.name thenFlow.fallthrough elseFlow.fallthrough
                              match s', fallthrough with
                              | some expected, some actual =>
                                  unless stackEquivalent actual expected do
                                    throw (SymbolicError.stackMismatch ctx1.function.name expected actual)
                              | none, some actual =>
                                  throw (SymbolicError.stackMismatch ctx1.function.name [] actual)
                              | _, none => pure ()
                              return { fallthrough, branches := thenFlow.branches ++ elseFlow.branches : Flow }) : Except SymbolicError Flow) = Except.ok f →
                            ((do
                              let thenFlow ← checkInstructions ctx2 s' (normRemapInstrs gMap t)
                              let elseFlow ← checkInstructions ctx2 s' (normRemapInstrs gMap e)
                              let fallthrough ← mergeFallthrough ctx2.function.name thenFlow.fallthrough elseFlow.fallthrough
                              match s', fallthrough with
                              | some expected, some actual =>
                                  unless stackEquivalent actual expected do
                                    throw (SymbolicError.stackMismatch ctx2.function.name expected actual)
                              | none, some actual =>
                                  throw (SymbolicError.stackMismatch ctx2.function.name [] actual)
                              | _, none => pure ()
                              return { fallthrough, branches := thenFlow.branches ++ elseFlow.branches : Flow }) : Except SymbolicError Flow) = Except.ok f := by
                          intro s' hR
                          simp only [Bind.bind, Except.bind] at hR ⊢
                          cases hT : checkInstructions ctx1 s' t with
                          | error _ => simp [hT] at hR
                          | ok tf =>
                              rw [hT] at hR; dsimp only at hR
                              rw [ih (sizeOf t) (by simp +arith) hFnRes hLocs hLabels hMem hGlobs hCalls hT rfl]; dsimp only
                              cases hE : checkInstructions ctx1 s' e with
                              | error _ => simp [hE] at hR
                              | ok ef =>
                                  rw [hE] at hR; dsimp only at hR
                                  rw [ih (sizeOf e) (by simp +arith) hFnRes hLocs hLabels hMem hGlobs hCalls hE rfl]; dsimp only
                                  cases hM : mergeFallthrough ctx1.function.name tf.fallthrough ef.fallthrough with
                                  | error _ => simp [hM] at hR
                                  | ok mf =>
                                      rw [hM] at hR; dsimp only at hR
                                      rw [mergeFallthrough_name_irrel _ _ _ _ _ hM]; dsimp only
                                      cases s' with
                                      | none =>
                                          cases mf with
                                          | none => exact hR
                                          | some _ => simp [throw, throwThe, MonadExceptOf.throw] at hR
                                      | some expected =>
                                          cases mf with
                                          | none => exact hR
                                          | some actual =>
                                              cases hEq : stackEquivalent actual expected with
                                              | false => simp [hEq, throw, throwThe, MonadExceptOf.throw] at hR
                                              | true => simpa [hEq] using hR
                        cases stack with
                        | none =>
                            simp only [Option.mapM, pure, Except.pure] at h1 ⊢
                            exact hRun none h1
                        | some s =>
                            simp only [Option.mapM, Functor.map, Except.map] at h1 ⊢
                            cases hP : popKinds ctx1.function.name s [.uint32] with
                            | error _ => rw [hP] at h1; cases h1
                            | ok rem =>
                                rw [hP] at h1
                                rw [popKinds_name_irrel ctx1.function.name ctx2.function.name _ _ _ hP]
                                exact hRun (some rem) h1
                    | _ =>
                        exact checkInstruction_normRemap_leaf gMap hFnRes hLocs hLabels hMem hGlobs hCalls
                          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) h1
                  have hRest := ih (sizeOf rest) (by simp +arith) hFnRes hLocs hLabels hMem hGlobs hCalls h2 rfl
                  rw [hOne]; dsimp only [Bind.bind, Except.bind]; rw [hRest]
                  exact congrArg Except.ok hOk

theorem checkInstructions_norm_id (ctx : CheckContext) (stack : Option OperandStack)
    (xs : List Instruction) :
    checkInstructions ctx stack (normRemapInstrs id xs) = checkInstructions ctx stack xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs stack ctx with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => rfl
      | cons op rest =>
          rw [normRemapInstrs, checkInstructions_cons, checkInstructions_cons]
          have hOne : checkInstruction ctx stack (normRemapInstr id op) = checkInstruction ctx stack op := by
            cases op with
            | block l b =>
                simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind]
                rw [ih (sizeOf b) (by simp +arith) _ stack b rfl]
            | loop l b =>
                simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind]
                rw [ih (sizeOf b) (by simp +arith) _ stack b rfl]
            | ifElse t e =>
                simp only [normRemapInstr, checkInstruction, Bind.bind, Except.bind]
                cases stack with
                | none =>
                    simp only [Option.mapM, pure, Except.pure]
                    rw [ih (sizeOf t) (by simp +arith) _ none t rfl,
                        ih (sizeOf e) (by simp +arith) _ none e rfl]
                | some s =>
                    simp only [Option.mapM, Functor.map, Except.map]
                    cases popKinds ctx.function.name s [.uint32] with
                    | error _ => rfl
                    | ok rem =>
                        dsimp only
                        rw [ih (sizeOf t) (by simp +arith) _ (some rem) t rfl,
                            ih (sizeOf e) (by simp +arith) _ (some rem) e rfl]
            | _ => simp only [normRemapInstr, checkInstruction, id]
          rw [hOne]
          cases checkInstruction ctx stack op with
          | error _ => rfl
          | ok f =>
              dsimp only [Bind.bind, Except.bind]
              rw [ih (sizeOf rest) (by simp +arith) ctx f.fallthrough rest rfl]

/-- Plain `CheckContext` without hash-map indices, suitable for fast kernel reduction. -/
def plainCheckContext (m : Fir.Wasm.Module) (fn : Function) : CheckContext := {
  module := m
  function := fn
  locals := (fn.params ++ fn.locals).toList }

theorem fvar_firstDup_none (xs : Array FVarId) (h : (xs.map (·.name)).toList.Nodup) :
    firstDuplicateIndexed? xs = none := by
  apply firstDuplicateIndexed?_none_of_nodup_poly
  have hMap : (xs.toList.map FVarId.name).Nodup := by simpa [Array.toList_map] using h
  exact list_nodup_of_map FVarId.name hMap

/-- Master lifting lemma: validate any function `fn2` in any module `res` by
exhibiting a reference module/function `(refMod, fn1)` whose plain `checkInstructions`
reduces to a valid flow (typically by `rfl` in the kernel) and whose normalized
global-remapped body matches `fn2.body`. -/
theorem validateFunction_of_normRemap
    (gMap : Nat → Nat) (refMod res : Fir.Wasm.Module) (fn1 fn2 : Function) (flow : Flow)
    (hLD : (((fn1.params ++ fn1.locals).map (·.fst.name)).toList).Nodup)
    (hLab : ((collectLabels fn1.body).map (·.name)).Nodup)
    (hRes : fn1.results = fn2.results)
    (hLocEq : (fn1.params ++ fn1.locals).toList = (fn2.params ++ fn2.locals).toList)
    (hBodyEq : normRemapInstrs gMap fn1.body = normRemapInstrs id fn2.body)
    (hMem : refMod.memory.isSome = true → res.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind),
      refMod.globalKinds[idx]? = some k → res.globalKinds[gMap idx]? = some k)
    (hCalls : ∀ t s, refMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s)
    (hCheck : checkInstructions (plainCheckContext refMod fn1) (some []) fn1.body = .ok flow)
    (hFlowBr : flow.branches.head? = none)
    (hFlowFt : match flow.fallthrough with
      | none => True
      | some actual => stackMatches actual fn2.results.toList = true) :
    validateFunctionWithIndex res.checkIndex res fn2 = .ok () := by
  have hLD2 : (((fn2.params ++ fn2.locals).map (·.fst.name)).toList).Nodup := by
    have hEqM : ((fn2.params ++ fn2.locals).map (·.fst.name)).toList =
        ((fn1.params ++ fn1.locals).map (·.fst.name)).toList := by
      simp only [Array.toList_map, hLocEq]
    rw [hEqM]; exact hLD
  have hLD' : firstDuplicateIndexed? ((fn2.params ++ fn2.locals).map (·.fst)) = none :=
    fvar_firstDup_none _ (by simpa [Array.map_map, Function.comp_def] using hLD2)
  have hLab2 : firstDuplicateIndexed? (collectLabels fn2.body).toArray = none := by
    have hEqL : collectLabels fn2.body = collectLabels fn1.body := by
      rw [← collectLabels_normRemap id fn2.body, ← hBodyEq, collectLabels_normRemap gMap fn1.body]
    rw [hEqL]
    exact fvar_firstDup_none _ (by simpa [Array.toList_map] using hLab)
  have hCheck2 : checkInstructions (validationContext res.checkIndex res fn2) (some []) fn2.body = .ok flow := by
    rw [← checkInstructions_norm_id, ← hBodyEq]
    apply checkInstructions_normRemap_mono (ctx1 := plainCheckContext refMod fn1)
      (ctx2 := validationContext res.checkIndex res fn2) gMap hRes _ rfl hMem _ _ hCheck
    · intro v k hK
      rw [validationContext_localKind?_of_nodup res.checkIndex res fn2 hLD' v]
      simpa [plainCheckContext, CheckContext.localKind?, validationContext, hLocEq] using hK
    · intro idx k hG
      have hG' : refMod.globalKinds[idx]? = some k := by simpa [plainCheckContext, CheckContext.globalKinds] using hG
      have hResG : (validationContext res.checkIndex res fn2).globalKinds = res.globalKinds := by
        simp [validationContext, CheckContext.globalKinds, Module.checkIndex]
      rw [hResG]; exact hGlobs idx k hG'
    · intro t s hS
      have hS' : refMod.callSignature? t = some s := by simpa [plainCheckContext, CheckContext.callSignature?] using hS
      simpa [validationContext, CheckContext.callSignature?] using hCalls t s hS'
  unfold validateFunctionWithIndex
  simp only [Bind.bind, Except.bind, hLD', hLab2, hCheck2, hFlowBr, pure, Except.pure]
  cases hFt : flow.fallthrough with
  | none => rfl
  | some actual =>
      rw [hFt] at hFlowFt; simp [hFlowFt]

/-- Boolean reflection of `checkInstructions (plainCheckContext m fn) (some []) fn.body = .ok { fallthrough := none, branches := [] }`,
so `decide +kernel` checks arbitrary closed reference modules (including `Array.foldl`/`Array.find?`) in the kernel. -/
def checkNoneOk (m : Fir.Wasm.Module) (fn : Function) : Bool :=
  match checkInstructions (plainCheckContext m fn) (some []) fn.body with
  | .ok { fallthrough := none, branches := [] } => true
  | _ => false

theorem checkInstructions_of_checkNoneOk (m : Fir.Wasm.Module) (fn : Function)
    (h : checkNoneOk m fn = true) :
    checkInstructions (plainCheckContext m fn) (some []) fn.body =
      .ok { fallthrough := none, branches := [] } := by
  unfold checkNoneOk at h
  cases hC : checkInstructions (plainCheckContext m fn) (some []) fn.body with
  | error _ => rw [hC] at h; cases h
  | ok fl =>
      rw [hC] at h
      cases fl with
      | mk ft br =>
          cases ft with
          | some _ => cases h
          | none =>
              cases br with
              | cons _ _ => cases h
              | nil => rfl

theorem validateFunction_of_normRemap_none
    (gMap : Nat → Nat) (refMod res : Fir.Wasm.Module) (fn1 fn2 : Function)
    (hLD : (((fn1.params ++ fn1.locals).map (·.fst.name)).toList).Nodup)
    (hLab : ((collectLabels fn1.body).map (·.name)).Nodup)
    (hRes : fn1.results = fn2.results)
    (hLocEq : (fn1.params ++ fn1.locals).toList = (fn2.params ++ fn2.locals).toList)
    (hBodyEq : normRemapInstrs gMap fn1.body = normRemapInstrs id fn2.body)
    (hMem : refMod.memory.isSome = true → res.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind),
      refMod.globalKinds[idx]? = some k → res.globalKinds[gMap idx]? = some k)
    (hCalls : ∀ t s, refMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s)
    (hCheck : checkNoneOk refMod fn1 = true) :
    validateFunctionWithIndex res.checkIndex res fn2 = .ok () :=
  validateFunction_of_normRemap gMap refMod res fn1 fn2 { fallthrough := none, branches := [] }
    hLD hLab hRes hLocEq hBodyEq hMem hGlobs hCalls
    (checkInstructions_of_checkNoneOk refMod fn1 hCheck) rfl trivial

theorem stackMatches_len_eq {a b : OperandStack} (h : stackMatches a b = true) :
    a.length = b.length := by
  unfold stackMatches at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem stackEquivalent_refl (s : OperandStack) : stackEquivalent s s = true := by
  have hSelf : ∀ k : AbiKind, k.leanCompatible k = true := by intro k; cases k <;> rfl
  have hSm : stackMatches s s = true := by
    unfold stackMatches
    simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro p hp
    have hEq : p.1 = p.2 := by
      have hMem : ∀ (l : List AbiKind), p ∈ l.zip l → p.1 = p.2 := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
            intro h
            simp only [List.zip_cons_cons, List.mem_cons] at h
            rcases h with rfl | h'
            · rfl
            · exact ih h'
      exact hMem s hp
    rw [hEq]; exact hSelf p.2
  simp [stackEquivalent, hSm]

/-- Single direct call to a helper declaration with matching signature is stack-polymorphic. -/
theorem stackPolymorphicFor_call_decl (ctx : CheckContext) (sig : Signature) (nm : Name)
    (hCall : ctx.callSignature? (.declaration nm) = some sig) :
    StackPolymorphicFor ctx sig [.call (.declaration nm)] := by
  refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], ?_, ?_⟩
  · intro ls base args hSm
    have hCallL : ({ ctx with labels := ls } : CheckContext).callSignature? (.declaration nm) = some sig := hCall
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hCallL, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
    have hPop : popKinds ctx.function.name (base ++ args) sig.params.toList = .ok base := by
      have hLen : args.length = sig.params.size := by simpa using stackMatches_len_eq hSm
      unfold popKinds
      have hNLt : ¬ (base.length + sig.params.size < sig.params.size) := by omega
      simp [hLen, hNLt, hSm, pure, Except.pure]
    rw [hPop]; rfl
  · intro ls
    have hCallL : ({ ctx with labels := ls } : CheckContext).callSignature? (.declaration nm) = some sig := hCall
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hCallL, Option.mapM, Bind.bind, Except.bind, pure, Except.pure, List.append_nil]

/-- `[.i32Const .uint32 a, .i32Const .uint32 b, .call (.declaration nm)]` is
stack-polymorphic for a `partialApply` signature when `nm` takes `fields ++ #[.uint32, .uint32]`. -/
theorem stackPolymorphicFor_const2_call_decl (ctx : CheckContext)
    (fields : Array AbiKind) (result : AbiKind) (a b : UInt32) (nm : Name)
    (hCall : ctx.callSignature? (.declaration nm) =
      some { params := fields ++ #[.uint32, .uint32], results := #[result] }) :
    StackPolymorphicFor ctx { params := fields, results := #[result] }
      [.i32Const .uint32 a, .i32Const .uint32 b, .call (.declaration nm)] := by
  refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], ?_, ?_⟩
  · intro ls base args hSm
    have hCallL : ({ ctx with labels := ls } : CheckContext).callSignature? (.declaration nm) =
        some { params := fields ++ #[.uint32, .uint32], results := #[result] } := hCall
    have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hCallL, hI32, Option.mapM, Option.map_some, Functor.map, Except.map,
      Bind.bind, Except.bind, pure, Except.pure, AbiKind.valueType, ↓reduceIte, List.append_nil]
    have hPop : popKinds ctx.function.name (base ++ args ++ [AbiKind.uint32] ++ [AbiKind.uint32])
        (fields ++ #[AbiKind.uint32, AbiKind.uint32]).toList = .ok base := by
      have hLen : args.length = fields.toList.length := stackMatches_len_eq hSm
      have hSm2 : stackMatches (args ++ ([AbiKind.uint32, AbiKind.uint32] : List AbiKind))
          (fields.toList ++ ([AbiKind.uint32, AbiKind.uint32] : List AbiKind)) = true := by
        unfold stackMatches at hSm ⊢
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hSm ⊢
        refine ⟨by simp [hSm.1], fun p hp => ?_⟩
        rw [List.zip_append hSm.1, List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hSm.2 p h1
        · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> rfl
      unfold popKinds
      have hApp : base ++ args ++ ([AbiKind.uint32] : List AbiKind) ++ ([AbiKind.uint32] : List AbiKind) =
          base ++ (args ++ ([AbiKind.uint32, AbiKind.uint32] : List AbiKind)) := by
        simp [List.append_assoc]
      rw [hApp]
      have hNLt : ¬ (base.length + (fields.size + 2) < fields.size + 2) := by omega
      simp [Array.toList_append, hLen, hNLt, hSm2, pure, Except.pure]
    rw [hPop]; rfl
  · intro ls
    have hCallL : ({ ctx with labels := ls } : CheckContext).callSignature? (.declaration nm) =
        some { params := fields ++ #[.uint32, .uint32], results := #[result] } := hCall
    have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hCallL, hI32, Option.mapM, Option.map_none, Bind.bind, Except.bind, pure, Except.pure,
      AbiKind.valueType, ↓reduceIte, List.append_nil]

/-- The rewritten inline `getTag` call-site body is stack-polymorphic for `RuntimeOp.getTag.signature`. -/
theorem stackPolymorphicFor_getTag_inline (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hObj : ctx.localKind? rrInlineGetTagObjectLocal = some .tobject)
    (hRes : ctx.localKind? rrInlineGetTagResultLocal = some .uint64)
    (hCall : ctx.callSignature? (.declaration ResidentRuntime.getTagName) = some RuntimeOp.getTag.signature) :
    StackPolymorphicFor ctx RuntimeOp.getTag.signature
      (rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName)) := by
  have hBodyEq : rrGetTagCallSiteBody.map (rrRewriteRuntimeInstr .getTag ResidentRuntime.getTagName) = [
    .localSet rrInlineGetTagObjectLocal,
    .localGet rrInlineGetTagObjectLocal,
    .i32Const .uint32 1,
    .i32And,
    .ifElse
      [.localGet rrInlineGetTagObjectLocal,
        .i32Const .uint32 1,
        .i32ShrU,
        .i64ExtendI32U .uint64,
        .localSet rrInlineGetTagResultLocal]
      [.localGet rrInlineGetTagObjectLocal,
        .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
        .i32Const .uint32 Concrete.ObjectKind.constructor.code,
        .i32Eq,
        .ifElse
          [.localGet rrInlineGetTagObjectLocal,
            .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
            .i64ExtendI32U .uint64,
            .localSet rrInlineGetTagResultLocal]
          [.localGet rrInlineGetTagObjectLocal,
            .call (.declaration ResidentRuntime.getTagName),
            .localSet rrInlineGetTagResultLocal]],
    .localGet rrInlineGetTagResultLocal] := by
    simp only [rrGetTagCallSiteBody, List.map, rrRewriteRuntimeInstr, Instruction.mapCalls, beq_self_eq_true, ↓reduceIte]
    rfl
  rw [hBodyEq]
  have hPop1 : ∀ (n : Name) (base : OperandStack) (a b : AbiKind),
      a.leanCompatible b = true → popKinds n (base ++ [a]) [b] = .ok base := by
    intro n base a b hr
    unfold popKinds
    have hNLt : ¬ (base.length + 1 < 1) := by omega
    simp [hNLt, stackMatches, hr, pure, Except.pure]
  have hUn : ∀ (c : CheckContext) (base : OperandStack) (a : AbiKind) (vt : ValueType) (rk : AbiKind),
      a.valueType = vt →
      checkUnaryPhysical c (some (base ++ [a])) vt rk = .ok { fallthrough := some (base ++ [rk]) } := by
    intro c base a vt rk hvt
    unfold checkUnaryPhysical
    have hNE : (base ++ [a]).isEmpty = false := by cases base <;> rfl
    have hVtEq : (vt == vt) = true := by cases vt <;> rfl
    simp [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map, hNE, hvt, hVtEq]
  have hBin : ∀ (c : CheckContext) (base : OperandStack) (a b : AbiKind) (vt : ValueType) (rk : AbiKind),
      a.valueType = vt → b.valueType = vt →
      checkBinaryPhysical c (some (base ++ [a] ++ [b])) vt rk = .ok { fallthrough := some (base ++ [rk]) } := by
    intro c base a b vt rk h1 h2
    unfold checkBinaryPhysical
    have hApp : base ++ [a] ++ [b] = base ++ [a, b] := by simp [List.append_assoc]
    rw [hApp]
    have hNLt : ¬ (base.length + 2 < 2) := by omega
    have hVtEq : (vt == vt) = true := by cases vt <;> rfl
    simp [Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map, hNLt, h1, h2, hVtEq]
  have hLd : ∀ (c : CheckContext) (base : OperandStack) (a : AbiKind) (rk : AbiKind),
      c.module.memory.isSome = true → a.valueType = .i32 →
      checkLoadPhysical c (some (base ++ [a])) rk = .ok { fallthrough := some (base ++ [rk]) } := by
    intro c base a rk hm hvt
    unfold checkLoadPhysical
    have hNE : (base ++ [a]).isEmpty = false := by cases base <;> rfl
    simp [hm, Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map, hNE, hvt]
    rfl
  have hI32Eq : ∀ (c : CheckContext) (base : OperandStack),
      checkInstruction c (some (base ++ [.uint32] ++ [.uint32])) .i32Eq =
        .ok { fallthrough := some (base ++ [.uint32]) } := by
    intro c base
    have hApp : base ++ [.uint32] ++ [.uint32] = base ++ [.uint32, .uint32] := by simp [List.append_assoc]
    rw [hApp]
    have hNLt : ¬ (base.length + 2 < 2) := by omega
    simp only [checkInstruction, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map, List.length_append, List.length_cons, List.length_nil,
      hNLt, ↓reduceIte, Nat.add_sub_cancel, List.take_left, List.drop_left]
    rfl
  refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], ?_, ?_⟩
  · intro ls base args hSm
    cases args with
    | nil => simp [RuntimeOp.signature, stackMatches] at hSm
    | cons a rest =>
        cases rest with
        | cons _ _ => simp [RuntimeOp.signature, stackMatches] at hSm
        | nil =>
            have haRef : a.leanCompatible .tobject = true := by
              simpa [RuntimeOp.signature, stackMatches] using hSm
            let c : CheckContext := { ctx with labels := ls }
            have hLocObj : c.localKind? rrInlineGetTagObjectLocal = some .tobject := hObj
            have hLocRes : c.localKind? rrInlineGetTagResultLocal = some .uint64 := hRes
            have hCallL : c.callSignature? (.declaration ResidentRuntime.getTagName) = some RuntimeOp.getTag.signature := hCall
            have hMemC : c.module.memory.isSome = true := hMem
            have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
            have hI64 : (ValueType.i64 == ValueType.i64) = true := rfl
            have hThen : checkInstructions c (some base)
                [.localGet rrInlineGetTagObjectLocal, .i32Const .uint32 1, .i32ShrU,
                  .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal] =
                .ok { fallthrough := some base, branches := [] } := by
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI32, ↓reduceIte, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, hBin c base .tobject .uint32 .i32 .uint32 rfl rfl, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI64, ↓reduceIte, hUn c base .uint32 .i32 .uint64 rfl, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocRes, Option.mapM, Functor.map, Except.map,
                hPop1 _ base .uint64 .uint64 rfl, Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil, List.append_nil]
            have hElseInnerThen : checkInstructions c (some base)
                [.localGet rrInlineGetTagObjectLocal,
                  .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
                  .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal] =
                .ok { fallthrough := some base, branches := [] } := by
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI32, ↓reduceIte, hLd c base .tobject .uint32 hMemC rfl, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI64, ↓reduceIte, hUn c base .uint32 .i32 .uint64 rfl, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocRes, Option.mapM, Functor.map, Except.map,
                hPop1 _ base .uint64 .uint64 rfl, Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil, List.append_nil]
            have hElseInnerElse : checkInstructions c (some base)
                [.localGet rrInlineGetTagObjectLocal,
                  .call (.declaration ResidentRuntime.getTagName),
                  .localSet rrInlineGetTagResultLocal] =
                .ok { fallthrough := some base, branches := [] } := by
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, hCallL, RuntimeOp.signature, Option.mapM,
                Functor.map, Except.map, hPop1 _ base .tobject .tobject rfl, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocRes, Option.mapM, Functor.map, Except.map,
                hPop1 _ base .uint64 .uint64 rfl, Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil, List.append_nil]
            have hElse : checkInstructions c (some base)
                [.localGet rrInlineGetTagObjectLocal,
                  .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
                  .i32Const .uint32 Concrete.ObjectKind.constructor.code, .i32Eq,
                  .ifElse
                    [.localGet rrInlineGetTagObjectLocal,
                      .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
                      .i64ExtendI32U .uint64, .localSet rrInlineGetTagResultLocal]
                    [.localGet rrInlineGetTagObjectLocal,
                      .call (.declaration ResidentRuntime.getTagName),
                      .localSet rrInlineGetTagResultLocal]] =
                .ok { fallthrough := some base, branches := [] } := by
              rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI32, ↓reduceIte, hLd c base .tobject .uint32 hMemC rfl, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI32, ↓reduceIte, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
              rw [checkInstructions_cons]; simp only [hI32Eq c base, Bind.bind, Except.bind]
              rw [checkInstructions_cons]; simp only [checkInstruction, Option.mapM, Functor.map, Except.map,
                hPop1 _ base .uint32 .uint32 rfl, Bind.bind, Except.bind, hElseInnerThen, hElseInnerElse,
                mergeFallthrough, stackEquivalent_refl, ↓reduceIte, pure, Except.pure, checkInstructions_nil, List.append_nil]
            change checkInstructions c (some (base ++ [a])) _ = _
            rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.mapM, Functor.map, Except.map,
              hPop1 _ base a .tobject haRef, Bind.bind, Except.bind, pure, Except.pure]
            rw [checkInstructions_cons]; simp only [checkInstruction, hLocObj, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
            rw [checkInstructions_cons]; simp only [checkInstruction, AbiKind.valueType, hI32, ↓reduceIte, Option.map_some, Bind.bind, Except.bind, pure, Except.pure]
            rw [checkInstructions_cons]; simp only [checkInstruction, hBin c base .tobject .uint32 .i32 .uint32 rfl rfl, Bind.bind, Except.bind]
            rw [checkInstructions_cons]; simp only [checkInstruction, Option.mapM, Functor.map, Except.map,
              hPop1 _ base .uint32 .uint32 rfl, Bind.bind, Except.bind, hThen, hElse,
              mergeFallthrough, stackEquivalent_refl, ↓reduceIte, pure, Except.pure]
            rw [checkInstructions_cons]; simp only [checkInstruction, hLocRes, Option.map_some, Bind.bind, Except.bind, pure, Except.pure,
              checkInstructions_nil, List.append_nil, RuntimeOp.signature]
  · intro ls
    let c : CheckContext := { ctx with labels := ls }
    have hLocObj : c.localKind? rrInlineGetTagObjectLocal = some .tobject := hObj
    have hLocRes : c.localKind? rrInlineGetTagResultLocal = some .uint64 := hRes
    have hCallL : c.callSignature? (.declaration ResidentRuntime.getTagName) = some RuntimeOp.getTag.signature := hCall
    have hMemC : c.module.memory.isSome = true := hMem
    change checkInstructions c none _ = _
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      checkBinaryPhysical, checkUnaryPhysical, checkLoadPhysical,
      hLocObj, hLocRes, hMemC, hCallL, Option.map_none, Option.mapM,
      mergeFallthrough, RuntimeOp.signature, Bind.bind, Except.bind, pure, Except.pure,
      AbiKind.valueType, ↓reduceIte, List.append_nil]
    rfl

/-! ### Part 5.2: Kernel-Verified Core Resident Helper Validations -/

/-- Minimal reference module owning resident memory, no globals, no calls. -/
def coreMemRefModule : Fir.Wasm.Module := {
  imports := #[]
  functions := #[]
  exports := #[]
  initializers := #[]
  runtimeOperations := #[]
  memory := some ResidentRuntime.residentMemory }

theorem coreMemRefModule_no_globs (idx : Nat) (k : AbiKind)
    (hG : coreMemRefModule.globalKinds[idx]? = some k) : False := by
  simp [coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG

theorem coreMemRefModule_no_calls (t : CallTarget) (s : Signature)
    (hS : coreMemRefModule.callSignature? t = some s) : False := by
  cases t <;> simp [coreMemRefModule, Module.callSignature?] at hS

theorem validateFunction_getTag (res : Fir.Wasm.Module)
    (hMem : res.memory.isSome = true) :
    validateFunctionWithIndex res.checkIndex res ResidentRuntime.getTagFunction = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule res
    ResidentRuntime.getTagFunction ResidentRuntime.getTagFunction
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
    (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
    (by decide +kernel)

theorem validateFunction_isShared (res : Fir.Wasm.Module)
    (hMem : res.memory.isSome = true) :
    validateFunctionWithIndex res.checkIndex res ResidentRuntime.isSharedFunction = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule res
    ResidentRuntime.isSharedFunction ResidentRuntime.isSharedFunction
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
    (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
    (by decide +kernel)

theorem validateFunction_incrementOnce (res : Fir.Wasm.Module)
    (hMem : res.memory.isSome = true) :
    validateFunctionWithIndex res.checkIndex res rrcIncOnceFn = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule res
    rrcIncOnceFn rrcIncOnceFn
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
    (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
    (by decide +kernel)

theorem validateFunction_releaseHeader (res : Fir.Wasm.Module)
    (hMem : res.memory.isSome = true) :
    validateFunctionWithIndex res.checkIndex res ResidentRelease.releaseHeaderFunction = .ok () :=
  validateFunction_of_normRemap_none id coreMemRefModule res
    ResidentRelease.releaseHeaderFunction ResidentRelease.releaseHeaderFunction
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
    (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
    (by decide +kernel)

/-- All 10 functions of `ResidentAllocator.functions frontierIndex` validate in any
module `res` that has memory, `res.globalKinds[frontierIndex]? = some .uint32`,
and exposes the allocator declarations in `res.checkIndex`. -/
theorem validateFunction_allocator_mem (res : Fir.Wasm.Module) (frontierIndex : Nat)
    (hMem : res.memory.isSome = true)
    (hGlob : res.globalKinds[frontierIndex]? = some .uint32)
    (hCalls : ∀ f ∈ (ResidentAllocator.functions frontierIndex).toList,
      res.checkIndex.callSignature? (.declaration f.name) = some f.signature) :
    ∀ fn ∈ (ResidentAllocator.functions frontierIndex).toList,
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hRefCalls : ∀ t s, ResidentAllocator.allocatorModule.callSignature? t = some s →
      res.checkIndex.callSignature? t = some s := by
    intro t s hS
    cases t with
    | runtime _ => simp [ResidentAllocator.allocatorModule, Module.callSignature?] at hS
    | declaration nm =>
        simp only [ResidentAllocator.allocatorModule, Module.callSignature?,
          ← Array.find?_toList] at hS
        cases hF : (ResidentAllocator.functions 0).toList.find? (·.name == nm) with
        | none => simp [hF] at hS
        | some g =>
            simp only [hF, Option.map_some] at hS
            have hS' : g.signature = s := Option.some.inj hS
            have hMemG := List.mem_of_find?_eq_some hF
            have hNmG : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == nm) hF)
            subst hNmG; rw [← hS']
            simp only [ResidentAllocator.functions, List.toList_toArray, List.mem_cons,
              List.not_mem_nil, or_false] at hMemG
            rcases hMemG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hCalls (ResidentAllocator.frontierFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls (ResidentAllocator.setFrontierFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls (ResidentAllocator.rewindFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls (ResidentAllocator.allocateFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls (ResidentAllocator.recycleFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls (ResidentAllocator.oomTrapFunction frontierIndex) (by simp [ResidentAllocator.functions])
            · exact hCalls ResidentAllocator.store8Function (by simp [ResidentAllocator.functions])
            · exact hCalls ResidentAllocator.store16Function (by simp [ResidentAllocator.functions])
            · exact hCalls ResidentAllocator.store32Function (by simp [ResidentAllocator.functions])
            · exact hCalls ResidentAllocator.store64Function (by simp [ResidentAllocator.functions])
  have hRefGlobs : ∀ (idx : Nat) (k : AbiKind),
      ResidentAllocator.allocatorModule.globalKinds[idx]? = some k →
      res.globalKinds[(fun _ => frontierIndex) idx]? = some k := by
    intro idx k hG
    cases idx with
    | zero =>
        have hEq : k = .uint32 := by
          have hG' : .uint32 = k := by simpa [ResidentAllocator.allocatorModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
          exact hG'.symm
        subst hEq; exact hGlob
    | succ n =>
        simp [ResidentAllocator.allocatorModule, Module.globalKinds, Module.cacheGlobalKinds] at hG
  intro fn hFn
  simp only [ResidentAllocator.functions, List.toList_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hFn
  rcases hFn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.frontierFunction 0) (ResidentAllocator.frontierFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.setFrontierFunction 0) (ResidentAllocator.setFrontierFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.rewindFunction 0) (ResidentAllocator.rewindFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.allocateFunction 0) (ResidentAllocator.allocateFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.recycleFunction 0) (ResidentAllocator.recycleFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      (ResidentAllocator.oomTrapFunction 0) (ResidentAllocator.oomTrapFunction frontierIndex)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      ResidentAllocator.store8Function ResidentAllocator.store8Function
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      ResidentAllocator.store16Function ResidentAllocator.store16Function
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      ResidentAllocator.store32Function ResidentAllocator.store32Function
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)
  · exact validateFunction_of_normRemap_none (fun _ => frontierIndex) ResidentAllocator.allocatorModule res
      ResidentAllocator.store64Function ResidentAllocator.store64Function
      (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem) hRefGlobs hRefCalls (by decide +kernel)

theorem validateFunction_cacheAwareRewind (res : Fir.Wasm.Module)
    (frontierIndex floorIndex : Nat)
    (hMem : res.memory.isSome = true)
    (hG0 : res.globalKinds[frontierIndex]? = some .uint32)
    (hG1 : res.globalKinds[floorIndex]? = some .uint32) :
    validateFunctionWithIndex res.checkIndex res
      (ResidentAllocator.cacheAwareRewindFunction frontierIndex floorIndex) = .ok () := by
  let refMod : Fir.Wasm.Module := {
    coreMemRefModule with
    globals := #[{ kind := .uint32, init := .i32 0 }, { kind := .uint32, init := .i32 0 }] }
  let gMap : Nat → Nat := fun idx => if idx == 0 then frontierIndex else floorIndex
  exact validateFunction_of_normRemap_none gMap refMod res
    (ResidentAllocator.cacheAwareRewindFunction 0 1)
    (ResidentAllocator.cacheAwareRewindFunction frontierIndex floorIndex)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl
    (fun _ => hMem)
    (fun idx k hG => by
      cases idx with
      | zero =>
          have hEq : k = .uint32 := by
            have hG' : .uint32 = k := by simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
            exact hG'.symm
          subst hEq; simpa [gMap] using hG0
      | succ n =>
          cases n with
          | zero =>
              have hEq : k = .uint32 := by
                have hG' : .uint32 = k := by simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
                exact hG'.symm
              subst hEq; simpa [gMap] using hG1
          | succ _ =>
              simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
    (fun t s hS => by cases t <;> simp [refMod, coreMemRefModule, Module.callSignature?] at hS)
    (by decide +kernel)

theorem validateFunction_increment (res : Fir.Wasm.Module)
    (ordinal amount : Nat) (check : Bool) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : ResidentReferenceCount.incrementFunction ordinal amount check = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hIncEq : ∀ (a0 : Nat),
      (a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold) →
      normRemapInstrs id (rrcIncrementBody a0) = normRemapInstrs id (rrcIncrementBody amount) := by
    intro a0 hIff
    by_cases hA : amount ≤ Concrete.stickyRefCountThreshold
    · have h0 : a0 ≤ Concrete.stickyRefCountThreshold := hIff.mpr hA
      simp only [rrcIncrementBody, h0, hA, ↓reduceIte, normRemapInstrs, normRemapInstr]
    · have h0 : ¬ a0 ≤ Concrete.stickyRefCountThreshold := fun hc => hA (hIff.mp hc)
      simp only [rrcIncrementBody, h0, hA, ↓reduceIte, normRemapInstrs, normRemapInstr]
  have hStep : ∀ (a0 : Nat),
      (a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold) →
      (match ResidentReferenceCount.incrementFunction 0 a0 check with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true →
      (match ResidentReferenceCount.incrementFunction 0 a0 check with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match ResidentReferenceCount.incrementFunction 0 a0 check with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro a0 hIff hChk hLD hLab
    unfold ResidentReferenceCount.incrementFunction at hFn hChk hLD hLab
    simp only [pure, Except.pure, Except.ok.injEq] at hFn hChk hLD hLab
    subst hFn
    exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
      (of_decide_eq_true hLD) (of_decide_eq_true hLab) rfl rfl
      (by
        simp only [rrcHeapBody, rrcAlignedHeapBody, rrcLiveHeapBody, normRemapInstrs_append,
          normRemapInstrs, normRemapInstr, hIncEq a0 hIff])
      (fun _ => hMem)
      (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
      (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
      hChk
  cases check <;> by_cases hLe : amount ≤ Concrete.stickyRefCountThreshold
  · exact hStep 0 ⟨fun _ => hLe, fun _ => by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) ⟨fun h => absurd h (by decide), fun h => absurd h hLe⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hStep 0 ⟨fun _ => hLe, fun _ => by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) ⟨fun h => absurd h (by decide), fun h => absurd h hLe⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem validateFunction_tagSetter (res : Fir.Wasm.Module)
    (ordinal tag : Nat) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : ResidentMutation.tagSetterFunction ordinal (.setTag tag) = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold ResidentMutation.tagSetterFunction at hFn
  simp only [RuntimeOp.abiWellFormed, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · simp [throw, throwThe, MonadExceptOf.throw] at hFn
  · simp only [Except.ok.injEq] at hFn
    subst hFn
    exact validateFunction_of_normRemap_none id coreMemRefModule res
      ({ name := ResidentMutation.tagSetterName 0
         params := #[(⟨`object⟩, .object)], results := #[]
         locals := #[(⟨`address⟩, .uint32), (⟨`savedScratch⟩, .uint32)]
         body := match ResidentMutation.tagSetterFunction 0 (.setTag 0) with | .ok f => f.body | .error _ => [] })
      _ (by decide +kernel) (by decide +kernel) rfl rfl rfl
      (fun _ => hMem)
      (fun idx k hG => False.elim (coreMemRefModule_no_globs idx k hG))
      (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
      (by decide +kernel)

theorem validateFunction_readProjection_obj (res : Fir.Wasm.Module)
    (idx : Nat) (kind : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rrObjectProjectionFn idx kind = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hStep : ∀ (k : AbiKind),
      (match rrObjectProjectionFn 0 k with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true →
      (match rrObjectProjectionFn 0 k with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rrObjectProjectionFn 0 k with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rrObjectProjectionFn idx k = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k hRef hLDB hLabB hK
    cases h0 : rrObjectProjectionFn 0 k with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rrObjectProjectionFn at h0 hK
        cases hN : ResidentRuntime.readProjectionName? (.objectProj 0 k) with
        | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h0
        | some n0 =>
            cases hN2 : ResidentRuntime.readProjectionName? (.objectProj idx k) with
            | none => simp [hN2, throw, throwThe, MonadExceptOf.throw] at hK
            | some n2 =>
                simp only [hN, Bind.bind, Except.bind, pure, Except.pure] at h0
                simp only [hN2, Bind.bind, Except.bind, pure, Except.pure] at hK
                cases hO0 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.objectSlotBytes * 0) with
                | error _ => rw [hO0] at h0; cases h0
                | ok o0 =>
                    cases hO2 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.objectSlotBytes * idx) with
                    | error _ => rw [hO2] at hK; cases hK
                    | ok o2 =>
                        rw [hO0] at h0; rw [hO2] at hK
                        simp only [Except.ok.injEq] at h0 hK
                        subst h0; subst hK
                        exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
                          (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl rfl (fun _ => hMem)
                          (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
                          (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
                          hRef
  cases kind with
  | object => exact hStep .object (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | tagged => exact hStep .tagged (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | tobject => exact hStep .tobject (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | erased => exact hStep .erased (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | _ => unfold rrObjectProjectionFn at hFn; cases hFn

theorem validateFunction_readProjection_scalar (res : Fir.Wasm.Module)
    (width byteOffset : Nat) (kind : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rrScalarProjectionFn width byteOffset kind = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hStep : ∀ (k : AbiKind),
      (match rrScalarProjectionFn 0 0 k with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true →
      (match rrScalarProjectionFn 0 0 k with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rrScalarProjectionFn 0 0 k with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rrScalarProjectionFn width byteOffset k = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k hRef hLDB hLabB hK
    cases h0 : rrScalarProjectionFn 0 0 k with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rrScalarProjectionFn at h0 hK
        cases hN : ResidentRuntime.readProjectionName? (.scalarProj 0 0 k) with
        | none => simp [hN, throw, throwThe, MonadExceptOf.throw] at h0
        | some n0 =>
            cases hN2 : ResidentRuntime.readProjectionName? (.scalarProj width byteOffset k) with
            | none => simp [hN2, throw, throwThe, MonadExceptOf.throw] at hK
            | some n2 =>
                simp only [hN, Bind.bind, Except.bind, pure, Except.pure] at h0
                simp only [hN2, Bind.bind, Except.bind, pure, Except.pure] at hK
                cases hO0 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.objectSlotBytes * 0 + 0) with
                | error _ => rw [hO0] at h0; cases h0
                | ok o0 =>
                    cases hO2 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.objectSlotBytes * width + byteOffset) with
                    | error _ => rw [hO2] at hK; cases hK
                    | ok o2 =>
                        rw [hO0] at h0; rw [hO2] at hK
                        simp only [Except.ok.injEq] at h0 hK
                        subst h0; subst hK
                        exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
                          (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl
                          (by cases k <;> rfl) (fun _ => hMem)
                          (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
                          (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
                          hRef
  cases kind with
  | uint8 => exact hStep .uint8 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint16 => exact hStep .uint16 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint32 => exact hStep .uint32 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint64 => exact hStep .uint64 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | usize => exact hStep .usize (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | float32 => exact hStep .float32 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | float => exact hStep .float (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | _ => unfold rrScalarProjectionFn at hFn; cases hFn

theorem validateFunction_readProjection_usize (res : Fir.Wasm.Module)
    (idx : Nat) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rrUsizeProjectionFn idx = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hRef : (match rrUsizeProjectionFn 0 with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true := by decide +kernel
  have hLDB : (match rrUsizeProjectionFn 0 with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true := by decide +kernel
  have hLabB : (match rrUsizeProjectionFn 0 with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true := by decide +kernel
  cases h0 : rrUsizeProjectionFn 0 with
  | error _ => simp [h0] at hRef
  | ok f0 =>
      rw [h0] at hRef hLDB hLabB
      unfold rrUsizeProjectionFn at h0 hFn
      simp only [ResidentRuntime.readProjectionName?, RuntimeOp.constructorAccess, Bind.bind, Except.bind, pure, Except.pure] at h0 hFn
      split at h0
      · cases h0
      · split at hFn
        · cases hFn
        · simp only [Except.ok.injEq] at h0 hFn
          subst h0; subst hFn
          exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
            (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl rfl (fun _ => hMem)
            (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
            (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
            hRef

theorem validateFunction_readProjection (res : Fir.Wasm.Module)
    (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rrReadProjectionFn op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  cases op with
  | objectProj idx kind => exact validateFunction_readProjection_obj res idx kind fn hMem hFn
  | usizeProj idx => exact validateFunction_readProjection_usize res idx fn hMem hFn
  | scalarProj width byteOffset kind => exact validateFunction_readProjection_scalar res width byteOffset kind fn hMem hFn
  | _ => unfold rrReadProjectionFn at hFn; cases hFn

theorem validateFunction_setter_obj (res : Fir.Wasm.Module)
    (ordinal idx : Nat) (field : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hWf : (RuntimeOp.objectSet idx field).abiWellFormed = true)
    (hFn : rmutObjectSetFn ordinal idx field = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hStep : ∀ (k : AbiKind),
      (match rmutObjectSetFn 0 0 k with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true →
      (match rmutObjectSetFn 0 0 k with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rmutObjectSetFn 0 0 k with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rmutObjectSetFn ordinal idx k = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k hRef hLDB hLabB hK
    cases h0 : rmutObjectSetFn 0 0 k with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rmutObjectSetFn at h0 hK
        simp only [Bind.bind, Except.bind, pure, Except.pure] at h0 hK
        split at h0
        · cases h0
        · split at h0
          · cases h0
          · split at hK
            · cases hK
            · split at hK
              · cases hK
              · simp only [Except.ok.injEq] at h0 hK
                subst h0; subst hK
                exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
                  (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl rfl (fun _ => hMem)
                  (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
                  (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
                  hRef
  cases field with
  | object => exact hStep .object (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | tagged => exact hStep .tagged (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | tobject => exact hStep .tobject (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | erased => exact hStep .erased (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | _ => simp [RuntimeOp.abiWellFormed, AbiKind.isObjectField] at hWf

theorem validateFunction_setter_scalar (res : Fir.Wasm.Module)
    (ordinal width byteOffset : Nat) (field : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rmutScalarSetFn ordinal width byteOffset field = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hStep : ∀ (k : AbiKind),
      (match rmutScalarSetFn 0 0 0 k with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true →
      (match rmutScalarSetFn 0 0 0 k with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rmutScalarSetFn 0 0 0 k with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rmutScalarSetFn ordinal width byteOffset k = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k hRef hLDB hLabB hK
    cases h0 : rmutScalarSetFn 0 0 0 k with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rmutScalarSetFn at h0 hK
        simp only [Bind.bind, Except.bind, pure, Except.pure] at h0 hK
        cases hS : rmutScalarBytes k with
        | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h0
        | some sb =>
            simp only [hS] at h0 hK
            split at h0
            · cases h0
            · split at h0
              · cases h0
              · split at h0
                · cases h0
                · split at hK
                  · cases hK
                  · split at hK
                    · cases hK
                    · split at hK
                      · cases hK
                      · cases hSt0 : rmutScalarStore k _ with
                        | error _ => rw [hSt0] at h0; cases h0
                        | ok st0 =>
                            cases hSt2 : rmutScalarStore k _ with
                            | error _ => rw [hSt2] at hK; cases hK
                            | ok st2 =>
                                rw [hSt0] at h0; rw [hSt2] at hK
                                simp only [Except.ok.injEq] at h0 hK
                                subst h0; subst hK
                                have hStEq : normRemapInstrs id st0 = normRemapInstrs id st2 := by
                                  cases k <;>
                                    (simp only [rmutScalarStore, pure, Except.pure, Except.ok.injEq,
                                      throw, throwThe, MonadExceptOf.throw] at hSt0 hSt2;
                                     try cases hSt0; try cases hSt2; rfl)
                                exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
                                  (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl
                                  (by simp only [rmutReqLiveCtor, rmutEqualsConst, normRemapInstrs_append,
                                        normRemapInstrs, normRemapInstr, hStEq])
                                  (fun _ => hMem)
                                  (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
                                  (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
                                  hRef
  cases field with
  | uint8 => exact hStep .uint8 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint16 => exact hStep .uint16 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint32 => exact hStep .uint32 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | uint64 => exact hStep .uint64 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | float32 => exact hStep .float32 (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | float => exact hStep .float (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | _ =>
      unfold rmutScalarSetFn at hFn
      cases hFn

theorem validateFunction_setter_usize (res : Fir.Wasm.Module)
    (ordinal idx : Nat) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : rmutUsizeSetFn ordinal idx = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hRef : (match rmutUsizeSetFn 0 0 with | .ok f => checkNoneOk coreMemRefModule f | .error _ => false) = true := by decide +kernel
  have hLDB : (match rmutUsizeSetFn 0 0 with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true := by decide +kernel
  have hLabB : (match rmutUsizeSetFn 0 0 with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true := by decide +kernel
  cases h0 : rmutUsizeSetFn 0 0 with
  | error _ => simp [h0] at hRef
  | ok f0 =>
      rw [h0] at hRef hLDB hLabB
      unfold rmutUsizeSetFn at h0 hFn
      simp only [Bind.bind, Except.bind, pure, Except.pure] at h0 hFn
      split at h0
      · cases h0
      · split at h0
        · cases h0
        · split at hFn
          · cases hFn
          · split at hFn
            · cases hFn
            · simp only [Except.ok.injEq] at h0 hFn
              subst h0; subst hFn
              exact validateFunction_of_normRemap_none id coreMemRefModule res _ _
                (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl rfl (fun _ => hMem)
                (fun i ki hG => False.elim (coreMemRefModule_no_globs i ki hG))
                (fun t s hS => False.elim (coreMemRefModule_no_calls t s hS))
                hRef

theorem validateFunction_setter (res : Fir.Wasm.Module)
    (ordinal : Nat) (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFn : ResidentMutation.setterFunction ordinal op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold ResidentMutation.setterFunction at hFn
  simp only [Bind.bind, Except.bind] at hFn
  cases hWf : op.abiWellFormed with
  | false => simp [hWf, throw, throwThe, MonadExceptOf.throw] at hFn
  | true =>
      rw [hWf] at hFn
      cases op with
      | objectSet idx field =>
          simp only [↓reduceIte] at hFn
          exact validateFunction_setter_obj res ordinal idx field fn hMem hWf hFn
      | usizeSet idx =>
          simp only [↓reduceIte] at hFn
          exact validateFunction_setter_usize res ordinal idx fn hMem hFn
      | scalarSet width byteOffset field =>
          simp only [↓reduceIte] at hFn
          exact validateFunction_setter_scalar res ordinal width byteOffset field fn hMem hFn
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at hFn

/-! ### Part 5.2b: Additional Kernel-Verified Fixed & Parameterized Core Helpers -/

/-- Helper to discharge `refMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s`
for any reference module with empty imports (`refMod.imports = #[]`). -/
theorem refMod_calls_of_fns (refMod res : Fir.Wasm.Module)
    (hNoImp : refMod.imports = #[])
    (hFns : ∀ f ∈ refMod.functions.toList,
      res.checkIndex.callSignature? (.declaration f.name) = some f.signature) :
    ∀ t s, refMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s := by
  intro t s hS
  cases t with
  | runtime _ => simp [Module.callSignature?, hNoImp] at hS
  | declaration nm =>
      simp only [Module.callSignature?, hNoImp, ← Array.find?_toList] at hS
      cases hF : refMod.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at hS
      | some g =>
          simp only [hF, Option.map_some] at hS
          have hMem := List.mem_of_find?_eq_some hF
          have hNm : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == nm) hF)
          subst hNm; rw [← Option.some.inj hS]
          exact hFns g hMem

/-- Minimal reference module with memory + `ResidentAllocator.allocateName`. -/
def allocRefModule : Fir.Wasm.Module := {
  coreMemRefModule with
  functions := #[ResidentAllocator.allocateFunction 0] }

theorem allocRefModule_no_globs (idx : Nat) (k : AbiKind)
    (hG : allocRefModule.globalKinds[idx]? = some k) : False := by
  simp [allocRefModule, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG

theorem allocRefModule_calls (res : Fir.Wasm.Module)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature) :
    ∀ t s, allocRefModule.callSignature? t = some s → res.checkIndex.callSignature? t = some s :=
  refMod_calls_of_fns allocRefModule res rfl fun f hf => by
    simp only [allocRefModule, List.toList_toArray, List.mem_singleton] at hf
    subst hf; exact hAlloc

/-- All 12 `ResidentScalarBox` runtime helpers validate in any module with memory and `fir_heap_alloc`. -/
theorem validateFunction_scalarBox (res : Fir.Wasm.Module)
    (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : rsbRuntimeFn op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hCheck : ∀ (f : Function),
      checkNoneOk allocRefModule f = true →
      decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup = true →
      decide ((collectLabels f.body).map (·.name)).Nodup = true →
      validateFunctionWithIndex res.checkIndex res f = .ok () := by
    intro f hC hLD hLab
    exact validateFunction_of_normRemap_none id allocRefModule res f f
      (of_decide_eq_true hLD) (of_decide_eq_true hLab) rfl rfl rfl (fun _ => hMem)
      (fun idx k hG => False.elim (allocRefModule_no_globs idx k hG))
      (allocRefModule_calls res hAlloc) hC
  cases op with
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        exact hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | unbox sk =>
      cases sk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        exact hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | _ => unfold rsbRuntimeFn at hFn; cases hFn

/-- All 4 `ResidentFloat` box/unbox helpers validate in any module with memory and `fir_heap_alloc`. -/
theorem validateFunction_floatBoxUnbox (res : Fir.Wasm.Module)
    (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hNotSproj : ∀ w o k, op ≠ .scalarProj w o k)
    (hFn : rfRuntimeFn op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hCheck : ∀ (f : Function),
      checkNoneOk allocRefModule f = true →
      decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup = true →
      decide ((collectLabels f.body).map (·.name)).Nodup = true →
      validateFunctionWithIndex res.checkIndex res f = .ok () := by
    intro f hC hLD hLab
    exact validateFunction_of_normRemap_none id allocRefModule res f f
      (of_decide_eq_true hLD) (of_decide_eq_true hLab) rfl rfl rfl (fun _ => hMem)
      (fun idx k hG => False.elim (allocRefModule_no_globs idx k hG))
      (allocRefModule_calls res hAlloc) hC
  cases op with
  | scalarProj w o k => exact absurd rfl (hNotSproj w o k)
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rfRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        exact hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | unbox sk =>
      cases sk <;>
        (unfold rfRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        exact hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | _ => unfold rfRuntimeFn at hFn; cases hFn

/-- `ResidentRelease.deleteWrapper ordinal recycle` validates in any module with memory,
`fir_release_header`, and (when `recycle = true`) `fir_heap_recycle`. -/
theorem validateFunction_deleteWrapper (res : Fir.Wasm.Module)
    (ordinal : Nat) (recycle : Bool)
    (hMem : res.memory.isSome = true)
    (hRelHdr : res.checkIndex.callSignature? (.declaration ResidentRelease.releaseHeaderName) =
      some ResidentRelease.releaseHeaderFunction.signature)
    (hRecycle : recycle = true →
      res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
      some (ResidentAllocator.recycleFunction 0).signature) :
    validateFunctionWithIndex res.checkIndex res (rrelDelWrapper ordinal recycle) = .ok () := by
  let refMod (r : Bool) : Fir.Wasm.Module := {
    coreMemRefModule with
    functions := if r then #[ResidentRelease.releaseHeaderFunction, ResidentAllocator.recycleFunction 0]
      else #[ResidentRelease.releaseHeaderFunction] }
  have hCheck : ∀ (r : Bool),
      (r = true → res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
        some (ResidentAllocator.recycleFunction 0).signature) →
      checkNoneOk (refMod r) (rrelDelWrapper 0 r) = true →
      decide ((((rrelDelWrapper 0 r).params ++ (rrelDelWrapper 0 r).locals).map (·.fst.name)).toList).Nodup = true →
      decide ((collectLabels (rrelDelWrapper 0 r).body).map (·.name)).Nodup = true →
      validateFunctionWithIndex res.checkIndex res (rrelDelWrapper ordinal r) = .ok () := by
    intro r hRec hC hLD hLab
    exact validateFunction_of_normRemap_none id (refMod r) res (rrelDelWrapper 0 r) (rrelDelWrapper ordinal r)
      (of_decide_eq_true hLD) (of_decide_eq_true hLab) rfl rfl rfl (fun _ => hMem)
      (fun idx k hG => by cases r <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
      (refMod_calls_of_fns (refMod r) res rfl fun f hf => by
        cases r with
        | false =>
            simp only [refMod, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.mem_singleton] at hf
            subst hf; exact hRelHdr
        | true =>
            simp only [refMod, ↓reduceIte, List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact hRelHdr
            · exact hRec rfl)
      hC
  cases recycle with
  | false => exact hCheck false hRecycle (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | true => exact hCheck true hRecycle (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `ResidentRuntime.closureProjectionFunction (mk gObj gRem) true index result recycle` validates
in any module with memory, `gObj` (`.tobject`), `gRem` (`.uint32`), and (when `recycle = true`)
`releasedBlockRecyclerName`. -/
theorem validateFunction_closureProjection (res : Fir.Wasm.Module)
    (gObj gRem index : Nat) (result : AbiKind) (recycle : Bool) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hG0 : res.globalKinds[gObj]? = some .tobject)
    (hG1 : res.globalKinds[gRem]? = some .uint32)
    (hRec : recycle = true →
      res.checkIndex.callSignature? (.declaration ResidentRuntime.releasedBlockRecyclerName) =
      some (ResidentAllocator.recycleFunction 0).signature)
    (hFn : rrClosureProjFn (rrClosureAppGlobalsMk gObj gRem) true index result recycle = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let refMod (r : Bool) : Fir.Wasm.Module := {
    coreMemRefModule with
    functions := if r then #[ResidentAllocator.recycleFunction 0] else #[]
    globals := #[{ kind := .tobject, init := .i32 0 }, { kind := .uint32, init := .i32 0 }] }
  let gMap : Nat → Nat := fun idx => if idx == 0 then gObj else gRem
  have hStep : ∀ (k : AbiKind) (r : Bool),
      (r = true → res.checkIndex.callSignature? (.declaration ResidentRuntime.releasedBlockRecyclerName) =
        some (ResidentAllocator.recycleFunction 0).signature) →
      (match rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 k r with | .ok f => checkNoneOk (refMod r) f | .error _ => false) = true →
      (match rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 k r with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 k r with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rrClosureProjFn (rrClosureAppGlobalsMk gObj gRem) true index k r = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k r hRecR hRef hLDB hLabB hK
    cases h0 : rrClosureProjFn (rrClosureAppGlobalsMk 0 1) true 0 k r with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rrClosureProjFn at h0 hK
        cases hN0 : ResidentRuntime.closureProjectionName? (.closureProj `resident (0 + 2) (0 + 1) 0 k) with
        | none => simp [hN0, throw, throwThe, MonadExceptOf.throw] at h0
        | some n0 =>
            cases hN2 : ResidentRuntime.closureProjectionName? (.closureProj `resident (index + 2) (index + 1) index k) with
            | none => simp [hN2, throw, throwThe, MonadExceptOf.throw] at hK
            | some n2 =>
                simp only [hN0, Bind.bind, Except.bind, pure, Except.pure] at h0
                simp only [hN2, Bind.bind, Except.bind, pure, Except.pure] at hK
                cases hO0 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.captureSlotBytes * 0) with
                | error _ => rw [hO0] at h0; cases h0
                | ok o0 =>
                    cases hO2 : rrCheckedProjOffset (Concrete.headerBytes + Concrete.captureSlotBytes * index) with
                    | error _ => rw [hO2] at hK; cases hK
                    | ok o2 =>
                        rw [hO0] at h0; rw [hO2] at hK
                        simp only [Except.ok.injEq] at h0 hK
                        subst h0; subst hK
                        exact validateFunction_of_normRemap_none gMap (refMod r) res _ _
                          (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl
                          (by cases k <;> cases r <;> rfl) (fun _ => hMem)
                          (fun idx ki hG => by
                            cases idx with
                            | zero =>
                                have hEq : ki = .tobject := by
                                  have hG' : .tobject = ki := by cases r <;> simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
                                  exact hG'.symm
                                subst hEq; simpa [gMap] using hG0
                            | succ n =>
                                cases n with
                                | zero =>
                                    have hEq : ki = .uint32 := by
                                      have hG' : .uint32 = ki := by cases r <;> simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
                                      exact hG'.symm
                                    subst hEq; simpa [gMap] using hG1
                                | succ _ =>
                                    cases r <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                          (refMod_calls_of_fns (refMod r) res rfl fun f hf => by
                            cases r with
                            | false => simp [refMod] at hf
                            | true =>
                                simp only [refMod, ↓reduceIte, List.toList_toArray, List.mem_singleton] at hf
                                subst hf; exact hRecR rfl)
                          hRef
  cases recycle with
  | false =>
      cases result with
      | object => exact hStep .object false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tagged => exact hStep .tagged false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tobject => exact hStep .tobject false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint8 => exact hStep .uint8 false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint16 => exact hStep .uint16 false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint32 => exact hStep .uint32 false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint64 => exact hStep .uint64 false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | usize => exact hStep .usize false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float32 => exact hStep .float32 false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float => exact hStep .float false hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | _ => unfold rrClosureProjFn at hFn; cases hFn
  | true =>
      cases result with
      | object => exact hStep .object true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tagged => exact hStep .tagged true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tobject => exact hStep .tobject true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint8 => exact hStep .uint8 true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint16 => exact hStep .uint16 true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint32 => exact hStep .uint32 true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint64 => exact hStep .uint64 true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | usize => exact hStep .usize true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float32 => exact hStep .float32 true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float => exact hStep .float true hRec (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | _ => unfold rrClosureProjFn at hFn; cases hFn

/-- `ResidentRuntime.closureMatchFunction dispatch true op` validates in any module with
memory and `fir_take_closure_application : (#[.tobject] -> #[])`. -/
theorem validateFunction_closureMatch (res : Fir.Wasm.Module)
    (dispatch : Array Name) (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hTake : res.checkIndex.callSignature? (.declaration rrTakeClosureAppName) =
      some { params := #[.tobject], results := #[] })
    (hFn : rrClosureMatchFn dispatch true op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let takeStub : Function := {
    name := rrTakeClosureAppName
    params := #[(⟨`object⟩, .tobject)]
    results := #[]
    locals := #[]
    body := [.ret] }
  let refMod : Fir.Wasm.Module := { coreMemRefModule with functions := #[takeStub] }
  have hRefOk : (match rrClosureMatchFn #[`f] true (.closureMatches `f 1 0) with
      | .ok f => checkNoneOk refMod f | .error _ => false) = true := by decide +kernel
  have hLD : (match rrClosureMatchFn #[`f] true (.closureMatches `f 1 0) with
      | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true := by decide +kernel
  have hLab : (match rrClosureMatchFn #[`f] true (.closureMatches `f 1 0) with
      | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true := by decide +kernel
  cases h0 : rrClosureMatchFn #[`f] true (.closureMatches `f 1 0) with
  | error _ => simp [h0] at hRefOk
  | ok f0 =>
      rw [h0] at hRefOk hLD hLab
      unfold rrClosureMatchFn at h0 hFn
      simp only [Bind.bind, Except.bind, pure, Except.pure] at h0 hFn
      cases hC0 : ResidentRuntime.closureMatchCoordinate? #[`f] (.closureMatches `f 1 0) with
      | none => simp [hC0, RuntimeOp.closureTarget?] at h0
      | some c0 =>
          cases hC2 : ResidentRuntime.closureMatchCoordinate? dispatch op with
          | none =>
              rw [hC2] at hFn
              cases hTgt : op.closureTarget? <;> simp [hTgt, throw, throwThe, MonadExceptOf.throw] at hFn
          | some c2 =>
              cases hN0 : ResidentRuntime.closureMatchName? #[`f] (.closureMatches `f 1 0) with
              | none => simp [hC0, hN0] at h0
              | some n0 =>
                  cases hN2 : ResidentRuntime.closureMatchName? dispatch op with
                  | none => simp [hC2, hN2] at hFn
                  | some n2 =>
                      simp only [hC0, hN0] at h0; simp only [hC2, hN2] at hFn
                      split at h0
                      · cases h0
                      · split at h0
                        · cases h0
                        · split at h0
                          · cases h0
                          · split at hFn
                            · cases hFn
                            · split at hFn
                              · cases hFn
                              · split at hFn
                                · cases hFn
                                · simp only [Except.ok.injEq] at h0 hFn
                                  subst h0; subst hFn
                                  exact validateFunction_of_normRemap_none id refMod res _ _
                                    (of_decide_eq_true hLD) (of_decide_eq_true hLab) rfl rfl rfl
                                    (fun _ => hMem)
                                    (fun idx k hG => by simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                                    (refMod_calls_of_fns refMod res rfl fun f hf => by
                                      simp only [refMod, List.mem_singleton] at hf
                                      subst hf; simpa [takeStub, Function.signature] using hTake)
                                    hRefOk

/-- `ResidentCache.cacheSetFunction ordinal op persistentFloorIndex` validates in any
module with memory, (if `value.isObjectLike`) `fir_mark_persistent`, and (if `persistentFloorIndex = some idx`)
`fir_heap_frontier` and `res.globalKinds[idx]? = some .uint32`. -/
theorem validateFunction_cacheSet (res : Fir.Wasm.Module)
    (ordinal : Nat) (initName : Name) (value : AbiKind) (floorIdx? : Option Nat) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hFlObj : floorIdx?.isSome = true → value.isObjectLike = true)
    (hMark : value.isObjectLike = true →
      res.checkIndex.callSignature? (.declaration rcaMarkPersistentName) =
      some { params := #[.tobject], results := #[] })
    (hFloor : ∀ idx, floorIdx? = some idx →
      res.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
        some (ResidentAllocator.frontierFunction 0).signature ∧
      res.globalKinds[idx]? = some .uint32)
    (hFn : rcaCacheSetFn ordinal (.cacheSet initName value) floorIdx? = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let markStub : Function := {
    name := rcaMarkPersistentName
    params := #[(⟨`object⟩, .tobject)], results := #[], locals := #[], body := [.ret] }
  let refMod (hasMark hasFloor : Bool) : Fir.Wasm.Module := {
    coreMemRefModule with
    functions := (if hasMark then #[markStub] else #[]) ++
      (if hasFloor then #[ResidentAllocator.frontierFunction 0] else #[])
    globals := if hasFloor then #[{ kind := .uint32, init := .i32 0 }] else #[] }
  have hStep : ∀ (k : AbiKind) (hasFloor : Bool) (fl? : Option Nat),
      fl?.isSome = hasFloor →
      (hasFloor = true → k.isObjectLike = true) →
      (k.isObjectLike = true →
        res.checkIndex.callSignature? (.declaration rcaMarkPersistentName) =
        some { params := #[.tobject], results := #[] }) →
      (∀ idx, fl? = some idx →
        res.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
          some (ResidentAllocator.frontierFunction 0).signature ∧
        res.globalKinds[idx]? = some .uint32) →
      (match rcaCacheSetFn 0 (.cacheSet `i k) (if hasFloor then some 0 else none) with | .ok f => checkNoneOk (refMod k.isObjectLike hasFloor) f | .error _ => false) = true →
      (match rcaCacheSetFn 0 (.cacheSet `i k) (if hasFloor then some 0 else none) with | .ok f => decide (((f.params ++ f.locals).map (·.fst.name)).toList).Nodup | .error _ => false) = true →
      (match rcaCacheSetFn 0 (.cacheSet `i k) (if hasFloor then some 0 else none) with | .ok f => decide ((collectLabels f.body).map (·.name)).Nodup | .error _ => false) = true →
      rcaCacheSetFn ordinal (.cacheSet initName k) fl? = .ok fn →
      validateFunctionWithIndex res.checkIndex res fn = .ok () := by
    intro k hasFloor fl? hHas hFlO hMk hFl hRef hLDB hLabB hK
    let gMap : Nat → Nat := fun _ => fl?.getD 0
    cases h0 : rcaCacheSetFn 0 (.cacheSet `i k) (if hasFloor then some 0 else none) with
    | error _ => simp [h0] at hRef
    | ok f0 =>
        rw [h0] at hRef hLDB hLabB
        unfold rcaCacheSetFn at h0 hK
        cases hWf : (RuntimeOp.cacheSet `i k).abiWellFormed with
        | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h0
        | true =>
            have hWf2 : (RuntimeOp.cacheSet initName k).abiWellFormed = true := hWf
            simp only [hWf, hWf2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h0 hK
            subst h0; subst hK
            cases fl? with
            | none =>
                cases hHas
                exact validateFunction_of_normRemap_none gMap (refMod k.isObjectLike false) res _ _
                  (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl (by cases k <;> rfl)
                  (fun _ => hMem)
                  (fun idx ki hG => by cases k.isObjectLike <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                  (refMod_calls_of_fns (refMod k.isObjectLike false) res rfl fun f hf => by
                    cases hObj : k.isObjectLike with
                    | false => simp [refMod, hObj] at hf
                    | true =>
                        simp only [refMod, hObj, ↓reduceIte, Bool.false_eq_true, Array.append_empty,
                          List.toList_toArray, List.mem_singleton] at hf
                        subst hf; simpa [markStub, Function.signature] using hMk hObj)
                  hRef
            | some fidx =>
                cases hHas
                exact validateFunction_of_normRemap_none gMap (refMod k.isObjectLike true) res _ _
                  (of_decide_eq_true hLDB) (of_decide_eq_true hLabB) rfl rfl (by cases k <;> rfl)
                  (fun _ => hMem)
                  (fun idx ki hG => by
                    cases idx with
                    | zero =>
                        have hEq : ki = .uint32 := by
                          have hG' : .uint32 = ki := by cases k.isObjectLike <;> simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
                          exact hG'.symm
                        subst hEq; simpa [gMap] using (hFl fidx rfl).2
                    | succ _ =>
                        cases k.isObjectLike <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
                  (refMod_calls_of_fns (refMod k.isObjectLike true) res rfl fun f hf => by
                    have hObj : k.isObjectLike = true := hFlO rfl
                    simp only [refMod, hObj, ↓reduceIte, Array.toList_append,
                      List.mem_append, List.mem_singleton] at hf
                    rcases hf with rfl | rfl
                    · simpa [markStub, Function.signature] using hMk hObj
                    · exact (hFl fidx rfl).1)
                  hRef
  cases floorIdx? with
  | none =>
      cases value with
      | object => exact hStep .object false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tagged => exact hStep .tagged false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tobject => exact hStep .tobject false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint8 => exact hStep .uint8 false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint16 => exact hStep .uint16 false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint32 => exact hStep .uint32 false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | uint64 => exact hStep .uint64 false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | usize => exact hStep .usize false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float32 => exact hStep .float32 false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | float => exact hStep .float false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | erased => unfold rcaCacheSetFn at hFn; simp [RuntimeOp.abiWellFormed, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
      | reuseToken => exact hStep .reuseToken false none rfl (by intro h; cases h) hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
  | some fidx =>
      cases value with
      | object => exact hStep .object true (some fidx) rfl hFlObj hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tagged => exact hStep .tagged true (some fidx) rfl hFlObj hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | tobject => exact hStep .tobject true (some fidx) rfl hFlObj hMark hFloor (by decide +kernel) (by decide +kernel) (by decide +kernel) hFn
      | _ => have := hFlObj rfl; simp [AbiKind.isObjectLike] at this

/-! ### Part 5.2c: Dynamic-List & Descriptor-Indexed Core Helper Validators -/

/-- Boolean reflection of `checkInstructions (plainCheckContext m fn) st xs = .ok { fallthrough := ft, branches := [] }`. -/
def checkFlowOk (m : Fir.Wasm.Module) (fn : Function)
    (st : Option OperandStack) (xs : List Instruction) (ft : Option OperandStack) : Bool :=
  match checkInstructions (plainCheckContext m fn) st xs with
  | .ok { fallthrough := f, branches := [] } => f == ft
  | _ => false

theorem checkInstructions_of_checkFlowOk (m : Fir.Wasm.Module) (fn : Function)
    (st : Option OperandStack) (xs : List Instruction) (ft : Option OperandStack)
    (h : checkFlowOk m fn st xs ft = true) :
    checkInstructions (plainCheckContext m fn) st xs =
      .ok { fallthrough := ft, branches := [] } := by
  unfold checkFlowOk at h
  cases hC : checkInstructions (plainCheckContext m fn) st xs with
  | error _ => rw [hC] at h; cases h
  | ok fl =>
      rw [hC] at h
      cases fl with
      | mk f br =>
          cases br with
          | cons _ _ => cases h
          | nil =>
              have hEq : f = ft := beq_iff_eq.mp h
              rw [hEq]

theorem ci_i32Load_u32 {ctx : CheckContext} {xs : OperandStack} {a rk : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : a.valueType = .i32) (hrk : rk.valueType = .i32) :
    checkInstruction ctx (some (xs ++ [a])) (.i32Load rk off) =
      .ok { fallthrough := some (xs ++ [rk]), branches := [] } := by
  have hNE : (xs ++ [a]).isEmpty = false := by cases xs <;> rfl
  have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
  simp [checkInstruction, checkLoadPhysical, hMem, hrk, ha, hI32, hNE,
    Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

theorem ci_i32Store_u32 {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (hk : k.valueType = .i32) :
    checkInstruction ctx (some (xs ++ [.uint32, k])) (.i32Store k off) =
      .ok { fallthrough := some xs, branches := [] } := by
  have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
  have hPop : popKinds ctx.function.name (xs ++ [.uint32, k]) [.uint32, k] = .ok xs := by
    unfold popKinds
    have hNLt : ¬ (xs.length + 2 < 2) := by omega
    have hM : stackMatches [.uint32, k] [.uint32, k] = true := by cases k <;> rfl
    simp [hNLt, hM, pure, Except.pure]
  simp [checkInstruction, checkStorePhysical, hMem, hk, hI32, hPop,
    Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

theorem ci_i32Store8_u8 {ctx : CheckContext} {xs : OperandStack} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) :
    checkInstruction ctx (some (xs ++ [.uint32, .uint8])) (.i32Store8 .uint8 off) =
      .ok { fallthrough := some xs, branches := [] } := by
  have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
  have hM : stackMatches [.uint32, .uint8] [.uint32, .uint8] = true := rfl
  have hPop : popKinds ctx.function.name (xs ++ [.uint32, .uint8]) [.uint32, .uint8] = .ok xs := by
    unfold popKinds
    have hNLt : ¬ (xs.length + 2 < 2) := by omega
    simp [hNLt, hM, pure, Except.pure]
  simp [checkInstruction, checkStorePhysical, hMem, AbiKind.valueType, hI32, hPop,
    Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

theorem ci_i64Store_u64 {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (hk : k.valueType = .i64) :
    checkInstruction ctx (some (xs ++ [.uint32, k])) (.i64Store k off) =
      .ok { fallthrough := some xs, branches := [] } := by
  have hI64 : (ValueType.i64 == ValueType.i64) = true := rfl
  have hPop : popKinds ctx.function.name (xs ++ [.uint32, k]) [.uint32, k] = .ok xs := by
    unfold popKinds
    have hNLt : ¬ (xs.length + 2 < 2) := by omega
    have hM : stackMatches [.uint32, k] [.uint32, k] = true := by cases k <;> rfl
    simp [hNLt, hM, pure, Except.pure]
  simp [checkInstruction, checkStorePhysical, hMem, hk, hI64, hPop,
    Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

theorem ci_i32Eq_same {ctx : CheckContext} {xs : OperandStack} {k : AbiKind}
    (hk : k.valueType = .i32) :
    checkInstruction ctx (some (xs ++ [k, k])) .i32Eq =
      .ok { fallthrough := some (xs ++ [.uint32]), branches := [] } := by
  have hNLt : ¬ (xs.length + 2 < 2) := by omega
  have hRef : k.refines k = true := by cases k <;> rfl
  have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
  simp [checkInstruction, Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind,
    pure, Except.pure, hNLt, hk, hRef, hI32]

theorem ci_call_exact {ctx : CheckContext} {xs : OperandStack} {t : CallTarget} {sig : Signature}
    (hCall : ctx.callSignature? t = some sig) :
    checkInstruction ctx (some (xs ++ sig.params.toList)) (.call t) =
      .ok { fallthrough := some (xs ++ sig.results.toList), branches := [] } := by
  have hPop : popKinds ctx.function.name (xs ++ sig.params.toList) sig.params.toList = .ok xs := by
    unfold popKinds
    have hNLt : ¬ (xs.length + sig.params.size < sig.params.size) := by omega
    have hSm : stackMatches sig.params.toList sig.params.toList = true := by
      have hEq := stackEquivalent_refl sig.params.toList
      simp only [stackEquivalent, Bool.and_self] at hEq; exact hEq
    simp [hNLt, hSm, pure, Except.pure]
  simp [checkInstruction, hCall, hPop, Option.mapM, Functor.map, Except.map,
    Bind.bind, Except.bind, pure, Except.pure]

theorem ci_i32Load_u32_0 {ctx : CheckContext} {ak rk : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : ak.valueType = .i32) (hrk : rk.valueType = .i32) :
    checkInstruction ctx (some [ak]) (.i32Load rk off) =
      .ok { fallthrough := some [rk], branches := [] } :=
  ci_i32Load_u32 (xs := []) hMem ha hrk

theorem ci_i32Store_u32_0 {ctx : CheckContext} {k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (hk : k.valueType = .i32) :
    checkInstruction ctx (some [.uint32, k]) (.i32Store k off) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_i32Store_u32 (xs := []) hMem hk

theorem ci_i64Store_u64_0 {ctx : CheckContext} {k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (hk : k.valueType = .i64) :
    checkInstruction ctx (some [.uint32, k]) (.i64Store k off) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_i64Store_u64 (xs := []) hMem hk

theorem ci_i32Eq_same_0 {ctx : CheckContext} {k : AbiKind}
    (hk : k.valueType = .i32) :
    checkInstruction ctx (some [k, k]) .i32Eq =
      .ok { fallthrough := some [.uint32], branches := [] } :=
  ci_i32Eq_same (xs := []) hk

theorem ci_call_exact_0 {ctx : CheckContext} {t : CallTarget} {sig : Signature}
    (hCall : ctx.callSignature? t = some sig) :
    checkInstruction ctx (some sig.params.toList) (.call t) =
      .ok { fallthrough := some sig.results.toList, branches := [] } :=
  ci_call_exact (xs := []) hCall

theorem ci_localSet_0 {ctx : CheckContext} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some [k]) (.localSet v) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_localSet (xs := []) hv

theorem ci_i32Store8_u8_0 {ctx : CheckContext} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) :
    checkInstruction ctx (some [.uint32, .uint8]) (.i32Store8 .uint8 off) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_i32Store8_u8 (xs := []) hMem

theorem ci_ret1_0 {ctx : CheckContext} {k : AbiKind}
    (hRes : ctx.function.results = #[k]) :
    checkInstruction ctx (some [k]) .ret =
      .ok { fallthrough := none, branches := [] } :=
  ci_ret1 (k := k) hRes

theorem ci_call_1_1 {ctx : CheckContext} {t : CallTarget} {p0 r0 : AbiKind}
    (hCall : ctx.callSignature? t = some { params := #[p0], results := #[r0] }) :
    checkInstruction ctx (some [p0]) (.call t) =
      .ok { fallthrough := some [r0], branches := [] } :=
  ci_call_exact (xs := []) (sig := { params := #[p0], results := #[r0] }) hCall

theorem ci_call_1_0 {ctx : CheckContext} {t : CallTarget} {p0 : AbiKind}
    (hCall : ctx.callSignature? t = some { params := #[p0], results := #[] }) :
    checkInstruction ctx (some [p0]) (.call t) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_call_exact (xs := []) (sig := { params := #[p0], results := #[] }) hCall

theorem ci_call_2_0 {ctx : CheckContext} {t : CallTarget} {p0 p1 : AbiKind}
    (hCall : ctx.callSignature? t = some { params := #[p0, p1], results := #[] }) :
    checkInstruction ctx (some [p0, p1]) (.call t) =
      .ok { fallthrough := some [], branches := [] } :=
  ci_call_exact (xs := []) (sig := { params := #[p0, p1], results := #[] }) hCall

theorem ci_store32_const (ctx : CheckContext) (addr : FVarId) (v off : UInt32)
    (hMem : ctx.module.memory.isSome = true) (hAddr : ctx.localKind? addr = some .uint32) :
    checkInstructions ctx (some []) [.localGet addr, .i32Const .uint32 v, .i32Store .uint32 off] =
      .ok { fallthrough := some [], branches := [] } := by
  rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Store_u32_0 hMem rfl]; rfl

/-- Helper: if two lists of instructions have identical `checkInstructions` results at `some []`,
replacing the then-branch or else-branch of an `ifElse` at `some [.uint32]` yields the same result. -/
theorem ci_ifElse_congr_then {ctx : CheckContext} {t1 t2 e : List Instruction}
    (hEq : checkInstructions ctx (some []) t1 = checkInstructions ctx (some []) t2) :
    checkInstruction ctx (some [.uint32]) (.ifElse t1 e) =
      checkInstruction ctx (some [.uint32]) (.ifElse t2 e) := by
  have hPop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
  simp only [checkInstruction, Option.mapM, Functor.map, Except.map, hPop, Bind.bind, Except.bind, hEq]

theorem ci_ifElse_congr_else {ctx : CheckContext} {t e1 e2 : List Instruction}
    (hEq : checkInstructions ctx (some []) e1 = checkInstructions ctx (some []) e2) :
    checkInstruction ctx (some [.uint32]) (.ifElse t e1) =
      checkInstruction ctx (some [.uint32]) (.ifElse t e2) := by
  have hPop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
  simp only [checkInstruction, Option.mapM, Functor.map, Except.map, hPop, Bind.bind, Except.bind, hEq]

theorem ci_append_congr_right {ctx : CheckContext} {st st' : Option OperandStack}
    {p q1 q2 : List Instruction}
    (hp : checkInstructions ctx st p = .ok { fallthrough := st', branches := [] })
    (hq : checkInstructions ctx st' q1 = checkInstructions ctx st' q2) :
    checkInstructions ctx st (p ++ q1) = checkInstructions ctx st (p ++ q2) := by
  cases hQ : checkInstructions ctx st' q1 with
  | ok fq =>
      have hQ2 : checkInstructions ctx st' q2 = .ok fq := by rw [← hq, hQ]
      cases fq with
      | mk ft br =>
          have h1 : ∀ (a b : List Instruction) (s0 s1 : Option OperandStack) (f2 : Flow),
              checkInstructions ctx s0 a = .ok { fallthrough := s1, branches := [] } →
              checkInstructions ctx s1 b = .ok f2 →
              checkInstructions ctx s0 (a ++ b) = .ok f2 := by
            intro a
            induction a with
            | nil =>
                intro b s0 s1 f2 ha hb
                simp only [checkInstructions_nil, Except.ok.injEq, Flow.mk.injEq] at ha
                rw [List.nil_append, ha.1]; exact hb
            | cons x xs ih =>
                intro b s0 s1 f2 ha hb
                rw [List.cons_append, checkInstructions_cons]
                rw [checkInstructions_cons] at ha
                cases h1 : checkInstruction ctx s0 x with
                | error _ => simp [h1, Bind.bind, Except.bind] at ha
                | ok fx =>
                    simp only [h1, Bind.bind, Except.bind] at ha ⊢
                    cases h2 : checkInstructions ctx fx.fallthrough xs with
                    | error _ => simp [h2] at ha
                    | ok fxs =>
                        simp only [h2, pure, Except.pure, Except.ok.injEq, Flow.mk.injEq] at ha
                        have ⟨hb1, hb2⟩ := List.append_eq_nil_iff.mp ha.2
                        have hxsOk : checkInstructions ctx fx.fallthrough xs = .ok { fallthrough := s1, branches := [] } := by
                          rw [h2]; cases fxs; simp_all
                        rw [ih b fx.fallthrough s1 f2 hxsOk hb]
                        simp [hb1, pure, Except.pure]
          rw [h1 p q1 st st' _ hp hQ, h1 p q2 st st' _ hp hQ2]
  | error err =>
      have hQ2 : checkInstructions ctx st' q2 = .error err := by rw [← hq, hQ]
      have hErr : ∀ (a b : List Instruction) (s0 s1 : Option OperandStack),
          checkInstructions ctx s0 a = .ok { fallthrough := s1, branches := [] } →
          checkInstructions ctx s1 b = .error err →
          checkInstructions ctx s0 (a ++ b) = .error err := by
        intro a
        induction a with
        | nil =>
            intro b s0 s1 ha hb
            simp only [checkInstructions_nil, Except.ok.injEq, Flow.mk.injEq] at ha
            rw [List.nil_append, ha.1]; exact hb
        | cons x xs ih =>
            intro b s0 s1 ha hb
            rw [List.cons_append, checkInstructions_cons]
            rw [checkInstructions_cons] at ha
            cases h1 : checkInstruction ctx s0 x with
            | error _ => simp [h1, Bind.bind, Except.bind] at ha
            | ok fx =>
                simp only [h1, Bind.bind, Except.bind] at ha ⊢
                cases h2 : checkInstructions ctx fx.fallthrough xs with
                | error _ => simp [h2] at ha
                | ok fxs =>
                    simp only [h2, pure, Except.pure, Except.ok.injEq, Flow.mk.injEq] at ha
                    have ⟨_, hb2⟩ := List.append_eq_nil_iff.mp ha.2
                    have hxsOk : checkInstructions ctx fx.fallthrough xs = .ok { fallthrough := s1, branches := [] } := by
                      rw [h2]; cases fxs; simp_all
                    rw [ih b fx.fallthrough s1 hxsOk hb]
      rw [hErr p q1 st st' hp hQ, hErr p q2 st st' hp hQ2]

theorem collectLabels_append (a b : List Instruction) :
    collectLabels (a ++ b) = collectLabels a ++ collectLabels b := by
  simp [collectLabels_eq_flatMap]

theorem collectLabels_nil : collectLabels [] = [] := by
  simp [collectLabels_eq_flatMap]

theorem collectLabels_cons (x : Instruction) (xs : List Instruction) :
    collectLabels (x :: xs) = collectLabelsInstruction x ++ collectLabels xs := by
  simp [collectLabels_eq_flatMap]

theorem collectLabels_nil_of_flatMap {α : Type} {xs : List α} {f : α → List Instruction}
    (h : ∀ x ∈ xs, collectLabels (f x) = []) : collectLabels (xs.flatMap f) = [] := by
  induction xs with
  | nil => simp [collectLabels_eq_flatMap]
  | cons a tl ih =>
      rw [List.flatMap_cons, collectLabels_append, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      rfl

theorem firstDuplicateIndexed?_empty_fvar :
    firstDuplicateIndexed? (#[] : Array FVarId) = none := by decide +kernel

theorem list_nodup_map_inj {α β : Type} {f : α → β} (hf : Function.Injective f)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
      simp only [List.nodup_cons] at h
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨fun ⟨b, hb, hEq⟩ => h.1 (hf hEq ▸ hb), ih h.2⟩

theorem nat_toString_injective : Function.Injective (fun n : Nat => toString n) :=
  fun _ _ h => nat_toString_inj h

theorem findLocalKind?_of_mem_nodup {l : LocalKinds} {v : FVarId} {k : AbiKind}
    (hNd : (l.map (·.fst.name)).Nodup) (hMem : (v, k) ∈ l) :
    findLocalKind? l v = some k := by
  induction l with
  | nil => cases hMem
  | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNd
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp [findLocalKind?]
      · have hNe : a.fst.name ≠ v.name := fun hEq =>
          hNd.1 (hEq.symm ▸ List.mem_map.mpr ⟨(v, k), hTl, rfl⟩)
        simp only [findLocalKind?, beq_eq_false_iff_ne.mpr hNe]
        exact ih hNd.2 hTl

/-- `ResidentConstructor.constructorFunction ordinal op` validates in any module with
memory and `fir_heap_alloc`. -/
theorem validateFunction_constructor (res : Fir.Wasm.Module)
    (ordinal : Nat) (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : ResidentConstructor.constructorFunction ordinal op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  cases op with
  | allocCtor info fields result =>
      unfold ResidentConstructor.constructorFunction at hFn
      cases hWf : (RuntimeOp.allocCtor info fields result).abiWellFormed with
      | false => simp [hWf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
      | true =>
          have hResObj : result.isObjectLike = true := by
            have hW := hWf
            simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true] at hW
            have hRef := hW.2
            unfold constructorKind at hRef
            split at hRef <;> cases result <;> simp [AbiKind.refines, AbiKind.isObjectLike] at hRef ⊢
          have hFieldsObj : ∀ k ∈ fields.toList, k.isObjectField = true := by
            have hW := hWf
            simp only [RuntimeOp.abiWellFormed, Bool.and_eq_true, Array.all_eq_true] at hW
            intro k hk
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
            exact hW.1.2 i (by simpa using hi)
          have hResI32 : result.valueType = .i32 := by cases result <;> simp [AbiKind.isObjectLike] at hResObj ⊢; all_goals rfl
          have hFieldNameNodup : (((fields.mapIdx fun i k => (rctorFieldId i, k)).map (·.fst.name)).toList).Nodup := by
            have hEq : ((fields.mapIdx fun i k => (rctorFieldId i, k)).map (·.fst.name)).toList =
                (List.range fields.size).map (fun i => Name.mkSimple s!"field_{i}") := by
              apply List.ext_getElem (by simp)
              intro i h1 h2
              simp [rctorFieldId]
            rw [hEq]
            exact list_nodup_map_inj (fun a b hab => by
              have hS : s!"field_{a}" = s!"field_{b}" := by
                have := congrArg (fun n => match n with | Name.str _ s => s | _ => "") hab
                simpa [Name.mkSimple] using this
              have hS2 : toString a = toString b := by
                have hL : ("field_".toList ++ (toString a).toList) = ("field_".toList ++ (toString b).toList) := by
                  simpa [String.toList_append] using congrArg String.toList hS
                have := List.append_cancel_left hL
                exact String.toList_injective this
              exact nat_toString_injective hS2) List.nodup_range
          have hAddrNotField : rctorAddressLocal.name ∉ ((fields.mapIdx fun i k => (rctorFieldId i, k)).map (·.fst.name)).toList := by
            intro hM
            simp only [Array.toList_map, List.mem_map] at hM
            obtain ⟨p, hp, hEq⟩ := hM
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
            simp only [Array.getElem_toList, Array.getElem_mapIdx, rctorAddressLocal, rctorFieldId, Name.mkSimple] at hEq
            have hS : s!"field_{i}" = "address" := by
              have := congrArg (fun n => match n with | Name.str _ s => s | _ => "") hEq
              simpa using this
            have hHead := congrArg (fun s => s.toList.head?) hS
            have hFL : ("field_" ++ toString i).toList.head? = some 'f' := by
              rw [String.toList_append]; rfl
            rw [show s!"field_{i}" = "field_" ++ toString i from rfl, hFL] at hHead
            simp at hHead
          simp only [hWf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
          split at hFn
          · -- empty immediate constructor
            by_cases hCidx : info.cidx ≤ Concrete.maxImmediatePayload
            · simp only [hCidx, ↓reduceIte] at hFn
              cases hW : rctorCheckedWord "immediate constructor tag" (info.cidx * 2 + 1) with
              | error _ => rw [hW] at hFn; cases hFn
              | ok enc =>
                  rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                  have hLD : firstDuplicateIndexed? ((fields.mapIdx fun i k => (rctorFieldId i, k)).map (·.fst)) = none :=
                    fvar_firstDup_none _ (by simpa [Array.map_map, Function.comp_def] using hFieldNameNodup)
                  unfold validateFunctionWithIndex
                  simp only [Bind.bind, Except.bind, Array.append_empty, hLD, collectLabels_eq_flatMap, collectLabelsInstruction,
                    List.flatMap_cons, List.flatMap_nil, List.append_nil, firstDuplicateIndexed?_empty_fvar]
                  rw [checkInstructions_cons, ci_i32Const (xs := []) hResI32]; simp only [List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_ret1_0 (k := result) rfl]; dsimp only [Bind.bind, Except.bind]
                  rw [checkInstructions_nil]; rfl
            · simp [hCidx, throw, throwThe, MonadExceptOf.throw] at hFn
          · -- heap-allocated constructor
            cases hW1 : rctorCheckedWord "constructor allocation bytes" (Concrete.ConstructorLayout.ofInfo info).allocationBytes with
            | error _ => rw [hW1] at hFn; cases hFn
            | ok allocB =>
                rw [hW1] at hFn; dsimp only at hFn
                cases hW2 : rctorCheckedWord "constructor tag" info.cidx with
                | error _ => rw [hW2] at hFn; cases hFn
                | ok _ =>
                    rw [hW2] at hFn; dsimp only at hFn
                    cases hW3 : rctorCheckedWord "constructor object-field count" info.size with
                    | error _ => rw [hW3] at hFn; cases hFn
                    | ok _ =>
                        rw [hW3] at hFn; dsimp only at hFn
                        cases hW4 : rctorCheckedWord "constructor usize-field count" info.usize with
                        | error _ => rw [hW4] at hFn; cases hFn
                        | ok _ =>
                            rw [hW4] at hFn; dsimp only at hFn
                            cases hW5 : rctorCheckedWord "constructor scalar byte count" info.ssize with
                            | error _ => rw [hW5] at hFn; cases hFn
                            | ok _ =>
                                rw [hW5] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                                let fnC : Function := {
                                  name := ResidentConstructor.constructorName ordinal
                                  params := fields.mapIdx fun index kind => (rctorFieldId index, kind)
                                  results := #[result]
                                  locals := #[(rctorAddressLocal, .uint32)]
                                  body := [.i32Const .uint32 allocB,
                                    .call (.declaration ResidentAllocator.allocateName),
                                    .localSet rctorAddressLocal] ++
                                    rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info) ++
                                    rctorHeaderStores info allocB ++
                                    rctorFieldStores fields ++
                                    rctorTypedAddrRes result }
                                change validateFunctionWithIndex res.checkIndex res fnC = .ok ()
                                have hLDNodup : (((fnC.params ++ fnC.locals).map (·.fst.name)).toList).Nodup := by
                                  simp only [fnC, Array.toList_map, Array.toList_append, List.map_append,
                                    List.map_cons, List.map_nil]
                                  exact List.nodup_append.mpr ⟨by simpa [Array.toList_map] using hFieldNameNodup,
                                    by simp,
                                    fun x hx y hy => by
                                      simp only [List.mem_singleton] at hy; subst hy
                                      intro hEq; rw [hEq] at hx
                                      exact hAddrNotField (by simpa [Array.toList_map] using hx)⟩
                                have hLD : firstDuplicateIndexed? ((fnC.params ++ fnC.locals).map (·.fst)) = none :=
                                  fvar_firstDup_none _ (by simpa [Array.map_map, Function.comp_def] using hLDNodup)
                                have hLabNil : collectLabels fnC.body = [] := by
                                  simp only [fnC, collectLabels_append]
                                  have h1 : collectLabels [.i32Const .uint32 allocB,
                                    .call (.declaration ResidentAllocator.allocateName),
                                    .localSet rctorAddressLocal] = [] := by simp [collectLabels_eq_flatMap, collectLabelsInstruction]
                                  have h2 : collectLabels (rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info)) = [] :=
                                    collectLabels_nil_of_flatMap fun _ _ => by
                                      simp [rctorStore32, collectLabels_eq_flatMap, collectLabelsInstruction]
                                  have h3 : collectLabels (rctorHeaderStores info allocB) = [] := by
                                    simp [rctorHeaderStores, rctorStore32, collectLabels_eq_flatMap, collectLabelsInstruction]
                                  have h4 : collectLabels (rctorFieldStores fields) = [] :=
                                    collectLabels_nil_of_flatMap fun _ _ => by
                                      simp [rctorStore32, collectLabels_eq_flatMap, collectLabelsInstruction]
                                  have h5 : collectLabels (rctorTypedAddrRes result) = [] := by
                                    simp [rctorTypedAddrRes, collectLabels_eq_flatMap, collectLabelsInstruction]
                                  simp [h1, h2, h3, h4, h5]
                                let ctx := validationContext res.checkIndex res fnC
                                have hLocEq : ∀ v, ctx.localKind? v = findLocalKind? (fnC.params ++ fnC.locals).toList v :=
                                  validationContext_localKind?_of_nodup res.checkIndex res fnC hLD
                                have hAddrLoc : ctx.localKind? rctorAddressLocal = some .uint32 := by
                                  rw [hLocEq]
                                  exact findLocalKind?_of_mem_nodup (by simpa [Array.toList_map] using hLDNodup) (by simp [fnC])
                                have hFieldLoc : ∀ (i : Nat) (hi : i < fields.size),
                                    ctx.localKind? (rctorFieldId i) = some fields[i] := by
                                  intro i hi
                                  rw [hLocEq]
                                  have hIn : (rctorFieldId i, fields[i]) ∈ (fnC.params ++ fnC.locals).toList := by
                                    simp only [fnC, Array.toList_append, List.mem_append]
                                    left
                                    exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩
                                  exact findLocalKind?_of_mem_nodup (by simpa [Array.toList_map] using hLDNodup) hIn
                                have hAllocC : ctx.callSignature? (.declaration ResidentAllocator.allocateName) =
                                    some { params := #[.uint32], results := #[.uint32] } := by
                                  simpa [ctx, validationContext, CheckContext.callSignature?, ResidentAllocator.allocateFunction,
                                    Function.signature] using hAlloc
                                have hMemC : ctx.module.memory.isSome = true := hMem
                                have hPre : checkInstructions ctx (some []) [.i32Const .uint32 allocB,
                                    .call (.declaration ResidentAllocator.allocateName), .localSet rctorAddressLocal] =
                                    .ok { fallthrough := some [], branches := [] } := by
                                  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
                                  rw [checkInstructions_cons, ci_call_1_1 hAllocC]; simp only [Bind.bind, Except.bind]
                                  rw [checkInstructions_cons, ci_localSet_0 hAddrLoc]; rfl
                                have hZero : checkInstructions ctx (some [])
                                    (rctorZeroUnwritten (Concrete.ConstructorLayout.ofInfo info)) =
                                    .ok { fallthrough := some [], branches := [] } :=
                                  ci_flatMap_empty fun _ _ => ci_store32_const ctx rctorAddressLocal 0 _ hMemC hAddrLoc
                                have hHdr : checkInstructions ctx (some []) (rctorHeaderStores info allocB) =
                                    .ok { fallthrough := some [], branches := [] } := by
                                  unfold rctorHeaderStores rctorStore32
                                  have hSt : ∀ v off,
                                      checkInstructions ctx (some [])
                                        ([.localGet rctorAddressLocal] ++ [.i32Const .uint32 v] ++ [.i32Store .uint32 off]) =
                                        .ok { fallthrough := some [], branches := [] } :=
                                    fun v off => ci_store32_const ctx rctorAddressLocal v off hMemC hAddrLoc
                                  exact ci_append (ci_append (ci_append (ci_append (ci_append (ci_append (ci_append
                                    (hSt _ _) (hSt _ _)) (hSt _ _)) (hSt _ _)) (hSt _ _)) (hSt _ _)) (hSt _ _)) (hSt _ _)
                                have hFlds : checkInstructions ctx (some []) (rctorFieldStores fields) =
                                    .ok { fallthrough := some [], branches := [] } := by
                                  refine ci_flatMap_empty fun p hp => ?_
                                  obtain ⟨k, i⟩ := p
                                  have hZip := List.mem_zipIdx hp
                                  have hi : i < fields.size := by simpa using hZip.2.1
                                  have hkEq : k = fields[i] := by simpa using hZip.2.2
                                  subst hkEq
                                  have hkI32 : fields[i].valueType = .i32 := by
                                    have hObj := hFieldsObj fields[i] (Array.getElem_mem_toList hi)
                                    cases hFi : fields[i] <;> simp [hFi, AbiKind.isObjectField] at hObj ⊢; all_goals rfl
                                  dsimp only [rctorStore32, List.cons_append, List.nil_append]
                                  rw [checkInstructions_cons, ci_localGet (xs := []) hAddrLoc]; simp only [List.nil_append, Bind.bind, Except.bind]
                                  rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) (hFieldLoc i hi)]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                                  rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC hkI32]; rfl
                                have hRet : checkInstructions ctx (some []) (rctorTypedAddrRes result) =
                                    .ok { fallthrough := none, branches := [] } := by
                                  unfold rctorTypedAddrRes
                                  have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
                                  have hI64 : (ValueType.i64 == ValueType.i64) = true := rfl
                                  rw [checkInstructions_cons, ci_localGet (xs := []) hAddrLoc]; simp only [List.nil_append, Bind.bind, Except.bind]
                                  rw [checkInstructions_cons]
                                  have hExt : checkInstruction ctx (some [.uint32]) (.i64ExtendI32U .uint64) =
                                      .ok { fallthrough := some [.uint64], branches := [] } := by
                                    simp [checkInstruction, checkUnaryPhysical, AbiKind.valueType, hI32, hI64,
                                      Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                                  rw [hExt]; dsimp only [Bind.bind, Except.bind]
                                  rw [checkInstructions_cons]
                                  have hWrp : checkInstruction ctx (some [.uint64]) (.i32WrapI64 result) =
                                      .ok { fallthrough := some [result], branches := [] } := by
                                    cases result <;> simp [AbiKind.isObjectLike] at hResObj <;>
                                      simp [checkInstruction, checkUnaryPhysical, AbiKind.valueType, hI32, hI64,
                                        Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                                  rw [hWrp]; dsimp only [Bind.bind, Except.bind]
                                  rw [checkInstructions_cons, ci_ret1 (k := result) rfl]; rfl
                                have hBody : checkInstructions ctx (some []) fnC.body =
                                    .ok { fallthrough := none, branches := [] } :=
                                  ci_append (ci_append (ci_append (ci_append hPre hZero) hHdr) hFlds) hRet
                                unfold validateFunctionWithIndex
                                simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
                                change (do let flow ← checkInstructions ctx (some []) fnC.body; _) = .ok ()
                                rw [hBody]; rfl
  | _ => unfold ResidentConstructor.constructorFunction at hFn; cases hFn

theorem rlit_retag_ok (res : Fir.Wasm.Module)
    (hMem : res.memory.isSome = true)
    (rk : AbiKind) (rI32 : rk.valueType = .i32) (fnL : Function)
    (hRes : fnL.results = #[rk])
    (hAddr : (validationContext res.checkIndex res fnL).localKind? rlitAddressLocal = some .uint32)
    (hSav : (validationContext res.checkIndex res fnL).localKind? rlitSavedScratchLocal = some .uint32)
    (hResL : (validationContext res.checkIndex res fnL).localKind? rlitResultLocal = some rk) :
    checkInstructions (validationContext res.checkIndex res fnL) (some []) (rlitRetagAddr rk) =
      .ok { fallthrough := none, branches := [] } := by
  let ctx := validationContext res.checkIndex res fnL
  have hMemC : ctx.module.memory.isSome = true := hMem
  unfold rlitRetagAddr
  change checkInstructions ctx (some []) _ = _
  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rfl]; simp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_localSet_0 hSav]; dsimp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) hAddr]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC rfl]; dsimp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rI32]; simp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_localSet_0 hResL]; dsimp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) hSav]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC rfl]; dsimp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_localGet (xs := []) hResL]; simp only [List.nil_append, Bind.bind, Except.bind]
  rw [checkInstructions_cons, ci_ret1_0 (k := rk) hRes]; rfl

theorem validateFunction_literal_nat (res : Fir.Wasm.Module)
    (name : Name) (val : Nat) (result : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : rlitNaturalFn name val result = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold rlitNaturalFn at hFn
  cases hNat : ResidentLiteral.isNaturalLiteral (.literal (.nat val) result) with
  | false =>
      simp only [hNat, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
      cases hFn
  | true =>
      have hResI32 : result.valueType = .i32 := by
        cases result <;> simp [ResidentLiteral.isNaturalLiteral, ResidentLiteral.isImmediateNatural,
          ResidentLiteral.isBigNatural] at hNat ⊢; all_goals rfl
      simp only [hNat, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
      split at hFn
      · cases hW : rlitCheckedWord .immediate (val * 2 + 1) with
        | error _ => rw [hW] at hFn; cases hFn
        | ok enc =>
            rw [hW] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
            unfold validateFunctionWithIndex
            simp only [Bind.bind, Except.bind, Array.append_empty, Array.map_empty,
              firstDuplicateIndexed?_empty_fvar, collectLabels_eq_flatMap, collectLabelsInstruction,
              List.flatMap_cons, List.flatMap_nil, List.append_nil]
            rw [checkInstructions_cons, ci_i32Const (xs := []) hResI32]; simp only [List.nil_append, Bind.bind, Except.bind]
            rw [checkInstructions_cons, ci_ret1_0 (k := result) rfl]; dsimp only [Bind.bind, Except.bind]
            rw [checkInstructions_nil]; rfl
      · cases hW1 : rlitCheckedWord .naturalLimbs (Concrete.naturalLimbs val).length with
        | error _ => rw [hW1] at hFn; cases hFn
        | ok limbCount =>
            rw [hW1] at hFn; dsimp only at hFn
            cases hW2 : rlitCheckedWord .naturalBytes
                (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) with
            | error _ => rw [hW2] at hFn; cases hFn
            | ok allocB =>
                rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
                let fnN : Function := {
                  name := name
                  params := #[]
                  results := #[result]
                  locals := #[(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)]
                  body := [.i32Const .uint32 allocB,
                      .call (.declaration ResidentAllocator.allocateName),
                      .localSet rlitAddressLocal] ++
                    rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length)) ++
                    rlitStore32 [.i32Const .uint32 Concrete.ObjectKind.natural.code] (UInt32.ofNat Concrete.headerKindOffset) ++
                    rlitStore32 [.i32Const .uint32 Concrete.liveFlag] (UInt32.ofNat Concrete.headerFlagsOffset) ++
                    rlitStore32 [.i32Const .uint32 1] (UInt32.ofNat Concrete.headerRefCountOffset) ++
                    rlitStore32 [.i32Const .uint32 allocB] (UInt32.ofNat Concrete.headerAllocationBytesOffset) ++
                    rlitStore32 [.i32Const .uint32 Concrete.bigNaturalMarker] (UInt32.ofNat Concrete.headerAux0Offset) ++
                    rlitStore32 [.i32Const .uint32 limbCount] (UInt32.ofNat Concrete.headerAux1Offset) ++
                    rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux2Offset) ++
                    rlitStore32 [.i32Const .uint32 0] (UInt32.ofNat Concrete.headerAux3Offset) ++
                    ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) => [
                      .localGet rlitAddressLocal, .i64Const .uint64 limb,
                      .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]) ++
                    rlitRetagAddr result }
                change validateFunctionWithIndex res.checkIndex res fnN = .ok ()
                have hLD : firstDuplicateIndexed? ((fnN.params ++ fnN.locals).map (·.fst)) = none :=
                  fvar_firstDup_none _ (by simp [fnN, rlitAddressLocal, rlitSavedScratchLocal, rlitResultLocal])
                have hLabNil : collectLabels fnN.body = [] := by
                  simp only [fnN, collectLabels_append]
                  have h1 : collectLabels (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length))) = [] :=
                    collectLabels_nil_of_flatMap fun _ _ => by simp [rlitStore32, collectLabels_eq_flatMap, collectLabelsInstruction]
                  have h2 : collectLabels ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) => [
                    .localGet rlitAddressLocal, .i64Const .uint64 limb,
                    .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]) = [] :=
                    collectLabels_nil_of_flatMap fun _ _ => by simp [collectLabels_eq_flatMap, collectLabelsInstruction]
                  simp only [h1, h2, rlitStore32, rlitRetagAddr, collectLabels_append,
                    collectLabels_cons, collectLabels_nil, collectLabelsInstruction, List.append_nil]
                let ctx := validationContext res.checkIndex res fnN
                have hLocEq := validationContext_localKind?_of_nodup res.checkIndex res fnN hLD
                have hAddr : ctx.localKind? rlitAddressLocal = some .uint32 := by
                  rw [hLocEq]
                  change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitAddressLocal = some .uint32
                  simp [findLocalKind?]
                have hSav : ctx.localKind? rlitSavedScratchLocal = some .uint32 := by
                  rw [hLocEq]
                  change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitSavedScratchLocal = some .uint32
                  simp [findLocalKind?, rlitAddressLocal, rlitSavedScratchLocal]
                have hResL : ctx.localKind? rlitResultLocal = some result := by
                  rw [hLocEq]
                  change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitResultLocal = some result
                  simp [findLocalKind?, rlitAddressLocal, rlitSavedScratchLocal, rlitResultLocal]
                have hAllocC : ctx.callSignature? (.declaration ResidentAllocator.allocateName) =
                    some { params := #[.uint32], results := #[.uint32] } := by
                  simpa [ctx, validationContext, CheckContext.callSignature?, ResidentAllocator.allocateFunction,
                    Function.signature] using hAlloc
                have hMemC : ctx.module.memory.isSome = true := hMem
                have hPre : checkInstructions ctx (some []) [.i32Const .uint32 allocB,
                    .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] =
                    .ok { fallthrough := some [], branches := [] } := by
                  rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_call_1_1 hAllocC]; simp only [Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_localSet_0 hAddr]; rfl
                have hZero : checkInstructions ctx (some [])
                    (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + Concrete.naturalLimbBytes * (Concrete.naturalLimbs val).length))) =
                    .ok { fallthrough := some [], branches := [] } :=
                  ci_flatMap_empty fun _ _ => ci_store32_const ctx rlitAddressLocal 0 _ hMemC hAddr
                have hLimbs : checkInstructions ctx (some []) ((Concrete.naturalLimbs val).zipIdx.flatMap fun (limb, index) => [
                    .localGet rlitAddressLocal, .i64Const .uint64 limb,
                    .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.naturalLimbBytes * index))]) =
                    .ok { fallthrough := some [], branches := [] } :=
                  ci_flatMap_empty fun p _ => by
                    obtain ⟨limb, idx⟩ := p; dsimp only
                    rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_i64Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_i64Store_u64_0 hMemC rfl]; rfl
                have hRet := rlit_retag_ok res hMem result hResI32 fnN rfl hAddr hSav hResL
                have hBody : checkInstructions ctx (some []) fnN.body = .ok { fallthrough := none, branches := [] } := by
                  simp only [fnN]
                  repeat apply ci_append
                  · exact hPre
                  · exact hZero
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr
                  · exact hLimbs
                  · exact hRet
                unfold validateFunctionWithIndex
                simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
                change (do let flow ← checkInstructions ctx (some []) fnN.body; _) = .ok ()
                rw [hBody]; rfl

theorem validateFunction_literal_str (res : Fir.Wasm.Module)
    (name : Name) (val : String) (result : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : rlitStringFn name val result = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold rlitStringFn at hFn
  cases hRes : (result == .object || result == .tobject) with
  | false => simp [hRes, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
  | true =>
      have hResI32 : result.valueType = .i32 := by cases result <;> simp at hRes ⊢; all_goals rfl
      simp only [hRes, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hFn
      cases hW1 : rlitCheckedByteCount val.toUTF8.data.toList.length with
      | error _ => rw [hW1] at hFn; cases hFn
      | ok byteCount =>
          rw [hW1] at hFn; dsimp only at hFn
          cases hW2 : rlitCheckedWord .stringAllocation
              (Concrete.align8 (Concrete.headerBytes + val.toUTF8.data.toList.length)) with
          | error _ => rw [hW2] at hFn; cases hFn
          | ok allocB =>
              rw [hW2] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
              let fnS : Function := {
                name := name
                params := #[]
                results := #[result]
                locals := #[(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)]
                body := [.i32Const .uint32 allocB,
                    .call (.declaration ResidentAllocator.allocateName),
                    .localSet rlitAddressLocal] ++
                  rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + val.toUTF8.data.toList.length)) ++
                  rlitStringHeaderStores allocB byteCount ++
                  rlitStringByteStores val.toUTF8.data.toList ++
                  rlitRetagAddr result }
              change validateFunctionWithIndex res.checkIndex res fnS = .ok ()
              have hLD : firstDuplicateIndexed? ((fnS.params ++ fnS.locals).map (·.fst)) = none :=
                fvar_firstDup_none _ (by simp [fnS, rlitAddressLocal, rlitSavedScratchLocal, rlitResultLocal])
              have hLabNil : collectLabels fnS.body = [] := by
                simp only [fnS, collectLabels_append]
                have h1 : collectLabels (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + val.toUTF8.data.toList.length))) = [] :=
                  collectLabels_nil_of_flatMap fun _ _ => by simp [rlitStore32, collectLabels_eq_flatMap, collectLabelsInstruction]
                have h2 : collectLabels (rlitStringByteStores val.toUTF8.data.toList) = [] :=
                  collectLabels_nil_of_flatMap fun _ _ => by simp [collectLabels_eq_flatMap, collectLabelsInstruction]
                simp only [h1, h2, rlitStringHeaderStores, rlitStore32, rlitRetagAddr,
                  collectLabels_append, collectLabels_cons, collectLabels_nil, collectLabelsInstruction, List.append_nil]
              let ctx := validationContext res.checkIndex res fnS
              have hLocEq := validationContext_localKind?_of_nodup res.checkIndex res fnS hLD
              have hAddr : ctx.localKind? rlitAddressLocal = some .uint32 := by
                rw [hLocEq]
                change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitAddressLocal = some .uint32
                simp [findLocalKind?]
              have hSav : ctx.localKind? rlitSavedScratchLocal = some .uint32 := by
                rw [hLocEq]
                change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitSavedScratchLocal = some .uint32
                simp [findLocalKind?, rlitAddressLocal, rlitSavedScratchLocal]
              have hResL : ctx.localKind? rlitResultLocal = some result := by
                rw [hLocEq]
                change findLocalKind? [(rlitAddressLocal, .uint32), (rlitSavedScratchLocal, .uint32), (rlitResultLocal, result)] rlitResultLocal = some result
                simp [findLocalKind?, rlitAddressLocal, rlitSavedScratchLocal, rlitResultLocal]
              have hAllocC : ctx.callSignature? (.declaration ResidentAllocator.allocateName) =
                  some { params := #[.uint32], results := #[.uint32] } := by
                simpa [ctx, validationContext, CheckContext.callSignature?, ResidentAllocator.allocateFunction,
                  Function.signature] using hAlloc
              have hMemC : ctx.module.memory.isSome = true := hMem
              have hPre : checkInstructions ctx (some []) [.i32Const .uint32 allocB,
                  .call (.declaration ResidentAllocator.allocateName), .localSet rlitAddressLocal] =
                  .ok { fallthrough := some [], branches := [] } := by
                rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
                rw [checkInstructions_cons, ci_call_1_1 hAllocC]; simp only [Bind.bind, Except.bind]
                rw [checkInstructions_cons, ci_localSet_0 hAddr]; rfl
              have hZero : checkInstructions ctx (some [])
                  (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + val.toUTF8.data.toList.length))) =
                  .ok { fallthrough := some [], branches := [] } :=
                ci_flatMap_empty fun _ _ => ci_store32_const ctx rlitAddressLocal 0 _ hMemC hAddr
              have hHdr : checkInstructions ctx (some []) (rlitStringHeaderStores allocB byteCount) =
                  .ok { fallthrough := some [], branches := [] } := by
                unfold rlitStringHeaderStores
                exact ci_append (ci_append (ci_append (ci_append (ci_append (ci_append (ci_append
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr)
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr))
                  (ci_store32_const ctx rlitAddressLocal _ _ hMemC hAddr)
              have hBytes : checkInstructions ctx (some []) (rlitStringByteStores val.toUTF8.data.toList) =
                  .ok { fallthrough := some [], branches := [] } :=
                ci_flatMap_empty fun p _ => by
                  obtain ⟨b, idx⟩ := p; dsimp only
                  rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_i32Store8_u8_0 hMemC]; rfl
              have hRet := rlit_retag_ok res hMem result hResI32 fnS rfl hAddr hSav hResL
              have hBody : checkInstructions ctx (some []) fnS.body = .ok { fallthrough := none, branches := [] } :=
                ci_append (ci_append (ci_append (ci_append hPre hZero) hHdr) hBytes) hRet
              unfold validateFunctionWithIndex
              simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
              change (do let flow ← checkInstructions ctx (some []) fnS.body; _) = .ok ()
              rw [hBody]; rfl

/-- `ResidentLiteral.literalFunction ordinal op` validates in any module with
memory and `fir_heap_alloc`. -/
theorem validateFunction_literal (res : Fir.Wasm.Module)
    (ordinal : Nat) (op : RuntimeOp) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : ResidentLiteral.literalFunction ordinal op = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold ResidentLiteral.literalFunction at hFn
  cases hWf : op.abiWellFormed with
  | false =>
      simp only [hWf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
      cases hFn
  | true =>
      simp only [hWf, ↓reduceIte] at hFn
      cases op with
      | literal lit result =>
          cases lit with
          | nat val => exact validateFunction_literal_nat res (ResidentLiteral.naturalName ordinal) val result fn hMem hAlloc hFn
          | str val => exact validateFunction_literal_str res (ResidentLiteral.stringName ordinal) val result fn hMem hAlloc hFn
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hFn
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at hFn

/-- `ResidentClosureAllocation.partialApplicationFunction` validates in any module with
memory and `fir_heap_alloc`. -/
theorem validateFunction_partialApplication (res : Fir.Wasm.Module)
    (descriptorIndices : Std.HashMap (Array AbiKind) Nat) (ordinal : Nat)
    (fields : Array AbiKind) (result : AbiKind) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hFn : ResidentClosureAllocation.partialApplicationFunction descriptorIndices ordinal fields result = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  have hCapNameNodup : (((fields.mapIdx fun i k => (ResidentClosureAllocation.captureId i, k)).map (·.fst.name)).toList).Nodup := by
    have hEq : ((fields.mapIdx fun i k => (ResidentClosureAllocation.captureId i, k)).map (·.fst.name)).toList =
        (List.range fields.size).map (fun i => Name.mkSimple s!"capture_{i}") := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [ResidentClosureAllocation.captureId]
    rw [hEq]
    exact list_nodup_map_inj (fun a b hab => by
      have hS : s!"capture_{a}" = s!"capture_{b}" := by
        have := congrArg (fun n => match n with | Name.str _ s => s | _ => "") hab
        simpa [Name.mkSimple] using this
      have hS2 : toString a = toString b := by
        have hL : ("capture_".toList ++ (toString a).toList) = ("capture_".toList ++ (toString b).toList) := by
          simpa [String.toList_append] using congrArg String.toList hS
        exact String.toList_injective (List.append_cancel_left hL)
      exact nat_toString_injective hS2) List.nodup_range
  have hNotCap : ∀ (s : String), s.toList.head? ≠ some 'c' →
      Name.mkSimple s ∉ ((fields.mapIdx fun i k => (ResidentClosureAllocation.captureId i, k)).map (·.fst.name)).toList := by
    intro s hHead hM
    simp only [Array.toList_map, List.mem_map] at hM
    obtain ⟨p, hp, hEq⟩ := hM
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [Array.getElem_toList, Array.getElem_mapIdx, ResidentClosureAllocation.captureId, Name.mkSimple] at hEq
    have hEqS : s!"capture_{i}" = s := by
      have := congrArg (fun n => match n with | Name.str _ str => str | _ => "") hEq
      simpa using this
    have hH := congrArg (fun str => str.toList.head?) hEqS
    have hCL : ("capture_" ++ toString i).toList.head? = some 'c' := by
      rw [String.toList_append]; rfl
    rw [show s!"capture_{i}" = "capture_" ++ toString i from rfl, hCL] at hH
    exact hHead hH.symm
  have hResObj : result.isObjectLike = true := by
    cases hR : result.isObjectLike with
    | true => rfl
    | false =>
        unfold ResidentClosureAllocation.partialApplicationFunction rcaPapFnForKey at hFn
        simp [hR, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
  have hResI32 : result.valueType = .i32 := by cases result <;> simp [AbiKind.isObjectLike] at hResObj ⊢; all_goals rfl
  obtain ⟨descIdx, hDesc, hDescB, hFixB, hExtB, stores, hStores, hFnEq⟩ :
      ∃ descIdx, descriptorIndices[fields]? = some descIdx ∧
        descIdx < UInt32.size ∧ fields.size < UInt32.size ∧
        (Concrete.ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size ∧
        ∃ stores, ResidentClosureAllocation.captureStores fields = .ok stores ∧
          ResidentClosureAllocation.partialApplicationFunction descriptorIndices ordinal fields result = .ok {
            name := ResidentClosureAllocation.partialApplicationName ordinal
            params := fields.mapIdx (fun index kind => (ResidentClosureAllocation.captureId index, kind)) ++ #[
              (ResidentClosureAllocation.targetIdLocal, .uint32), (ResidentClosureAllocation.arityLocal, .uint32)]
            results := #[result]
            locals := #[(ResidentClosureAllocation.addressLocal, .uint32)]
            body := [
              .i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
              .call (.declaration ResidentAllocator.allocateName),
              .localSet ResidentClosureAllocation.addressLocal] ++
              ResidentClosureAllocation.zeroUnwrittenBytes fields ++
              ResidentClosureAllocation.headerStores (UInt32.ofNat fields.size) (UInt32.ofNat descIdx)
                (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes) ++
              stores ++ ResidentClosureAllocation.typedAddressResult result } := by
    have hStoresOk : ∃ stores, ResidentClosureAllocation.captureStores fields = .ok stores := by
      have hAll : ∀ l : List (AbiKind × Nat),
          ∃ ss, l.mapM (fun (k, i) => ResidentClosureAllocation.captureStore k i) = .ok ss := by
        intro l; induction l with
        | nil => exact ⟨[], rfl⟩
        | cons p tl ih =>
            obtain ⟨k, i⟩ := p
            obtain ⟨ss, hss⟩ := ih
            rw [List.mapM_cons]; dsimp only
            rw [ResidentClosureAllocation.captureStore_eq k i]
            simp [Bind.bind, Except.bind, pure, Except.pure, hss]
      obtain ⟨ss, hss⟩ := hAll fields.toList.zipIdx
      refine ⟨ss.flatten, ?_⟩
      rw [ResidentClosureAllocation.captureStores_eq, hss]; rfl
    obtain ⟨stores, hStores⟩ := hStoresOk
    have hFnCopy := hFn
    unfold ResidentClosureAllocation.partialApplicationFunction rcaPapFnForKey at hFnCopy
    simp only [hResObj, ↓reduceIte, Bind.bind, Except.bind] at hFnCopy
    cases hGet : descriptorIndices.get? fields with
    | none => rw [hGet] at hFnCopy; cases hFnCopy
    | some descIdx =>
        rw [hGet] at hFnCopy
        unfold rcaCheckedWord at hFnCopy
        by_cases h1 : descIdx < UInt32.size
        · simp only [h1, ↓reduceIte, pure, Except.pure] at hFnCopy
          by_cases h2 : fields.size < UInt32.size
          · simp only [h2, ↓reduceIte] at hFnCopy
            by_cases h3 : (Concrete.ClosureLayout.ofCaptures fields).allocationBytes < UInt32.size
            · have hD : descriptorIndices[fields]? = some descIdx := by simpa [Std.HashMap.get?_eq_getElem?] using hGet
              exact ⟨descIdx, hD, h1, h2, h3, stores, hStores,
                ResidentClosureAllocation.partialApplicationFunction_eq_ok descriptorIndices ordinal fields result descIdx stores
                  hResObj hD h1 h2 h3 hStores⟩
            · simp only [h3, ↓reduceIte] at hFnCopy; cases hFnCopy
          · simp only [h2, ↓reduceIte] at hFnCopy; cases hFnCopy
        · simp only [h1, ↓reduceIte] at hFnCopy; cases hFnCopy
  rw [hFnEq] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
  let fnP : Function := {
    name := ResidentClosureAllocation.partialApplicationName ordinal
    params := fields.mapIdx (fun index kind => (ResidentClosureAllocation.captureId index, kind)) ++ #[
      (ResidentClosureAllocation.targetIdLocal, .uint32), (ResidentClosureAllocation.arityLocal, .uint32)]
    results := #[result]
    locals := #[(ResidentClosureAllocation.addressLocal, .uint32)]
    body := [
      .i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
      .call (.declaration ResidentAllocator.allocateName),
      .localSet ResidentClosureAllocation.addressLocal] ++
      ResidentClosureAllocation.zeroUnwrittenBytes fields ++
      ResidentClosureAllocation.headerStores (UInt32.ofNat fields.size) (UInt32.ofNat descIdx)
        (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes) ++
      stores ++ ResidentClosureAllocation.typedAddressResult result }
  change validateFunctionWithIndex res.checkIndex res fnP = .ok ()
  have hStoresFlat : stores = fields.toList.zipIdx.flatMap (fun (k, i) =>
      match k.valueType with
      | .i32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
          .i32Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
      | .i64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
          .i64Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
      | .f32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
          .i32ReinterpretF32 .uint32, .i32Store .uint32 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
      | .f64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
          .i64ReinterpretF64 .uint64, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]) := by
    have hMapM : ∀ (l : List (AbiKind × Nat)),
        l.mapM (fun (k, i) => ResidentClosureAllocation.captureStore k i) =
          .ok (l.map fun (k, i) => match k.valueType with
            | .i32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
                .i32Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
            | .i64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
                .i64Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
            | .f32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
                .i32ReinterpretF32 .uint32, .i32Store .uint32 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
            | .f64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
                .i64ReinterpretF64 .uint64, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]) := by
      intro l; induction l with
      | nil => rfl
      | cons p tl ih =>
          obtain ⟨k, i⟩ := p
          rw [List.mapM_cons]; dsimp only
          rw [ResidentClosureAllocation.captureStore_eq k i, ih]; rfl
    rw [ResidentClosureAllocation.captureStores_eq, hMapM] at hStores
    simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hStores
    rw [← hStores]; rfl
  have hLDNodup : (((fnP.params ++ fnP.locals).map (·.fst.name)).toList).Nodup := by
    simp only [fnP, Array.toList_map, Array.toList_append, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    apply List.nodup_append.mpr
    refine ⟨by simpa [Array.toList_map] using hCapNameNodup, by decide +kernel, fun x hx y hy => ?_⟩
    simp only [ResidentClosureAllocation.targetIdLocal, ResidentClosureAllocation.arityLocal,
      ResidentClosureAllocation.addressLocal, List.mem_cons, List.not_mem_nil, or_false] at hy
    intro hEq; rw [hEq] at hx
    have hx' : y ∈ ((fields.mapIdx fun i k => (ResidentClosureAllocation.captureId i, k)).map (·.fst.name)).toList := by
      simpa [Array.toList_map] using hx
    rcases hy with rfl | rfl | rfl
    · exact hNotCap "targetId" (by decide) hx'
    · exact hNotCap "arity" (by decide) hx'
    · exact hNotCap "address" (by decide) hx'
  have hLD : firstDuplicateIndexed? ((fnP.params ++ fnP.locals).map (·.fst)) = none :=
    fvar_firstDup_none _ (by simpa [Array.map_map, Function.comp_def] using hLDNodup)
  have hLabNil : collectLabels fnP.body = [] := by
    simp only [fnP, collectLabels_append,
      ResidentClosureAllocation.headerStores_eq, ResidentClosureAllocation.typedAddressResult_eq, hStoresFlat]
    have h1 : collectLabels (ResidentClosureAllocation.zeroUnwrittenBytes fields) = [] := by
      rw [ResidentClosureAllocation.zeroUnwrittenBytes_eq]
      exact collectLabels_nil_of_flatMap fun p _ => by
        obtain ⟨k, i⟩ := p; dsimp only; cases k.valueType <;> simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    have h2 : collectLabels (fields.toList.zipIdx.flatMap fun (k, i) =>
        match k.valueType with
        | .i32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
            .i32Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
        | .i64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
            .i64Store k (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
        | .f32 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
            .i32ReinterpretF32 .uint32, .i32Store .uint32 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]
        | .f64 => [.localGet ResidentClosureAllocation.addressLocal, .localGet (ResidentClosureAllocation.captureId i),
            .i64ReinterpretF64 .uint64, .i64Store .uint64 (UInt32.ofNat (Concrete.headerBytes + Concrete.captureSlotBytes * i))]) = [] :=
      collectLabels_nil_of_flatMap fun p _ => by
        obtain ⟨k, i⟩ := p; dsimp only; cases k.valueType <;> simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    have hPreL : collectLabels [.i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
        .call (.declaration ResidentAllocator.allocateName), .localSet ResidentClosureAllocation.addressLocal] = [] := by
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    have hHdrL : collectLabels [
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 2, .i32Store .uint32 0,
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 2, .i32Store .uint32 4,
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 1, .i32Store .uint32 8,
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes), .i32Store .uint32 12,
        .localGet ResidentClosureAllocation.addressLocal, .localGet ResidentClosureAllocation.targetIdLocal, .i32Store .uint32 16,
        .localGet ResidentClosureAllocation.addressLocal, .localGet ResidentClosureAllocation.arityLocal, .i32Store .uint32 20,
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 (UInt32.ofNat fields.size), .i32Store .uint32 24,
        .localGet ResidentClosureAllocation.addressLocal, .i32Const .uint32 (UInt32.ofNat descIdx), .i32Store .uint32 28] = [] := by
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    have hRetL : collectLabels [.localGet ResidentClosureAllocation.addressLocal, .i64ExtendI32U .uint64, .i32WrapI64 result, .ret] = [] := by
      simp [collectLabels_eq_flatMap, collectLabelsInstruction]
    simp only [hPreL, h1, hHdrL, h2, hRetL, List.nil_append]
  let ctx := validationContext res.checkIndex res fnP
  have hLocEq := validationContext_localKind?_of_nodup res.checkIndex res fnP hLD
  have hNodupL : ((fnP.params ++ fnP.locals).toList.map (·.fst.name)).Nodup := by
    simpa [Array.toList_map] using hLDNodup
  have hAddr : ctx.localKind? ResidentClosureAllocation.addressLocal = some .uint32 := by
    rw [hLocEq]; exact findLocalKind?_of_mem_nodup hNodupL (by
      simp only [validationContext, fnP, Array.toList_append, List.mem_append]; right; exact List.mem_cons_self)
  have hTgt : ctx.localKind? ResidentClosureAllocation.targetIdLocal = some .uint32 := by
    rw [hLocEq]; exact findLocalKind?_of_mem_nodup hNodupL (by
      simp only [validationContext, fnP, Array.toList_append, List.mem_append]; left; right; exact List.mem_cons_self)
  have hAr : ctx.localKind? ResidentClosureAllocation.arityLocal = some .uint32 := by
    rw [hLocEq]; exact findLocalKind?_of_mem_nodup hNodupL (by
      simp only [validationContext, fnP, Array.toList_append, List.mem_append]; left; right; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hCapLoc : ∀ (i : Nat) (hi : i < fields.size),
      ctx.localKind? (ResidentClosureAllocation.captureId i) = some fields[i] := by
    intro i hi; rw [hLocEq]
    apply findLocalKind?_of_mem_nodup hNodupL
    simp only [fnP, Array.toList_append, List.mem_append]
    left; left; exact List.mem_iff_getElem.mpr ⟨i, by simp [hi], by simp⟩
  have hAllocC : ctx.callSignature? (.declaration ResidentAllocator.allocateName) =
      some { params := #[.uint32], results := #[.uint32] } := by
    simpa [ctx, validationContext, CheckContext.callSignature?, ResidentAllocator.allocateFunction,
      Function.signature] using hAlloc
  have hMemC : ctx.module.memory.isSome = true := hMem
  have hPre : checkInstructions ctx (some []) [.i32Const .uint32 (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes),
      .call (.declaration ResidentAllocator.allocateName), .localSet ResidentClosureAllocation.addressLocal] =
      .ok { fallthrough := some [], branches := [] } := by
    rw [checkInstructions_cons, ci_i32Const (xs := []) rfl]; simp only [List.nil_append, Bind.bind, Except.bind]
    rw [checkInstructions_cons, ci_call_1_1 hAllocC]; simp only [Bind.bind, Except.bind]
    rw [checkInstructions_cons, ci_localSet_0 hAddr]; rfl
  have hZero : checkInstructions ctx (some []) (ResidentClosureAllocation.zeroUnwrittenBytes fields) =
      .ok { fallthrough := some [], branches := [] } := by
    rw [ResidentClosureAllocation.zeroUnwrittenBytes_eq]
    refine ci_flatMap_empty fun p _ => ?_
    obtain ⟨k, i⟩ := p; dsimp only
    cases k.valueType
    · exact ci_store32_const ctx ResidentClosureAllocation.addressLocal 0 _ hMemC hAddr
    · rfl
    · exact ci_store32_const ctx ResidentClosureAllocation.addressLocal 0 _ hMemC hAddr
    · rfl
  have hHdr : checkInstructions ctx (some []) (ResidentClosureAllocation.headerStores (UInt32.ofNat fields.size) (UInt32.ofNat descIdx)
      (UInt32.ofNat (Concrete.ClosureLayout.ofCaptures fields).allocationBytes)) =
      .ok { fallthrough := some [], branches := [] } := by
    rw [ResidentClosureAllocation.headerStores_eq]
    have hLocSt : ∀ (v : FVarId) (off : UInt32), ctx.localKind? v = some .uint32 →
        checkInstructions ctx (some []) [.localGet ResidentClosureAllocation.addressLocal, .localGet v, .i32Store .uint32 off] =
          .ok { fallthrough := some [], branches := [] } := by
      intro v off hv
      rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
      rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) hv]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
      rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC rfl]; rfl
    have hSplit : ∀ (a b c : Instruction) (rest : List Instruction),
        checkInstructions ctx (some []) [a, b, c] = .ok { fallthrough := some [], branches := [] } →
        checkInstructions ctx (some []) rest = .ok { fallthrough := some [], branches := [] } →
        checkInstructions ctx (some []) (a :: b :: c :: rest) = .ok { fallthrough := some [], branches := [] } :=
      fun a b c rest h1 h2 => ci_append (xs := [a, b, c]) (ys := rest) h1 h2
    refine hSplit _ _ _ _ (ci_store32_const ctx _ _ _ hMemC hAddr)
      (hSplit _ _ _ _ (ci_store32_const ctx _ _ _ hMemC hAddr)
      (hSplit _ _ _ _ (ci_store32_const ctx _ _ _ hMemC hAddr)
      (hSplit _ _ _ _ (ci_store32_const ctx _ _ _ hMemC hAddr)
      (hSplit _ _ _ _ (hLocSt _ _ hTgt)
      (hSplit _ _ _ _ (hLocSt _ _ hAr)
      (hSplit _ _ _ _ (ci_store32_const ctx _ _ _ hMemC hAddr)
      (ci_store32_const ctx _ _ _ hMemC hAddr)))))))
  have hCaps : checkInstructions ctx (some []) stores = .ok { fallthrough := some [], branches := [] } := by
    rw [hStoresFlat]
    refine ci_flatMap_empty fun p hp => ?_
    obtain ⟨k, i⟩ := p
    have hZip := List.mem_zipIdx hp
    have hi : i < fields.size := by simpa using hZip.2.1
    have hkEq : k = fields[i] := by simpa using hZip.2.2
    subst hkEq; dsimp only
    have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
    have hI64 : (ValueType.i64 == ValueType.i64) = true := rfl
    have hF32 : (ValueType.f32 == ValueType.f32) = true := rfl
    have hF64 : (ValueType.f64 == ValueType.f64) = true := rfl
    cases hVt : fields[i].valueType with
    | i32 =>
        rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) (hCapLoc i hi)]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC hVt]; rfl
    | i64 =>
        rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) (hCapLoc i hi)]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_i64Store_u64_0 hMemC hVt]; rfl
    | f32 =>
        rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) (hCapLoc i hi)]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons]
        have hR : checkInstruction ctx (some [.uint32, fields[i]]) (.i32ReinterpretF32 .uint32) =
            .ok { fallthrough := some [.uint32, .uint32], branches := [] } := by
          have hU32 : AbiKind.uint32.valueType = .i32 := rfl
          simp [checkInstruction, hU32, hI32, hVt, hF32,
            Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
        rw [hR]; dsimp only [Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_i32Store_u32_0 hMemC rfl]; rfl
    | f64 =>
        rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) (hCapLoc i hi)]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons]
        have hR : checkInstruction ctx (some [.uint32, fields[i]]) (.i64ReinterpretF64 .uint64) =
            .ok { fallthrough := some [.uint32, .uint64], branches := [] } := by
          have hU64 : AbiKind.uint64.valueType = .i64 := rfl
          simp [checkInstruction, hU64, hI64, hVt, hF64,
            Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
        rw [hR]; dsimp only [Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_i64Store_u64_0 hMemC rfl]; rfl
  have hRet : checkInstructions ctx (some []) (ResidentClosureAllocation.typedAddressResult result) =
      .ok { fallthrough := none, branches := [] } := by
    rw [ResidentClosureAllocation.typedAddressResult_eq]
    have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
    have hI64 : (ValueType.i64 == ValueType.i64) = true := rfl
    rw [checkInstructions_cons, ci_localGet (xs := []) hAddr]; simp only [List.nil_append, Bind.bind, Except.bind]
    rw [checkInstructions_cons]
    have hExt : checkInstruction ctx (some [.uint32]) (.i64ExtendI32U .uint64) =
        .ok { fallthrough := some [.uint64], branches := [] } := by
      simp [checkInstruction, checkUnaryPhysical, AbiKind.valueType, hI32, hI64,
        Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
    rw [hExt]; dsimp only [Bind.bind, Except.bind]
    rw [checkInstructions_cons]
    have hWrp : checkInstruction ctx (some [.uint64]) (.i32WrapI64 result) =
        .ok { fallthrough := some [result], branches := [] } := by
      cases result <;> simp [AbiKind.isObjectLike] at hResObj <;>
        simp [checkInstruction, checkUnaryPhysical, AbiKind.valueType, hI32, hI64,
          Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
    rw [hWrp]; dsimp only [Bind.bind, Except.bind]
    rw [checkInstructions_cons, ci_ret1 (k := result) rfl]; rfl
  have hBody : checkInstructions ctx (some []) fnP.body = .ok { fallthrough := none, branches := [] } :=
    ci_append (ci_append (ci_append (ci_append hPre hZero) hHdr) hCaps) hRet
  unfold validateFunctionWithIndex
  simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
  change (do let flow ← checkInstructions ctx (some []) fnP.body; _) = .ok ()
  rw [hBody]; rfl

/-- `ResidentRelease.decrementWrapper ordinal amount check` validates in any module
exposing `fir_dec_once : (#[.tobject, .uint32] -> #[])`. -/
theorem validateFunction_decrementWrapper (res : Fir.Wasm.Module)
    (ordinal amount : Nat) (check : Bool) (fn : Function)
    (hDecOnce : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] })
    (hFn : rrelDecWrapper ordinal amount check = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold rrelDecWrapper at hFn
  cases hW : ResidentRelease.checkedWord amount with
  | error _ => rw [hW] at hFn; simp [Bind.bind, Except.bind] at hFn
  | ok _ =>
      rw [hW] at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hFn
      subst hFn
      let calls := (List.replicate amount (rrelDecOnceCall check)).flatten
      let body := if amount == 0 then [] else if check then rrelCheckedDecCalls calls else calls
      let fnW : Function := {
        name := ResidentRelease.releaseName ordinal
        params := #[(rrelObjectParam, .tobject)]
        results := #[]
        locals := #[]
        body := body ++ [.ret] }
      change validateFunctionWithIndex res.checkIndex res fnW = .ok ()
      have hCallsEq : calls = (List.replicate amount ()).flatMap (fun _ => rrelDecOnceCall check) := by
        have hRep : ∀ (n : Nat) (l : List Instruction),
            (List.replicate n l).flatten = (List.replicate n ()).flatMap (fun _ => l) := by
          intro n l; induction n with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, List.flatten_cons, List.flatMap_cons, ih]
        exact hRep amount (rrelDecOnceCall check)
      have hCallsLab : collectLabels calls = [] := by
        rw [hCallsEq]
        exact collectLabels_nil_of_flatMap fun _ _ => by
          simp [rrelDecOnceCall, collectLabels_eq_flatMap, collectLabelsInstruction]
      have hLabNil : collectLabels fnW.body = [] := by
        simp only [fnW, body, collectLabels_append]
        split
        · simp [collectLabels_eq_flatMap, collectLabelsInstruction]
        · split
          · simp [rrelCheckedDecCalls, hCallsLab, collectLabels_eq_flatMap, collectLabelsInstruction]
          · simp [hCallsLab, collectLabels_eq_flatMap, collectLabelsInstruction]
      have hLD : firstDuplicateIndexed? ((fnW.params ++ fnW.locals).map (·.fst)) = none :=
        fvar_firstDup_none _ (by simp [fnW])
      let ctx := validationContext res.checkIndex res fnW
      have hObj : ctx.localKind? rrelObjectParam = some .tobject := by
        rw [validationContext_localKind?_of_nodup res.checkIndex res fnW hLD]
        change findLocalKind? [(rrelObjectParam, .tobject)] rrelObjectParam = some .tobject
        simp [findLocalKind?]
      have hDecC : ctx.callSignature? (.declaration ResidentRelease.decrementOnceName) =
          some { params := #[.tobject, .uint32], results := #[] } := hDecOnce
      have hCallsOk : checkInstructions ctx (some []) calls = .ok { fallthrough := some [], branches := [] } := by
        rw [hCallsEq]
        refine ci_flatMap_empty fun _ _ => ?_
        unfold rrelDecOnceCall
        rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_i32Const (xs := [.tobject]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
        rw [checkInstructions_cons, ci_call_2_0 hDecC]; rfl
      have hBodyPre : checkInstructions ctx (some []) body = .ok { fallthrough := some [], branches := [] } := by
        simp only [body]
        split
        · rfl
        · split
          · unfold rrelCheckedDecCalls
            have hI32 : (ValueType.i32 == ValueType.i32) = true := rfl
            rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
            rw [checkInstructions_cons]
            have hEqz : checkInstruction ctx (some [.tobject]) .i32Eqz = .ok { fallthrough := some [.uint32], branches := [] } := by
              simp [checkInstruction, checkUnaryPhysical, AbiKind.valueType, hI32,
                Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
            rw [hEqz]; dsimp only [Bind.bind, Except.bind]
            rw [checkInstructions_cons, ci_localGet (xs := [.uint32]) hObj]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
            rw [checkInstructions_cons, ci_i32Const (xs := [.uint32, .tobject]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
            rw [checkInstructions_cons]
            have hAnd : checkInstruction ctx (some [.uint32, .tobject, .uint32]) .i32And =
                .ok { fallthrough := some [.uint32, .uint32], branches := [] } := by
              simp [checkInstruction, checkBinaryPhysical, AbiKind.valueType, hI32,
                Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
            rw [hAnd]; dsimp only [Bind.bind, Except.bind]
            rw [checkInstructions_cons]
            have hOr : checkInstruction ctx (some [.uint32, .uint32]) .i32Or =
                .ok { fallthrough := some [.uint32], branches := [] } := by
              simp [checkInstruction, checkBinaryPhysical, AbiKind.valueType, hI32,
                Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
            rw [hOr]; dsimp only [Bind.bind, Except.bind]
            rw [checkInstructions_cons, ci_ifElse_u32 rfl hCallsOk (by simp [mergeFallthrough, stackEquivalent_refl, pure, Except.pure]) (Or.inl rfl)]
            rfl
          · exact hCallsOk
      have hBody : checkInstructions ctx (some []) fnW.body = .ok { fallthrough := none, branches := [] } :=
        ci_append hBodyPre (by rw [checkInstructions_cons, ci_ret0 rfl]; rfl)
      unfold validateFunctionWithIndex
      simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
      change (do let flow ← checkInstructions ctx (some []) fnW.body; _) = .ok ()
      rw [hBody]; rfl

/-- `ResidentRelease.operationFunction ordinal op recycle` validates in any module with
memory, `fir_dec_once`, `fir_release_header`, and (when `recycle = true`) `fir_heap_recycle`. -/
theorem validateFunction_releaseOp (res : Fir.Wasm.Module)
    (ordinal : Nat) (op : RuntimeOp) (recycle : Bool) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hDecOnce : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] })
    (hRelHdr : res.checkIndex.callSignature? (.declaration ResidentRelease.releaseHeaderName) =
      some ResidentRelease.releaseHeaderFunction.signature)
    (hRec : recycle = true →
      res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
      some (ResidentAllocator.recycleFunction 0).signature)
    (hFn : rrelOpFn ordinal op recycle = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  cases op with
  | dec amount check _ => exact validateFunction_decrementWrapper res ordinal amount check fn hDecOnce hFn
  | delete =>
      unfold rrelOpFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; subst hFn
      exact validateFunction_deleteWrapper res ordinal recycle hMem hRelHdr hRec
  | _ => unfold rrelOpFn at hFn; cases hFn

/-- `ResidentRelease.decrementOnceFunction descriptors recycle` validates for ANY `descriptors`
in any module with memory, `fir_release_header`, `fir_dec_once`, and (when `recycle = true`) `fir_heap_recycle`. -/
theorem validateFunction_decrementOnce (res : Fir.Wasm.Module)
    (descriptors : Array (Array AbiKind)) (recycle : Bool) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hRelHdr : res.checkIndex.callSignature? (.declaration ResidentRelease.releaseHeaderName) =
      some ResidentRelease.releaseHeaderFunction.signature)
    (hDecOnce : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some { params := #[.tobject, .uint32], results := #[] })
    (hRec : recycle = true →
      res.checkIndex.callSignature? (.declaration ResidentAllocator.recycleName) =
      some (ResidentAllocator.recycleFunction 0).signature)
    (hFn : ResidentRelease.decrementOnceFunction descriptors recycle = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let decStub : Function := {
    name := ResidentRelease.decrementOnceName
    params := #[(rrelObjectParam, .tobject), (⟨`check⟩, .uint32)]
    results := #[], locals := #[], body := [.ret] }
  let refMod (r : Bool) : Fir.Wasm.Module := {
    coreMemRefModule with
    functions := #[ResidentRelease.releaseHeaderFunction, decStub] ++
      if r then #[ResidentAllocator.recycleFunction 0] else #[] }
  unfold ResidentRelease.decrementOnceFunction at hFn
  split at hFn
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
    cases hBody0 : ResidentRelease.decrementOnceBody descriptors recycle with
    | error _ => rw [hBody0] at hFn; cases hFn
    | ok body =>
        rw [hBody0] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
        -- Unpack descriptorReleaseBody from decrementOnceBody
        unfold ResidentRelease.decrementOnceBody ResidentRelease.alignedReleaseBody
          ResidentRelease.liveReleaseBody ResidentRelease.ordinaryReleaseBody
          ResidentRelease.lastReferenceReleaseBody ResidentRelease.ownedReleaseBody at hBody0
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hBody0
        cases hDesc : ResidentRelease.descriptorReleaseBody recycle descriptors.toList 0 with
        | error _ => rw [hDesc] at hBody0; cases hBody0
        | ok descBody =>
            rw [hDesc] at hBody0; simp only [Except.ok.injEq] at hBody0; subst hBody0
            -- Prove descBody has zero labels and checks to fallthrough = none on `some []` in `refMod recycle`
            let fnEmpty : Function := match ResidentRelease.decrementOnceFunction #[] recycle with
              | .ok f => f | .error _ => decStub
            have hDescProps : ∀ (ds : List (Array AbiKind)) (idx : Nat) (db : List Instruction),
                ResidentRelease.descriptorReleaseBody recycle ds idx = .ok db →
                collectLabels db = [] ∧
                checkInstructions (plainCheckContext (refMod recycle) fnEmpty) (some []) db =
                  .ok { fallthrough := none, branches := [] } := by
              intro ds
              induction ds with
              | nil =>
                  intro idx db hdb
                  simp only [ResidentRelease.descriptorReleaseBody, pure, Except.pure, Except.ok.injEq] at hdb
                  subst hdb
                  refine ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                    by rw [checkInstructions_cons, ci_unreachable]; rfl⟩
              | cons d rest ih =>
                  intro idx db hdb
                  unfold ResidentRelease.descriptorReleaseBody at hdb
                  simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure] at hdb
                  cases hW1 : ResidentRelease.checkedWord idx with
                  | error _ => rw [hW1] at hdb; cases hdb
                  | ok di =>
                      rw [hW1] at hdb; dsimp only at hdb
                      cases hW2 : ResidentRelease.checkedWord d.size with
                      | error _ => rw [hW2] at hdb; cases hdb
                      | ok cc =>
                          rw [hW2] at hdb; dsimp only at hdb
                          cases hR : ResidentRelease.descriptorReleaseBody recycle rest (idx + 1) with
                          | error _ => rw [hR] at hdb; cases hdb
                          | ok rdb =>
                              rw [hR] at hdb; simp only [Except.ok.injEq] at hdb; subst hdb
                              obtain ⟨hRLab, hRChk⟩ := ih (idx + 1) rdb hR
                              have hOwnLab : collectLabels (ResidentRelease.descriptorOwnedFields d) = [] :=
                                collectLabels_nil_of_flatMap fun p _ => by
                                  obtain ⟨k, i⟩ := p; dsimp only
                                  cases k.isObjectField <;>
                                    simp [ResidentRelease.releaseCaptureChild, collectLabels_eq_flatMap, collectLabelsInstruction]
                              have hFinLab : collectLabels (ResidentRelease.finishReleaseBody recycle) = [] := by
                                cases recycle <;> decide +kernel
                              refine ⟨by
                                simp only [collectLabels_append, ResidentRelease.equalsConst,
                                  collectLabels_cons, collectLabels_nil, collectLabelsInstruction,
                                  hOwnLab, hFinLab, hRLab, List.append_nil], ?_⟩
                              let ctx0 := plainCheckContext (refMod recycle) fnEmpty
                              have hMem0 : ctx0.module.memory.isSome = true := by cases recycle <;> rfl
                              have hAddr0 : ctx0.localKind? rrelAddressLocal = some .uint32 := by cases recycle <;> decide +kernel
                              have hDesc0 : ctx0.localKind? rrelDescriptorLocal = some .uint32 := by cases recycle <;> decide +kernel
                              have hCap0 : ctx0.localKind? rrelCaptureCountLocal = some .uint32 := by cases recycle <;> decide +kernel
                              have hDec0 : ctx0.callSignature? (.declaration ResidentRelease.decrementOnceName) =
                                  some { params := #[.tobject, .uint32], results := #[] } := by
                                have hNeHD : (ResidentRelease.releaseHeaderName == ResidentRelease.decrementOnceName) = false := by decide
                                cases recycle <;>
                                  (simp only [ctx0, plainCheckContext, CheckContext.callSignature?, refMod, coreMemRefModule,
                                    Module.callSignature?, ← Array.find?_toList, Array.toList_append,
                                    ↓reduceIte, Bool.false_eq_true, List.append_nil, List.cons_append, List.find?_cons,
                                    List.find?_nil, ResidentRelease.releaseHeaderFunction, decStub, hNeHD,
                                    beq_self_eq_true]; simp [Function.signature])
                              have hFin0 : checkInstructions ctx0 (some []) (ResidentRelease.finishReleaseBody recycle) =
                                  .ok { fallthrough := none, branches := [] } := by
                                cases recycle
                                · exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
                                · exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
                              have hOwn0 : checkInstructions ctx0 (some []) (ResidentRelease.descriptorOwnedFields d) =
                                  .ok { fallthrough := some [], branches := [] } := by
                                refine ci_flatMap_empty fun p _ => ?_
                                obtain ⟨k, i⟩ := p; dsimp only
                                cases k.isObjectField with
                                | false => rfl
                                | true =>
                                    simp only [↓reduceIte]
                                    unfold ResidentRelease.releaseCaptureChild
                                    rw [checkInstructions_cons, ci_localGet (xs := []) hAddr0]; simp only [List.nil_append, Bind.bind, Except.bind]
                                    rw [checkInstructions_cons, ci_i32Load_u32_0 hMem0 rfl rfl]; simp only [Bind.bind, Except.bind]
                                    rw [checkInstructions_cons, ci_i32Const (xs := [.tobject]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                                    rw [checkInstructions_cons, ci_call_2_0 hDec0]; rfl
                              have hInnerThen : checkInstructions ctx0 (some [])
                                  (ResidentRelease.descriptorOwnedFields d ++ ResidentRelease.finishReleaseBody recycle) =
                                  .ok { fallthrough := none, branches := [] } := ci_append hOwn0 hFin0
                              have hUnr : checkInstructions ctx0 (some []) [.unreachable] =
                                  .ok { fallthrough := none, branches := [] } := by
                                rw [checkInstructions_cons, ci_unreachable]; rfl
                              have hCapIf : checkInstructions ctx0 (some [])
                                  ([.localGet rrelCaptureCountLocal] ++ ResidentRelease.equalsConst .uint32 cc ++
                                    [.ifElse (ResidentRelease.descriptorOwnedFields d ++ ResidentRelease.finishReleaseBody recycle) [.unreachable]]) =
                                  .ok { fallthrough := none, branches := [] } := by
                                unfold ResidentRelease.equalsConst
                                simp only [List.cons_append, List.nil_append]
                                rw [checkInstructions_cons, ci_localGet (xs := []) hCap0]; simp only [List.nil_append, Bind.bind, Except.bind]
                                rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                                rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                                rw [checkInstructions_cons, ci_ifElse_u32 hInnerThen hUnr rfl (Or.inr rfl)]; rfl
                              unfold ResidentRelease.equalsConst
                              simp only [List.cons_append, List.nil_append]
                              rw [checkInstructions_cons, ci_localGet (xs := []) hDesc0]; simp only [List.nil_append, Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                              have hCapIf' : checkInstructions ctx0 (some [])
                                  [.localGet rrelCaptureCountLocal, .i32Const .uint32 cc, .i32Eq,
                                   .ifElse (ResidentRelease.descriptorOwnedFields d ++ ResidentRelease.finishReleaseBody recycle) [.unreachable]] =
                                  .ok { fallthrough := none, branches := [] } := hCapIf
                              rw [checkInstructions_cons, ci_ifElse_u32 hCapIf' hRChk rfl (Or.inr rfl)]; rfl
            obtain ⟨hDescLab, hDescChk⟩ := hDescProps descriptors.toList 0 descBody hDesc
            -- Replace `[.unreachable]` (which has identical check result at `some []`) inside the outer skeleton!
            let ctx0 := plainCheckContext (refMod recycle) fnEmpty
            have hSwapEq : checkInstructions ctx0 (some []) descBody = checkInstructions ctx0 (some []) [.unreachable] := by
              rw [hDescChk, checkInstructions_cons, ci_unreachable]; rfl
            let b1 (d : List Instruction) : List Instruction :=
              [.localGet ⟨`kind⟩] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code ++
                [.ifElse d ([.localGet ⟨`kind⟩] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.opaque.code ++
                  [.ifElse (ResidentRelease.opaqueReleaseBody recycle) (ResidentRelease.finishReleaseBody recycle)])]
            let b2 (d : List Instruction) : List Instruction :=
              [.localGet ⟨`kind⟩] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code ++
                [.ifElse (ResidentRelease.constructorReleaseBody recycle) (b1 d)]
            let b3 (d : List Instruction) : List Instruction :=
              [.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset), .localSet ⟨`kind⟩,
               .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset), .localSet ⟨`marker⟩,
               .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset), .localSet ⟨`count⟩,
               .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset), .localSet rrelCaptureCountLocal,
               .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] ++ b2 d
            let b4 (d : List Instruction) : List Instruction :=
              [.i32Const .uint32 1, .localGet ⟨`refCount⟩, .i32LtU] ++
                [.ifElse ResidentRelease.decrementAboveOneBody (b3 d)]
            let b5 (d : List Instruction) : List Instruction :=
              [.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                .localSet ⟨`refCount⟩, .localGet ⟨`refCount⟩] ++ ResidentRelease.equalsConst .uint32 0 ++
                [.ifElse [.unreachable] (b4 d)]
            let b6 (d : List Instruction) : List Instruction :=
              ResidentRelease.probeCompleteHeader ++
                [.localGet ⟨`flags⟩, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                ResidentRelease.equalsConst .uint32 Concrete.persistentFlag ++
                [.ifElse ResidentRelease.persistentReleaseBody (b5 d)]
            let b7 (d : List Instruction) : List Instruction :=
              [.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset),
                .localSet ⟨`flags⟩, .localGet ⟨`flags⟩, .i32Const .uint32 Concrete.liveFlag, .i32And] ++
                ResidentRelease.equalsConst .uint32 Concrete.liveFlag ++
                [.ifElse (b6 d) [.unreachable]]
            let b8 (d : List Instruction) : List Instruction :=
              [.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
                ResidentRelease.equalsConst .uint32 0 ++
                [.ifElse (b7 d) [.unreachable]]
            let b9 (d : List Instruction) : List Instruction :=
              [.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0 ++
                [.ifElse ResidentRelease.checkedNoop (b8 d)]
            let b10 (d : List Instruction) : List Instruction :=
              [.localGet rrelObjectParam, .i32Const .uint32 1, .i32And] ++
                [.ifElse ResidentRelease.checkedNoop (b9 d)]
            let fnD : Function := {
              name := ResidentRelease.decrementOnceName
              params := #[(rrelObjectParam, .tobject), (rrelCheckParam, .uint32)]
              results := #[]
              locals := #[
                (rrelAddressLocal, .uint32), (rrelKindLocal, .uint32), (rrelCountLocal, .uint32),
                (rrelCaptureCountLocal, .uint32), (rrelDescriptorLocal, .uint32),
                (rrelRefCountLocal, .uint32), (rrelFlagsLocal, .uint32), (rrelMarkerLocal, .uint32),
                (rrelArrayCursorLocal, .uint32), (rrelArrayIndexLocal, .uint32)]
              body := b10 descBody }
            change validateFunctionWithIndex res.checkIndex res fnD = .ok ()
            have hEmptyBody : fnEmpty.body = b10 [.unreachable] := by cases recycle <;> rfl
            have hOuterCheck : checkInstructions ctx0 (some []) fnD.body =
                .ok { fallthrough := none, branches := [] } := by
              have hP1 : checkInstructions ctx0 (some []) ([.localGet ⟨`kind⟩] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.closure.code) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS1 : checkInstructions ctx0 (some []) (b1 descBody) = checkInstructions ctx0 (some []) (b1 [.unreachable]) := by
                apply ci_append_congr_right hP1
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_then hSwapEq]
              have hP2 : checkInstructions ctx0 (some []) ([.localGet ⟨`kind⟩] ++ ResidentRelease.equalsConst .uint32 Concrete.ObjectKind.constructor.code) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS2 : checkInstructions ctx0 (some []) (b2 descBody) = checkInstructions ctx0 (some []) (b2 [.unreachable]) := by
                apply ci_append_congr_right hP2
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS1]
              have hP3 : checkInstructions ctx0 (some [])
                  [.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerKindOffset), .localSet ⟨`kind⟩,
                   .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux0Offset), .localSet ⟨`marker⟩,
                   .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux1Offset), .localSet ⟨`count⟩,
                   .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerAux2Offset), .localSet rrelCaptureCountLocal,
                   .localGet rrelAddressLocal, .call (.declaration ResidentRelease.releaseHeaderName)] =
                  .ok { fallthrough := some [], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS3 : checkInstructions ctx0 (some []) (b3 descBody) = checkInstructions ctx0 (some []) (b3 [.unreachable]) :=
                ci_append_congr_right hP3 hS2
              have hP4 : checkInstructions ctx0 (some []) [.i32Const .uint32 1, .localGet ⟨`refCount⟩, .i32LtU] =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS4 : checkInstructions ctx0 (some []) (b4 descBody) = checkInstructions ctx0 (some []) (b4 [.unreachable]) := by
                apply ci_append_congr_right hP4
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS3]
              have hP5 : checkInstructions ctx0 (some [])
                  ([.localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerRefCountOffset),
                    .localSet ⟨`refCount⟩, .localGet ⟨`refCount⟩] ++ ResidentRelease.equalsConst .uint32 0) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS5 : checkInstructions ctx0 (some []) (b5 descBody) = checkInstructions ctx0 (some []) (b5 [.unreachable]) := by
                apply ci_append_congr_right hP5
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS4]
              have hP6 : checkInstructions ctx0 (some [])
                  (ResidentRelease.probeCompleteHeader ++ [.localGet ⟨`flags⟩, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
                    ResidentRelease.equalsConst .uint32 Concrete.persistentFlag) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS6 : checkInstructions ctx0 (some []) (b6 descBody) = checkInstructions ctx0 (some []) (b6 [.unreachable]) := by
                apply ci_append_congr_right hP6
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS5]
              have hP7 : checkInstructions ctx0 (some [])
                  ([.localGet rrelObjectParam, .i32Const .uint32 0, .i32Add, .localSet rrelAddressLocal,
                    .localGet rrelAddressLocal, .i32Load .uint32 (ResidentRelease.u32 Concrete.headerFlagsOffset),
                    .localSet ⟨`flags⟩, .localGet ⟨`flags⟩, .i32Const .uint32 Concrete.liveFlag, .i32And] ++
                    ResidentRelease.equalsConst .uint32 Concrete.liveFlag) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS7 : checkInstructions ctx0 (some []) (b7 descBody) = checkInstructions ctx0 (some []) (b7 [.unreachable]) := by
                apply ci_append_congr_right hP7
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_then hS6]
              have hP8 : checkInstructions ctx0 (some [])
                  ([.localGet rrelObjectParam, .i32Const .uint32 (ResidentRelease.u32 (Concrete.target.heapAlignment - 1)), .i32And] ++
                    ResidentRelease.equalsConst .uint32 0) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS8 : checkInstructions ctx0 (some []) (b8 descBody) = checkInstructions ctx0 (some []) (b8 [.unreachable]) := by
                apply ci_append_congr_right hP8
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_then hS7]
              have hP9 : checkInstructions ctx0 (some [])
                  ([.localGet rrelObjectParam] ++ ResidentRelease.equalsConst .tobject 0) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS9 : checkInstructions ctx0 (some []) (b9 descBody) = checkInstructions ctx0 (some []) (b9 [.unreachable]) := by
                apply ci_append_congr_right hP9
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS8]
              have hP10 : checkInstructions ctx0 (some []) [.localGet rrelObjectParam, .i32Const .uint32 1, .i32And] =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
              have hS10 : checkInstructions ctx0 (some []) (b10 descBody) = checkInstructions ctx0 (some []) (b10 [.unreachable]) := by
                apply ci_append_congr_right hP10
                rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS9]
              have hBaseOk : checkInstructions ctx0 (some []) fnEmpty.body =
                  .ok { fallthrough := none, branches := [] } := by
                cases recycle
                · exact checkInstructions_of_checkNoneOk _ _ (by decide +kernel)
                · exact checkInstructions_of_checkNoneOk _ _ (by decide +kernel)
              exact hS10.trans (hEmptyBody ▸ hBaseOk)
            have hLabNodup : ((collectLabels fnD.body).map (·.name)).Nodup := by
              have hEqL : collectLabels fnD.body = collectLabels fnEmpty.body := by
                rw [hEmptyBody]
                simp only [fnD, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1,
                  collectLabels_append, collectLabels_cons, collectLabels_nil,
                  collectLabelsInstruction, hDescLab]
                rfl
              rw [hEqL]; cases recycle <;> decide +kernel
            -- Now lift from `plainCheckContext (refMod recycle) fnD` to `res` via `validateFunction_of_normRemap`!
            have hResEq : fnD.results = fnD.results := rfl
            have hLocEq : (fnD.params ++ fnD.locals).toList = (fnD.params ++ fnD.locals).toList := rfl
            have hLDNodup : (((fnD.params ++ fnD.locals).map (·.fst.name)).toList).Nodup := by
              dsimp only [fnD]; decide +kernel
            have hRefCalls : ∀ t s, (refMod recycle).callSignature? t = some s → res.checkIndex.callSignature? t = some s :=
              refMod_calls_of_fns (refMod recycle) res rfl fun f hf => by
                cases recycle with
                | false =>
                    simp only [refMod, Bool.false_eq_true, ↓reduceIte, Array.append_empty,
                      List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl
                    · exact hRelHdr
                    · simpa [decStub, Function.signature] using hDecOnce
                | true =>
                    simp only [refMod, ↓reduceIte, Array.toList_append,
                      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with (rfl | rfl) | rfl
                    · exact hRelHdr
                    · simpa [decStub, Function.signature] using hDecOnce
                    · exact hRec rfl
            have hBodyCheck : checkInstructions (plainCheckContext (refMod recycle) fnD) (some []) fnD.body =
                .ok { fallthrough := none, branches := [] } := by
              rw [← checkInstructions_norm_id]
              exact checkInstructions_normRemap_mono id (ctx1 := ctx0) (ctx2 := plainCheckContext (refMod recycle) fnD)
                (by cases recycle <;> rfl)
                (fun v k h => by
                  have hLE : (fnEmpty.params.toList ++ fnEmpty.locals.toList) =
                      (fnD.params.toList ++ fnD.locals.toList) := by
                    cases recycle <;> rfl
                  simpa [CheckContext.localKind?, plainCheckContext, ctx0, hLE] using h)
                rfl (fun h => h) (fun _ _ h => h) (fun _ _ h => h) hOuterCheck
            exact validateFunction_of_normRemap id (refMod recycle) res
              fnD fnD { fallthrough := none, branches := [] }
              hLDNodup hLabNodup hResEq hLocEq rfl (fun _ => hMem)
              (fun idx k hG => by cases recycle <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
              hRefCalls hBodyCheck rfl trivial

/-- `ResidentRuntime.takeClosureApplicationFunction descriptors (mk gObj gRem) recycle`
validates for ANY `descriptors` in any module with memory, `gObj` (`.tobject`), `gRem` (`.uint32`),
`.runtime (.inc 1 true)`, and (when `recycle = true`) `releasedBlockRecyclerName`. -/
theorem validateFunction_takeClosureApplication (res : Fir.Wasm.Module)
    (descriptors : Array (Array AbiKind)) (gObj gRem : Nat) (recycle : Bool) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hG0 : res.globalKinds[gObj]? = some .tobject)
    (hG1 : res.globalKinds[gRem]? = some .uint32)
    (hInc : descriptors.any (fun d => d.any AbiKind.isObjectField) = true →
      res.checkIndex.callSignature? (.runtime (.inc 1 true)) = some (RuntimeOp.inc 1 true).signature)
    (hRec : recycle = true →
      res.checkIndex.callSignature? (.declaration ResidentRuntime.releasedBlockRecyclerName) =
      some (ResidentAllocator.recycleFunction 0).signature)
    (hFn : rrTakeClosureAppFn descriptors (rrClosureAppGlobalsMk gObj gRem) recycle = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let refMod (r : Bool) : Fir.Wasm.Module := {
    coreMemRefModule with
    imports := #[]
    functions := if r then #[ResidentAllocator.recycleFunction 0] else #[]
    runtimeOperations := #[]
    globals := #[{ kind := .tobject, init := .i32 0 }, { kind := .uint32, init := .i32 0 }] }
  let gMap : Nat → Nat := fun idx => if idx == 0 then gObj else gRem
  unfold rrTakeClosureAppFn at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  cases hDesc : rrClosureDescAppBody descriptors (rrClosureAppGlobalsMk gObj gRem) 0 recycle with
  | error _ => rw [hDesc] at hFn; cases hFn
  | ok descBody =>
      rw [hDesc] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
      let fn0 : Function := {
        name := rrTakeClosureAppName
        params := #[(ResidentRuntime.objectParam, .tobject)]
        results := #[]
        locals := #[(ResidentRuntime.closureRefCountLocal, .uint32)]
        body := rrClosureHeapBody [.unreachable] ++ [.ret] }
      -- Prove `descBody` has zero labels AND validates directly in `validationContext res.checkIndex res fnA`
      let fnA : Function := {
        name := rrTakeClosureAppName
        params := #[(ResidentRuntime.objectParam, .tobject)]
        results := #[]
        locals := #[(ResidentRuntime.closureRefCountLocal, .uint32)]
        body := rrClosureHeapBody descBody ++ [.ret] }
      change validateFunctionWithIndex res.checkIndex res fnA = .ok ()
      have hLD : firstDuplicateIndexed? ((fnA.params ++ fnA.locals).map (·.fst)) = none :=
        fvar_firstDup_none _ (by change ((#[(ResidentRuntime.objectParam, AbiKind.tobject)] ++ #[(ResidentRuntime.closureRefCountLocal, AbiKind.uint32)]).map (·.fst) |>.map (·.name)).toList.Nodup; decide +kernel)
      let ctx := validationContext res.checkIndex res fnA
      have hLocEq := validationContext_localKind?_of_nodup res.checkIndex res fnA hLD
      have hObj : ctx.localKind? ResidentRuntime.objectParam = some .tobject := by
        rw [hLocEq]; change findLocalKind? [(ResidentRuntime.objectParam, AbiKind.tobject), (ResidentRuntime.closureRefCountLocal, AbiKind.uint32)] ResidentRuntime.objectParam = some .tobject; decide +kernel
      have hRc : ctx.localKind? ResidentRuntime.closureRefCountLocal = some .uint32 := by
        rw [hLocEq]; change findLocalKind? [(ResidentRuntime.objectParam, AbiKind.tobject), (ResidentRuntime.closureRefCountLocal, AbiKind.uint32)] ResidentRuntime.closureRefCountLocal = some .uint32; decide +kernel
      have hMemC : ctx.module.memory.isSome = true := hMem
      have hG0C : ctx.globalKinds[gObj]? = some .tobject := by
        simpa [ctx, validationContext, CheckContext.globalKinds, Module.checkIndex] using hG0
      have hG1C : ctx.globalKinds[gRem]? = some .uint32 := by
        simpa [ctx, validationContext, CheckContext.globalKinds, Module.checkIndex] using hG1
      have hIncC : descriptors.any (fun d => d.any AbiKind.isObjectField) = true →
          ctx.callSignature? (.runtime (.inc 1 true)) = some { params := #[.tobject], results := #[] } := fun hAny => by
        simpa [ctx, validationContext, CheckContext.callSignature?, RuntimeOp.signature] using hInc hAny
      have hRefGlobs : ∀ (idx : Nat) (k : AbiKind), (refMod recycle).globalKinds[idx]? = some k →
          res.globalKinds[gMap idx]? = some k := by
        intro idx k hG
        cases idx with
        | zero =>
            have hEq : k = .tobject := by
              have hG' : .tobject = k := by cases recycle <;> simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
              exact hG'.symm
            subst hEq; simpa [gMap] using hG0
        | succ n =>
            cases n with
            | zero =>
                have hEq : k = .uint32 := by
                  have hG' : .uint32 = k := by cases recycle <;> simpa [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] using hG
                  exact hG'.symm
                subst hEq; simpa [gMap] using hG1
            | succ _ =>
                cases recycle <;> simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG
      have hRefCalls : ∀ t s, (refMod recycle).callSignature? t = some s → res.checkIndex.callSignature? t = some s := by
        intro t s hS
        cases t with
        | runtime op =>
            cases recycle <;> simp [refMod, coreMemRefModule, Module.callSignature?] at hS
        | declaration nm =>
            cases recycle with
            | false =>
                simp [refMod, Module.callSignature?] at hS
            | true =>
                simp only [refMod, Module.callSignature?, ↓reduceIte,
                  ← Array.find?_toList, List.toList_toArray, List.find?_cons, List.find?_nil] at hS
                by_cases hNm : (ResidentAllocator.recycleName == nm) = true
                · have hNmEq : ResidentAllocator.recycleName = nm := beq_iff_eq.mp hNm
                  subst hNmEq
                  simp only [ResidentAllocator.recycleFunction, beq_self_eq_true, Option.map_some] at hS
                  rw [← Option.some.inj hS]; exact hRec rfl
                · have hNmF : (ResidentAllocator.recycleName == nm) = false := Bool.eq_false_iff.mpr hNm
                  simp only [ResidentAllocator.recycleFunction, hNmF] at hS; cases hS
      -- Lift any fixed sub-body from `plainCheckContext (refMod recycle) fn0` to `ctx`
      have hLift : ∀ (xs : List Instruction) (st : Option OperandStack) (fl : Flow),
          checkInstructions (plainCheckContext (refMod recycle) fn0) st xs = .ok fl →
          checkInstructions ctx st (normRemapInstrs gMap xs) = .ok fl := by
        intro xs st fl hOk
        apply checkInstructions_normRemap_mono (ctx1 := plainCheckContext (refMod recycle) fn0) (ctx2 := ctx) gMap rfl
          (fun v k hK => by
            rw [hLocEq]; exact hK)
          rfl (fun _ => hMemC)
          (fun idx k hG => by
            have hG' : (refMod recycle).globalKinds[idx]? = some k := by simpa [plainCheckContext, CheckContext.globalKinds] using hG
            have hResG : ctx.globalKinds = res.globalKinds := by simp [ctx, validationContext, CheckContext.globalKinds, Module.checkIndex]
            rw [hResG]; exact hRefGlobs idx k hG')
          (fun t s hS => by
            have hS' : (refMod recycle).callSignature? t = some s := by simpa [plainCheckContext, CheckContext.callSignature?] using hS
            simpa [ctx, validationContext, CheckContext.callSignature?] using hRefCalls t s hS')
          hOk
      have hClearOk : checkInstructions ctx (some []) (rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)) =
          .ok { fallthrough := some [], branches := [] } := by
        rw [← checkInstructions_norm_id]
        have hEq : normRemapInstrs gMap (rrClearClosureApp (rrClosureAppGlobalsMk 0 1)) =
            normRemapInstrs id (rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)) := rfl
        rw [← hEq]
        exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
      have hCanRelOk : checkInstructions ctx (some []) (ResidentRuntime.canonicalClosureApplicationRelease recycle) =
          .ok { fallthrough := some [], branches := [] } := by
        rw [← checkInstructions_norm_id]
        have hEq : normRemapInstrs gMap (ResidentRuntime.canonicalClosureApplicationRelease recycle) =
            normRemapInstrs id (ResidentRuntime.canonicalClosureApplicationRelease recycle) := by cases recycle <;> rfl
        rw [← hEq]
        exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
      have hBeginOk : ∀ (d : Array AbiKind) (bb : List Instruction),
          d ∈ descriptors.toList →
          rrBeginClosureApp (rrClosureAppGlobalsMk gObj gRem) d recycle = .ok bb →
          collectLabels bb = [] ∧ checkInstructions ctx (some []) bb = .ok { fallthrough := some [], branches := [] } := by
        intro d bb hdIn hbb
        unfold rrBeginClosureApp at hbb
        simp only [Bind.bind, Except.bind, pure, Except.pure] at hbb
        cases hP : rrCheckedClosureWord .captureCount _ with
        | error _ => rw [hP] at hbb; cases hbb
        | ok pCnt =>
            rw [hP] at hbb; simp only [Except.ok.injEq] at hbb; subst hbb
            have hRetCapLab : collectLabels (rrRetainClosureCaptures d) = [] :=
              collectLabels_nil_of_flatMap fun p _ => by
                obtain ⟨k, i⟩ := p; dsimp only
                cases k.isObjectField <;>
                  simp [rrRetainClosureCapture, rrEqualsConst, collectLabels_eq_flatMap, collectLabelsInstruction]
            have hCanLab : collectLabels (ResidentRuntime.canonicalClosureApplicationRelease recycle) = [] := by
              cases recycle <;> decide +kernel
            refine ⟨by
              cases hZ : (pCnt == 0) <;>
                simp only [↓reduceIte, Bool.false_eq_true, collectLabels_append, collectLabels_cons,
                  collectLabels_nil, collectLabelsInstruction, hRetCapLab, hCanLab,
                  rrClearClosureApp, rrLoadFlags, rrEqualsConst, List.append_nil], ?_⟩
            have hRetCapsOk : checkInstructions ctx (some []) (rrRetainClosureCaptures d) =
                .ok { fallthrough := some [], branches := [] } := by
              refine ci_flatMap_empty fun p hp => ?_
              obtain ⟨k, i⟩ := p; dsimp only
              cases hObjK : k.isObjectField with
              | false => rfl
              | true =>
                  have hkIn : k ∈ d.toList := by
                    have := mem_fst_of_mem_zipIdx hp
                    exact this
                  have hAnyObj : descriptors.any (fun d0 => d0.any AbiKind.isObjectField) = true := by
                    rw [← Array.any_toList, List.any_eq_true]
                    refine ⟨d, hdIn, ?_⟩
                    rw [← Array.any_toList, List.any_eq_true]
                    exact ⟨k, hkIn, hObjK⟩
                  simp only [↓reduceIte]
                  unfold rrRetainClosureCapture rrEqualsConst
                  simp only [List.cons_append, List.nil_append]
                  rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rfl]; simp only [Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_i32Const (xs := [.tobject]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                  rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                  have hElse : checkInstructions ctx (some [])
                      [.localGet ResidentRuntime.objectParam,
                       .i32Load .tobject (rrOffset (Concrete.headerBytes + Concrete.captureSlotBytes * i)),
                       .call (.runtime (.inc 1 true))] =
                      .ok { fallthrough := some [], branches := [] } := by
                    rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rfl]; simp only [Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_call_1_0 (hIncC hAnyObj)]; rfl
                  rw [checkInstructions_cons,
                    ci_ifElse_u32 (ci_nil (ctx := ctx) (st := some [])) hElse rfl (Or.inl rfl)]
                  rfl
            have hClrIf : checkInstructions ctx (some []) (if pCnt == 0 then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else []) =
                .ok { fallthrough := some [], branches := [] } := by
              split
              · exact hClearOk
              · rfl
            have hExcl : checkInstructions ctx (some [])
                (if pCnt == 0 then ResidentRuntime.canonicalClosureApplicationRelease recycle ++ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)
                 else [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
                   .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]) =
                .ok { fallthrough := some [], branches := [] } := by
              split
              · exact ci_append hCanRelOk hClearOk
              · rw [← checkInstructions_norm_id]
                have hEq : normRemapInstrs gMap [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
                    .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)] =
                    normRemapInstrs id [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
                    .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)] := rfl
                rw [← hEq]
                exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
            have hShPre : checkInstructions ctx (some [])
                [.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
                  .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
                    .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
                    .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] =
                .ok { fallthrough := some [], branches := [] } := by
              rw [← checkInstructions_norm_id]
              have hEq : normRemapInstrs gMap [.i32Const .uint32 Concrete.stickyRefCountThresholdU32,
                  .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
                  .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
                    .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
                    .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] =
                  normRemapInstrs id [.i32Const .uint32 Concrete.stickyRefCountThresholdU32,
                  .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
                  .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
                    .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
                    .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]] := rfl
              rw [← hEq]
              exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
            let exclBody : List Instruction :=
              if pCnt == 0 then ResidentRuntime.canonicalClosureApplicationRelease recycle ++ rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem)
              else [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add, .i32Const .uint32 0,
                .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]
            let shPreBody : List Instruction :=
              [.i32Const .uint32 Concrete.stickyRefCountThresholdU32, .localGet ResidentRuntime.closureRefCountLocal, .i32LtU,
                .ifElse [] [.localGet ResidentRuntime.objectParam, .i32Const .uint32 0, .i32Add,
                  .localGet ResidentRuntime.closureRefCountLocal, .i32Const .uint32 1, .i32Sub,
                  .i32Store .uint32 (rrOffset Concrete.headerRefCountOffset)]]
            let sharedBody : List Instruction :=
              shPreBody ++ rrRetainClosureCaptures d ++
                (if pCnt == 0 then rrClearClosureApp (rrClosureAppGlobalsMk gObj gRem) else [])
            have hShared : checkInstructions ctx (some []) sharedBody =
                .ok { fallthrough := some [], branches := [] } :=
              ci_append (ci_append hShPre hRetCapsOk) hClrIf
            have hOrdPre : checkInstructions ctx (some [])
                ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (rrOffset Concrete.headerRefCountOffset),
                  .localSet ResidentRuntime.closureRefCountLocal, .localGet ResidentRuntime.closureRefCountLocal] ++
                  rrEqualsConst .uint32 0) = .ok { fallthrough := some [.uint32], branches := [] } := by
              rw [← checkInstructions_norm_id]
              have hEq : normRemapInstrs gMap ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (rrOffset Concrete.headerRefCountOffset),
                  .localSet ResidentRuntime.closureRefCountLocal, .localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 0) =
                  normRemapInstrs id ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (rrOffset Concrete.headerRefCountOffset),
                  .localSet ResidentRuntime.closureRefCountLocal, .localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 0) := rfl
              rw [← hEq]
              exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
            have hOrdInner : checkInstructions ctx (some [])
                ([.localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 1 ++ [.ifElse exclBody sharedBody]) =
                .ok { fallthrough := some [], branches := [] } := by
              have hC1 : checkInstructions ctx (some []) ([.localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 1) =
                  .ok { fallthrough := some [.uint32], branches := [] } := by
                rw [← checkInstructions_norm_id]
                have hEq : normRemapInstrs gMap ([.localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 1) =
                    normRemapInstrs id ([.localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 1) := rfl
                rw [← hEq]
                exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
              exact ci_append hC1 (by
                rw [checkInstructions_cons, ci_ifElse_u32 hExcl hShared rfl (Or.inl rfl)]; rfl)
            have hOrd : checkInstructions ctx (some [])
                ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (rrOffset Concrete.headerRefCountOffset),
                  .localSet ResidentRuntime.closureRefCountLocal, .localGet ResidentRuntime.closureRefCountLocal] ++
                  rrEqualsConst .uint32 0 ++
                  [.ifElse [.unreachable] ([.localGet ResidentRuntime.closureRefCountLocal] ++ rrEqualsConst .uint32 1 ++ [.ifElse exclBody sharedBody])]) =
                .ok { fallthrough := some [], branches := [] } :=
              ci_append hOrdPre (by
                have hU : checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none, branches := [] } := by
                  rw [checkInstructions_cons, ci_unreachable]; rfl
                rw [checkInstructions_cons, ci_ifElse_u32 hU hOrdInner rfl (Or.inl rfl)]; rfl)
            have hTopPre : checkInstructions ctx (some [])
                ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
                  [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
                   .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
                  rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag) =
                .ok { fallthrough := some [.uint32], branches := [] } := by
              rw [← checkInstructions_norm_id]
              have hEq : normRemapInstrs gMap
                  ([.globalGet 0 .tobject] ++ rrEqualsConst .tobject 0 ++
                    [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet 0 .tobject,
                     .i32Const .uint32 0, .globalSet 1 .uint32] ++
                    rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag) =
                  normRemapInstrs id
                  ([.globalGet gObj .tobject] ++ rrEqualsConst .tobject 0 ++
                    [.ifElse [] [.unreachable], .localGet ResidentRuntime.objectParam, .globalSet gObj .tobject,
                     .i32Const .uint32 pCnt, .globalSet gRem .uint32] ++
                    rrLoadFlags ++ [.i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.persistentFlag) := rfl
              rw [← hEq]
              exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
            exact ci_append hTopPre (by
              rw [checkInstructions_cons, ci_ifElse_u32 hClrIf hOrd rfl (Or.inl rfl)]; rfl)
      have hDescRec : ∀ (n idx : Nat) (db : List Instruction),
          descriptors.size - idx = n →
          rrClosureDescAppBody descriptors (rrClosureAppGlobalsMk gObj gRem) idx recycle = .ok db →
          collectLabels db = [] ∧
          ∃ ft, (ft = some [] ∨ ft = none) ∧
            checkInstructions ctx (some []) db = .ok { fallthrough := ft, branches := [] } := by
        intro n
        induction n with
        | zero =>
            intro idx db hN hdb
            have hGe : ¬ idx < descriptors.size := by omega
            unfold rrClosureDescAppBody at hdb
            simp only [hGe, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hdb
            subst hdb
            exact ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction], none, Or.inr rfl,
              by rw [checkInstructions_cons, ci_unreachable]; rfl⟩
        | succ m ih =>
            intro idx db hN hdb
            have hLt : idx < descriptors.size := by omega
            unfold rrClosureDescAppBody at hdb
            simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure] at hdb
            cases hW1 : rrCheckedClosureWord .descriptorIndex idx with
            | error _ => rw [hW1] at hdb; cases hdb
            | ok did =>
                rw [hW1] at hdb; dsimp only at hdb
                cases hW2 : rrCheckedClosureWord .captureCount descriptors[idx].size with
                | error _ => rw [hW2] at hdb; cases hdb
                | ok fix =>
                    rw [hW2] at hdb; dsimp only at hdb
                    cases hB : rrBeginClosureApp (rrClosureAppGlobalsMk gObj gRem) descriptors[idx] recycle with
                    | error _ => rw [hB] at hdb; cases hdb
                    | ok bb =>
                        rw [hB] at hdb; dsimp only at hdb
                        cases hR : rrClosureDescAppBody descriptors (rrClosureAppGlobalsMk gObj gRem) (idx + 1) recycle with
                        | error _ => rw [hR] at hdb; cases hdb
                        | ok rdb =>
                            rw [hR] at hdb; simp only [Except.ok.injEq] at hdb; subst hdb
                            obtain ⟨hBLab, hBChk⟩ := hBeginOk descriptors[idx] bb (Array.getElem_mem_toList hLt) hB
                            obtain ⟨hRLab, rft, hRft, hRChk⟩ := ih (idx + 1) rdb (by omega) hR
                            refine ⟨by
                              simp [rrEqualsConst, hBLab, hRLab,
                                collectLabels_eq_flatMap, collectLabelsInstruction], some [], Or.inl rfl, ?_⟩
                            have hUnr : checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none, branches := [] } := by
                              rw [checkInstructions_cons, ci_unreachable]; rfl
                            have hInner : checkInstructions ctx (some [])
                                ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (rrOffset Concrete.headerAux2Offset)] ++
                                  rrEqualsConst .uint32 fix ++ [.ifElse bb [.unreachable]]) =
                                .ok { fallthrough := some [], branches := [] } := by
                              unfold rrEqualsConst; simp only [List.cons_append, List.nil_append]
                              rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rfl]; simp only [Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                              rw [checkInstructions_cons, ci_ifElse_u32 hBChk hUnr rfl (Or.inl rfl)]; rfl
                            unfold rrEqualsConst at hInner; simp only [List.cons_append, List.nil_append] at hInner
                            unfold rrEqualsConst; simp only [List.cons_append, List.nil_append]
                            rw [checkInstructions_cons, ci_localGet (xs := []) hObj]; simp only [List.nil_append, Bind.bind, Except.bind]
                            rw [checkInstructions_cons, ci_i32Load_u32_0 hMemC rfl rfl]; simp only [Bind.bind, Except.bind]
                            rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                            rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                            have hM : mergeFallthrough ctx.function.name (some []) rft = .ok (some []) := by
                              rcases hRft with rfl | rfl
                              · rfl
                              · rfl
                            rw [checkInstructions_cons, ci_ifElse_u32 hInner hRChk hM (Or.inl rfl)]; rfl
      obtain ⟨hDescLab, dft, hDft, hDescChk⟩ := hDescRec descriptors.size 0 descBody (Nat.sub_zero _) hDesc
      -- Wrap `descBody` inside `rrClosureHeapBody descBody ++ [.ret]`
      have hHeapOk : checkInstructions ctx (some []) (rrClosureHeapBody descBody) =
          .ok { fallthrough := dft, branches := [] } := by
        unfold rrClosureHeapBody rrLiveClosureBody rrRequireFlag
        have hUnr : checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none, branches := [] } := by
          rw [checkInstructions_cons, ci_unreachable]; rfl
        have hM : mergeFallthrough ctx.function.name dft none = .ok dft := by rcases hDft with rfl | rfl <;> rfl
        have hM2 : mergeFallthrough ctx.function.name none dft = .ok dft := by rcases hDft with rfl | rfl <;> rfl
        have hPre1 : checkInstructions ctx (some [])
            ([.localGet ResidentRuntime.objectParam] ++ rrEqualsConst .tobject 0) =
            .ok { fallthrough := some [.uint32], branches := [] } := by
          rw [← checkInstructions_norm_id]
          have hEq : normRemapInstrs gMap ([.localGet ResidentRuntime.objectParam] ++ rrEqualsConst .tobject 0) =
              normRemapInstrs id ([.localGet ResidentRuntime.objectParam] ++ rrEqualsConst .tobject 0) := rfl
          rw [← hEq]
          exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
        have hPre2 : checkInstructions ctx (some [])
            ([.localGet ResidentRuntime.objectParam, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++
              rrEqualsConst .uint32 0) = .ok { fallthrough := some [.uint32], branches := [] } := by
          rw [← checkInstructions_norm_id]
          have hEq : normRemapInstrs gMap ([.localGet ResidentRuntime.objectParam, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++
              rrEqualsConst .uint32 0) =
              normRemapInstrs id ([.localGet ResidentRuntime.objectParam, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++
              rrEqualsConst .uint32 0) := rfl
          rw [← hEq]
          exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
        have hPre3 : checkInstructions ctx (some [])
            (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag) =
            .ok { fallthrough := some [.uint32], branches := [] } := by
          rw [← checkInstructions_norm_id]
          have hEq : normRemapInstrs gMap (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag) =
              normRemapInstrs id (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag) := rfl
          rw [← hEq]
          exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
        have hPre4 : checkInstructions ctx (some [])
            ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
              rrEqualsConst .uint32 Concrete.ObjectKind.closure.code) =
            .ok { fallthrough := some [.uint32], branches := [] } := by
          rw [← checkInstructions_norm_id]
          have hEq : normRemapInstrs gMap ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
              rrEqualsConst .uint32 Concrete.ObjectKind.closure.code) =
              normRemapInstrs id ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
              rrEqualsConst .uint32 Concrete.ObjectKind.closure.code) := rfl
          rw [← hEq]
          exact hLift _ _ _ (by cases recycle <;> exact checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel))
        have hIn : checkInstructions ctx (some [])
            ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
              rrEqualsConst .uint32 Concrete.ObjectKind.closure.code ++ [.ifElse descBody [.unreachable]]) =
            .ok { fallthrough := dft, branches := [] } :=
          ci_append hPre4 (by
            rw [checkInstructions_cons, ci_ifElse_u32 hDescChk hUnr hM hDft]
            simp [Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil])
        have hLive : checkInstructions ctx (some [])
            (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag ++
              [.ifElse ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
                rrEqualsConst .uint32 Concrete.ObjectKind.closure.code ++ [.ifElse descBody [.unreachable]]) [.unreachable]]) =
            .ok { fallthrough := dft, branches := [] } :=
          ci_append hPre3 (by
            rw [checkInstructions_cons, ci_ifElse_u32 hIn hUnr hM hDft]
            simp [Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil])
        have hAlign : checkInstructions ctx (some [])
            ([.localGet ResidentRuntime.objectParam, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++
              rrEqualsConst .uint32 0 ++
              [.ifElse (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag ++
                [.ifElse ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
                  rrEqualsConst .uint32 Concrete.ObjectKind.closure.code ++ [.ifElse descBody [.unreachable]]) [.unreachable]]) [.unreachable]]) =
            .ok { fallthrough := dft, branches := [] } :=
          ci_append hPre2 (by
            rw [checkInstructions_cons, ci_ifElse_u32 hLive hUnr hM hDft]
            simp [Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil])
        exact ci_append hPre1 (by
          have hTop : checkInstructions ctx (some [.uint32])
              [.ifElse [.unreachable]
                ([.localGet ResidentRuntime.objectParam, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++
                  rrEqualsConst .uint32 0 ++
                  [.ifElse (rrLoadFlags ++ [.i32Const .uint32 Concrete.liveFlag, .i32And] ++ rrEqualsConst .uint32 Concrete.liveFlag ++
                    [.ifElse ([.localGet ResidentRuntime.objectParam, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset)] ++
                      rrEqualsConst .uint32 Concrete.ObjectKind.closure.code ++ [.ifElse descBody [.unreachable]]) [.unreachable]]) [.unreachable]])] =
              .ok { fallthrough := dft, branches := [] } := by
            rw [checkInstructions_cons, ci_ifElse_u32 hUnr hAlign hM2 hDft]
            simp [Bind.bind, Except.bind, pure, Except.pure, checkInstructions_nil]
          exact hTop)
      have hBody : checkInstructions ctx (some []) fnA.body = .ok { fallthrough := none, branches := [] } :=
        ci_append hHeapOk (by
          rcases hDft with rfl | rfl
          · rw [checkInstructions_cons, ci_ret0 rfl]; rfl
          · rw [checkInstructions_cons]; simp [checkInstruction, pure, Except.pure]; rfl)
      have hLabNil : collectLabels fnA.body = [] := by
        simp [fnA, rrClosureHeapBody, rrLoadFlags, rrEqualsConst, hDescLab,
          collectLabels_eq_flatMap, collectLabelsInstruction, rrLiveClosureBody, rrRequireFlag]
      unfold validateFunctionWithIndex
      simp only [Bind.bind, Except.bind, hLD, hLabNil, firstDuplicateIndexed?_empty_fvar]
      change (do let flow ← checkInstructions ctx (some []) fnA.body; _) = .ok ()
      rw [hBody]
      simp [Bind.bind, Except.bind, pure, Except.pure]

/-- `ResidentCache.markPersistentFunction descriptors` validates for ANY `descriptors` in
any module with memory, `fir_mark_persistent`, and `fir_heap_frontier`. -/
theorem validateFunction_markPersistent (res : Fir.Wasm.Module)
    (descriptors : Array (Array AbiKind)) (fn : Function)
    (hMem : res.memory.isSome = true)
    (hMark : res.checkIndex.callSignature? (.declaration rcaMarkPersistentName) =
      some { params := #[.tobject], results := #[] })
    (hFront : res.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
      some (ResidentAllocator.frontierFunction 0).signature)
    (hFn : rcaMarkPersistentFn descriptors = .ok fn) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  let markStub : Function := {
    name := rcaMarkPersistentName
    params := #[(⟨`object⟩, .tobject)], results := #[], locals := #[], body := [.ret] }
  let refMod : Fir.Wasm.Module := {
    coreMemRefModule with
    functions := #[markStub, ResidentAllocator.frontierFunction 0] }
  unfold rcaMarkPersistentFn at hFn
  split at hFn
  · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hFn
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
    unfold rcaAlignedBody rcaLiveBody rcaOwnedBody at hFn
    simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
    cases hDesc : rcaDescriptorBody descriptors 0 with
    | error _ => rw [hDesc] at hFn; cases hFn
    | ok descBody =>
        rw [hDesc] at hFn; simp only [Except.ok.injEq] at hFn; subst hFn
        let b1 (d : List Instruction) : List Instruction :=
          [.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.closure.code ++
            [.ifElse d ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse rcaOpaqueBody [.ret]])]
        let b2 (d : List Instruction) : List Instruction :=
          [.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.constructor.code ++
            [.ifElse (rcaMarkSlots rcaConstructorLoop) (b1 d)]
        let b3 (d : List Instruction) : List Instruction :=
          ((([.localGet ⟨`flags⟩] ++ rcaEqualsConst .uint32 Concrete.liveFlag) ++ [.ifElse [] [.unreachable]]) ++
            [.localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset), .localSet ⟨`kind⟩,
             .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset), .localSet ⟨`count⟩,
             .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset), .localSet rcaCaptureCountLocal,
             .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux3Offset), .localSet rcaDescriptorLocal,
             .localGet rcaAddressLocal, .i32Const .uint32 (Concrete.liveFlag + Concrete.persistentFlag), .i32Store .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
             .localGet rcaAddressLocal, .i32Const .uint32 0, .i32Store .uint32 (UInt32.ofNat Concrete.headerRefCountOffset)]) ++ b2 d
        let b4 (d : List Instruction) : List Instruction :=
          ([.localGet ⟨`flags⟩, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++
            rcaEqualsConst .uint32 Concrete.persistentFlag) ++ [.ifElse [.ret] (b3 d)]
        let b5 (d : List Instruction) : List Instruction :=
          ([.localGet ⟨`object⟩, .i32Const .uint32 0, .i32Add, .localSet rcaAddressLocal,
            .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset), .localSet ⟨`flags⟩,
            .localGet ⟨`flags⟩, .i32Const .uint32 Concrete.liveFlag, .i32And] ++
            rcaEqualsConst .uint32 Concrete.liveFlag) ++
            [.ifElse (b4 d)
              ([.localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset), .localSet ⟨`kind⟩] ++
                rcaCanonicalFreedBody)]
        let b6 (d : List Instruction) : List Instruction :=
          ((([.localGet ⟨`object⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU] ++ [.ifElse [.unreachable] []]) ++
            ([.localGet ⟨`object⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++ [.ifElse [.unreachable] []]))) ++ b5 d
        let b7 (d : List Instruction) : List Instruction :=
          ([.localGet ⟨`object⟩] ++ rcaEqualsConst .tobject 0) ++ [.ifElse [.ret] (b6 d)]
        let b8 (d : List Instruction) : List Instruction :=
          [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32And] ++ [.ifElse [.ret] (b7 d)]
        let fnEmpty : Function := {
          name := rcaMarkPersistentName
          params := #[(⟨`object⟩, .tobject)]
          results := #[]
          locals := #[
            (rcaAddressLocal, .uint32), (⟨`flags⟩, .uint32), (⟨`kind⟩, .uint32), (⟨`count⟩, .uint32),
            (rcaCaptureCountLocal, .uint32), (rcaDescriptorLocal, .uint32),
            (⟨`allocationBytes⟩, .uint32), (⟨`allocationEnd⟩, .uint32), (⟨`cursor⟩, .uint32), (⟨`index⟩, .uint32)]
          body := b8 [.unreachable] }
        let ctx0 := plainCheckContext refMod fnEmpty
        have hDescRec : ∀ (n idx : Nat) (db : List Instruction),
            descriptors.size - idx = n →
            rcaDescriptorBody descriptors idx = .ok db →
            collectLabels db = [] ∧
            checkInstructions ctx0 (some []) db = .ok { fallthrough := none, branches := [] } := by
          intro n
          induction n with
          | zero =>
              intro idx db hN hdb
              have hGe : ¬ idx < descriptors.size := by omega
              unfold rcaDescriptorBody at hdb
              simp only [hGe, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at hdb
              subst hdb
              exact ⟨by simp [collectLabels_eq_flatMap, collectLabelsInstruction],
                by rw [checkInstructions_cons, ci_unreachable]; rfl⟩
          | succ m ih =>
              intro idx db hN hdb
              have hLt : idx < descriptors.size := by omega
              unfold rcaDescriptorBody at hdb
              simp only [hLt, ↓reduceDIte, Bind.bind, Except.bind, pure, Except.pure] at hdb
              split at hdb
              · simp [throw, throwThe, MonadExceptOf.throw] at hdb
              · cases hR : rcaDescriptorBody descriptors (idx + 1) with
                | error _ => rw [hR] at hdb; cases hdb
                | ok rdb =>
                    rw [hR] at hdb; simp only [Except.ok.injEq] at hdb; subst hdb
                    obtain ⟨hRLab, hRChk⟩ := ih (idx + 1) rdb (by omega) hR
                    have hOwnLab : collectLabels (rcaDescriptorOwnedFields descriptors[idx]) = [] :=
                      collectLabels_nil_of_flatMap fun p _ => by
                        obtain ⟨k, i⟩ := p; dsimp only
                        cases k.isObjectField <;>
                          simp [rcaMarkCaptureChild, collectLabels_eq_flatMap, collectLabelsInstruction]
                    refine ⟨by
                      simp only [collectLabels_append, rcaEqualsConst, collectLabels_cons,
                        collectLabels_nil, collectLabelsInstruction, hOwnLab, hRLab, List.append_nil], ?_⟩
                    have hMem0 : ctx0.module.memory.isSome = true := rfl
                    have hAddr0 : ctx0.localKind? rcaAddressLocal = some .uint32 := by decide +kernel
                    have hDesc0 : ctx0.localKind? rcaDescriptorLocal = some .uint32 := by decide +kernel
                    have hCap0 : ctx0.localKind? rcaCaptureCountLocal = some .uint32 := by decide +kernel
                    have hMark0 : ctx0.callSignature? (.declaration rcaMarkPersistentName) =
                        some { params := #[.tobject], results := #[] } := by
                      simp only [ctx0, plainCheckContext, CheckContext.callSignature?, refMod, coreMemRefModule,
                        Module.callSignature?, ← Array.find?_toList, List.find?_cons, List.find?_nil,
                        markStub, beq_self_eq_true]
                      simp [Function.signature]
                    have hOwn0 : checkInstructions ctx0 (some []) (rcaDescriptorOwnedFields descriptors[idx]) =
                        .ok { fallthrough := some [], branches := [] } := by
                      refine ci_flatMap_empty fun p _ => ?_
                      obtain ⟨k, i⟩ := p; dsimp only
                      cases k.isObjectField with
                      | false => rfl
                      | true =>
                          simp only [↓reduceIte]
                          unfold rcaMarkCaptureChild
                          rw [checkInstructions_cons, ci_localGet (xs := []) hAddr0]; simp only [List.nil_append, Bind.bind, Except.bind]
                          rw [checkInstructions_cons, ci_i32Load_u32_0 hMem0 rfl rfl]; simp only [Bind.bind, Except.bind]
                          rw [checkInstructions_cons, ci_call_1_0 hMark0]; rfl
                    have hThen : checkInstructions ctx0 (some []) (rcaDescriptorOwnedFields descriptors[idx] ++ [.ret]) =
                        .ok { fallthrough := none, branches := [] } :=
                      ci_append hOwn0 (by rw [checkInstructions_cons, ci_ret0 (by decide +kernel)]; rfl)
                    have hUnr : checkInstructions ctx0 (some []) [.unreachable] = .ok { fallthrough := none, branches := [] } := by
                      rw [checkInstructions_cons, ci_unreachable]; rfl
                    have hCapIf : checkInstructions ctx0 (some [])
                        ([.localGet rcaCaptureCountLocal] ++ rcaEqualsConst .uint32 (UInt32.ofNat descriptors[idx].size) ++
                          [.ifElse (rcaDescriptorOwnedFields descriptors[idx] ++ [.ret]) [.unreachable]]) =
                        .ok { fallthrough := none, branches := [] } := by
                      unfold rcaEqualsConst; simp only [List.cons_append, List.nil_append]
                      rw [checkInstructions_cons, ci_localGet (xs := []) hCap0]; simp only [List.nil_append, Bind.bind, Except.bind]
                      rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                      rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                      rw [checkInstructions_cons, ci_ifElse_u32 hThen hUnr rfl (Or.inr rfl)]; rfl
                    unfold rcaEqualsConst; simp only [List.cons_append, List.nil_append]
                    rw [checkInstructions_cons, ci_localGet (xs := []) hDesc0]; simp only [List.nil_append, Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_i32Const (xs := [.uint32]) rfl]; simp only [List.cons_append, List.nil_append, Bind.bind, Except.bind]
                    rw [checkInstructions_cons, ci_i32Eq_same_0 rfl]; simp only [Bind.bind, Except.bind]
                    have hCapIf' : checkInstructions ctx0 (some [])
                        [.localGet rcaCaptureCountLocal, .i32Const .uint32 (rcaU32 descriptors[idx].size), .i32Eq,
                         .ifElse (rcaDescriptorOwnedFields descriptors[idx] ++ [.ret]) [.unreachable]] =
                        .ok { fallthrough := none, branches := [] } := hCapIf
                    have hIfStep : checkInstruction ctx0 (some [.uint32])
                        (.ifElse [.localGet rcaCaptureCountLocal, .i32Const .uint32 (rcaU32 descriptors[idx].size), .i32Eq,
                         .ifElse (rcaDescriptorOwnedFields descriptors[idx] ++ [.ret]) [.unreachable]] rdb) =
                        .ok { fallthrough := none, branches := [] } :=
                      ci_ifElse_u32 hCapIf' hRChk rfl (Or.inr rfl)
                    have hIfStep' : checkInstructions ctx0 (some [.uint32])
                        [.ifElse [.localGet rcaCaptureCountLocal, .i32Const .uint32 (rcaU32 descriptors[idx].size), .i32Eq,
                         .ifElse (rcaDescriptorOwnedFields descriptors[idx] ++ [.ret]) [.unreachable]] rdb] =
                        .ok { fallthrough := none, branches := [] } := by
                      rw [checkInstructions_cons, hIfStep]; rfl
                    rw [hIfStep']; rfl
        obtain ⟨hDescLab, hDescChk⟩ := hDescRec descriptors.size 0 descBody (Nat.sub_zero _) hDesc
        have hSwapEq : checkInstructions ctx0 (some []) descBody = checkInstructions ctx0 (some []) [.unreachable] := by
          rw [hDescChk, checkInstructions_cons, ci_unreachable]; rfl
        let fnM : Function := { fnEmpty with body := b8 descBody }
        change validateFunctionWithIndex res.checkIndex res fnM = .ok ()
        -- Lift hSwapEq through the outer skeleton via `checkFlowOk` + `decide +kernel`!
        have hP1 : checkInstructions ctx0 (some []) ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.closure.code) =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS1 : checkInstructions ctx0 (some []) (b1 descBody) = checkInstructions ctx0 (some []) (b1 [.unreachable]) := by
          apply ci_append_congr_right hP1
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_then hSwapEq]
        have hP2 : checkInstructions ctx0 (some []) ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.constructor.code) =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS2 : checkInstructions ctx0 (some []) (b2 descBody) = checkInstructions ctx0 (some []) (b2 [.unreachable]) := by
          apply ci_append_congr_right hP2
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS1]
        have hP3 : checkInstructions ctx0 (some [])
            ((([.localGet ⟨`flags⟩] ++ rcaEqualsConst .uint32 Concrete.liveFlag) ++ [.ifElse [] [.unreachable]]) ++
              [.localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset), .localSet ⟨`kind⟩,
               .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset), .localSet ⟨`count⟩,
               .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset), .localSet rcaCaptureCountLocal,
               .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux3Offset), .localSet rcaDescriptorLocal,
               .localGet rcaAddressLocal, .i32Const .uint32 (Concrete.liveFlag + Concrete.persistentFlag), .i32Store .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
               .localGet rcaAddressLocal, .i32Const .uint32 0, .i32Store .uint32 (UInt32.ofNat Concrete.headerRefCountOffset)]) =
            .ok { fallthrough := some [], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS3 : checkInstructions ctx0 (some []) (b3 descBody) = checkInstructions ctx0 (some []) (b3 [.unreachable]) :=
          ci_append_congr_right hP3 hS2
        have hP4 : checkInstructions ctx0 (some [])
            ([.localGet ⟨`flags⟩, .i32Const .uint32 Concrete.persistentFlag, .i32And] ++ rcaEqualsConst .uint32 Concrete.persistentFlag) =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS4 : checkInstructions ctx0 (some []) (b4 descBody) = checkInstructions ctx0 (some []) (b4 [.unreachable]) := by
          apply ci_append_congr_right hP4
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS3]
        have hP5 : checkInstructions ctx0 (some [])
            ([.localGet ⟨`object⟩, .i32Const .uint32 0, .i32Add, .localSet rcaAddressLocal,
              .localGet rcaAddressLocal, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset), .localSet ⟨`flags⟩,
              .localGet ⟨`flags⟩, .i32Const .uint32 Concrete.liveFlag, .i32And] ++ rcaEqualsConst .uint32 Concrete.liveFlag) =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS5 : checkInstructions ctx0 (some []) (b5 descBody) = checkInstructions ctx0 (some []) (b5 [.unreachable]) := by
          apply ci_append_congr_right hP5
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_then hS4]
        have hP6 : checkInstructions ctx0 (some [])
            ((([.localGet ⟨`object⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU] ++ [.ifElse [.unreachable] []]) ++
              ([.localGet ⟨`object⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)), .i32And] ++ [.ifElse [.unreachable] []]))) =
            .ok { fallthrough := some [], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS6 : checkInstructions ctx0 (some []) (b6 descBody) = checkInstructions ctx0 (some []) (b6 [.unreachable]) :=
          ci_append_congr_right hP6 hS5
        have hP7 : checkInstructions ctx0 (some []) ([.localGet ⟨`object⟩] ++ rcaEqualsConst .tobject 0) =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS7 : checkInstructions ctx0 (some []) (b7 descBody) = checkInstructions ctx0 (some []) (b7 [.unreachable]) := by
          apply ci_append_congr_right hP7
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS6]
        have hP8 : checkInstructions ctx0 (some []) [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32And] =
            .ok { fallthrough := some [.uint32], branches := [] } :=
          checkInstructions_of_checkFlowOk _ _ _ _ _ (by decide +kernel)
        have hS8 : checkInstructions ctx0 (some []) (b8 descBody) = checkInstructions ctx0 (some []) (b8 [.unreachable]) := by
          apply ci_append_congr_right hP8
          rw [checkInstructions_cons, checkInstructions_cons, ci_ifElse_congr_else hS7]
        have hEmptyBody : fnEmpty.body = b8 [.unreachable] := rfl
        have hBaseOk : checkInstructions ctx0 (some []) fnEmpty.body = .ok { fallthrough := none, branches := [] } :=
          checkInstructions_of_checkNoneOk _ _ (by decide +kernel)
        have hOuterCheck : checkInstructions ctx0 (some []) fnM.body = .ok { fallthrough := none, branches := [] } :=
          hS8.trans (hEmptyBody ▸ hBaseOk)
        have hLabNodup : ((collectLabels fnM.body).map (·.name)).Nodup := by
          have hEqL : collectLabels fnM.body = collectLabels fnEmpty.body := by
            rw [hEmptyBody]
            simp only [fnM, b8, b7, b6, b5, b4, b3, b2, b1, collectLabels_append,
              collectLabels_cons, collectLabels_nil, collectLabelsInstruction, hDescLab]
            rfl
          rw [hEqL]; decide +kernel
        have hLDNodupM : (((fnM.params ++ fnM.locals).map (·.fst.name)).toList).Nodup := by
          dsimp only [fnM, fnEmpty]; decide +kernel
        have hBodyCheck : checkInstructions (plainCheckContext refMod fnM) (some []) fnM.body =
            .ok { fallthrough := none, branches := [] } := by
          rw [← checkInstructions_norm_id]
          exact checkInstructions_normRemap_mono id (ctx1 := ctx0) (ctx2 := plainCheckContext refMod fnM)
            rfl (fun v k h => h) rfl (fun h => h) (fun _ _ h => h) (fun _ _ h => h) hOuterCheck
        exact validateFunction_of_normRemap id refMod res fnM fnM
          { fallthrough := none, branches := [] }
          hLDNodupM hLabNodup rfl rfl rfl (fun _ => hMem)
          (fun idx k hG => by simp [refMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hG)
          (refMod_calls_of_fns refMod res rfl fun f hf => by
            simp only [refMod, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · simpa [markStub, Function.signature] using hMark
            · exact hFront)
          hBodyCheck rfl trivial


end Fir.Compiler.LinkCoverageGeneral
