import Fir.Compiler.LinkCoverage.General
import Fir.Compiler.LinkCoverage.ExtNames

/-!
# Stack validation for the numeric caller rewrites

The arithmetic, shift, USize and big-numeric rewrites replace a declaration
call with an instruction sequence. Each proof runs that exact body over an
arbitrary stack below or in unreachable code, with the temporary locals
and the fallback signature supplied by the linker.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage Fir.Compiler.LinkCoverage
open Internal

/-- Simple `fir_*` helper name shape shared by all resident external helpers. -/
def isFirSimpleName : Name → Bool
  | .str .anonymous s => hasPrefix s "fir_"
  | _ => false

/-- Structural check that every declaration call in an instruction tree targets a
resident `fir_*` helper name (`isFirSimpleName = true`), never a Lean source/extern name. -/
def callsAllFirInstr : Instruction → Bool
  | .call (.declaration c) => isFirSimpleName c
  | .block _ body | .loop _ body => callsAllFirList body
  | .ifElse t e => callsAllFirList t && callsAllFirList e
  | _ => true
where
  callsAllFirList : List Instruction → Bool
    | [] => true
    | i :: rest => callsAllFirInstr i && callsAllFirList rest

namespace InlineProof

/- The prefix can be either an arbitrary caller stack or unreachable code.
Keeping it abstract lets the two cases share the same instruction proofs. -/
def frame (p : Option OperandStack) (xs : OperandStack) := p.map (· ++ xs)
def Runs (ctx : CheckContext) (p : Option OperandStack)
    (xs : OperandStack) (code : List Instruction) (ys : OperandStack) : Prop :=
  checkInstructions ctx (frame p xs) code =
    .ok { fallthrough := frame p ys, branches := [] } ∧ collectLabels code = []

variable {c : CheckContext} {p : Option OperandStack}
    {xs ys zs : OperandStack} {i : Instruction} {is : List Instruction}
    {k a b : AbiKind} {v : FVarId} {u : UInt32}

theorem done : Runs c p xs [] xs := ⟨ci_nil, collectLabels_nil⟩

theorem next (h : checkInstruction c (frame p xs) i =
    .ok { fallthrough := frame p ys, branches := [] })
    (hl : collectLabelsInstruction i = []) (r : Runs c p ys is zs) : Runs c p xs (i :: is) zs :=
  ⟨ci_step h r.1, by rw [collectLabels_cons, hl, r.2]; rfl⟩

theorem read (h : c.localKind? v = some k)
    (r : Runs c p (xs ++ [k]) is zs) : Runs c p xs (.localGet v :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => simp [frame, checkInstruction, h, pure, Except.pure]
  | some pre => simpa [frame] using ci_localGet (xs := pre ++ xs) h

theorem write (h : c.localKind? v = some k) (ok : a.leanCompatible k = true)
    (r : Runs c p xs is zs) : Runs c p (xs ++ [a]) (.localSet v :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  have pop (ls : OperandStack) : popKinds c.function.name (ls ++ [a]) [k] = .ok ls := by
    have hm : stackMatches [a] [k] = true := by simpa [stackMatches] using ok
    simp [popKinds, hm, pure, Except.pure]
  cases p <;> simp only [frame, Option.map, ← List.append_assoc, checkInstruction, h, Option.mapM,
    pop, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

theorem konst (h : k.valueType = .i32)
    (r : Runs c p (xs ++ [k]) is zs) : Runs c p xs (.i32Const k u :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => simp [frame, checkInstruction, h, pure, Except.pure, show (ValueType.i32 == ValueType.i32) = true from rfl]
  | some pre => simpa [frame] using ci_i32Const (xs := pre ++ xs) (ctx := c) (v := u) h

theorem load (preStack : OperandStack) (m : c.module.memory.isSome = true) (ha : a.valueType = .i32)
    (hk : k.valueType = .i32) (r : Runs c p (preStack ++ [k]) is zs) :
    Runs c p (preStack ++ [a]) (.i32Load k u :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => simp [frame, checkInstruction, checkLoadPhysical, m, hk, Option.mapM, show (ValueType.i32 == ValueType.i32) = true from rfl,
      Bind.bind, Except.bind, pure, Except.pure]
  | some pre => simpa [frame] using ci_i32Load_u32 (xs := pre ++ preStack) (off := u) m ha hk

theorem store (m : c.module.memory.isSome = true) (hk : k.valueType = .i32)
    (r : Runs c p [] is zs) : Runs c p [.uint32,k] (.i32Store k u :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => simp [frame, checkInstruction, checkStorePhysical, m, hk, Option.mapM, show (ValueType.i32 == ValueType.i32) = true from rfl,
      Bind.bind, Except.bind, pure, Except.pure]
  | some pre => simpa [frame] using ci_i32Store_u32 (xs := pre) (off := u) m hk

theorem binary (op : i = .i32And ∨ i = .i32ShrU ∨ i = .i32Add ∨ i = .i32LtU)
    (ha : a.valueType = .i32) (hb : b.valueType = .i32)
    (r : Runs c p [.uint32] is zs) : Runs c p [a,b] (i :: is) zs := by
  refine next ?_ (by rcases op with rfl | rfl | rfl | rfl <;> simp [collectLabelsInstruction]) r
  cases p with
  | none => rcases op with rfl | rfl | rfl | rfl <;> rfl
  | some pre =>
    have h := ci_i32LtU (ctx := c) (xs := pre) ha hb
    rcases op with rfl | rfl | rfl | rfl <;> exact h

theorem equal (hk : k.valueType = .i32)
    (r : Runs c p [.uint32] is zs) : Runs c p [k,k] (.i32Eq :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => rfl
  | some pre => exact ci_i32Eq_same hk

theorem invoke {t : CallTarget} {sig : Signature} (h : c.callSignature? t = some sig)
    (r : Runs c p sig.results.toList is zs) :
    Runs c p sig.params.toList (.call t :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => simp [frame, checkInstruction, h, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  | some pre => exact ci_call_exact h

theorem branch {t e : List Instruction}
    (ht : Runs c p [] t []) (he : Runs c p [] e []) (r : Runs c p [] is zs) :
    Runs c p [.uint32] (.ifElse t e :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction, ht.2, he.2]) r
  have ht := ht.1
  have he := he.1
  unfold frame at ht he
  cases p with
  | none =>
    simp only [Option.map] at ht he
    simp [frame, checkInstruction, ht, he, mergeFallthrough, Option.mapM,
      Bind.bind, Except.bind, pure, Except.pure]
  | some pre =>
    have pop : popKinds c.function.name (pre ++ [.uint32]) [.uint32] = .ok pre := by
      have hm : stackMatches [.uint32] [.uint32] = true := rfl
      simp [popKinds, hm, pure, Except.pure]
    simp only [Option.map, List.append_nil] at ht he
    simp [frame, checkInstruction, pop, ht, he, mergeFallthrough, stackEquivalent_refl,
      Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

/-- The arithmetic rules inspect an arbitrary prefix of the caller's
operand stack. Their tests consume two words and leave an i32. -/
theorem word (below : OperandStack)
    (op : i = .i32And ∨ i = .i32ShrU ∨ i = .i32Add ∨ i = .i32LtU ∨ i = .i32Sub ∨
      i = .i32LeU ∨ i = .i32RemU ∨ i = .i32Shl ∨ i = .i32Or)
    (ha : a.valueType = .i32) (hb : b.valueType = .i32)
    (r : Runs c p (below ++ [.uint32]) is zs) : Runs c p (below ++ [a,b]) (i :: is) zs := by
  refine next ?_ ?_ r
  · cases p with
    | none => rcases op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | some pre =>
      have h := ci_i32LtU (ctx := c) (xs := pre ++ below) ha hb
      simp only [frame, Option.map, ← List.append_assoc]
      rcases op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h
  · rcases op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [collectLabelsInstruction]

theorem wideConst {u : UInt64} (r : Runs c p (xs ++ [.uint64]) is zs) :
    Runs c p xs (.i64Const .uint64 u :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => rfl
  | some pre => simpa [frame] using ci_i64Const (xs := pre ++ xs) (ctx := c) (v := u) (k := .uint64) rfl

theorem wide (op : i = .i64Mul ∨ i = .i64Shl ∨ i = .i64Or)
    (r : Runs c p [.uint64] is zs) : Runs c p [.uint64,.uint64] (i :: is) zs := by
  refine next ?_ (by rcases op with rfl | rfl | rfl <;> simp [collectLabelsInstruction]) r
  cases p with
  | none => rcases op with rfl | rfl | rfl <;> rfl
  | some pre =>
    have ok : checkBinaryPhysical c (some (pre ++ [.uint64, .uint64])) .i64 .uint64 =
        .ok { fallthrough := some (pre ++ [.uint64]), branches := [] } := by
      have h : ¬ (pre.length + 2 < 2) := by omega
      simp [checkBinaryPhysical, Option.mapM, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, h, AbiKind.valueType, show (ValueType.i64 == .i64) = true from rfl]
    rcases op with rfl | rfl | rfl <;> exact ok

theorem wideLt (r : Runs c p [.uint32] is zs) : Runs c p [.uint64,.uint64] (.i64LtU :: is) zs := by
  refine next ?_ (by simp [collectLabelsInstruction]) r
  cases p with
  | none => rfl
  | some pre =>
    have h : ¬ (pre.length + 2 < 2) := by omega
    simp [frame, checkInstruction, checkBinaryPhysical, Option.mapM, Bind.bind, Except.bind,
      pure, Except.pure, Functor.map, Except.map, h, AbiKind.valueType,
      show (ValueType.i64 == .i64) = true from rfl]

private theorem unary (below : OperandStack) (input : ValueType) (ha : a.valueType = input)
    (op : ∀ st, checkInstruction c st i = checkUnaryPhysical c st input k)
    (labels : collectLabelsInstruction i = []) (r : Runs c p (below ++ [k]) is zs) :
    Runs c p (below ++ [a]) (i :: is) zs := by
  refine next ?_ labels r
  rw [op]
  have inputEq : (input == input) = true := by cases input <;> rfl
  cases p <;> simp [frame, ← List.append_assoc, checkUnaryPhysical, ha, inputEq, Option.mapM,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem extend (below : OperandStack) (ha : a.valueType = .i32)
    (r : Runs c p (below ++ [.uint64]) is zs) :
    Runs c p (below ++ [a]) (.i64ExtendI32U .uint64 :: is) zs :=
  unary below .i32 ha (fun _ => rfl) (by simp [collectLabelsInstruction]) r

theorem wrap (hk : k.valueType = .i32) (r : Runs c p [k] is zs) :
    Runs c p [.uint64] (.i32WrapI64 k :: is) zs := by
  refine unary [] .i64 rfl ?_ (by simp [collectLabelsInstruction]) r
  intro st
  simp only [checkInstruction, hk, show (ValueType.i32 == .i32) = true from rfl, ↓reduceIte]

theorem eqz (r : Runs c p [.uint32] is zs) : Runs c p [.uint32] (.i32Eqz :: is) zs :=
  unary [] .i32 rfl (fun _ => rfl) (by simp [collectLabelsInstruction]) r


/-- The arithmetic and decision rewrites have a common immediate test and
a shared out-of-line branch with the original signature. -/
def pairBody (left right out : FVarId) (t : CallTarget) (hot : List Instruction) :
    List Instruction :=
  [.localSet right, .localSet left, .localGet left, .i32Const .uint32 1, .i32And,
    .localGet right, .i32Const .uint32 1, .i32And, .i32And,
    .ifElse hot [.localGet left, .localGet right, .call t, .localSet out], .localGet out]

theorem pair {ctx : CheckContext} {left right out : FVarId} {t : CallTarget}
    {hot : List Instruction} (hl : ctx.localKind? left = some .tobject)
    (hr : ctx.localKind? right = some .tobject) (ho : ctx.localKind? out = some k)
    (hc : ctx.callSignature? t = some ⟨#[.tobject, .tobject], #[k]⟩)
    (hotOk : ∀ labs p, Runs {ctx with labels := labs} p [] hot []) :
    StackPolymorphicFor ctx ⟨#[.tobject, .tobject], #[k]⟩ (pairBody left right out t hot) := by
  have run (labs : List LabelTarget) (base : Option OperandStack) (actual : OperandStack)
      (hm : stackMatches actual [.tobject, .tobject] = true) :
      Runs {ctx with labels := labs} base actual (pairBody left right out t hot) [k] := by
    let ctx' := {ctx with labels := labs}
    have hl : ctx'.localKind? left = some .tobject := hl
    have hr : ctx'.localKind? right = some .tobject := hr
    have ho : ctx'.localKind? out = some k := ho
    have hc : ctx'.callSignature? t = some ⟨#[.tobject, .tobject], #[k]⟩ := hc
    have len := stackMatches_len_eq hm
    obtain ⟨a0, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    obtain ⟨a1, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    have hn : actual = [] := by simpa using len
    subst actual
    simp [stackMatches] at hm
    refine write (xs := [a0]) hr hm.2 (write (xs := []) hl hm.1 (read hl ?_))
    refine konst (k := .uint32) rfl (binary (.inl rfl) rfl rfl (read hr ?_))
    refine konst (k := .uint32) rfl (word [.uint32] (.inl rfl) rfl rfl ?_)
    refine binary (.inl rfl) rfl rfl (branch (hotOk labs base) ?_ (read ho done))
    exact read hl (read hr (invoke hc (write (xs := []) ho (by cases k <;> rfl) done)))
  have dead := fun labs => run labs none [.tobject, .tobject] (by decide +kernel)
  exact ⟨(dead []).2, fun labs remaining actual h => (run labs (some remaining) actual h).1,
    fun labs => (dead labs).1⟩


/-- Re-encode an immediate payload and store the result. -/
theorem box {out : FVarId} (h : c.localKind? out = some .tobject) :
    Runs c p [.uint64] [.i64Const .uint64 1, .i64Shl, .i64Const .uint64 1, .i64Or,
      .i32WrapI64 .tagged, .localSet out] [] :=
  wideConst (wide (.inr (.inl rfl)) (wideConst (wide (.inr (.inr rfl))
    (wrap rfl (write (xs := []) h rfl done)))))

theorem payload (below : OperandStack) (h : c.localKind? v = some .tobject)
    (r : Runs c p (below ++ [.uint32]) is zs) :
    Runs c p below (.localGet v :: .i32Const .uint32 1 :: .i32ShrU :: is) zs :=
  by
    refine read h (konst rfl ?_)
    rw [List.append_assoc]
    exact word below (.inr (.inl rfl)) rfl rfl r

def landRewrite : ResidentCallSite.Rewrite := ResidentNatArithmetic.callSiteRewrites[0]!

theorem land_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ landRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentNatArithmetic.externalName `Nat.land)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx landRewrite.signature landRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_result⟩, .tobject) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject := ho
  refine read hl (read hr (binary (.inl rfl) rfl rfl ?_))
  exact extend [] rfl (wrap rfl (write (xs := []) ho rfl done))


def modRewrite : ResidentCallSite.Rewrite := ResidentNatArithmetic.callSiteRewrites[1]!

theorem mod_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ modRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentNatArithmetic.externalName `Nat.mod)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx modRewrite.signature modRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_result⟩, .tobject) (by decide +kernel)
  have hx : ctx.localKind? ⟨`_fir_inline_Nat_binary_left_payload⟩ = some .uint32 :=
    hLoc (⟨`_fir_inline_Nat_binary_left_payload⟩, .uint32) (by decide +kernel)
  have hy : ctx.localKind? ⟨`_fir_inline_Nat_binary_right_payload⟩ = some .uint32 :=
    hLoc (⟨`_fir_inline_Nat_binary_right_payload⟩, .uint32) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject := ho
  have hx : c.localKind? ⟨`_fir_inline_Nat_binary_left_payload⟩ = some .uint32 := hx
  have hy : c.localKind? ⟨`_fir_inline_Nat_binary_right_payload⟩ = some .uint32 := hy
  refine payload [] hr (write (xs := []) hy rfl (read hy (eqz (branch ?_ ?_ done))))
  · exact read hl (write (xs := []) ho rfl done)
  · refine payload [] hl (write (xs := []) hx rfl (read hx (read hy ?_)))
    exact word [] (by simp) rfl rfl (extend [] rfl (box ho))

def mulRewrite : ResidentCallSite.Rewrite := ResidentNatArithmetic.callSiteRewrites[2]!

theorem mul_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ mulRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx mulRewrite.signature mulRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_binary_result⟩, .tobject) (by decide +kernel)
  have hx : ctx.localKind? ⟨`_fir_inline_Nat_mul_product⟩ = some .uint64 :=
    hLoc (⟨`_fir_inline_Nat_mul_product⟩, .uint64) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_binary_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_binary_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_binary_result⟩ = some .tobject := ho
  have hx : c.localKind? ⟨`_fir_inline_Nat_mul_product⟩ = some .uint64 := hx
  have hc : c.callSignature? (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩ := hCall
  refine payload [] hl (extend [] rfl (payload [.uint64] hr (extend [.uint64] rfl ?_)))
  refine wide (.inl rfl) (write (xs := []) hx rfl (read hx (wideConst (wideLt ?_))))
  refine branch (read hx (box ho)) ?_ done
  exact read hl (read hr (invoke hc (write (xs := []) ho rfl done)))

def shiftRightRewrite : ResidentCallSite.Rewrite := ResidentNatShift.callSiteRewrites[0]!

theorem shiftRight_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ shiftRightRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration ResidentNatShift.helperName) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx shiftRightRewrite.signature shiftRightRewrite.body := by
  have hl : ctx.localKind? ⟨`inlineNatShiftRightValue⟩ = some .tobject :=
    hLoc (⟨`inlineNatShiftRightValue⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`inlineNatShiftRightCountParam⟩ = some .tobject :=
    hLoc (⟨`inlineNatShiftRightCountParam⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`inlineNatShiftRightResult⟩ = some .tobject :=
    hLoc (⟨`inlineNatShiftRightResult⟩, .tobject) (by decide +kernel)
  have hx : ctx.localKind? ⟨`inlineNatShiftRightCount⟩ = some .uint32 :=
    hLoc (⟨`inlineNatShiftRightCount⟩, .uint32) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`inlineNatShiftRightValue⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`inlineNatShiftRightCountParam⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`inlineNatShiftRightResult⟩ = some .tobject := ho
  have hx : c.localKind? ⟨`inlineNatShiftRightCount⟩ = some .uint32 := hx
  refine payload [] hr (write (xs := []) hx rfl (read hx (konst rfl ?_)))
  refine binary (by simp) rfl rfl (branch ?_ ?_ done)
  · refine payload [] hl (read hx (binary (.inr (.inl rfl)) rfl rfl ?_))
    exact extend [] rfl (box ho)
  · exact konst rfl (write (xs := []) ho rfl done)


def addRewrite : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[0]!

theorem add_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ addRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.add)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx addRewrite.signature addRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_add_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_add_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_add_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_add_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_add_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_add_result⟩, .tobject) (by decide +kernel)
  have hx : ctx.localKind? ⟨`_fir_inline_Nat_add_payload⟩ = some .uint32 :=
    hLoc (⟨`_fir_inline_Nat_add_payload⟩, .uint32) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_add_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_add_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_add_result⟩ = some .tobject := ho
  have hx : c.localKind? ⟨`_fir_inline_Nat_add_payload⟩ = some .uint32 := hx
  have hc : c.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.add)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩ := hCall
  refine payload [] hl (payload [.uint32] hr (binary (by simp) rfl rfl ?_))
  refine write (xs := []) hx rfl (read hx (konst rfl (binary (by simp) rfl rfl ?_)))
  refine branch (read hx (extend [] rfl (box ho))) ?_ done
  exact read hl (read hr (invoke hc (write (xs := []) ho rfl done)))

def subRewrite : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[1]!

theorem sub_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ subRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.sub)) =
      some ⟨#[.tobject, .tobject], #[.tobject]⟩) :
    StackPolymorphicFor ctx subRewrite.signature subRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_sub_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_sub_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_sub_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_sub_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_sub_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_sub_result⟩, .tobject) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_sub_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_sub_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_sub_result⟩ = some .tobject := ho
  refine read hl (read hr (binary (by simp) rfl rfl (branch ?_ ?_ done)))
  · exact konst rfl (write (xs := []) ho rfl done)
  · refine read hl (read hr (word [] (by simp) rfl rfl (konst rfl ?_)))
    refine binary (by simp) rfl rfl (extend [] rfl ?_)
    exact wrap rfl (write (xs := []) ho rfl done)

def decEqRewrite : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[2]!

theorem decEq_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ decEqRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.decEq)) =
      some ⟨#[.tobject, .tobject], #[.uint8]⟩) :
    StackPolymorphicFor ctx decEqRewrite.signature decEqRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 :=
    hLoc (⟨`_fir_inline_Nat_decision_result⟩, .uint8) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 := ho
  refine read hl (read hr (equal rfl ?_))
  exact extend [] rfl (wrap rfl (write (xs := []) ho rfl done))

def decLtRewrite : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[3]!

theorem decLt_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ decLtRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.decLt)) =
      some ⟨#[.tobject, .tobject], #[.uint8]⟩) :
    StackPolymorphicFor ctx decLtRewrite.signature decLtRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 :=
    hLoc (⟨`_fir_inline_Nat_decision_result⟩, .uint8) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 := ho
  refine read hl (read hr (binary (by simp) rfl rfl ?_))
  exact extend [] rfl (wrap rfl (write (xs := []) ho rfl done))

def decLeRewrite : ResidentCallSite.Rewrite := ResidentBigNumeric.callSiteRewrites[4]!

theorem decLe_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ decLeRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentBigNumeric.externalName `Nat.decLe)) =
      some ⟨#[.tobject, .tobject], #[.uint8]⟩) :
    StackPolymorphicFor ctx decLeRewrite.signature decLeRewrite.body := by
  have hl : ctx.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_left⟩, .tobject) (by decide +kernel)
  have hr : ctx.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_Nat_decision_right⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 :=
    hLoc (⟨`_fir_inline_Nat_decision_result⟩, .uint8) (by decide +kernel)
  refine pair hl hr ho hCall ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hl : c.localKind? ⟨`_fir_inline_Nat_decision_left⟩ = some .tobject := hl
  have hr : c.localKind? ⟨`_fir_inline_Nat_decision_right⟩ = some .tobject := hr
  have ho : c.localKind? ⟨`_fir_inline_Nat_decision_result⟩ = some .uint8 := ho
  refine read hl (read hr (word [] (by simp) rfl rfl ?_))
  exact extend [] rfl (wrap rfl (write (xs := []) ho rfl done))


/-- The two USize conversions branch on one input word. -/
theorem single {ctx : CheckContext} {src out : FVarId} {t : CallTarget}
    {hot : List Instruction} (hv : ctx.localKind? src = some a)
    (ho : ctx.localKind? out = some k)
    (hc : ctx.callSignature? t = some ⟨#[a], #[k]⟩)
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) (op : i = .i32And ∨ i = .i32LtU)
    (hotOk : ∀ labs p, Runs {ctx with labels := labs} p [] hot []) :
    StackPolymorphicFor ctx ⟨#[a], #[k]⟩ [.localSet src, .localGet src, .i32Const b u, i,
      .ifElse hot [.localGet src, .call t, .localSet out], .localGet out] := by
  have run (labs : List LabelTarget) (base : Option OperandStack) (actual : OperandStack)
      (hm : stackMatches actual [a] = true) :
      Runs {ctx with labels := labs} base actual [.localSet src, .localGet src, .i32Const b u, i,
        .ifElse hot [.localGet src, .call t, .localSet out], .localGet out] [k] := by
    let ctx' := {ctx with labels := labs}
    have hv : ctx'.localKind? src = some a := hv
    have ho : ctx'.localKind? out = some k := ho
    have hc : ctx'.callSignature? t = some ⟨#[a], #[k]⟩ := hc
    have len := stackMatches_len_eq hm
    obtain ⟨a0, actual, rfl⟩ := List.exists_cons_of_ne_nil (show actual ≠ [] from by intro e; simp [e] at len)
    have hn : actual = [] := by simpa using len
    subst actual
    simp [stackMatches] at hm
    refine write (xs := []) hv hm (read hv (konst hb ?_))
    refine binary (by rcases op with rfl | rfl <;> simp) ha hb (branch (hotOk labs base) ?_ (read ho done))
    exact read hv (invoke hc (write (xs := []) ho (by cases k <;> rfl) done))
  have dead := fun labs => run labs none [a] (by cases a <;> rfl)
  exact ⟨(dead []).2, fun labs remaining actual h => (run labs (some remaining) actual h).1,
    fun labs => (dead labs).1⟩

def ofNatRewrite : ResidentCallSite.Rewrite := ResidentUSize.callSiteRewrites[0]!

theorem ofNat_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ ofNatRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentUSize.externalName `USize.ofNat)) =
      some ⟨#[.tobject], #[.usize]⟩) :
    StackPolymorphicFor ctx ofNatRewrite.signature ofNatRewrite.body := by
  have hv : ctx.localKind? ⟨`_fir_inline_USize_ofNat_value⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_USize_ofNat_value⟩, .tobject) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_USize_ofNat_result⟩ = some .usize :=
    hLoc (⟨`_fir_inline_USize_ofNat_result⟩, .usize) (by decide +kernel)
  refine single hv ho hCall rfl rfl (by simp) ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hv : c.localKind? ⟨`_fir_inline_USize_ofNat_value⟩ = some .tobject := hv
  have ho : c.localKind? ⟨`_fir_inline_USize_ofNat_result⟩ = some .usize := ho
  exact payload [] hv (extend [] rfl (wrap rfl (write (xs := []) ho rfl done)))

def toNatRewrite : ResidentCallSite.Rewrite := ResidentUSize.callSiteRewrites[1]!

theorem toNat_stack (ctx : CheckContext)
    (hLoc : ∀ l ∈ toNatRewrite.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ctx.callSignature? (.declaration (ResidentUSize.externalName `USize.toNat)) =
      some ⟨#[.usize], #[.tobject]⟩) :
    StackPolymorphicFor ctx toNatRewrite.signature toNatRewrite.body := by
  have hv : ctx.localKind? ⟨`_fir_inline_USize_toNat_value⟩ = some .usize :=
    hLoc (⟨`_fir_inline_USize_toNat_value⟩, .usize) (by decide +kernel)
  have ho : ctx.localKind? ⟨`_fir_inline_USize_toNat_result⟩ = some .tobject :=
    hLoc (⟨`_fir_inline_USize_toNat_result⟩, .tobject) (by decide +kernel)
  refine single hv ho hCall rfl rfl (by simp) ?_
  intro labs p
  let c := {ctx with labels := labs}
  have hv : c.localKind? ⟨`_fir_inline_USize_toNat_value⟩ = some .usize := hv
  have ho : c.localKind? ⟨`_fir_inline_USize_toNat_result⟩ = some .tobject := ho
  refine read hv (konst rfl (word [] (by simp) rfl rfl (konst rfl ?_)))
  exact word [] (by simp) rfl rfl (extend [] rfl (wrap rfl (write (xs := []) ho rfl done)))

def bodySafe (r : ResidentCallSite.Rewrite) : Bool :=
  r.body.all noRuntimeOpBool && r.body.all noGlobalAccessBool &&
  callsAllFirInstr.callsAllFirList r.body


/-- Numeric registry entries in linker order, without the Array step. -/
def numericSites : List ResidentCallSite.Rewrite :=
  [addRewrite, subRewrite, decEqRewrite, decLtRewrite, decLeRewrite,
    landRewrite, modRewrite, mulRewrite, shiftRightRewrite, ofNatRewrite, toNatRewrite]

open Lean Elab Command in
local elab "site_private " mod:ident decl:ident " as " aliasName:ident : command => do
  let base := mod.getId
  let hidden := mkPrivateNameCore base (base ++ decl.getId)
  let nm := if (← getEnv).contains hidden then hidden else base ++ decl.getId
  unless (← getEnv).contains nm do throwError "missing declaration {nm}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ aliasName.getId) nm

site_private Fir.Wasm.Emit.ResidentBigNumeric natAddCallSiteRewriteFor as bigAdd
site_private Fir.Wasm.Emit.ResidentBigNumeric natSubCallSiteRewriteFor as bigSub
site_private Fir.Wasm.Emit.ResidentBigNumeric natDecisionCallSiteRewriteFor as bigDecision
site_private Fir.Wasm.Emit.ResidentNatArithmetic landCallSiteRewrite as rawLand
site_private Fir.Wasm.Emit.ResidentNatArithmetic modCallSiteRewrite as rawMod
site_private Fir.Wasm.Emit.ResidentNatArithmetic mulCallSiteRewrite as rawMul
site_private Fir.Wasm.Emit.ResidentUSize ofNatCallSiteRewrite as rawOfNat
site_private Fir.Wasm.Emit.ResidentUSize toNatCallSiteRewrite as rawToNat

set_option maxHeartbeats 800000 in
theorem numericSafe : numericSites.all bodySafe = true := by
  obtain ⟨_, _, _, _, add, eq, sub, _, lt, le, _⟩ := rbnExt_eval
  have land : ResidentNatArithmetic.externalName `Nat.land = ExtNames.plainExtName `Nat.land :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  have mod : ResidentNatArithmetic.externalName `Nat.mod = ExtNames.plainExtName `Nat.mod :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  have mul : ResidentNatArithmetic.externalName `Nat.mul = ExtNames.plainExtName `Nat.mul :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  have ofNat : ResidentUSize.externalName `USize.ofNat = ExtNames.plainExtName `USize.ofNat :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  have toNat : ResidentUSize.externalName `USize.toNat = ExtNames.plainExtName `USize.toNat :=
    ExtNames.externalName_eq_plain (by decide +kernel)
  change [bigAdd `Nat.add (ResidentBigNumeric.externalName `Nat.add),
    bigSub `Nat.sub (ResidentBigNumeric.externalName `Nat.sub),
    bigDecision `Nat.decEq (ResidentBigNumeric.externalName `Nat.decEq) .i32Eq,
    bigDecision `Nat.decLt (ResidentBigNumeric.externalName `Nat.decLt) .i32LtU,
    bigDecision `Nat.decLe (ResidentBigNumeric.externalName `Nat.decLe) .i32LeU,
    rawLand, rawMod, rawMul, shiftRightRewrite, rawOfNat, rawToNat].all bodySafe = true
  simp only [add, sub, eq, lt, le, rawLand, rawMod, rawMul, rawOfNat, rawToNat,
    land, mod, mul, ofNat, toNat]
  decide +kernel


/-- The numeric step has a second pass which redirects to big-number
helpers. Other declaration rewrites use the ordinary external helper. -/
def fallbackName (d : Name) : Name :=
  if ResidentNumeric.externalDeclarations.contains d then ResidentBigNumeric.externalName d
  else ResidentNumeric.externalName d

theorem numeric_coverage (rw : ResidentCallSite.Rewrite) (hr : rw ∈ numericSites)
    (ctx : CheckContext)
    (hLoc : ∀ l ∈ rw.locals.toList, ctx.localKind? l.1 = some l.2)
    (hCall : ∀ n, rw.target = .declaration n →
      ctx.callSignature? (.declaration (fallbackName n)) = some rw.signature) :
    StackPolymorphicFor ctx rw.signature rw.body ∧
    (∀ i ∈ rw.body, NoRuntimeOpInstr i) ∧ rw.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList rw.body = true := by
  have safe := List.all_eq_true.mp numericSafe rw hr
  simp only [bodySafe, Bool.and_eq_true] at safe
  refine ⟨?_, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp safe.1.1 i hi), safe.1.2, safe.2⟩
  simp only [numericSites, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hCall `Nat.add rfl
    rw [fallbackName, ite_eq_left (by decide +kernel)] at h
    exact add_stack ctx hLoc h
  · have h := hCall `Nat.sub rfl
    rw [fallbackName, ite_eq_left (by decide +kernel)] at h
    exact sub_stack ctx hLoc h
  · have h := hCall `Nat.decEq rfl
    rw [fallbackName, ite_eq_left (by decide +kernel)] at h
    exact decEq_stack ctx hLoc h
  · have h := hCall `Nat.decLt rfl
    rw [fallbackName, ite_eq_left (by decide +kernel)] at h
    exact decLt_stack ctx hLoc h
  · have h := hCall `Nat.decLe rfl
    rw [fallbackName, ite_eq_left (by decide +kernel)] at h
    exact decLe_stack ctx hLoc h
  · have h := hCall `Nat.land rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    exact land_stack ctx hLoc h
  · have h := hCall `Nat.mod rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    exact mod_stack ctx hLoc h
  · have h := hCall `Nat.mul rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    exact mul_stack ctx hLoc h
  · have h := hCall `Nat.shiftRight rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    have eq : ResidentNumeric.externalName `Nat.shiftRight = ResidentNatShift.helperName :=
      ExtNames.externalName_eq_plain (d := `Nat.shiftRight) (by decide +kernel)
    rw [eq] at h
    exact shiftRight_stack ctx hLoc h
  · have h := hCall `USize.ofNat rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    exact ofNat_stack ctx hLoc h
  · have h := hCall `USize.toNat rfl
    rw [fallbackName, ite_eq_right (by decide +kernel)] at h
    exact toNat_stack ctx hLoc h

end InlineProof


namespace SiteLocals

abbrev Entry := FVarId × AbiKind

/-- Different call sites may reuse a temporary with exactly the same kind.
This is the case for all three Nat comparisons and for land/mod/mul. -/
def Compatible (pool : List Entry) : Prop :=
  ∀ x ∈ pool, ∀ y ∈ pool, x.1 = y.1 → x.2 = y.2

def insert (acc : Array Entry) (x : Entry) : Array Entry :=
  if (acc.find? (·.1 == x.1)).isSome then acc else acc.push x

def collect (xs : List Entry) := xs.foldl insert #[]

variable {pool : List Entry}

theorem Compatible.subset (h : Compatible pool) {xs : List Entry}
    (sub : xs ⊆ pool) : Compatible xs :=
  fun x hx y hy => h x (sub hx) y (sub hy)

private theorem insert_subset {acc : Array Entry} (inside : acc.toList ⊆ pool)
    {x : Entry} (hx : x ∈ pool) : (insert acc x).toList ⊆ pool := by
  unfold insert
  split
  · exact inside
  · rw [Array.toList_push]
    exact List.append_subset.mpr ⟨inside, by simpa using hx⟩

private theorem fold_subset (xs : List Entry) (sub : xs ⊆ pool)
    (acc : Array Entry) (inside : acc.toList ⊆ pool) :
    (xs.foldl insert acc).toList ⊆ pool := by
  induction xs generalizing acc with
  | nil => exact inside
  | cons x xs ih =>
    rw [List.cons_subset] at sub
    exact ih sub.2 _ (insert_subset inside sub.1)

theorem mem_collect {x : Entry} (h : Compatible pool) :
    x ∈ (collect pool).toList ↔ x ∈ pool := by
  refine ⟨fun hx => fold_subset pool (List.Subset.refl _) #[] (by simp) hx, ?_⟩
  suffices keep : ∀ xs : List Entry, xs ⊆ pool → ∀ acc : Array Entry, acc.toList ⊆ pool →
      x ∈ acc.toList ++ xs → x ∈ (xs.foldl insert acc).toList by
    exact fun hx => keep pool (List.Subset.refl _) #[] (by simp) (by simpa)
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro sub acc inside hx
    rw [List.cons_subset] at sub
    refine ih sub.2 _ (insert_subset inside sub.1) ?_
    unfold insert
    cases he : acc.find? (·.1 == y.1) with
    | none => simpa [List.append_assoc] using hx
    | some z =>
      rw [← Array.find?_toList] at he
      have hz := List.mem_of_find?_eq_some he
      have eq := beq_iff_eq.mp (List.find?_some (p := fun v : Entry => v.1 == y.1) he)
      have same := Prod.ext eq (h z (inside hz) y sub.1 eq)
      subst y
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_left _ hz
      · exact List.mem_append_right _ hx

theorem nodup (xs : List Entry) : ((collect xs).toList.map Prod.fst).Nodup := by
  suffices go : ∀ acc : Array Entry, (acc.toList.map Prod.fst).Nodup →
      ((xs.foldl insert acc).toList.map Prod.fst).Nodup from go #[] (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro acc nd
    apply ih
    unfold insert
    cases he : acc.find? (·.1 == x.1) with
    | some _ => exact nd
    | none =>
      rw [← Array.find?_toList, List.find?_eq_none] at he
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Array.toList_push,
        List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨nd, by simp, ?_⟩
      intro a ha b hb eq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_singleton] at hb
      exact he v hv (beq_iff_eq.mpr (eq.trans hb))


private theorem reserveLoop {α : Type} (items : α → List Entry) (xs : List α)
    (acc : Array Entry) (step : α → Array Entry →
      Except ResidentCallSite.Error (ForInStep (Array Entry)))
    (inside : acc.toList ⊆ pool) (sub : xs.flatMap items ⊆ pool)
    (hStep : ∀ x ∈ xs, ∀ prev : Array Entry, prev.toList ⊆ pool →
      step x prev = .ok (.yield ((items x).foldl insert prev))) :
    ForIn.forIn xs acc step = .ok ((xs.flatMap items).foldl insert acc) := by
  induction xs generalizing acc with
  | nil => simp [List.forIn_nil, pure, Except.pure]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_subset] at sub
    rw [List.forIn_cons, hStep x List.mem_cons_self acc inside]
    simp only [Bind.bind, Except.bind, List.flatMap_cons, List.foldl_append]
    exact ih _ (fold_subset _ sub.1 acc inside) sub.2
      (fun y hy => hStep y (List.mem_cons_of_mem _ hy))

/-- The actual two nested reservation loops implement an ordered union,
including repeated requirements from separately selected sites. -/
theorem reserve (rws : Array ResidentCallSite.Rewrite) (fn : Function)
    (hc : Compatible (rws.toList.flatMap (requestedLocals fn)))
    (fresh : ∀ r ∈ rws.toList, fn.body.any (rcsInstructionCalls r.target) = true →
      ∀ l ∈ r.locals.toList,
      fn.params.any (·.1 == l.1) = false ∧ fn.locals.any (·.1 == l.1) = false) :
    ResidentCallSite.reserveLocals rws fn = .ok
      { fn with locals := fn.locals ++ collect (rws.toList.flatMap (requestedLocals fn)) } := by
  let all := rws.toList.flatMap (requestedLocals fn)
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList, reserveLoop (pool := all) (requestedLocals fn) _ _ _ (by simp)
    (List.Subset.refl _)]
  · rfl
  intro r hr acc ha
  unfold requestedLocals
  split
  · rename_i hCall
    have sub : r.locals.toList ⊆ all := by
      intro l hl
      exact List.mem_flatMap.mpr ⟨r, hr, by simpa [requestedLocals, hCall] using hl⟩
    have hItems : r.locals.toList.flatMap (fun x => [x]) = r.locals.toList := by simp
    rw [← Array.forIn_toList, reserveLoop (fun x => [x]) _ _ _ ha (by rwa [hItems])]
    · rw [hItems]; rfl
    intro l hl prev hp
    have hF := fresh r hr hCall l hl
    simp only [hF.1, hF.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.foldl_cons,
      List.foldl_nil, insert]
    cases he : prev.find? (·.1 == l.1) with
    | none => rfl
    | some x =>
      rw [← Array.find?_toList] at he
      have eq := beq_iff_eq.mp (List.find?_some (p := fun v : Entry => v.1 == l.1) he)
      have same := hc x (hp (List.mem_of_find?_eq_some he)) l (sub hl) eq
      have ht : (x.2 == l.2) = true := by rw [same]; cases l.2 <;> rfl
      simp only [ht, ↓reduceIte]; rfl
  · simp [pure, Except.pure]

end SiteLocals


namespace SiteTable

open InlineProof SiteLocals

/-- All external call sites which can be enabled in the second batch. -/
def all := plan2Batch.flatMap rlCallSiteRewritesForStep

theorem entries : all.toList =
    [addRewrite, subRewrite, decEqRewrite, decLtRewrite, decLeRewrite,
      landRewrite, modRewrite, mulRewrite,
      ResidentArray.trustedCallSiteRewrites[0]!, ResidentArray.trustedCallSiteRewrites[1]!,
      shiftRightRewrite, ofNatRewrite, toNatRewrite] := by
  rfl

theorem cases_mem (r : ResidentCallSite.Rewrite) (hr : r ∈ all.toList) :
    r ∈ numericSites ∨ r ∈ ResidentArray.trustedCallSiteRewrites.toList := by
  rw [entries] at hr
  change _ ∨ r ∈ [ResidentArray.trustedCallSiteRewrites[0]!, ResidentArray.trustedCallSiteRewrites[1]!]
  simp only [numericSites, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  simpa only [or_assoc, or_left_comm, or_comm] using hr

theorem all_decl (r : ResidentCallSite.Rewrite) (hr : r ∈ all.toList) :
    ∃ n, r.target = .declaration n := by
  rw [entries] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem targets : (rrGetTagCallSiteRewrite :: all.toList).map (·.target) =
    [.runtime .getTag, .declaration `Nat.add, .declaration `Nat.sub,
      .declaration `Nat.decEq, .declaration `Nat.decLt, .declaration `Nat.decLe,
      .declaration `Nat.land, .declaration `Nat.mod, .declaration `Nat.mul,
      .declaration `Array.set, .declaration `Array.set!, .declaration `Nat.shiftRight,
      .declaration `USize.ofNat, .declaration `USize.toNat] := by rw [entries]; rfl

theorem distinct : ((rrGetTagCallSiteRewrite :: all.toList).map (·.target)).Nodup := by
  rw [targets]
  simp

theorem compatible : Compatible (all.toList.flatMap (·.locals.toList)) := by
  let pool := all.toList.flatMap (·.locals.toList)
  have check : pool.all (fun x => pool.all fun y => x.1 != y.1 || x.2 == y.2) = true := by
    unfold pool; rw [entries]; decide +kernel
  intro x hx y hy eq
  have h := List.all_eq_true.mp (List.all_eq_true.mp check x hx) y hy
  simp only [eq, bne_self_eq_false, Bool.false_or] at h
  exact (show ∀ a b : AbiKind, (a == b) = true → a = b by
    intro a b; cases a <;> cases b <;> decide +kernel) _ _ h

theorem requested_compatible (fn : Function) (rws : Array ResidentCallSite.Rewrite)
    (sub : rws.toList ⊆ all.toList) :
    Compatible (rws.toList.flatMap (requestedLocals fn)) := by
  apply compatible.subset
  intro l hl
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hl
  refine List.mem_flatMap.mpr ⟨r, sub hr, ?_⟩
  unfold requestedLocals at hm
  split at hm
  · exact hm
  · cases hm

private def compatibleArg (p : Option AbiKind × AbiKind) : Bool :=
  match p.1 with
  | none => true
  | some k => k.refines p.2

private def validRefinement (r : ResidentCallSite.Rewrite) : Bool :=
  match r.conditionalResultRefinement? with
  | none => true
  | some ref =>
    ref.argumentKinds.size == r.signature.params.size &&
    (ref.argumentFacts.isEmpty || ref.argumentFacts.size == r.signature.params.size) &&
    (match r.signature.results[0]? with
     | some k => r.signature.results.size == 1 && ref.kind.refines k
     | none => false) &&
    (ref.argumentKinds.zip r.signature.params).toList.all compatibleArg

private theorem validRefinements :
    (rrGetTagCallSiteRewrite :: all.toList).all validRefinement = true := by
  rw [entries]
  decide +kernel

private theorem checkArgs (i : Nat) (xs : List (Option AbiKind × AbiKind))
    (ok : xs.all compatibleArg = true) :
    ForIn.forIn (m := Except ResidentCallSite.Error) xs PUnit.unit (fun pair _ =>
      match pair.1 with
      | some actual =>
        if actual.refines pair.2 = true then Except.ok (ForInStep.yield PUnit.unit)
        else do
          throw (ResidentCallSite.Error.invalidConditionalRefinement i)
          Except.ok (ForInStep.yield PUnit.unit)
      | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [List.forIn_cons]
    have h := ok.1
    unfold compatibleArg at h
    cases he : p.1 <;> simp only [he] at h <;>
      simp only [h, ↓reduceIte, Bind.bind, Except.bind] <;> exact ih ok.2

set_option maxHeartbeats 800000 in
/-- The selected signatures and all conditional result refinements pass
the linker checks, both before linking and at the second batch. -/
theorem validate (m : Fir.Wasm.Module) (rws : Array ResidentCallSite.Rewrite)
    (hSub : rws.toList.Sublist (rrGetTagCallSiteRewrite :: all.toList))
    (hSig : ∀ r ∈ rws.toList, m.callSignature? r.target = some r.signature) :
    ResidentCallSite.validateRewrites rws m = .ok () := by
  have hNd := List.Nodup.sublist (hSub.map (·.target)) distinct
  let Map := Std.HashMap CallTarget Nat
  have loop : ∀ (xs : List (ResidentCallSite.Rewrite × Nat)) (seen : Map)
      (step : ResidentCallSite.Rewrite × Nat → Map → Except ResidentCallSite.Error (ForInStep Map)),
      (xs.map (·.1.target)).Nodup →
      (∀ p ∈ xs, seen.get? p.1.target = none) →
      (∀ p ∈ xs, ∀ prev : Map, prev.get? p.1.target = none →
        step p prev = .ok (.yield (prev.insert p.1.target p.2))) →
      ∃ last, ForIn.forIn xs seen step = .ok last := by
    intro xs
    induction xs with
    | nil => intro seen _ _ _ _; exact ⟨seen, rfl⟩
    | cons hd tl ih =>
      intro seen step hn hf hstep
      rw [List.forIn_cons, hstep hd List.mem_cons_self seen (hf hd List.mem_cons_self)]
      rw [List.map_cons, List.nodup_cons] at hn
      apply ih _ step hn.2 _ (fun p hp => hstep p (List.mem_cons_of_mem _ hp))
      intro p hp
      have ne : hd.1.target ≠ p.1.target := fun h =>
        hn.1 (List.mem_map.mpr ⟨p, hp, h.symm⟩)
      rw [Std.HashMap.get?_insert]
      simp only [beq_iff_eq, ne, ↓reduceIte]
      exact hf p (List.mem_cons_of_mem _ hp)
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  have hProj : rws.zipIdx.toList.map Prod.fst = rws.toList := by simp
  generalize hStep : ForIn.forIn (m := Except ResidentCallSite.Error) rws.zipIdx.toList _ _ = ans
  have hOK : ∃ last, ans = .ok last := by
    rw [← hStep]
    apply loop
    · rw [← hProj, List.map_map] at hNd
      exact hNd
    · intro p _; simp
    · rintro ⟨r, i⟩ hr prev hp
      have hR : r ∈ rws.toList := by
        rw [← hProj]
        exact List.mem_map.mpr ⟨_, hr, rfl⟩
      simp only [hp, hSig r hR, signature_beq_refl, ↓reduceIte, ← Array.forIn_toList,
        pure, Except.pure]
      have h := List.all_eq_true.mp validRefinements r (hSub.subset hR)
      unfold validRefinement at h
      cases he : r.conditionalResultRefinement? with
      | none => rfl
      | some ref =>
        simp only [he, Bool.and_eq_true] at h
        obtain ⟨⟨⟨sz, facts⟩, res⟩, args⟩ := h
        simp only [sz, facts, ↓reduceIte]
        cases h0 : r.signature.results[0]? with
        | none => simp [h0] at res
        | some k =>
          simp only [h0] at res
          simp only [res, ↓reduceIte]
          erw [checkArgs i _ args]
          rfl
  obtain ⟨last, rfl⟩ := hOK
  rfl

end SiteTable

end Fir.Compiler.LinkCoverageGeneral
