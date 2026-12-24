import Fir.Compiler.LCNF
import Fir.LeanIR.Spec.Check
import Fir.Wasm.Lower
import Fir.Wasm.Validate
import Fir.Wasm.Concrete.SpecBridge
import Lean.Elab.Command
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# `control-reuse-preserved-scalar` Compiled Program Artifact

Defines one real Lean record (`ReuseBox`) and update entry (`updateReuseBox`)
exercising Lean 4's real `ExpandResetReuse` pass across all three constructor
storage classes simultaneously:
- Object field 0 (`obj : Nat`): unchanged — self-`oset` is omitted in the
  exclusive reuse path; passed directly to `ctor` after `inc` in the shared path.
- `USize` field 1 (`keepU : USize`): unchanged — `uset` is omitted in the
  exclusive reuse path; copied via `uset[1]` in the shared path.
- Scalar `UInt32` field at `(2, 0)` (`keepS : UInt32`): unchanged — `sset` at
  offset 0 is omitted in the exclusive reuse path; copied via `sset[2, 0]` in
  the shared path.
- Scalar `UInt32` field at `(2, 4)` (`modS : UInt32`): modified — written via
  `sset[2, 4]` at the shared join point on both paths.

The final impure LCNF program `reuseArtifact` / `reuseProgram` is captured
directly at elaboration time from
`Fir.Compiler.Lcnf.compileEntry ``updateReuseBox #[]`, verified against a fresh
`compileEntry` run, checked against `Fir.LeanIR.Spec.checkTypedImpureProgram .bits32 .leanC`
and `Fir.LeanIR.Spec.checkModule .bits32`, lowered via `Fir.Wasm.lower`, and
validated via `Fir.Wasm.validateModule`.
-/

namespace Fir.Compiler.ControlReusePreservedScalar

open Lean Lean.Compiler Lean.Elab.Command
open Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete

/-! ## Real Lean Source Program -/

/-- Constructor with object, `USize`, preserved scalar, and modified scalar fields
(48 bytes in Pure Wasm32: 32-byte header + 4-byte object slot + 4-byte `USize`
slot + 8-byte packed scalar payload). -/
structure ReuseBox where
  obj : Nat
  keepU : USize
  keepS : UInt32
  modS : UInt32

/-- Real Lean match-and-rebuild entry point compiled through `ExpandResetReuse`. -/
def updateReuseBox (b : ReuseBox) (newMod : UInt32) : ReuseBox :=
  match b with
  | .mk obj keepU keepS _ => .mk obj keepU keepS newMod

/-! ## Metaprogrammatic Capture from `Fir.Compiler.Lcnf.compileEntry` -/

section Capture

private def purityImpureExpr : Expr :=
  .const ``LCNF.Purity.impure []

private def impureReflExpr : Expr :=
  mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
    (.const ``LCNF.Purity []) purityImpureExpr

private def mkArrayExpr (elemTy : Expr) (elems : Array Expr) : Expr :=
  let nilExpr := mkApp (.const ``List.nil [Level.zero]) elemTy
  let listExpr := elems.foldr
    (fun e acc => mkApp3 (.const ``List.cons [Level.zero]) elemTy e acc)
    nilExpr
  mkApp2 (.const ``List.toArray [Level.zero]) elemTy listExpr

private def mkListExpr (elemTy : Expr) (elems : List Expr) : Expr :=
  let nilExpr := mkApp (.const ``List.nil [Level.zero]) elemTy
  elems.foldr
    (fun e acc => mkApp3 (.const ``List.cons [Level.zero]) elemTy e acc)
    nilExpr

private def mkOptionExpr (elemTy : Expr) : Option Expr → Expr
  | none => mkApp (.const ``Option.none [Level.zero]) elemTy
  | some e => mkApp2 (.const ``Option.some [Level.zero]) elemTy e

private def encodeFVarId (id : FVarId) : Expr :=
  mkApp (.const ``FVarId.mk []) (toExpr id.name)

private def encodeLevel : Level → Expr
  | .zero => .const ``Level.zero []
  | .succ l => mkApp (.const ``Level.succ []) (encodeLevel l)
  | .max l₁ l₂ => mkApp2 (.const ``Level.max []) (encodeLevel l₁) (encodeLevel l₂)
  | .imax l₁ l₂ => mkApp2 (.const ``Level.imax []) (encodeLevel l₁) (encodeLevel l₂)
  | .param n => mkApp (.const ``Level.param []) (toExpr n)
  | .mvar id => mkApp (.const ``Level.param []) (toExpr id.name)

private def encodeBinderInfo : BinderInfo → Expr
  | .default => .const ``BinderInfo.default []
  | .implicit => .const ``BinderInfo.implicit []
  | .strictImplicit => .const ``BinderInfo.strictImplicit []
  | .instImplicit => .const ``BinderInfo.instImplicit []

private def encodeLiteral : Literal → Expr
  | .natVal n => mkApp (.const ``Literal.natVal []) (toExpr n)
  | .strVal s => mkApp (.const ``Literal.strVal []) (toExpr s)

private partial def encodeExpr : Expr → Expr
  | .bvar i => mkApp (.const ``Expr.bvar []) (toExpr i)
  | .fvar id => mkApp (.const ``Expr.fvar []) (encodeFVarId id)
  | .mvar id => mkApp (.const ``Expr.mvar []) (mkApp (.const ``MVarId.mk []) (toExpr id.name))
  | .sort l => mkApp (.const ``Expr.sort []) (encodeLevel l)
  | .const n ls =>
      mkApp2 (.const ``Expr.const []) (toExpr n)
        (mkListExpr (.const ``Level []) (ls.map encodeLevel))
  | .app f a => mkApp2 (.const ``Expr.app []) (encodeExpr f) (encodeExpr a)
  | .lam n t b bi =>
      mkApp4 (.const ``Expr.lam []) (toExpr n) (encodeExpr t) (encodeExpr b) (encodeBinderInfo bi)
  | .forallE n t b bi =>
      mkApp4 (.const ``Expr.forallE []) (toExpr n) (encodeExpr t) (encodeExpr b) (encodeBinderInfo bi)
  | .letE n t v b nondep =>
      mkApp5 (.const ``Expr.letE []) (toExpr n) (encodeExpr t) (encodeExpr v) (encodeExpr b) (toExpr nondep)
  | .lit l => mkApp (.const ``Expr.lit []) (encodeLiteral l)
  | .mdata _ e => encodeExpr e
  | .proj n i e => mkApp3 (.const ``Expr.proj []) (toExpr n) (toExpr i) (encodeExpr e)

private def encodeCtorInfo (info : LCNF.CtorInfo) : Expr :=
  mkApp5 (.const ``LCNF.CtorInfo.mk [])
    (toExpr info.name) (toExpr info.cidx) (toExpr info.size)
    (toExpr info.usize) (toExpr info.ssize)

private def encodeLitValue : LCNF.LitValue → Expr
  | .nat n => mkApp (.const ``LCNF.LitValue.nat []) (toExpr n)
  | .str s => mkApp (.const ``LCNF.LitValue.str []) (toExpr s)
  | .uint8 v => mkApp (.const ``LCNF.LitValue.uint8 []) (toExpr v)
  | .uint16 v => mkApp (.const ``LCNF.LitValue.uint16 []) (toExpr v)
  | .uint32 v => mkApp (.const ``LCNF.LitValue.uint32 []) (toExpr v)
  | .uint64 v => mkApp (.const ``LCNF.LitValue.uint64 []) (toExpr v)
  | .usize v => mkApp (.const ``LCNF.LitValue.usize []) (toExpr v)

private def encodeExternEntry : ExternEntry → Expr
  | .adhoc n => mkApp (.const ``ExternEntry.adhoc []) (toExpr n)
  | .inline n s => mkApp2 (.const ``ExternEntry.inline []) (toExpr n) (toExpr s)
  | .standard n s => mkApp2 (.const ``ExternEntry.standard []) (toExpr n) (toExpr s)
  | .opaque => .const ``ExternEntry.opaque []

private def encodeExternAttrData (data : ExternAttrData) : Expr :=
  mkApp (.const ``ExternAttrData.mk [])
    (mkListExpr (.const ``ExternEntry []) (data.entries.map encodeExternEntry))

private def encodeInlineAttr : Compiler.InlineAttributeKind → Expr
  | .inline => .const ``Compiler.InlineAttributeKind.inline []
  | .noinline => .const ``Compiler.InlineAttributeKind.noinline []
  | .macroInline => .const ``Compiler.InlineAttributeKind.macroInline []
  | .inlineIfReduce => .const ``Compiler.InlineAttributeKind.inlineIfReduce []
  | .alwaysInline => .const ``Compiler.InlineAttributeKind.alwaysInline []

private def encodeParam (p : LCNF.Param .impure) : Expr :=
  mkApp5 (.const ``LCNF.Param.mk []) purityImpureExpr
    (encodeFVarId p.fvarId) (toExpr p.binderName) (encodeExpr p.type) (toExpr p.borrow)

private def encodeArg : LCNF.Arg .impure → Expr
  | .erased => mkApp (.const ``LCNF.Arg.erased []) purityImpureExpr
  | .fvar id => mkApp2 (.const ``LCNF.Arg.fvar []) purityImpureExpr (encodeFVarId id)
  | .type _ h => nomatch h

private def argTyExpr : Expr :=
  mkApp (.const ``LCNF.Arg []) purityImpureExpr

private def encodeArgs (xs : Array (LCNF.Arg .impure)) : Expr :=
  mkArrayExpr argTyExpr (xs.map encodeArg)

private def encodeLetValue : LCNF.LetValue .impure → Expr
  | .lit l => mkApp2 (.const ``LCNF.LetValue.lit []) purityImpureExpr (encodeLitValue l)
  | .erased => mkApp (.const ``LCNF.LetValue.erased []) purityImpureExpr
  | .proj _ _ _ h | .const _ _ _ h => nomatch h
  | .fvar id xs =>
      mkApp3 (.const ``LCNF.LetValue.fvar []) purityImpureExpr (encodeFVarId id) (encodeArgs xs)
  | .ctor info xs =>
      mkApp4 (.const ``LCNF.LetValue.ctor []) purityImpureExpr
        (encodeCtorInfo info) (encodeArgs xs) impureReflExpr
  | .oproj i id =>
      mkApp4 (.const ``LCNF.LetValue.oproj []) purityImpureExpr
        (toExpr i) (encodeFVarId id) impureReflExpr
  | .uproj i id =>
      mkApp4 (.const ``LCNF.LetValue.uproj []) purityImpureExpr
        (toExpr i) (encodeFVarId id) impureReflExpr
  | .sproj i off id =>
      mkApp5 (.const ``LCNF.LetValue.sproj []) purityImpureExpr
        (toExpr i) (toExpr off) (encodeFVarId id) impureReflExpr
  | .fap n xs =>
      mkApp4 (.const ``LCNF.LetValue.fap []) purityImpureExpr
        (toExpr n) (encodeArgs xs) impureReflExpr
  | .pap n xs =>
      mkApp4 (.const ``LCNF.LetValue.pap []) purityImpureExpr
        (toExpr n) (encodeArgs xs) impureReflExpr
  | .reset n id =>
      mkApp4 (.const ``LCNF.LetValue.reset []) purityImpureExpr
        (toExpr n) (encodeFVarId id) impureReflExpr
  | .reuse id info u xs =>
      mkApp6 (.const ``LCNF.LetValue.reuse []) purityImpureExpr
        (encodeFVarId id) (encodeCtorInfo info) (toExpr u) (encodeArgs xs) impureReflExpr
  | .box ty id =>
      mkApp4 (.const ``LCNF.LetValue.box []) purityImpureExpr
        (encodeExpr ty) (encodeFVarId id) impureReflExpr
  | .unbox id =>
      mkApp3 (.const ``LCNF.LetValue.unbox []) purityImpureExpr
        (encodeFVarId id) impureReflExpr
  | .isShared id =>
      mkApp3 (.const ``LCNF.LetValue.isShared []) purityImpureExpr
        (encodeFVarId id) impureReflExpr

private def encodeLetDecl (d : LCNF.LetDecl .impure) : Expr :=
  mkApp5 (.const ``LCNF.LetDecl.mk []) purityImpureExpr
    (encodeFVarId d.fvarId) (toExpr d.binderName) (encodeExpr d.type) (encodeLetValue d.value)

mutual
private partial def encodeFunDecl (d : LCNF.FunDecl .impure) : Expr :=
  let paramTy := mkApp (.const ``LCNF.Param []) purityImpureExpr
  mkApp6 (.const ``LCNF.FunDecl.mk []) purityImpureExpr
    (encodeFVarId d.fvarId) (toExpr d.binderName)
    (mkArrayExpr paramTy (d.params.map encodeParam))
    (encodeExpr d.type) (encodeCode d.value)

private partial def encodeAlt : LCNF.Alt .impure → Expr
  | .alt _ _ _ h => nomatch h
  | .ctorAlt info k =>
      mkApp4 (.const ``LCNF.Alt.ctorAlt []) purityImpureExpr
        (encodeCtorInfo info) (encodeCode k) impureReflExpr
  | .default k =>
      mkApp2 (.const ``LCNF.Alt.default []) purityImpureExpr (encodeCode k)

private partial def encodeCode : LCNF.Code .impure → Expr
  | .let d k =>
      mkApp3 (.const ``LCNF.Code.let []) purityImpureExpr (encodeLetDecl d) (encodeCode k)
  | .fun _ _ h => nomatch h
  | .jp d k =>
      mkApp3 (.const ``LCNF.Code.jp []) purityImpureExpr (encodeFunDecl d) (encodeCode k)
  | .jmp id xs =>
      mkApp3 (.const ``LCNF.Code.jmp []) purityImpureExpr (encodeFVarId id) (encodeArgs xs)
  | .cases c =>
      let altTy := mkApp (.const ``LCNF.Alt []) purityImpureExpr
      let cExpr := mkApp5 (.const ``LCNF.Cases.mk []) purityImpureExpr
        (toExpr c.typeName) (encodeExpr c.resultType) (encodeFVarId c.discr)
        (mkArrayExpr altTy (c.alts.map encodeAlt))
      mkApp2 (.const ``LCNF.Code.cases []) purityImpureExpr cExpr
  | .return id =>
      mkApp2 (.const ``LCNF.Code.return []) purityImpureExpr (encodeFVarId id)
  | .unreach ty =>
      mkApp2 (.const ``LCNF.Code.unreach []) purityImpureExpr (encodeExpr ty)
  | .oset x i y k =>
      mkApp6 (.const ``LCNF.Code.oset []) purityImpureExpr
        (encodeFVarId x) (toExpr i) (encodeArg y) (encodeCode k) impureReflExpr
  | .uset x i y k =>
      mkApp6 (.const ``LCNF.Code.uset []) purityImpureExpr
        (encodeFVarId x) (toExpr i) (encodeFVarId y) (encodeCode k) impureReflExpr
  | .sset x i off y ty k =>
      mkApp8 (.const ``LCNF.Code.sset []) purityImpureExpr
        (encodeFVarId x) (toExpr i) (toExpr off) (encodeFVarId y) (encodeExpr ty)
        (encodeCode k) impureReflExpr
  | .setTag x n k =>
      mkApp5 (.const ``LCNF.Code.setTag []) purityImpureExpr
        (encodeFVarId x) (toExpr n) (encodeCode k) impureReflExpr
  | .inc x n c p k =>
      mkApp7 (.const ``LCNF.Code.inc []) purityImpureExpr
        (encodeFVarId x) (toExpr n) (toExpr c) (toExpr p) (encodeCode k) impureReflExpr
  | .dec x n c p cnt k =>
      mkApp8 (.const ``LCNF.Code.dec []) purityImpureExpr
        (encodeFVarId x) (toExpr n) (toExpr c) (toExpr p)
        (mkOptionExpr (.const ``Nat []) (cnt.map toExpr)) (encodeCode k) impureReflExpr
  | .del x k =>
      mkApp4 (.const ``LCNF.Code.del []) purityImpureExpr
        (encodeFVarId x) (encodeCode k) impureReflExpr
end

private def encodeDeclValue : LCNF.DeclValue .impure → Expr
  | .code k => mkApp2 (.const ``LCNF.DeclValue.code []) purityImpureExpr (encodeCode k)
  | .extern d => mkApp2 (.const ``LCNF.DeclValue.extern []) purityImpureExpr (encodeExternAttrData d)

private def encodeDecl (d : LCNF.Decl .impure) : Expr :=
  let paramTy := mkApp (.const ``LCNF.Param []) purityImpureExpr
  let sig := mkApp6 (.const ``LCNF.Signature.mk []) purityImpureExpr
    (toExpr d.name)
    (mkListExpr (.const ``Name []) (d.levelParams.map toExpr))
    (encodeExpr d.type)
    (mkArrayExpr paramTy (d.params.map encodeParam))
    (toExpr d.safe)
  mkApp5 (.const ``LCNF.Decl.mk []) purityImpureExpr sig
    (encodeDeclValue d.value)
    (toExpr d.recursive)
    (mkOptionExpr (.const ``Compiler.InlineAttributeKind []) (d.inlineAttr?.map encodeInlineAttr))

private def encodeImpureProgram (p : ImpureProgram) : Expr :=
  let declTy := mkApp (.const ``LCNF.Decl []) purityImpureExpr
  mkApp2 (.const ``Fir.LeanIR.Program.mk []) (.const ``LCNF.Phase.impure [])
    (mkArrayExpr declTy (p.decls.map encodeDecl))

private def encodeArtifact (a : Fir.Compiler.Lcnf.Artifact) : Expr :=
  mkApp4 (.const ``Fir.Compiler.Lcnf.Artifact.mk [])
    (toExpr a.entry)
    (encodeImpureProgram a.program)
    (mkArrayExpr (.const ``Name []) (a.externalNames.map toExpr))
    (mkArrayExpr (.const ``String []) (a.forms.map toExpr))

-- Capture `Fir.Compiler.Lcnf.compileEntry ``updateReuseBox #[]` directly as the
-- kernel definition `Fir.Compiler.ControlReusePreservedScalar.reuseArtifact`.
run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``updateReuseBox #[]
  let valExpr := encodeArtifact art
  let decl := Declaration.defnDecl {
    name := `Fir.Compiler.ControlReusePreservedScalar.reuseArtifact
    levelParams := []
    type := .const ``Fir.Compiler.Lcnf.Artifact []
    value := valExpr
    hints := .abbrev
    safety := .safe
  }
  liftCoreM <| do
    addAndCompile decl
    enableRealizationsForConst `Fir.Compiler.ControlReusePreservedScalar.reuseArtifact

-- Verify at elaboration time that the encoded kernel artifact `reuseArtifact`
-- matches a fresh `Fir.Compiler.Lcnf.compileEntry ``updateReuseBox #[]` run.
run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``updateReuseBox #[]
  let a := reuseArtifact
  let metaEq :=
    art.entry == a.entry &&
    art.externalNames == a.externalNames &&
    art.forms == a.forms
  let declsEq := art.program.decls == a.program.decls
  unless metaEq && declsEq do
    throwError "captured reuseArtifact differs from fresh Lcnf.compileEntry output"

end Capture

/-! ## Exported Captured Program, `ExpandResetReuse` Structural Checks, and Spec Checks -/

/-- Exact entry declaration name (`updateReuseBox`). -/
def reuseEntryName : Name := ``updateReuseBox

/-- Exact final impure LCNF program captured by `Fir.Compiler.Lcnf.compileEntry`. -/
def reuseProgram : ImpureProgram :=
  reuseArtifact.program

/-- Spec module wrapper for `reuseProgram` (single regular declaration, empty `initOrder`). -/
def reuseSpecModule : Fir.LeanIR.Spec.Module :=
  Fir.LeanIR.Spec.Module.ofProgram reuseProgram

/-- Exact `CtorInfo` of `ReuseBox.mk` emitted by `compileEntry` in `reuseProgram`. -/
def reuseCtorInfo : LCNF.CtorInfo :=
  { name := ``ReuseBox.mk, cidx := 0, size := 1, usize := 1, ssize := 8 }

theorem reuseCtorInfo_layoutFits :
    Fir.LeanIR.Spec.layoutFits .bits32 .leanC reuseCtorInfo = true := by
  decide

theorem reuseCtorInfo_isRef :
    reuseCtorInfo.isRef = true := by
  decide

theorem reuseCtorInfo_allocBytes :
    (ConstructorLayout.ofInfo reuseCtorInfo).allocationBytes = 48 := by
  decide

section ExpandResetReuseStructuralAudit

private theorem code_alts_sizeOf_lt (c : LCNF.Cases .impure) :
    sizeOf c.alts.toList < sizeOf (LCNF.Code.cases c) := by
  cases c with
  | mk _ _ _ alts =>
    cases alts
    simp_wf
    simp [LCNF.Cases.alts]
    omega

private theorem code_funDeclValue_sizeOf_lt (d : LCNF.FunDecl .impure) (k : LCNF.Code .impure) :
    sizeOf d.value < sizeOf (LCNF.Code.jp d k) := by
  cases d
  simp_wf
  simp [LCNF.FunDecl.value]
  omega

mutual
  private def codeAny (p : LCNF.Code .impure → Bool) : LCNF.Code .impure → Bool
    | .let d k => p (.let d k) || codeAny p k
    | .jp d k => p (.jp d k) || codeAny p d.value || codeAny p k
    | .cases cs => p (.cases cs) || altsAny p cs.alts.toList
    | .oset x i y k => p (.oset x i y k) || codeAny p k
    | .uset x i y k => p (.uset x i y k) || codeAny p k
    | .sset x i o y t k => p (.sset x i o y t k) || codeAny p k
    | .setTag x n k => p (.setTag x n k) || codeAny p k
    | .inc x n c pe k => p (.inc x n c pe k) || codeAny p k
    | .dec x n c pe cnt k => p (.dec x n c pe cnt k) || codeAny p k
    | .del x k => p (.del x k) || codeAny p k
    | .jmp id args => p (.jmp id args)
    | .return id => p (.return id)
    | .unreach ty => p (.unreach ty)
    | .fun _ _ h => nomatch h
  termination_by c => sizeOf c
  decreasing_by
    all_goals first
      | exact code_alts_sizeOf_lt _
      | exact code_funDeclValue_sizeOf_lt _ _
      | (simp_wf; try omega)

  private def altsAny (p : LCNF.Code .impure → Bool) : List (LCNF.Alt .impure) → Bool
    | [] => false
    | .ctorAlt _ k :: rest => codeAny p k || altsAny p rest
    | .default k :: rest => codeAny p k || altsAny p rest
    | .alt _ _ _ h :: _ => nomatch h
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf; omega
end

private def codeHasOset : LCNF.Code .impure → Bool :=
  codeAny fun | .oset _ _ _ _ => true | _ => false

private def codeHasIsShared : LCNF.Code .impure → Bool :=
  codeAny fun
    | .let d _ => match d.value with | .isShared _ => true | _ => false
    | _ => false

private def codeHasCtor (info : LCNF.CtorInfo) : LCNF.Code .impure → Bool :=
  codeAny fun
    | .let d _ => match d.value with | .ctor i _ => i == info | _ => false
    | _ => false

private def codeHasUset (slot : Nat) : LCNF.Code .impure → Bool :=
  codeAny fun | .uset _ i _ _ => i == slot | _ => false

private def codeHasSset (slot off : Nat) : LCNF.Code .impure → Bool :=
  codeAny fun | .sset _ i o _ _ _ => i == slot && o == off | _ => false

private def codeHasDec : LCNF.Code .impure → Bool :=
  codeAny fun | .dec _ _ _ _ _ _ => true | _ => false

/-- Body of the single captured declaration `updateReuseBox`. -/
def reuseEntryCode : LCNF.Code .impure :=
  match reuseProgram.decls[0]!.value with
  | .code c => c
  | .extern _ => .unreach default

/-- Inner `jp _uniq.11` body (shared vs exclusive constructor rebuild dispatch). -/
def reuseJp11Body : LCNF.Code .impure :=
  match reuseEntryCode with
  | .let _ (.let _ (.let _ (.jp d _))) => d.value
  | _ => .unreach default

/-- Inner `jp _uniq.9` body (common modified-field write `sset[2, 4]` and return). -/
def reuseJp9Body : LCNF.Code .impure :=
  match reuseJp11Body with
  | .jp d _ => d.value
  | _ => .unreach default

/-- Exclusive arm inside `jp _uniq.11` (`cidx = 0`, `isShared = 0`). -/
def reuseExclusiveRebuildArm : LCNF.Code .impure :=
  match reuseJp11Body with
  | .jp _ (.cases c) =>
      match (c.alts[0]? : Option (LCNF.Alt .impure)) with
      | some (.ctorAlt _ k) => k
      | _ => .unreach default
  | _ => .unreach default

/-- Shared arm inside `jp _uniq.11` (`cidx = 1`, `isShared = 1`). -/
def reuseSharedRebuildArm : LCNF.Code .impure :=
  match reuseJp11Body with
  | .jp _ (.cases c) =>
      match (c.alts[1]? : Option (LCNF.Alt .impure)) with
      | some (.ctorAlt _ k) => k
      | _ => .unreach default
  | _ => .unreach default

/-- Captured `updateReuseBox` has `isShared` branching. -/
theorem reuseProgram_has_isShared : codeHasIsShared reuseEntryCode = true := by cbv

/-- Captured `updateReuseBox` omits self-`oset` completely (zero `oset` in the entire body). -/
theorem reuseProgram_omits_self_oset : codeHasOset reuseEntryCode = false := by cbv

/-- Exclusive arm (`isShared = 0`) performs zero allocation, zero `oset`, zero `uset`,
and zero `sset` on preserved `keepS` at `(2, 0)`. -/
theorem reuseExclusive_omits_alloc_and_preserved_writes :
    codeHasCtor reuseCtorInfo reuseExclusiveRebuildArm = false ∧
    codeHasOset reuseExclusiveRebuildArm = false ∧
    codeHasUset 1 reuseExclusiveRebuildArm = false ∧
    codeHasSset 2 0 reuseExclusiveRebuildArm = false := by
  refine ⟨by cbv, by cbv, by cbv, by cbv⟩

/-- Common continuation `jp _uniq.9` writes ONLY the modified scalar `modS` at `(2, 4)`
and omits `oset`, `uset`, and preserved `sset[2, 0]`. -/
theorem reuseCommonJoin_writes_only_modS :
    codeHasSset 2 4 reuseJp9Body = true ∧
    codeHasSset 2 0 reuseJp9Body = false ∧
    codeHasUset 1 reuseJp9Body = false ∧
    codeHasOset reuseJp9Body = false := by
  refine ⟨by cbv, by cbv, by cbv, by cbv⟩

/-- Shared arm (`isShared = 1`) allocates a fresh `ReuseBox.mk` constructor and
explicitly copies preserved `keepU` (`uset[1]`) and `keepS` (`sset[2, 0]`),
while the outer shared branch emits `dec` on the shared original. -/
theorem reuseShared_allocates_copies_and_decs :
    codeHasCtor reuseCtorInfo reuseSharedRebuildArm = true ∧
    codeHasUset 1 reuseSharedRebuildArm = true ∧
    codeHasSset 2 0 reuseSharedRebuildArm = true ∧
    codeHasDec reuseEntryCode = true := by
  refine ⟨by cbv, by cbv, by cbv, by cbv⟩

#guard reuseProgram.decls.size == 1
#guard codeHasIsShared reuseEntryCode
#guard !codeHasOset reuseEntryCode
#guard !codeHasCtor reuseCtorInfo reuseExclusiveRebuildArm
#guard !codeHasUset 1 reuseExclusiveRebuildArm
#guard !codeHasSset 2 0 reuseExclusiveRebuildArm
#guard codeHasSset 2 4 reuseJp9Body
#guard codeHasCtor reuseCtorInfo reuseSharedRebuildArm
#guard codeHasUset 1 reuseSharedRebuildArm
#guard codeHasSset 2 0 reuseSharedRebuildArm
#guard codeHasDec reuseEntryCode

end ExpandResetReuseStructuralAudit

/-- `reuseProgram` passes the executable `bits32` / `leanC` typed-impure checker. -/
theorem reuseProgram_typed :
    Fir.LeanIR.Spec.checkTypedImpureProgram .bits32 .leanC reuseProgram = true := by
  cbv

/-- Soundness consequence: `reuseProgram` satisfies `TypedImpureProgram .bits32`. -/
theorem reuseProgram_TypedImpureProgram :
    Fir.LeanIR.Spec.TypedImpureProgram .bits32 reuseProgram .leanC :=
  Fir.LeanIR.Spec.checkTypedImpureProgram_sound reuseProgram_typed

/-- `reuseSpecModule` passes `Spec.checkModule .bits32`. -/
theorem reuseModule_checked :
    Fir.LeanIR.Spec.checkModule .bits32 reuseSpecModule = true := by
  cbv

/-- Soundness consequence: `reuseSpecModule.WF .bits32`. -/
theorem reuseModule_wf :
    reuseSpecModule.WF .bits32 :=
  Fir.LeanIR.Spec.checkModule_sound reuseModule_checked

/-- Lowered symbolic Wasm module produced directly by `Fir.Wasm.lower reuseProgram`. -/
def reuseWasmModule : Fir.Wasm.Module :=
  match Fir.Wasm.lower reuseProgram with
  | .ok m => m
  | .error _ =>
      { imports := #[], functions := #[], exports := #[],
        initializers := #[], runtimeOperations := #[] }

section LowerAndValidate

attribute [local cbv_opaque] Lean.Name.toString

private def u (n : Nat) : FVarId :=
  ⟨Name.num `_uniq n⟩

private def reuseFn0 : Fir.Wasm.Function :=
  { name := reuseEntryName
    params := #[(u 1, .object), (u 2, .uint32)]
    results := #[.object]
    locals := #[(u 3, .tobject), (u 4, .usize), (u 5, .uint32),
                (u 6, .object), (u 7, .uint8), (u 8, .object),
                (u 10, .object), (u 12, .uint8)]
    body :=
      [ .localGet (u 1), .call (.runtime (.objectProj 0 .tobject)), .localSet (u 3),
        .localGet (u 1), .call (.runtime (.usizeProj 1)), .localSet (u 4),
        .localGet (u 1), .call (.runtime (.scalarProj 2 0 .uint32)), .localSet (u 5),
        .block (u 11)
          [ .localGet (u 1), .call (.runtime .isShared), .localSet (u 12),
            .localGet (u 12), .i32Const .uint8 0, .i32Eq,
            .ifElse
              [ .localGet (u 1), .localGet (u 12), .localSet (u 7), .localSet (u 6),
                .br (u 11) ]
              [ .localGet (u 12), .i32Const .uint8 1, .i32Eq,
                .ifElse
                  [ .localGet (u 3), .call (.runtime (.inc 1 true)),
                    .localGet (u 1), .call (.runtime (.dec 1 true none)),
                    .i32Const .object 0, .localGet (u 12), .localSet (u 7), .localSet (u 6),
                    .br (u 11) ]
                  [ .unreachable ] ] ],
        .block (u 9)
          [ .localGet (u 7), .i32Const .uint8 0, .i32Eq,
            .ifElse
              [ .localGet (u 6), .localSet (u 8), .br (u 9) ]
              [ .localGet (u 7), .i32Const .uint8 1, .i32Eq,
                .ifElse
                  [ .localGet (u 3),
                    .call (.runtime (.allocCtor reuseCtorInfo #[.tobject] .object)),
                    .localSet (u 10),
                    .localGet (u 10), .localGet (u 4), .call (.runtime (.usizeSet 1)),
                    .localGet (u 10), .localGet (u 5), .call (.runtime (.scalarSet 2 0 .uint32)),
                    .localGet (u 10), .localSet (u 8), .br (u 9) ]
                  [ .unreachable ] ] ],
        .localGet (u 8), .localGet (u 2), .call (.runtime (.scalarSet 2 4 .uint32)),
        .localGet (u 8), .ret ] }

private theorem reuseLowerDecl_0 :
    lowerDeclWithClosureCandidates reuseProgram #[] none reuseProgram.decls[0]! = .ok (some reuseFn0) := by
  set_option maxRecDepth 4096 in cbv

local instance : LawfulBEq LCNF.LitValue where
  rfl := by intro a; cases a <;> simp [BEq.beq, LCNF.instBEqLitValue.beq]
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, LCNF.instBEqLitValue.beq]

local instance : LawfulBEq LCNF.CtorInfo where
  rfl := by
    intro a
    change ((a.name == a.name) && ((a.cidx == a.cidx) &&
      ((a.size == a.size) && ((a.usize == a.usize) && (a.ssize == a.ssize))))) = true
    simp
  eq_of_beq := by
    intro a b h
    change ((a.name == b.name) && ((a.cidx == b.cidx) &&
      ((a.size == b.size) && ((a.usize == b.usize) && (a.ssize == b.ssize))))) = true at h
    cases a; cases b
    simpa [Bool.and_eq_true] using h

deriving instance ReflBEq, LawfulBEq for AbiKind
deriving instance ReflBEq, LawfulBEq for RuntimeOp

local instance : LawfulHashable RuntimeOp where
  hash_eq := by
    intro a b h
    have : a = b := LawfulBEq.eq_of_beq h
    subst this
    rfl

private def reuseRuntimeOps : Array RuntimeOp :=
  #[ .objectProj 0 .tobject,
     .usizeProj 1,
     .scalarProj 2 0 .uint32,
     .isShared,
     .inc 1 true,
     .dec 1 true none,
     .allocCtor reuseCtorInfo #[.tobject] .object,
     .usizeSet 1,
     .scalarSet 2 0 .uint32,
     .scalarSet 2 4 .uint32 ]

private theorem reuseCollectRuntimeOps :
    collectRuntimeOps #[reuseFn0] = reuseRuntimeOps := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  simp only [← Array.foldl_toList]
  change (([reuseFn0].foldl
    (fun state function => function.body.foldl collectRuntimeOpsFrom.collectInstruction state)
    (#[], Std.HashSet.emptyWithCapacity 1)).1) = reuseRuntimeOps
  simp only [List.foldl_cons, List.foldl_nil,
    reuseFn0, reuseRuntimeOps, reuseCtorInfo,
    collectRuntimeOpsFrom.collectInstruction,
    Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_insert,
    Bool.or_eq_true, beq_iff_eq, reduceCtorEq, RuntimeOp.scalarSet.injEq,
    and_false, false_and, or_self,
    ↓reduceIte, Bool.false_eq_true]
  rfl

/-- Expected symbolic Wasm module produced by `Fir.Wasm.lower reuseProgram`. -/
def reuseExpectedWasmModule : Fir.Wasm.Module :=
  { imports := reuseRuntimeOps.mapIdx runtimeImport
    functions := #[reuseFn0]
    exports := #[reuseEntryName]
    initializers := #[]
    runtimeOperations := reuseRuntimeOps
    closureDispatch := #[]
    closureDescriptors := #[] }

theorem reuseWasmModule_eq_expected :
    Fir.Wasm.lower reuseProgram = .ok reuseExpectedWasmModule := by
  unfold Fir.Wasm.lower lowerWithClosureTargetFilter
  have hCache : cachedDeclarationNames reuseProgram = #[] := by cbv
  rw [hCache]
  simp only [Option.map_none, Bind.bind, Except.bind]
  have hDecls : reuseProgram.decls.toList = [reuseProgram.decls[0]!] := rfl
  have hFuncs :
      reuseProgram.decls.filterMapM (lowerDeclWithClosureCandidates reuseProgram #[] none) =
      .ok #[reuseFn0] := by
    unfold Array.filterMapM
    rw [← Array.foldlM_toList, hDecls]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure]
    rw [reuseLowerDecl_0]
    rfl
  rw [hFuncs]
  simp only [reuseCollectRuntimeOps]
  have hWell : reuseRuntimeOps.all RuntimeOp.abiWellFormed = true := by cbv
  rw [hWell]
  simp only [↓reduceIte]
  unfold Array.filterMapM
  rw [← Array.foldlM_toList, hDecls]
  cbv

/-- `Fir.Wasm.lower reuseProgram` genuinely succeeds with `reuseWasmModule`. -/
theorem reuseWasmModule_lowered :
    Fir.Wasm.lower reuseProgram = .ok reuseWasmModule := by
  simp [reuseWasmModule, reuseWasmModule_eq_expected]

theorem reuseWasmModule_eq :
    reuseWasmModule = reuseExpectedWasmModule := by
  simp [reuseWasmModule, reuseWasmModule_eq_expected]

#guard (Fir.Wasm.validateModule reuseWasmModule).isOk

end LowerAndValidate

end Fir.Compiler.ControlReusePreservedScalar
