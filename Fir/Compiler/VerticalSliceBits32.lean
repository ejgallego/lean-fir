import Fir.Compiler.LCNF
import Fir.LeanIR.Spec.Check
import Fir.Wasm.Lower
import Fir.Wasm.Validate
import Fir.Wasm.Concrete.SpecBridge
import Lean.Elab.Command
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# `bits32-vertical-slice` Compiled Program Artifact

Defines ONE real Lean program (`sliceEntry`) exercising all five `Target.lean`
behavioral classes through the same compiled entry:
1. Mode `SliceMode.normal` (tag `0`): constructor allocation (`SliceBox.wrap`),
   tag inspection, object projection (`oproj`), sticky-RC `inc`/`dec`, and
   normal return (`.terminates`), OR concrete `.heapMemory` exhaustion
   (`.exhausted`) when initial heap headroom cannot cover the 40-byte
   `SliceBox.wrap` allocation.
2. Mode `SliceMode.silent` (tag `1`): silent infinite recursion (`spinSilent`)
   emitting zero visible events (`.silentDiverges`).
3. Mode `SliceMode.reactive` (tag `2`): infinite reactive host I/O loop
   (`pulseLoop`) calling the public external import `slicePulse` (`.reacts`),
   OR `.definedFail (.externalRefusal ...)` when the host refuses a call.

The final impure LCNF program `sliceArtifact` / `sliceProgram` is captured
directly at elaboration time from `Fir.Compiler.Lcnf.compileEntry ``sliceEntry`,
checked against `Fir.LeanIR.Spec.checkTypedImpureProgram .bits32 .leanC` and
`Fir.LeanIR.Spec.checkModule .bits32`, lowered via `Fir.Wasm.lower`, and
validated via `Fir.Wasm.validateModule`.
-/

namespace Fir.Compiler.VerticalSliceBits32

open Lean Lean.Compiler Lean.Elab.Command
open Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete

/-! ## Real Lean Source Program -/

/-- Dispatch mode for the single compiled vertical-slice entry. -/
inductive SliceMode where
  | normal
  | silent
  | reactive

/-- Non-trivial two-constructor box ensuring `SliceBox.wrap` allocates a real
heap constructor cell with 1 object field (40 bytes in Pure Wasm32). -/
inductive SliceBox where
  | empty
  | wrap (val : Nat)

/-- Single public host I/O external import exercised by `pulseLoop`. -/
@[extern "fir_slice_io"]
opaque slicePulse (v : Nat) : Nat

/-- Allocates a heap `SliceBox.wrap v` constructor (`ctor_1`). -/
@[noinline] def wrapBox (v : Nat) : SliceBox :=
  .wrap v

/-- Inspects `b`'s constructor tag, projects object field `0` (`oproj`), and
retains the projected value (`inc`). -/
@[noinline] def unwrapBox (b : SliceBox) (fallback : Nat) : Nat :=
  match b with
  | .empty => fallback
  | .wrap x => x

/-- Silent recursive loop with zero visible events when `mode = .silent`. -/
@[noinline] partial def spinSilent (mode : SliceMode) (v : Nat) : Nat :=
  match mode with
  | .normal => v
  | .silent => spinSilent mode v
  | .reactive => v

/-- Infinite reactive loop performing repeated visible `slicePulse` calls. -/
@[noinline] partial def pulseLoop (v : Nat) : Nat :=
  pulseLoop (slicePulse v)

/-- Single compiled entry point exercising all five `bits32` behaviors. -/
def sliceEntry (mode : SliceMode) (v : Nat) : Nat :=
  match mode with
  | .normal =>
      let b := wrapBox v
      unwrapBox b v
  | .silent =>
      spinSilent mode v
  | .reactive =>
      pulseLoop v

/-! ## Metaprogrammatic Capture from `Fir.Compiler.Lcnf.compileEntry` -/

section Capture

private def purityImpureExpr : Expr :=
  .const ``LCNF.Purity.impure []

private def impureReflExpr : Expr :=
  mkApp2 (.const ``Eq.refl [Level.succ Level.zero])
    (.const ``LCNF.Purity []) purityImpureExpr

private def mkArrayExpr (elemTy : Expr) (elems : Array Expr) : Expr :=
  let listTy := mkApp (.const ``List [Level.zero]) elemTy
  let nilExpr := mkApp (.const ``List.nil [Level.zero]) elemTy
  let listExpr := elems.foldr
    (fun e acc => mkApp3 (.const ``List.cons [Level.zero]) elemTy e acc)
    nilExpr
  let _ := listTy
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

-- Capture `Fir.Compiler.Lcnf.compileEntry ``sliceEntry #[]` directly as the
-- kernel definition `Fir.Compiler.VerticalSliceBits32.sliceArtifact`.
run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``sliceEntry #[]
  let valExpr := encodeArtifact art
  let decl := Declaration.defnDecl {
    name := `Fir.Compiler.VerticalSliceBits32.sliceArtifact
    levelParams := []
    type := .const ``Fir.Compiler.Lcnf.Artifact []
    value := valExpr
    hints := .abbrev
    safety := .safe
  }
  liftCoreM <| do
    addAndCompile decl
    enableRealizationsForConst `Fir.Compiler.VerticalSliceBits32.sliceArtifact

-- Verify at elaboration time that the encoded kernel artifact `sliceArtifact`
-- matches a fresh `Fir.Compiler.Lcnf.compileEntry ``sliceEntry #[]` run.
run_cmd do
  let art ← liftCoreM <| withoutModifyingEnv <|
    Fir.Compiler.Lcnf.compileEntry ``sliceEntry #[]
  let a := sliceArtifact
  let metaEq :=
    art.entry == a.entry &&
    art.externalNames == a.externalNames &&
    art.forms == a.forms
  let declsEq := art.program.decls == a.program.decls
  unless metaEq && declsEq do
    throwError "captured sliceArtifact differs from fresh Lcnf.compileEntry output"

end Capture

/-! ## Exported Captured Program, Spec Module, and Lowered Wasm Module -/

/-- Exact entry declaration name (`sliceEntry`). -/
def sliceEntryName : Name := ``sliceEntry

/-- Exact public host I/O external name (`slicePulse`). -/
def slicePulseName : Name := ``slicePulse

/-- Exact helper declaration names in `sliceProgram`. -/
def sliceWrapBoxName : Name := ``wrapBox
def sliceUnwrapBoxName : Name := ``unwrapBox
def sliceSpinSilentName : Name := ``spinSilent
def slicePulseLoopName : Name := ``pulseLoop

/-- Exact final impure LCNF program captured by `Fir.Compiler.Lcnf.compileEntry`. -/
def sliceProgram : ImpureProgram :=
  sliceArtifact.program

/-- Spec module wrapper for `sliceProgram` (all regular declarations, empty `initOrder`). -/
def sliceSpecModule : Fir.LeanIR.Spec.Module :=
  Fir.LeanIR.Spec.Module.ofProgram sliceProgram

/-- `sliceProgram` passes the executable `bits32` / `leanC` typed-impure checker. -/
theorem sliceProgram_typed :
    Fir.LeanIR.Spec.checkTypedImpureProgram .bits32 .leanC sliceProgram = true := by
  cbv

/-- Soundness consequence: `sliceProgram` satisfies `TypedImpureProgram .bits32`. -/
theorem sliceProgram_TypedImpureProgram :
    Fir.LeanIR.Spec.TypedImpureProgram .bits32 sliceProgram .leanC :=
  Fir.LeanIR.Spec.checkTypedImpureProgram_sound sliceProgram_typed

/-- `sliceSpecModule` passes `Spec.checkModule .bits32`. -/
theorem sliceModule_checked :
    Fir.LeanIR.Spec.checkModule .bits32 sliceSpecModule = true := by
  cbv

/-- Soundness consequence: `sliceSpecModule.WF .bits32`. -/
theorem sliceModule_wf :
    sliceSpecModule.WF .bits32 :=
  Fir.LeanIR.Spec.checkModule_sound sliceModule_checked

/-- Lowered symbolic Wasm module produced directly by `Fir.Wasm.lower sliceProgram`. -/
def sliceWasmModule : Fir.Wasm.Module :=
  match Fir.Wasm.lower sliceProgram with
  | .ok m => m
  | .error _ =>
      { imports := #[], functions := #[], exports := #[],
        initializers := #[], runtimeOperations := #[] }

/-- Exact `CtorInfo` of `SliceBox.wrap` used by `wrapBox` in `sliceProgram`. -/
def sliceWrapCtorInfo : LCNF.CtorInfo :=
  { name := ``SliceBox.wrap, cidx := 1, size := 1, usize := 0, ssize := 0 }

theorem sliceWrapCtorInfo_layoutFits :
    Fir.LeanIR.Spec.layoutFits .bits32 .leanC sliceWrapCtorInfo = true := by
  decide

theorem sliceWrapCtorInfo_isRef :
    sliceWrapCtorInfo.isRef = true := by
  decide

theorem sliceWrapCtorInfo_allocBytes :
    (ConstructorLayout.ofInfo sliceWrapCtorInfo).allocationBytes = 40 := by
  decide

section LowerAndValidate

attribute [local cbv_opaque] Lean.Name.toString Fir.Wasm.Symbol.spelling

private theorem slicePulseLoop_fvarUses_false :
    fvarUsesOnlyAtErasedParameters sliceProgram
      sliceProgram.decls[4]!.params[0]!.fvarId
      (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) =
    false := by
  exact directExternalUseBlocksUniversalErasure
    (program := sliceProgram)
    (tracked := sliceProgram.decls[4]!.params[0]!.fvarId)
    (name := slicePulseName)
    (args := #[.fvar sliceProgram.decls[4]!.params[0]!.fvarId])
    (decl := match sliceProgram.decls[4]!.value with
      | .code (.let d _) => d
      | _ => default)
    (continuation := match sliceProgram.decls[4]!.value with
      | .code (.let _ k) => k
      | _ => .unreach default)
    (target := sliceProgram.decls[5]!)
    (param := sliceProgram.decls[5]!.params[0]!)
    rfl (by cbv)
    ⟨match sliceProgram.decls[5]!.value with | .extern d => d | _ => { entries := [] }, rfl⟩
    (by simp [sliceProgram, sliceArtifact]) (by cbv)

private theorem slicePulseLoop_erasedOnly_false :
    erasedOnlyParameter sliceProgram sliceProgram.decls[4]!
      sliceProgram.decls[4]!.params[0]! = false := by
  have h := slicePulseLoop_fvarUses_false
  unfold erasedOnlyParameter
  have hVal : sliceProgram.decls[4]!.value =
      .code (match sliceProgram.decls[4]!.value with
        | .code c => c | .extern _ => .unreach default) := rfl
  rw [hVal]
  dsimp only
  rw [h]
  simp

private def u (n : Nat) : FVarId :=
  ⟨Name.num `_uniq n⟩

private def sliceFn0 : Fir.Wasm.Function :=
  { name := sliceEntryName
    params := #[(u 1, .uint8), (u 2, .tobject)]
    results := #[.tobject]
    locals := #[(u 3, .object), (u 4, .tobject),
                (u 5, .tobject), (u 6, .tobject)]
    body :=
      [.localGet (u 1), .i32Const .uint8 0, .i32Eq,
       .ifElse
         [.localGet (u 2), .call (.runtime (.inc 1 true)),
          .localGet (u 2), .call (.declaration sliceWrapBoxName), .localSet (u 3),
          .localGet (u 3), .localGet (u 2), .call (.declaration sliceUnwrapBoxName), .localSet (u 4),
          .localGet (u 2), .call (.runtime (.dec 1 true none)),
          .localGet (u 3), .call (.runtime (.dec 1 true none)),
          .localGet (u 4), .ret]
         [.localGet (u 1), .i32Const .uint8 1, .i32Eq,
          .ifElse
            [.localGet (u 1), .localGet (u 2), .call (.declaration sliceSpinSilentName), .localSet (u 5),
             .localGet (u 2), .call (.runtime (.dec 1 true none)),
             .localGet (u 5), .ret]
            [.localGet (u 1), .i32Const .uint8 2, .i32Eq,
             .ifElse
               [.localGet (u 2), .call (.declaration slicePulseLoopName), .localSet (u 6),
                .localGet (u 6), .ret]
               [.unreachable]]]] }

private def sliceFn1 : Fir.Wasm.Function :=
  { name := sliceWrapBoxName
    params := #[(u 1, .tobject)]
    results := #[.object]
    locals := #[(u 2, .object)]
    body :=
      [.localGet (u 1),
       .call (.runtime (.allocCtor sliceWrapCtorInfo #[.tobject] .object)),
       .localSet (u 2),
       .localGet (u 2), .ret] }

private def sliceFn2 : Fir.Wasm.Function :=
  { name := sliceUnwrapBoxName
    params := #[(u 1, .tobject), (u 2, .tobject)]
    results := #[.tobject]
    locals := #[(u 3, .tobject)]
    body :=
      [.localGet (u 1), .call (.runtime .getTag), .i64Const .uint64 0, .i64Eq,
       .ifElse
         [.localGet (u 2), .call (.runtime (.inc 1 true)),
          .localGet (u 2), .ret]
         [.localGet (u 1), .call (.runtime .getTag), .i64Const .uint64 1, .i64Eq,
          .ifElse
            [.localGet (u 1), .call (.runtime (.objectProj 0 .tobject)), .localSet (u 3),
             .localGet (u 3), .call (.runtime (.inc 1 true)),
             .localGet (u 3), .ret]
            [.unreachable]]] }

private def sliceFn3 : Fir.Wasm.Function :=
  { name := sliceSpinSilentName
    params := #[(u 1, .uint8), (u 2, .tobject)]
    results := #[.tobject]
    locals := #[(u 3, .tobject)]
    body :=
      [.localGet (u 1), .i32Const .uint8 1, .i32Eq,
       .ifElse
         [.localGet (u 1), .localGet (u 2), .call (.declaration sliceSpinSilentName), .localSet (u 3),
          .localGet (u 3), .ret]
         [.localGet (u 2), .call (.runtime (.inc 1 true)),
          .localGet (u 2), .ret]] }

private def sliceFn4 : Fir.Wasm.Function :=
  { name := slicePulseLoopName
    params := #[(u 1, .tobject)]
    results := #[.tobject]
    locals := #[(u 2, .tobject), (u 3, .tobject)]
    body :=
      [.localGet (u 1), .call (.declaration slicePulseName), .localSet (u 2),
       .localGet (u 2), .call (.declaration slicePulseLoopName), .localSet (u 3),
       .localGet (u 3), .ret] }

private theorem slicePulseLoop_checkedParam :
    checkedDeclarationParamKind sliceProgram sliceProgram.decls[4]!
      sliceProgram.decls[4]!.params[0]! = .ok .tobject := by
  unfold checkedDeclarationParamKind
  rw [slicePulseLoop_erasedOnly_false]
  cbv

private theorem sliceLowerDecl_0 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[0]! = .ok (some sliceFn0) := by
  set_option maxRecDepth 2048 in cbv

private theorem sliceLowerDecl_1 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[1]! = .ok (some sliceFn1) := by
  cbv

private theorem sliceLowerDecl_2 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[2]! = .ok (some sliceFn2) := by
  cbv

private theorem sliceLowerDecl_3 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[3]! = .ok (some sliceFn3) := by
  set_option maxRecDepth 4096 in cbv

set_option maxRecDepth 2048 in
private theorem sliceLowerDecl_4 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[4]! = .ok (some sliceFn4) := by
  have hAdd : addDeclarationParams sliceProgram sliceProgram.decls[4]! =
      .ok [(u 1, .tobject)] := by
    unfold addDeclarationParams
    have hPs : sliceProgram.decls[4]!.params.toList = [sliceProgram.decls[4]!.params[0]!] := rfl
    rw [← Array.foldlM_toList, hPs]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure,
      insertLocal, List.filter_nil]
    rw [slicePulseLoop_checkedParam]
    rfl
  let ctx : Fir.Wasm.Context :=
    { program := sliceProgram
      localKinds := [(u 1, .tobject), (u 2, .tobject), (u 3, .tobject)]
      cachedDeclarations := #[]
      closureCandidates? := none }
  let arg2 : Array (LCNF.Arg .impure) := #[.fvar (u 2)]
  have hCallArgs :
      compileDeclarationArguments ctx sliceProgram.decls[4]! arg2 =
      .ok ([.localGet (u 2)], #[.tobject]) := by
    unfold compileDeclarationArguments
    have hSize : (arg2.size != sliceProgram.decls[4]!.params.size) = false := by cbv
    rw [hSize]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hZip : (sliceProgram.decls[4]!.params.zip arg2).toList =
        [(sliceProgram.decls[4]!.params[0]!, .fvar (u 2))] := by cbv
    rw [← Array.foldlM_toList, hZip]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure]
    rw [slicePulseLoop_checkedParam]
    cbv
  unfold lowerDeclWithClosureCandidates
  have hCode : sliceProgram.decls[4]!.value =
      .code (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) := rfl
  rw [hCode]
  dsimp only
  simp only [hAdd, Bind.bind, Except.bind]
  have hLocs : collectLocals [] (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) =
      .ok [(u 3, .tobject), (u 2, .tobject)] := by cbv
  have hRef : refineNamedCallLocalKinds sliceProgram
      [(u 3, .tobject), (u 2, .tobject)]
      (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) =
      .ok [(u 3, .tobject), (u 2, .tobject)] := by cbv
  rw [hLocs]; dsimp only
  rw [hRef]; dsimp only
  have hEff : effectiveDeclarationResultKind? sliceProgram.decls[4]! = some .tobject := by cbv
  have h1 : compileLetValue ctx
      (match sliceProgram.decls[4]!.value with | .code (.let d _) => d | _ => default) =
      .ok [.localGet (u 1), .call (.declaration slicePulseName)] := by cbv
  have h2 : compileLetValue ctx
      (match sliceProgram.decls[4]!.value with | .code (.let _ (.let d _)) => d | _ => default) =
      .ok [.localGet (u 2), .call (.declaration slicePulseLoopName)] := by
    unfold compileLetValue
    have hKind : letValueKind (match sliceProgram.decls[4]!.value with | .code (.let _ (.let d _)) => d | _ => default) =
        .ok .tobject := by cbv
    have hFind : ctx.program.findDecl? slicePulseLoopName = some sliceProgram.decls[4]! := by cbv
    change (do
      let _ ← letValueKind (match sliceProgram.decls[4]!.value with | .code (.let _ (.let d _)) => d | _ => default)
      match ctx.program.findDecl? slicePulseLoopName with
      | some target =>
          if target.params.isEmpty then throw (CompileError.malformed "")
          else do
            let (arguments, _) ← compileDeclarationArguments ctx target arg2
            return arguments ++ [Fir.Wasm.Instruction.call (.declaration slicePulseLoopName)]
      | none => throw (CompileError.unknownDeclaration slicePulseLoopName)) = _
    rw [hKind]; simp only [Bind.bind, Except.bind]
    rw [hFind]; dsimp only
    have hNotEmpty : sliceProgram.decls[4]!.params.isEmpty = false := by cbv
    rw [hNotEmpty]; simp only [Bool.false_eq_true, ↓reduceIte, hCallArgs, pure, Except.pure,
      List.cons_append, List.nil_append]
  have hBody :
      compileCode ctx
        (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) =
      .ok sliceFn4.body := by
    have hCodeEq :
        (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default) =
        .let (match sliceProgram.decls[4]!.value with | .code (.let d _) => d | _ => default)
          (.let (match sliceProgram.decls[4]!.value with | .code (.let _ (.let d _)) => d | _ => default)
            (.return (u 3))) := rfl
    rw [hCodeEq]
    unfold compileCode
    rw [compileCodeCore.eq_def]
    simp only [h1, Bind.bind]
    have hRec :
        compileCodeCore ctx
          (.let (match sliceProgram.decls[4]!.value with | .code (.let _ (.let d _)) => d | _ => default)
            (.return (u 3))) =
        some (.ok [.localGet (u 2), .call (.declaration slicePulseLoopName), .localSet (u 3),
                   .localGet (u 3), .ret]) := by
      rw [compileCodeCore.eq_def]
      simp only [h2, Bind.bind]
      cbv
    rw [hRec]
    rfl
  change (do
    let body ← compileCode ctx
      (match sliceProgram.decls[4]!.value with | .code c => c | .extern _ => .unreach default)
    let results ← match effectiveDeclarationResultKind? sliceProgram.decls[4]! with
      | some kind => pure #[kind]
      | none =>
          match resultKinds sliceProgram.decls[4]!.type with
          | .ok results => pure results
          | .error error => throw (CompileError.abi error)
    pure (some ({
      name := sliceProgram.decls[4]!.name
      params := #[(u 1, .tobject)]
      results
      locals := #[(u 2, .tobject), (u 3, .tobject)]
      body } : Fir.Wasm.Function))) = .ok (some sliceFn4)
  rw [hBody, hEff]
  rfl

private theorem sliceLowerDecl_5 :
    lowerDeclWithClosureCandidates sliceProgram #[] none sliceProgram.decls[5]! = .ok none := by
  rfl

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

private def sliceRuntimeOps : Array RuntimeOp :=
  #[.inc 1 true, .dec 1 true none, .allocCtor sliceWrapCtorInfo #[.tobject] .object,
    .getTag, .objectProj 0 .tobject]

private theorem sliceCollectRuntimeOps :
    collectRuntimeOps #[sliceFn0, sliceFn1, sliceFn2, sliceFn3, sliceFn4] = sliceRuntimeOps := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  simp only [← Array.foldl_toList]
  change (([sliceFn0, sliceFn1, sliceFn2, sliceFn3, sliceFn4].foldl
    (fun state function => function.body.foldl collectRuntimeOpsFrom.collectInstruction state)
    (#[], Std.HashSet.emptyWithCapacity 5)).1) = sliceRuntimeOps
  simp only [List.foldl_cons, List.foldl_nil,
    sliceFn0, sliceFn1, sliceFn2, sliceFn3, sliceFn4, sliceRuntimeOps, sliceWrapCtorInfo,
    collectRuntimeOpsFrom.collectInstruction,
    Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_insert,
    Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self, or_false, or_true,
    ↓reduceIte, Bool.false_eq_true]
  rfl

/-- Expected symbolic Wasm module produced by `Fir.Wasm.lower sliceProgram`. -/
def sliceExpectedWasmModule : Fir.Wasm.Module :=
  let extImp : Fir.Wasm.Import :=
    { key := .external slicePulseName
      moduleName := "lean.extern"
      itemName := Fir.Wasm.Symbol.spelling slicePulseName
      signature := { params := #[.tobject], results := #[.tobject] }
      externalTypes? := some { params := #[LCNF.ImpureType.tobject], result := LCNF.ImpureType.tobject } }
  { imports := sliceRuntimeOps.mapIdx runtimeImport ++ #[extImp]
    functions := #[sliceFn0, sliceFn1, sliceFn2, sliceFn3, sliceFn4]
    exports := #[sliceEntryName, sliceWrapBoxName, sliceUnwrapBoxName, sliceSpinSilentName, slicePulseLoopName]
    initializers := #[]
    runtimeOperations := sliceRuntimeOps
    closureDispatch := #[]
    closureDescriptors := #[] }

theorem sliceWasmModule_eq_expected :
    Fir.Wasm.lower sliceProgram = .ok sliceExpectedWasmModule := by
  unfold Fir.Wasm.lower lowerWithClosureTargetFilter
  have hCache : cachedDeclarationNames sliceProgram = #[] := by cbv
  rw [hCache]
  simp only [Option.map_none, Bind.bind, Except.bind]
  have hDecls : sliceProgram.decls.toList =
      [sliceProgram.decls[0]!, sliceProgram.decls[1]!, sliceProgram.decls[2]!,
       sliceProgram.decls[3]!, sliceProgram.decls[4]!, sliceProgram.decls[5]!] := rfl
  have hFuncs :
      sliceProgram.decls.filterMapM (lowerDeclWithClosureCandidates sliceProgram #[] none) =
      .ok #[sliceFn0, sliceFn1, sliceFn2, sliceFn3, sliceFn4] := by
    unfold Array.filterMapM
    rw [← Array.foldlM_toList, hDecls]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Except.bind, pure, Except.pure]
    rw [sliceLowerDecl_0]
    rw [sliceLowerDecl_1]
    rw [sliceLowerDecl_2]
    rw [sliceLowerDecl_3]
    rw [sliceLowerDecl_4]
    rw [sliceLowerDecl_5]
    rfl
  rw [hFuncs]
  simp only [sliceCollectRuntimeOps]
  have hWell : sliceRuntimeOps.all RuntimeOp.abiWellFormed = true := by cbv
  rw [hWell]
  simp only [↓reduceIte]
  unfold Array.filterMapM
  rw [← Array.foldlM_toList, hDecls]
  cbv

/-- `Fir.Wasm.lower sliceProgram` genuinely succeeds with `sliceWasmModule`. -/
theorem sliceWasmModule_lowered :
    Fir.Wasm.lower sliceProgram = .ok sliceWasmModule := by
  simp [sliceWasmModule, sliceWasmModule_eq_expected]

theorem sliceWasmModule_eq :
    sliceWasmModule = sliceExpectedWasmModule := by
  simp [sliceWasmModule, sliceWasmModule_eq_expected]

#guard (Fir.Wasm.validateModule sliceWasmModule).isOk

end LowerAndValidate

end Fir.Compiler.VerticalSliceBits32
