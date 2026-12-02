import FirBlueprint.Contracts.ScalarFragment
import FirBlueprint.Targets.CoreFragmentLowering

open FirBlueprint.Targets.CoreFragment (compileCoreCaseArm)

/-! Exact production lowering for the scalar dispatch and boxing programs. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene hiding Scope

open FirBlueprint.Contracts.ScalarFragment

namespace FirBlueprint.Targets.ScalarFragment

def ScalarAbi.kind : FirBlueprint.Contracts.ScalarFragment.ScalarAbi → AbiKind
  | .tobject => .tobject
  | .uint64 => .uint64
  | .uint32 => .uint32
  | .uint8 => .uint8

theorem scalarAbi_kind (abi : FirBlueprint.Contracts.ScalarFragment.ScalarAbi) :
    abiKind? abi.type = .ok (some (ScalarAbi.kind abi)) := by
  cases abi <;> rfl

namespace Examples

private def param (id : Name) (abi : FirBlueprint.Contracts.ScalarFragment.ScalarAbi) :
    LCNF.Param .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := abi.type, borrow := true }

private def letBind (id : Name) (abi : FirBlueprint.Contracts.ScalarFragment.ScalarAbi)
    (value : LCNF.LetValue .impure) (next : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨id⟩, binderName := id, type := abi.type, value } next

private def declaration (name : Name) (params : Array (LCNF.Param .impure))
    (result : FirBlueprint.Contracts.ScalarFragment.ScalarAbi) (body : LCNF.Code .impure) :
    LCNF.Decl .impure :=
  { name, params, type := result.type, value := .code body,
    levelParams := [], recursive := false, inlineAttr? := none }

private def ctor (name : Name) (tag fields : Nat) : LCNF.CtorInfo :=
  { name, cidx := tag, size := fields, usize := 0, ssize := 0 }

def someInfo : LCNF.CtorInfo := ctor ``Option.some 1 1

def roundTripEntry : Name := .num .anonymous 1

def roundTripHelper : Name := .num .anonymous 2

private def roundTripBody : LCNF.Code .impure :=
  letBind `boxed .tobject (.box LCNF.ImpureType.uint64 ⟨`input⟩) <|
  letBind `option .tobject (.ctor someInfo #[.fvar ⟨`boxed⟩]) <|
  letBind `answer .uint64 (.fap roundTripHelper #[.fvar ⟨`option⟩]) <|
  .return ⟨`answer⟩

private def helperSome : LCNF.Code .impure :=
  letBind `field .tobject (.oproj 0 ⟨`input⟩) <|
  letBind `unboxed .uint64 (.unbox ⟨`field⟩) <|
  .return ⟨`unboxed⟩

private def helperBody : LCNF.Code .impure :=
  .cases ⟨``Option, LCNF.ImpureType.uint64, ⟨`input⟩,
    #[.ctorAlt someInfo helperSome,
      .default (letBind `zero .uint64 (.lit (.uint64 0)) (.return ⟨`zero⟩))]⟩

private def roundTripDecl : LCNF.Decl .impure :=
  declaration roundTripEntry #[param `input .uint64] .uint64 roundTripBody

private def helperDecl : LCNF.Decl .impure :=
  declaration roundTripHelper #[param `input .tobject] .uint64 helperBody

def roundTripProgram : ImpureProgram := ⟨#[roundTripDecl, helperDecl]⟩

def boolBranchEntry : Name := .num .anonymous 3

private def boolArm (id : Name) (n : UInt64) : LCNF.Code .impure :=
  letBind id .uint64 (.lit (.uint64 n)) (.return ⟨id⟩)

private def boolBranchBody : LCNF.Code .impure :=
  .cases ⟨``Bool, LCNF.ImpureType.uint64, ⟨`input⟩,
    #[.ctorAlt (ctor ``Bool.false 0 0) (boolArm `zero 41),
      .ctorAlt (ctor ``Bool.true 1 0) (boolArm `one 73)]⟩

private def boolBranchDecl : LCNF.Decl .impure :=
  declaration boolBranchEntry #[param `input .uint8] .uint64 boolBranchBody

def boolBranchProgram : ImpureProgram := ⟨#[boolBranchDecl]⟩

theorem roundTripInFragment : ScalarProgram roundTripProgram roundTripEntry := by decide +kernel

theorem boolBranchInFragment : ScalarProgram boolBranchProgram boolBranchEntry := by decide +kernel

private def roundTripIR : Function :=
  { name := roundTripEntry, params := #[(⟨`input⟩, .uint64)], results := #[.uint64],
    locals := #[(⟨`boxed⟩, .tobject), (⟨`option⟩, .tobject), (⟨`answer⟩, .uint64)],
    body := [
      .localGet ⟨`input⟩, .call (.runtime (.box .uint64 .tobject)), .localSet ⟨`boxed⟩,
      .localGet ⟨`boxed⟩, .call (.runtime (.allocCtor someInfo #[.tobject] .tobject)),
      .localSet ⟨`option⟩, .localGet ⟨`option⟩, .call (.declaration roundTripHelper),
      .localSet ⟨`answer⟩, .localGet ⟨`answer⟩, .ret] }

private def helperIR : Function :=
  { name := roundTripHelper, params := #[(⟨`input⟩, .tobject)], results := #[.uint64],
    locals := #[(⟨`field⟩, .tobject), (⟨`unboxed⟩, .uint64), (⟨`zero⟩, .uint64)],
    body := [
      .localGet ⟨`input⟩, .call (.runtime .getTag), .i64Const .uint64 1, .i64Eq,
      .ifElse [.localGet ⟨`input⟩, .call (.runtime (.objectProj 0 .tobject)), .localSet ⟨`field⟩,
        .localGet ⟨`field⟩, .call (.runtime (.unbox .uint64)), .localSet ⟨`unboxed⟩,
        .localGet ⟨`unboxed⟩, .ret]
        [.i64Const .uint64 0, .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret]] }

private def boolBranchIR : Function :=
  { name := boolBranchEntry, params := #[(⟨`input⟩, .uint8)], results := #[.uint64],
    locals := #[(⟨`zero⟩, .uint64), (⟨`one⟩, .uint64)],
    body := [.localGet ⟨`input⟩, .i32Const .uint8 0, .i32Eq,
      .ifElse [.i64Const .uint64 41, .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret]
        [.localGet ⟨`input⟩, .i32Const .uint8 1, .i32Eq,
          .ifElse [.i64Const .uint64 73, .localSet ⟨`one⟩, .localGet ⟨`one⟩, .ret]
            [.unreachable]]] }

private def context (p : ImpureProgram) (fn : Function) : Context :=
  { program := p, localKinds := fn.params.toList ++ fn.locals.toList }

-- Kernel evaluation can leave a recursor on the opaque Expr.eqv operand of
-- erasedParameterCarrierType even when the forwarding check has ruled it out.
private theorem boolRecFalse (b : Bool) : Bool.rec false false b = false := by cases b <;> rfl

private theorem roundTripCompiled :
    compileCode (context roundTripProgram roundTripIR) roundTripBody = .ok roundTripIR.body := by
  refine compileCode_let (valueCode := [.localGet ⟨`input⟩, .call (.runtime (.box .uint64 .tobject))]) rfl ?_
  refine compileCode_let (valueCode := [.localGet ⟨`boxed⟩, .call (.runtime (.allocCtor someInfo #[.tobject] .tobject))]) rfl ?_
  refine compileCode_let (valueCode := [.localGet ⟨`option⟩, .call (.declaration roundTripHelper)]) ?_ ?_
  · cbv
    simp only [boolRecFalse, Bool.false_eq_true, ↓reduceIte]
    cbv
  · exact compileCode_return (kind := .uint64) rfl

private theorem helperCompiled :
    compileCode (context roundTripProgram helperIR) helperBody = .ok helperIR.body := by
  apply compileCode_cases (fallback := [.i64Const .uint64 0, .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret])
  · change compileCode _ (letBind `zero .uint64 (.lit (.uint64 0)) (.return ⟨`zero⟩)) = _
    refine compileCode_let (valueCode := [.i64Const .uint64 0]) rfl ?_
    exact compileCode_return (kind := .uint64) rfl
  · apply compileCoreCaseArm rfl (by decide)
    · refine compileCode_let (valueCode := [.localGet ⟨`input⟩, .call (.runtime (.objectProj 0 .tobject))]) rfl ?_
      refine compileCode_let (valueCode := [.localGet ⟨`field⟩, .call (.runtime (.unbox .uint64))]) rfl ?_
      exact compileCode_return (kind := .uint64) rfl
    · simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]

private theorem boolBranchCompiled :
    compileCode (context boolBranchProgram boolBranchIR) boolBranchBody = .ok boolBranchIR.body := by
  let ctx := context boolBranchProgram boolBranchIR
  have onFalse : compileCode ctx (boolArm `zero 41) =
      .ok [.i64Const .uint64 41, .localSet ⟨`zero⟩, .localGet ⟨`zero⟩, .ret] := by
    refine compileCode_let (valueCode := [.i64Const .uint64 41]) rfl ?_
    exact compileCode_return (kind := .uint64) rfl
  have onTrue : compileCode ctx (boolArm `one 73) =
      .ok [.i64Const .uint64 73, .localSet ⟨`one⟩, .localGet ⟨`one⟩, .ret] := by
    refine compileCode_let (valueCode := [.i64Const .uint64 73]) rfl ?_
    exact compileCode_return (kind := .uint64) rfl
  apply compileCode_cases (context := ctx) (fallback := [.unreachable])
  · rfl
  · change compileCaseChain ctx ⟨`input⟩
      [.ctorAlt (ctor ``Bool.false 0 0) (boolArm `zero 41),
       .ctorAlt (ctor ``Bool.true 1 0) (boolArm `one 73)] _ = _
    have mode : caseDiscriminatorMode ctx ⟨`input⟩ = .scalarUInt8 := rfl
    simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, mode,
      onFalse, onTrue, caseConstructorTagFits, constructorTagFitsUInt8, ctor,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl

private theorem roundTripLoweredDecl :
    lowerDecl roundTripProgram #[] roundTripDecl = .ok (some roundTripIR) := by
  have params : addDeclarationParams roundTripProgram roundTripDecl = .ok roundTripIR.params.toList.reverse := by
    cbv
    simp only [boolRecFalse, Bool.false_eq_true, ↓reduceIte]
  have locals : collectLocals [] roundTripBody = .ok roundTripIR.locals.toList.reverse := by cbv
  have refined : refineNamedCallLocalKinds roundTripProgram roundTripIR.locals.toList.reverse
      roundTripBody = .ok roundTripIR.locals.toList.reverse := by cbv
  simp only [lowerDecl, lowerDeclWithClosureCandidates, show roundTripDecl.value = .code roundTripBody from rfl,
    params, locals, refined, Bind.bind, Except.bind, List.reverse_reverse]
  have emitted := roundTripCompiled
  unfold context at emitted
  rw [emitted]
  rfl

private theorem helperLoweredDecl :
    lowerDecl roundTripProgram #[] helperDecl = .ok (some helperIR) := by
  have params : addDeclarationParams roundTripProgram helperDecl = .ok helperIR.params.toList.reverse := by
    cbv
    simp only [boolRecFalse, Bool.false_eq_true, ↓reduceIte]
  have locals : collectLocals [] helperBody = .ok helperIR.locals.toList.reverse := by cbv
  have refined : refineNamedCallLocalKinds roundTripProgram helperIR.locals.toList.reverse
      helperBody = .ok helperIR.locals.toList.reverse := by cbv
  simp only [lowerDecl, lowerDeclWithClosureCandidates, show helperDecl.value = .code helperBody from rfl,
    params, locals, refined, Bind.bind, Except.bind, List.reverse_reverse]
  have emitted := helperCompiled
  unfold context at emitted
  rw [emitted]
  rfl

private theorem boolBranchLoweredDecl :
    lowerDecl boolBranchProgram #[] boolBranchDecl = .ok (some boolBranchIR) := by
  have params : addDeclarationParams boolBranchProgram boolBranchDecl = .ok boolBranchIR.params.toList.reverse := by
    cbv
    simp only [boolRecFalse, Bool.false_eq_true, ↓reduceIte]
  have locals : collectLocals [] boolBranchBody = .ok boolBranchIR.locals.toList.reverse := by cbv
  have refined : refineNamedCallLocalKinds boolBranchProgram boolBranchIR.locals.toList.reverse
      boolBranchBody = .ok boolBranchIR.locals.toList.reverse := by cbv
  simp only [lowerDecl, lowerDeclWithClosureCandidates, show boolBranchDecl.value = .code boolBranchBody from rfl,
    params, locals, refined, Bind.bind, Except.bind, List.reverse_reverse]
  have emitted := boolBranchCompiled
  unfold context at emitted
  rw [emitted]
  rfl

def roundTripSymbolic : Fir.Wasm.Module :=
  let ops : Array RuntimeOp := #[.box .uint64 .tobject, .allocCtor someInfo #[.tobject] .tobject,
    .getTag, .objectProj 0 .tobject, .unbox .uint64]
  { imports := ops.mapIdx runtimeImport, functions := #[roundTripIR, helperIR],
    runtimeOperations := ops, exports := #[roundTripEntry, roundTripHelper], initializers := #[] }

def boolBranchSymbolic : Fir.Wasm.Module :=
  { imports := #[], functions := #[boolBranchIR], exports := #[boolBranchEntry], initializers := #[], runtimeOperations := #[] }

private theorem retainedParameterKind {program : ImpureProgram} {decl : LCNF.Decl .impure}
    {param : LCNF.Param .impure} {kind : AbiKind}
    (type : abiKind? param.type = .ok (some kind))
    (retained : erasedOnlyParameter program decl param = false) :
    declarationParamKind? program decl param = some kind := by
  simp [declarationParamKind?, type, retained]

private theorem roundTripParamRetained :
    erasedOnlyParameter roundTripProgram roundTripDecl (param `input .uint64) = false := by
  have forwarded : fvarForwardedToErasedParameter roundTripProgram ⟨`input⟩ roundTripBody = false := by
    cbv
  simp only [erasedOnlyParameter, show roundTripDecl.value = .code roundTripBody from rfl,
    show (param `input .uint64).fvarId = ⟨`input⟩ from rfl, forwarded, Bool.and_false]

private theorem helperParamRetained :
    erasedOnlyParameter roundTripProgram helperDecl (param `input .tobject) = false := by
  have forwarded : fvarForwardedToErasedParameter roundTripProgram ⟨`input⟩ helperBody = false := by
    cbv
  simp only [erasedOnlyParameter, show helperDecl.value = .code helperBody from rfl,
    show (param `input .tobject).fvarId = ⟨`input⟩ from rfl, forwarded, Bool.and_false]

private theorem boolBranchParamRetained :
    erasedOnlyParameter boolBranchProgram boolBranchDecl (param `input .uint8) = false := by
  have forwarded : fvarForwardedToErasedParameter boolBranchProgram ⟨`input⟩ boolBranchBody = false := by
    cbv
  simp only [erasedOnlyParameter, show boolBranchDecl.value = .code boolBranchBody from rfl,
    show (param `input .uint8).fvarId = ⟨`input⟩ from rfl, forwarded, Bool.and_false]

private theorem roundTripParameterKind :
    declarationParamKind? roundTripProgram roundTripDecl (param `input .uint64) = some .uint64 := by
  exact retainedParameterKind rfl roundTripParamRetained

private theorem roundTripSupportParams :
    addSupportedDeclarationParams? roundTripProgram roundTripDecl [] =
      some [(⟨`input⟩, .uint64)] := by
  unfold addSupportedDeclarationParams?
  rw [show roundTripDecl.params = [param `input .uint64].toArray from rfl, List.foldlM_toArray]
  simp only [List.foldlM_cons, roundTripParameterKind, show abiTypeKnown (param `input
    .uint64).type = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem helperParameterKind :
    declarationParamKind? roundTripProgram helperDecl (param `input .tobject) = some .tobject := by
  exact retainedParameterKind rfl helperParamRetained

private theorem helperSupportParams :
    addSupportedDeclarationParams? roundTripProgram helperDecl [] =
      some [(⟨`input⟩, .tobject)] := by
  unfold addSupportedDeclarationParams?
  rw [show helperDecl.params = [param `input .tobject].toArray from rfl, List.foldlM_toArray]
  simp only [List.foldlM_cons, helperParameterKind, show abiTypeKnown (param `input
    .tobject).type = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem boolBranchParameterKind :
    declarationParamKind? boolBranchProgram boolBranchDecl (param `input .uint8) = some .uint8 := by
  exact retainedParameterKind rfl boolBranchParamRetained

private theorem boolBranchSupportParams :
    addSupportedDeclarationParams? boolBranchProgram boolBranchDecl [] =
      some [(⟨`input⟩, .uint8)] := by
  unfold addSupportedDeclarationParams?
  rw [show boolBranchDecl.params = [param `input .uint8].toArray from rfl, List.foldlM_toArray]
  simp only [List.foldlM_cons, boolBranchParameterKind, show abiTypeKnown (param `input
    .uint8).type = true from rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem helperArgumentKinds :
    declarationParameterKinds? roundTripProgram helperDecl = some #[.tobject] := by
  rw [declarationParameterKinds?, Array.mapM_eq_mapM_toList]
  change ([param `input .tobject].mapM (declarationParamKind? roundTripProgram helperDecl)).map
    List.toArray = _
  simp [List.mapM_cons, helperParameterKind]

private theorem roundTripSupported : validateSupported roundTripProgram = .ok () := by
  change forM [roundTripDecl, helperDecl].toArray (validateSupportedDecl roundTripProgram) = _
  rw [List.forM_toArray]
  have checkHelper : validateSupportedDecl roundTripProgram helperDecl = .ok () := by
    simp only [validateSupportedDecl, show helperDecl.value = .code helperBody from rfl,
      supportedDecl, helperSupportParams]
    cbv
  have checkEntry : validateSupportedDecl roundTripProgram roundTripDecl = .ok () := by
    simp only [validateSupportedDecl, show roundTripDecl.value = .code roundTripBody from rfl,
      supportedDecl, roundTripSupportParams]
    have found : roundTripProgram.findDecl? roundTripHelper = some helperDecl := rfl
    simp [supportedCode, roundTripBody, letBind, supportedCodeWithJoins,
      supportedLetDeclKind?, supportedNamedCall, supportedDeclarationArgumentKinds?,
      found, helperArgumentKinds]
    cbv
  simp [List.forM_cons, checkEntry, checkHelper, Bind.bind, Except.bind, pure, Except.pure]

private theorem boolBranchSupported : validateSupported boolBranchProgram = .ok () := by
  change forM [boolBranchDecl].toArray (validateSupportedDecl boolBranchProgram) = _
  rw [List.forM_toArray]
  have checkEntry : validateSupportedDecl boolBranchProgram boolBranchDecl = .ok () := by
    simp only [validateSupportedDecl, show boolBranchDecl.value = .code boolBranchBody from rfl,
      supportedDecl, boolBranchSupportParams]
    cbv
  simp [List.forM_cons, checkEntry, Bind.bind, Except.bind, pure, Except.pure]

theorem roundTripLowered : lowerSupported roundTripProgram = .ok roundTripSymbolic := by
  rw [lowerSupported, roundTripSupported]
  have cache : cachedDeclarationNames roundTripProgram = #[] := by cbv
  simp only [lower, lowerWithClosureTargetFilter, cache, Option.map_none]
  rw [show (roundTripProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates roundTripProgram #[] none)) = .ok #[roundTripIR, helperIR] by
    change ([roundTripDecl, helperDecl].toArray.filterMapM
      (lowerDecl roundTripProgram #[])) = _
    rw [List.filterMapM_toArray]
    simp [List.filterMapM_cons, roundTripLoweredDecl, helperLoweredDecl,
      Bind.bind, Except.bind, pure, Except.pure, Except.map]]
  cbv

theorem boolBranchLowered : lowerSupported boolBranchProgram = .ok boolBranchSymbolic := by
  rw [lowerSupported, boolBranchSupported]
  have cache : cachedDeclarationNames boolBranchProgram = #[] := by cbv
  simp only [lower, lowerWithClosureTargetFilter, cache, Option.map_none]
  rw [show (boolBranchProgram.decls.filterMapM
      (lowerDeclWithClosureCandidates boolBranchProgram #[] none)) = .ok #[boolBranchIR] by
    change ([boolBranchDecl].toArray.filterMapM (lowerDecl boolBranchProgram #[])) = _
    rw [List.filterMapM_toArray]
    simp [List.filterMapM_cons, boolBranchLoweredDecl,
      Bind.bind, Except.bind, pure, Except.pure, Except.map]]
  cbv

end Examples

end FirBlueprint.Targets.ScalarFragment
