import FirBlueprint.Contracts.CoreFragment
import Fir.Wasm.WellFormed

/-! Final impure LCNF with mixed representations, local control flow, and
checked ownership effects. Lexical scopes record the compiler-selected kinds
of lets and join parameters. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.CoreFragment (ObjectConstructor isCodeDecl)

namespace FirBlueprint.Contracts.UnifiedFragment

/-- The selected source annotations occupy the i32 and i64 Wasm lanes. -/
def unifiedAbi? : Expr → Option AbiKind
  | LCNF.ImpureType.object => some .object
  | LCNF.ImpureType.tagged => some .tagged
  | LCNF.ImpureType.tobject => some .tobject
  | LCNF.ImpureType.uint8 => some .uint8
  | LCNF.ImpureType.uint32 => some .uint32
  | LCNF.ImpureType.uint64 => some .uint64
  | _ => none

inductive NatOperation where
  | add | sub | mul | eq | lt | le
  deriving DecidableEq, Repr

/-- Match the declaration identity recorded in the source and concrete
external-call events. -/
def NatOperation.ofName (name : Name) : Option NatOperation :=
  if name == ``Nat.add then some .add
  else if name == ``Nat.sub then some .sub
  else if name == ``Nat.mul then some .mul
  else if name == ``Nat.decEq then some .eq
  else if name == ``Nat.decLt then some .lt
  else if name == ``Nat.decLe then some .le
  else none

def NatOperation.resultKind : NatOperation → AbiKind
  | .add | .sub | .mul => .tobject
  | .eq | .lt | .le => .uint8

inductive ArrayOperation where
  | emptyWithCapacity | push | size | get!Internal
  deriving DecidableEq, Repr

def ArrayOperation.ofName (name : Name) : Option ArrayOperation :=
  if name == ``Array.emptyWithCapacity then some .emptyWithCapacity
  else if name == ``Array.push then some .push
  else if name == ``Array.size then some .size
  else if name == ``Array.get!Internal then some .get!Internal
  else none

def ArrayOperation.objectArity : ArrayOperation → Nat
  | .emptyWithCapacity | .size => 1
  | .push => 2
  | .get!Internal => 3

inductive UnifiedExternal where
  | nat (op : NatOperation)
  | array (op : ArrayOperation)
  deriving DecidableEq

def UnifiedExternal.ofName (name : Name) : Option UnifiedExternal :=
  (NatOperation.ofName name).map .nat <|> (ArrayOperation.ofName name).map .array

def UnifiedExternal.paramTypes : UnifiedExternal → Array Expr
  | .nat _ => #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
  | .array op => #[LCNF.ImpureType.erased] ++ Array.replicate op.objectArity LCNF.ImpureType.tobject

def UnifiedExternal.params : UnifiedExternal → Array AbiKind
  | .nat _ => #[.tobject, .tobject]
  | .array op => #[.erased] ++ Array.replicate op.objectArity .tobject

def UnifiedExternal.resultKind : UnifiedExternal → AbiKind
  | .nat op => op.resultKind
  | .array _ => .tobject

def UnifiedExternal.signature (op : UnifiedExternal) : Signature :=
  ⟨op.params, #[op.resultKind]⟩

private def operandKind? (locals : LocalKinds) : LCNF.Arg .impure → Option AbiKind
  | .fvar id => findLocalKind? locals id
  | .erased => none
  | .type _ impossible => nomatch impossible

/-- Physical compatibility alone cannot establish directional object
refinement. Check it at each control-transfer operand. -/
private def checkOperands (locals : LocalKinds) (kinds : Array AbiKind)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  args.size == kinds.size &&
    (args.zip kinds).all fun (arg, kind) =>
      (operandKind? locals arg).any (·.refines kind)

private def checkCallOperands (locals : LocalKinds) (kinds : Array AbiKind)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  args.size == kinds.size &&
    (args.zip kinds).all fun (arg, kind) =>
      (supportedArgKind? locals arg).any (·.refines kind)

/-- Array imports carry the erased type argument in slot zero. Ordinary
named calls continue to take their operands from locals. -/
private def checkCallErasure (decl : LCNF.Decl .impure) (args : Array (LCNF.Arg .impure)) : Bool :=
  match decl.value, ArrayOperation.ofName decl.name with
  | .extern _, some _ =>
    match (args[0]? : Option (LCNF.Arg .impure)) with
    | some .erased => true
    | _ => false
  | _, _ => args.all fun
    | .erased => false
    | _ => true

def checkLet (program : ImpureProgram) (locals : LocalKinds) (declared : AbiKind) :
    LCNF.LetValue .impure → Bool
  | .lit (.nat n) =>
      declared == .tobject || (declared == .tagged && decide (n ≤ Fir.LeanIR.Impure.maxTaggedPayload))
  | .lit (.uint8 _) | .lit (.uint32 _) | .lit (.uint64 _) => true
  | .box type _ => (unifiedAbi? type).any AbiKind.isScalar
  | .unbox _ => declared.isScalar
  | .ctor info args =>
      decide (ObjectConstructor info args.size ∧ info.size < UInt32.size) &&
        args.all fun arg => (operandKind? locals arg).any AbiKind.isObjectLike
  -- With arbitrary object-valued fields the result representation may vary
  -- at runtime. The production checker verifies the projection's operand.
  | .oproj _ _ => declared == .tobject
  | .fap name args =>
      !args.isEmpty && (program.findDecl? name).any fun decl =>
        (declarationParameterKinds? program decl).any fun kinds =>
          checkCallErasure decl args && checkCallOperands locals kinds args
  | _ => false

private theorem caseBodySmaller (cases : LCNF.Cases .impure) (alt : LCNF.Alt .impure)
    (member : alt ∈ cases.alts) : sizeOf alt.getCode < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  cases alt <;> simp_all [LCNF.Cases.alts, LCNF.Alt.getCode] <;> omega

private theorem joinBodySmaller (join : LCNF.FunDecl .impure) (tail : LCNF.Code .impure) :
    sizeOf join.value < sizeOf (LCNF.Code.jp join tail) := by
  cases join
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

private def joinScope? (locals : LocalKinds) (join : LCNF.FunDecl .impure) : Option LocalKinds :=
  join.params.foldlM (init := locals) fun scope param => do
    let _ ← unifiedAbi? param.type
    let kind ← joinParamAbiKind? join param
    return insertLocal scope param.fvarId kind

/-- Check the fragment's source shape and the directional ABI constraints
needed by the concrete value relation. A join body can transfer to enclosing
joins, and its own label is available in its continuation. -/
def checkUnifiedCode (program : ImpureProgram) (locals : LocalKinds)
    (joins : JoinPoints) (result : AbiKind) : LCNF.Code .impure → Bool
  | .return id => (findLocalKind? locals id).any (·.refines result)
  | .let decl tail =>
      (unifiedAbi? decl.type).any fun declared =>
        checkLet program locals declared decl.value &&
          (supportedLetDeclKind? program locals decl).any fun kind =>
            checkUnifiedCode program (insertLocal locals decl.fvarId kind) joins result tail
  | .cases cases =>
      unifiedAbi? cases.resultType == some result &&
        cases.alts.attach.all fun alt =>
          checkUnifiedCode program locals joins result alt.val.getCode
  | .jp join tail =>
      unifiedAbi? join.type == some result &&
        (joinScope? locals join).any (fun scope =>
          checkUnifiedCode program scope joins result join.value) &&
        checkUnifiedCode program locals ((join.fvarId, join) :: joins) result tail
  | .jmp id args =>
      (findJoinPoint? joins id).any fun join =>
        unifiedAbi? join.type == some result &&
          (join.params.mapM (joinParamAbiKind? join)).any fun kinds =>
            checkOperands locals kinds args
  | .inc id _ checked persistent tail | .dec id _ checked persistent _ tail =>
      checked && !persistent && (findLocalKind? locals id).any AbiKind.isObjectLike &&
        checkUnifiedCode program locals joins result tail
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf <;> omega

/-- The unified external signatures use canonical constants without universe arguments. -/
private def sameParamType : Expr → Expr → Bool
  | .const a [], .const b [] => a == b
  | _, _ => false

private theorem eq_of_sameParamType {a b : Expr} (checked : sameParamType a b = true) : a = b := by
  unfold sameParamType at checked
  split at checked
  · simp_all
  · cases checked

/-- Declared parameter annotations and effective local ABI kinds are
checked independently because lowering can refine the latter. -/
def checkUnifiedDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Bool :=
  (match decl.value with
    | .extern _ => true
    | .code _ => decl.params.all (fun param => (unifiedAbi? param.type).isSome)) &&
    (unifiedAbi? decl.type).any fun declared =>
      match decl.value with
      | .extern _ =>
        (UnifiedExternal.ofName decl.name).any fun op =>
          op.resultKind == declared && (decl.params.map (·.type)).isEqv op.paramTypes sameParamType
      | .code code =>
        (addSupportedDeclarationParams? program decl).any fun locals =>
          (effectiveDeclarationResultKind? decl).any fun effective =>
            checkUnifiedCode program locals [] effective code

/-- The fragment checks directional ABI refinement in addition to the shared
FIR source-admission gate. In particular, object-family ABI annotations do
not turn a tagged word into a heap pointer. -/
structure UnifiedProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : (program.decls.toList.filter isCodeDecl |>.map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  supported : WasmSupported program
  declarations : ∀ decl ∈ program.decls.toList, checkUnifiedDecl program decl = true

def checkUnifiedProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup &&
    (program.findDecl? entryName).any isCodeDecl &&
    supportedProgram program &&
    program.decls.toList.all (checkUnifiedDecl program)

theorem checkUnifiedProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkUnifiedProgram program entryName = true ↔ UnifiedProgram program entryName := by
  simp only [checkUnifiedProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨unique, exports⟩, entry⟩, supported⟩, declarations⟩
    exact ⟨unique, exports, entry, supported, declarations⟩
  · intro source
    exact ⟨⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩,
      source.supported⟩, source.declarations⟩

instance (program : ImpureProgram) (entryName : Name) : Decidable (UnifiedProgram program entryName) :=
  decidable_of_iff _ (checkUnifiedProgram_iff program entryName)

end FirBlueprint.Contracts.UnifiedFragment
