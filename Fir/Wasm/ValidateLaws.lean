module

public import Fir.LeanIR.Arch
public import Fir.Wasm.Validate
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas
import all Fir.Wasm.ABI
import all Fir.Wasm.Validate

/-!
Reusable symbolic-validator equations and index-folding laws for `Fir.Wasm`.
-/

@[expose] public section

open Lean

namespace Fir.Wasm

instance instReflBEqCallTarget [ReflBEq RuntimeOp] : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op

instance instLawfulBEqCallTarget [LawfulBEq RuntimeOp] : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

/-- A local read resolves its identifier even when fallthrough is unreachable. -/
theorem symbolicValidatorLocalGet (context : CheckContext)
    (stack? : Option OperandStack) (fvarId : FVarId) :
    checkInstruction context stack? (.localGet fvarId) =
      match context.localKind? fvarId with
      | none => .error (.unknownLocal context.function.name fvarId)
      | some kind => .ok { fallthrough := stack?.map (fun stack => stack ++ [kind]) } := by
  rw [checkInstruction_unfold]; dsimp only
  cases context.localKind? fvarId <;> rfl

/-- A local write resolves its identifier first, then pops the required kind
from a present stack. Missing-local and pop errors propagate unchanged. -/
theorem symbolicValidatorLocalSet (context : CheckContext)
    (stack? : Option OperandStack) (fvarId : FVarId) :
    checkInstruction context stack? (.localSet fvarId) =
      match context.localKind? fvarId with
      | none => .error (.unknownLocal context.function.name fvarId)
      | some kind => do
          let remaining? ← stack?.mapM fun stack =>
            popKinds context.function.name stack [kind]
          return { fallthrough := remaining? } := by
  rw [checkInstruction_unfold]; dsimp only
  cases context.localKind? fvarId <;> rfl

/-- A call resolves its target even when unreachable. On a present stack it
pops the parameters and appends the results; lookup and pop errors are retained. -/
theorem symbolicValidatorCall (context : CheckContext)
    (stack? : Option OperandStack) (target : CallTarget) :
    checkInstruction context stack? (.call target) =
      match context.callSignature? target with
      | none => .error (.unknownCallTarget context.function.name)
      | some signature => do
          let remaining? ← stack?.mapM fun stack => do
            let remaining ← popKinds context.function.name stack signature.params.toList
            return remaining ++ signature.results.toList
          return { fallthrough := remaining? } := by
  rw [checkInstruction_unfold]; dsimp only
  cases context.callSignature? target <;> rfl

/-- Return checks the entire reachable stack against the result row and ends
fallthrough. An unreachable return succeeds without a stack comparison. -/
theorem symbolicValidatorReturn (context : CheckContext)
    (stack? : Option OperandStack) :
    checkInstruction context stack? .ret =
      match stack? with
      | none => .ok { fallthrough := none }
      | some actual =>
          if stackMatches actual context.function.results.toList then
            .ok { fallthrough := none }
          else
            .error (.stackMismatch context.function.name context.function.results.toList actual) := by
  rw [checkInstruction_unfold]; dsimp only
  cases stack? <;> rfl

/-- None of the four straight-line instruction forms introduces a label. -/
theorem symbolicValidatorLabelFreeInstructions (fvarId : FVarId) (target : CallTarget) :
    collectLabelsInstruction (.localGet fvarId) = [] ∧
      collectLabelsInstruction (.localSet fvarId) = [] ∧
      collectLabelsInstruction (.call target) = [] ∧
      collectLabelsInstruction .ret = [] := by
  simp only [collectLabelsInstruction, and_self]

/-- Folding uniform-kind local rows into a `HashMap` preserves any previously
recorded kind and binds every listed `FVarId`. -/
theorem foldLocalIndex_uniform (vars : List FVarId) (kind : AbiKind)
    (index : Std.HashMap Name AbiKind) (name : Name)
    (known : name ∈ vars.map (·.name) ∨ index[name]? = some kind) :
    ((vars.map fun id => (id, kind)).foldl
      (fun map row => map.insert row.1.name row.2) index)[name]? = some kind := by
  induction vars generalizing index with
  | nil => simpa using known
  | cons id rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    by_cases same : id.name = name
    · exact Or.inr (by simp [same])
    · simpa [same, Ne.symm same, Std.HashMap.getElem?_insert] using known

/-- Folding imports into the runtime-operation `HashSet` preserves membership
and adds every import's `operation?`. -/
theorem foldRuntimeIndex [LawfulBEq RuntimeOp] [LawfulHashable RuntimeOp]
    (rows : List Fir.Wasm.Import)
    (index : Std.HashSet RuntimeOp) (op : RuntimeOp)
    (known : index.contains op = true ∨ ∃ imp ∈ rows, imp.operation? = some op) :
    (rows.foldl (fun calls imp =>
      match imp.operation? with
      | some runtime => calls.insert runtime
      | none => calls) index).contains op = true := by
  induction rows generalizing index with
  | nil => simpa using known
  | cons imp rest ih =>
    simp only [List.foldl_cons]
    cases kind : imp.operation? with
    | none =>
      apply ih
      simpa [kind] using known
    | some runtime =>
      apply ih
      rcases known with present | ⟨row, member, selected⟩
      · exact Or.inl (by simp [Std.HashSet.contains_insert, present])
      · rcases List.mem_cons.mp member with rfl | member
        · rw [kind] at selected
          cases selected
          exact Or.inl (by simp [Std.HashSet.contains_insert])
        · exact Or.inr ⟨row, member, selected⟩

/-- Runtime imports generated from a duplicate-free operation array carry
duplicate-free import keys. -/
theorem runtimeImportKeys_nodup (ops : Array RuntimeOp) (unique : ops.toList.Nodup) :
    ((ops.mapIdx runtimeImport).map (·.key)).toList.Nodup := by
  have keys : ((ops.mapIdx runtimeImport).map (·.key)).toList =
      ops.toList.map ImportKey.runtime := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [runtimeImport]
  rw [keys]
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  apply List.nodup_iff_eq_of_getElem_eq.mp unique i j
  exact ImportKey.runtime.inj (by simpa only [List.getElem_map] using equal)

/-- Mapping from target-independent `ImpureType` to Wasm's `Option AbiKind`
(`void` maps to `none`, matching `Fir.Wasm.abiKind?`). -/
def impureTypeToAbiKind? : Fir.LeanIR.ImpureType → Option AbiKind
  | .object          => some .object
  | .tagged          => some .tagged
  | .tobject         => some .tobject
  | .erased          => some .erased
  | .void            => none
  | .scalar .uint8   => some .uint8
  | .scalar .uint16  => some .uint16
  | .scalar .uint32  => some .uint32
  | .scalar .uint64  => some .uint64
  | .scalar .usize   => some .usize
  | .scalar .float32 => some .float32
  | .scalar .float   => some .float

/-- 12-way correspondence between `Fir.LeanIR.ImpureType.ofExpr?` and
`Fir.Wasm.abiKind?` on every canonical `LCNF.ImpureType.*` constant. -/
theorem abiKind?_eq_impureType_ofExpr? (e : Expr) (ty : Fir.LeanIR.ImpureType)
    (h : Fir.LeanIR.ImpureType.ofExpr? e = some ty) :
    abiKind? e = .ok (impureTypeToAbiKind? ty) := by
  unfold Fir.LeanIR.ImpureType.ofExpr? at h
  split at h <;> cases h <;> rfl

end Fir.Wasm
