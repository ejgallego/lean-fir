import Batteries.Tactic.OpenPrivate
import Fir.Compiler.LCNF.Structural
import Fir.Wasm.Emit.ResidentLinker
import FirBlueprint.Targets.Common
import FirBlueprint.Targets.ImportKeyEquality

/-! Construct LCNF fixtures, quote lowered modules and probe resident link plans. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.ResidentModuleSupport

open Lean Fir.Wasm Fir.Wasm.Emit
open private rewriteProbeName rewriteProbeLabel from Fir.Wasm.Emit.ResidentLinker

open Lean.Compiler
open LCNF.ImpureType (tobject)

def param (id : Name) (ty : Expr := tobject) : LCNF.Param .impure :=
  { fvarId := ⟨id⟩, binderName := id, type := ty, borrow := false }

def external (name : Name) (params : Array (LCNF.Param .impure)) (ty : Expr) :
    LCNF.Decl .impure :=
  { name, params, type := ty, inlineAttr? := none, levelParams := [], value := .extern { entries := [] } }

def bindValue (id : Name) (ty : Expr) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨id⟩, binderName := id, type := ty, value } tail

def arg (id : Name) : LCNF.Arg .impure := .fvar ⟨id⟩

theorem validateEach {α ε : Type} {check : α → Except ε Unit} {rows : List α}
    (each : ∀ a ∈ rows, check a = .ok ()) : rows.forM check = .ok () := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forM_eq_forM, List.forM_cons, each a (List.mem_cons_self ..), Bind.bind, Except.bind]
    exact ih fun b member => each b (List.mem_cons_of_mem _ member)

section Quotation

local instance : ToExpr Expr where
  toTypeExpr := mkConst ``Expr
  toExpr e := (Fir.Compiler.Lcnf.Structural.quoteExpr e).toOption.getD (.bvar 0)

deriving instance ToExpr for AbiKind
deriving instance ToExpr for Lean.Compiler.LCNF.CtorInfo
deriving instance ToExpr for Lean.Compiler.LCNF.LitValue
deriving instance ToExpr for Signature
deriving instance ToExpr for ExternalTypes
deriving instance ToExpr for RuntimeOp
deriving instance ToExpr for ImportKey
deriving instance ToExpr for Fir.Wasm.Import
deriving instance ToExpr for CallTarget
deriving instance ToExpr for Instruction
deriving instance ToExpr for Function
deriving instance ToExpr for MemoryDecl
deriving instance ToExpr for DataSegment
deriving instance ToExpr for GlobalInit
deriving instance ToExpr for GlobalDecl
deriving instance ToExpr for Fir.Wasm.Module

end Quotation

def planTargets (module : Fir.Wasm.Module) : Array CallTarget :=
  let externalDeclarations := module.imports.filterMap (·.declaration?)
  let declarations := externalDeclarations.foldl
    (init := module.functions.map (·.name)) Fir.Wasm.addUnique
  module.runtimeOperations.map CallTarget.runtime ++ declarations.map CallTarget.declaration

def planningView (module : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let probe : Function := {
    name := rewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := (planTargets module).toList.zipIdx.map fun (target, index) =>
      .block (rewriteProbeLabel index) [.call target] }
  let skeletons := module.functions.map fun function => { function with body := [] }
  { module with functions := skeletons.push probe }

end FirBlueprint.Targets.ResidentModuleSupport
