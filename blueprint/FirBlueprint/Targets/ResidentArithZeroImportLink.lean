import FirBlueprint.Targets.ResidentArithZeroImportHelpers
import Fir.Wasm.Emit.ResidentLinker
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open FirBlueprint.Contracts.ArithFragment
open private RewritePlan RewritePlan.mk rewriteInstructionsBatch from Fir.Wasm.Emit.ResidentLinker

namespace FirBlueprint.Targets.ResidentArithZeroImport

private def x : FVarId := ⟨`left⟩
private def y : FVarId := ⟨`right⟩
private def wide : FVarId := ⟨`wide⟩

private def symbolicPayload (id : FVarId) : List Instruction :=
  [.localGet id, .i32Const .uint32 1, .i32ShrU, .i64ExtendI32U .uint64]

private def symbolicArithmetic (op : Instruction) : List Instruction :=
  symbolicPayload x ++ symbolicPayload y ++
    [op, .localSet wide, .localGet wide, .i64Const .uint64 2147483648, .i64LtU,
     .ifElse [.localGet wide, .i64Const .uint64 2, .i64Mul, .i64Const .uint64 1,
       .i64Add, .i32WrapI64 .tagged, .ret] [.unreachable]]

private def symbolicDecision (op : Instruction) : List Instruction :=
  [.localGet x, .localGet y, op,
   .ifElse [.i32Const .uint8 1, .ret] [.i32Const .uint8 0, .ret]]

def symbolicHelper (op : NatOperation) : Fir.Wasm.Function :=
  let arm := match op with
    | .add => symbolicArithmetic .i64Add
    | .mul => symbolicArithmetic .i64Mul
    | .sub => [.localGet x, .localGet y, .i32LtU,
        .ifElse [.i32Const .tagged 1, .ret]
          [.localGet x, .localGet y, .i32Sub, .i32Const .uint32 1, .i32Add,
           .i64ExtendI32U .uint64, .i32WrapI64 .tagged, .ret]]
    | .eq => symbolicDecision .i32Eq
    | .lt => symbolicDecision .i32LtU
    | .le => symbolicDecision .i32LeU
  { name := op.name, params := #[(x, .tobject), (y, .tobject)], locals := #[(wide, .uint64)]
    results := #[op.resultKind]
    body := [.localGet x, .i32Const .uint32 1, .i32And, .localGet y, .i32Const .uint32 1,
      .i32And, .i32And, .ifElse arm [.unreachable]] }

/-- The immediate linker handles natural literal materialization and the six
arithmetic externals. Other runtime operations need their own resident support. -/
inductive ImmediateImport where
  | literal (n : Nat)
  | arithmetic (op : NatOperation)

def immediateImport? (row : Fir.Wasm.Import) : Option ImmediateImport :=
  match row.key with
  | .runtime (.literal (.nat n) .tobject) => some (.literal n)
  | .external name => (NatOperation.ofName name).map .arithmetic
  | _ => none

private def planRows (rows : List ImmediateImport) :
    Std.HashMap CallTarget (List Instruction) × Array Fir.Wasm.Function :=
  rows.foldl (init := ({}, #[])) fun (literals, helpers) row =>
    match row with
    | .literal n =>
      let body := if n ≤ maxImmediatePayload then [.i32Const .tobject (word n)] else [.unreachable]
      (literals.insert (.runtime (.literal (.nat n) .tobject)) body, helpers)
    | .arithmetic op => (literals, helpers.push (symbolicHelper op))

private def replacementPlan (source : Fir.Wasm.Module) :
    Except String (Std.HashMap CallTarget (List Instruction) × Array Fir.Wasm.Function) :=
  match source.imports.toList.mapM immediateImport? with
  | none => .error "unsupported immediate import"
  | some rows => .ok (planRows rows)

private def installPlan (source : Fir.Wasm.Module)
    (literals : Std.HashMap CallTarget (List Instruction)) (helpers : Array Fir.Wasm.Function) :=
  let plan := RewritePlan.mk literals #[]
  let users := source.functions.map fun f => { f with body := rewriteInstructionsBatch plan f.body }
  { source with imports := #[], runtimeOperations := #[], functions := users ++ helpers }

/-- Declaration calls keep their names and are reindexed by the encoder. The
production traversal applies literal replacements inside nested branches. -/
def linkImmediate (source : Fir.Wasm.Module) : Except String Fir.Wasm.Module := do
  let (literals, helpers) ← replacementPlan source
  let linked := installPlan source literals helpers
  let _ ← (validateModule linked).mapError (fun e => reprStr e)
  return linked

theorem linkImmediate_checked {source linked : Fir.Wasm.Module}
    (h : linkImmediate source = .ok linked) :
    linked.imports = #[] ∧ validateModule linked = .ok () := by
  cases plan : replacementPlan source with
  | error e => simp [linkImmediate, plan, Bind.bind, Except.bind] at h
  | ok pair =>
    obtain ⟨literals, helpers⟩ := pair
    cases checked : validateModule (installPlan source literals helpers) with
    | error e => simp [linkImmediate, plan, checked, Except.mapError, Bind.bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [linkImmediate, plan, checked, Except.mapError, Bind.bind, Except.bind,
        pure, Except.pure, Except.ok.injEq] at h
      subst linked
      exact ⟨rfl, checked⟩

/-- Construct the linked rows directly from a classified import table. -/
def residentCandidate (source : Fir.Wasm.Module) (rows : List ImmediateImport) : Fir.Wasm.Module :=
  let plan := planRows rows
  installPlan source plan.1 plan.2

theorem classifyImports {source : Fir.Wasm.Module}
    (supported : ∀ row ∈ source.imports.toList, (immediateImport? row).isSome) :
    ∃ rows, source.imports.toList.mapM immediateImport? = some rows := by
  generalize source.imports.toList = xs at *
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp (supported x (by simp))
    obtain ⟨rows, rest⟩ := ih (fun r hr => supported r (by simp [hr]))
    exact ⟨row :: rows, by simp [List.mapM_cons, found, rest]⟩

/-- A successfully adapted candidate already carries the validation result
needed by the checked linker. -/
theorem linkImmediate_of_adapt {source : Fir.Wasm.Module} {rows : List ImmediateImport}
    (classified : source.imports.toList.mapM immediateImport? = some rows)
    {target : FirTalos.AdaptedModule} (adapted : FirTalos.adapt (residentCandidate source rows) = .ok target) :
    linkImmediate source = .ok (residentCandidate source rows) := by
  let m := residentCandidate source rows
  have valid : validateModule m = .ok () := by
    cases checked : validateModule m with
    | error e =>
      change FirTalos.adapt m = .ok target at adapted
      simp [FirTalos.adapt, checked, Bind.bind, Except.bind, throw, MonadExceptOf.throw] at adapted
    | ok u => cases u; rfl
  change validateModule (installPlan source (planRows rows).1 (planRows rows).2) = .ok () at valid
  simp [linkImmediate, replacementPlan, classified, residentCandidate, valid, Bind.bind, Except.bind,
    Except.mapError, pure, Except.pure]

set_option maxRecDepth 8192 in
/-- Each typed helper body adapts to the exact Wasm code used by the WP proof. -/
theorem symbolicHelper_adapts (m : Fir.Wasm.Module) (op : NatOperation) :
    FirTalos.instructions m (symbolicHelper op) [] (symbolicHelper op).body =
      .ok (helperFunction op none []).body := by
  cases op <;> cbv

set_option maxRecDepth 8192 in
theorem symbolicHelper_valid (m : Fir.Wasm.Module) (op : NatOperation) :
    validateFunction m (symbolicHelper op) = .ok () := by
  cases op <;> cbv

end FirBlueprint.Targets.ResidentArithZeroImport
