import FirBlueprint.Targets.ResidentArithZeroImportRecursion
import FirBlueprint.Targets.ResidentArithZeroImportBounds
import FirBlueprint.Targets.ResidentArithZeroImportRoundTrip

open Lean Fir.Wasm Fir.Wasm.Emit
open FirBlueprint.Contracts.ArithFragment FirBlueprint.Targets.ArithFragment.Examples

namespace FirBlueprint.Targets.ResidentArithZeroImport

private theorem helperRow {m : Fir.Wasm.Module} {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt m = .ok target) (op : NatOperation) {dst : Nat}
    (atF : m.functions[dst]? = some (symbolicHelper op)) :
    BodyRow m target.wasmModule dst (helperFunction op none []) := by
  apply bodyRowOfSource adapted _ atF
  · cases op <;> rfl
  · cases op <;> rfl
  · cases op <;> rfl
  · exact symbolicHelper_adapts m op

private theorem exampleRows (entry : Name) (test combine : NatOperation) (threshold base oneSlot : Nat)
    (k : AbiKind) (object : k.isObjectLike = true) {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt (exampleLinked entry test combine threshold base k) = .ok target)
    (code : let f := recursiveFunction entry test combine threshold base k true
      FirTalos.instructions (exampleLinked entry test combine threshold base k) f [] f.body =
        .ok (relocate (recursiveTable test combine threshold base oneSlot) (recursiveEntry oneSlot).body)) :
    LinkedRows (exampleLinked entry test combine threshold base k) target.wasmModule
      (recursiveTable test combine threshold base oneSlot) := by
  constructor
  · intro i dst op row
    have bound : i < 6 := (List.getElem?_eq_some_iff.mp row).choose
    interval_cases i <;> simp only [recursiveTable, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at row
    all_goals cases row
    all_goals apply helperRow adapted _ rfl
  · intro i dst fn row
    have bound : i < 6 := (List.getElem?_eq_some_iff.mp row).choose
    interval_cases i <;> simp only [recursiveTable, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at row
    all_goals cases row
    apply bodyRowOfSource adapted (recursiveFunction entry test combine threshold base k true) rfl
    · rfl
    · cases k <;> cases object <;> rfl
    · cases k <;> cases object <;> rfl
    · exact code

attribute [local cbv_eval] relocate.eq_def
set_option maxRecDepth 8192

theorem factorialRows (k : AbiKind) (object : k.isObjectLike = true) {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt (factorialLinked k) = .ok target) :
    LinkedRows (factorialLinked k) target.wasmModule factorialTable := by
  apply exampleRows factorialEntry .eq .mul 0 1 1 k object adapted
  cbv

theorem triangularRows (k : AbiKind) (object : k.isObjectLike = true) {target : FirTalos.AdaptedModule}
    (adapted : FirTalos.adapt (triangularLinked k) = .ok target) :
    LinkedRows (triangularLinked k) target.wasmModule triangularTable := by
  apply exampleRows triangularSumEntry .lt .add 1 0 0 k object adapted
  cbv

end FirBlueprint.Targets.ResidentArithZeroImport
