import FirBlueprint.Targets.UnifiedFragmentExecution

/-! Charges and representation requirements for local, non-call bindings.
Use the ordinary evaluator to distinguish immediate and heap boxes. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ScalarFragment (scalarBoxAllocationBytes)

namespace FirBlueprint.Targets.UnifiedFragment

/-- An unbox needs a compatible representation at the declared scalar kind.
The other direct operations only require a charge, determined locally. -/
def DirectCharge (s : MachineState) (decl : LCNF.LetDecl .impure) (cost : Nat) : Prop :=
  match decl.value with
  | .lit _ => cost = directLetAllocationCost decl
  | .ctor info _ => cost = constructorAllocationBytes info
  | .box .. =>
      match evalLetValue s decl with
      | .ok (_, .value v) => cost = scalarBoxAllocationBytes v
      | _ => False
  | .unbox id =>
      cost = 0 ∧ ∀ object, lookup s.env id = some object →
        ∀ kind : BoxedScalarKind, decl.type = kind.semanticType →
          SourceUnboxKindCompatible s.runtime kind object
  | _ => cost = 0

/-- All success equations, including allocation and lookup, are recovered
from the actual interpreter operation. -/
theorem DirectCharge.derive {s : MachineState} {decl : LCNF.LetDecl .impure}
    {locals kind cost result}
    (charge : DirectCharge s decl cost)
    (checked : checkLet s.program locals kind decl.value = true)
    (direct : ∀ name args, decl.value ≠ .fap name args)
    (evaluated : evalLetValue s decl = .ok result) :
    ∃ middle value, UnifiedLetExecution s.program s.runtime s.env decl middle value cost := by
  cases h : decl.value <;> simp [h, checkLet] at checked
  case fap name args _ => exact False.elim (direct name args h)
  case lit =>
    simp only [DirectCharge, h] at charge
    exact ⟨_, _, charge.symm ▸ UnifiedLetExecution.lit h⟩
  case ctor info args _ =>
    cases operands : evalArgs s.env args with
    | error fault => simp [evalLetValue, h, operands, Bind.bind, Except.bind] at evaluated
    | ok fields =>
      cases allocated : allocCtor s.runtime info fields with
      | error fault => simp [evalLetValue, h, operands, allocated, Bind.bind, Except.bind] at evaluated
      | ok pair =>
        obtain ⟨middle, value⟩ := pair
        simp only [DirectCharge, h] at charge
        subst cost
        exact ⟨_, _, .ctor h operands allocated⟩
  case oproj idx id _ =>
    cases found : lookup s.env id with
    | none => simp [evalLetValue, h, lookupValue, found, Bind.bind, Except.bind] at evaluated
    | some object =>
      cases projected : getObjectField s.runtime object idx with
      | error => simp [evalLetValue, h, lookupValue, found, projected, Bind.bind, Except.bind] at evaluated
      | ok value =>
        simp only [DirectCharge, h] at charge
        subst cost
        exact ⟨_, _, .proj h found projected⟩
  case box type id _ =>
    cases found : lookup s.env id with
    | none => simp [evalLetValue, h, lookupValue, found, Bind.bind, Except.bind] at evaluated
    | some scalar =>
      cases boxed : Fir.LeanIR.Impure.box s.runtime type scalar with
      | error => simp [evalLetValue, h, lookupValue, found, boxed, Bind.bind, Except.bind] at evaluated
      | ok pair =>
        obtain ⟨middle, value⟩ := pair
        simp [DirectCharge, h, evalLetValue, lookupValue, found, boxed, Bind.bind, Except.bind,
          pure, Except.pure] at charge
        subst cost
        exact ⟨_, _, .box h found boxed⟩
  case unbox id _ =>
    cases found : lookup s.env id with
    | none => simp [evalLetValue, h, lookupValue, found, Bind.bind, Except.bind] at evaluated
    | some object =>
      cases unboxed : Fir.LeanIR.Impure.unbox s.runtime decl.type object with
      | error => simp [evalLetValue, h, lookupValue, found, unboxed, Bind.bind, Except.bind] at evaluated
      | ok value =>
        simp only [DirectCharge, h] at charge
        obtain ⟨rfl, compatible⟩ := charge
        exact ⟨_, _, .unbox h found unboxed (compatible object found)⟩

end FirBlueprint.Targets.UnifiedFragment
