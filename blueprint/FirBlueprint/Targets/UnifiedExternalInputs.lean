import FirBlueprint.Targets.UnifiedFragmentExecution

/-! Independent input conditions for successful unified external operations.
These premises describe the source operands and resources before the call.
They do not assume an external response or an execution derivation. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)

namespace FirBlueprint.Targets.UnifiedFragment

/-- Source-side domain and exact allocation charge for a supported external
operation. The indexed arguments and costs are fixed by their source inputs. -/
inductive ExternalInputs (runtime : RuntimeState) : Name → Array Value → Nat → Prop where
  | nat {name : Name} {leftValue rightValue : Value} {left right : Nat}
      {op : NatOperation}
      (operation : NatOperation.ofName name = some op)
      (leftInput : NatArgument runtime leftValue left)
      (rightInput : NatArgument runtime rightValue right) :
      ExternalInputs runtime name #[leftValue, rightValue]
        (naturalBytes (NatOperation.evaluate op left right))
  | empty {capacityArg : Value} {capacity : Nat}
      (input : NatArgument runtime capacityArg capacity) :
      ExternalInputs runtime ``Array.emptyWithCapacity #[.erased, capacityArg]
        (residentArrayAllocationBytes capacity)
  | push {location : Location} {cell : HeapCell} {elements : Array Value}
      {capacity : Nat} {item : Value}
      (array : LiveArray runtime location cell elements capacity)
      (ordinary : cell.persistent = false)
      (unique : cell.rc = 1)
      (spare : elements.size < capacity) :
      ExternalInputs runtime ``Array.push #[.erased, .object (.heap location), item] 0
  | size {location : Location} {cell : HeapCell} {elements : Array Value}
      {capacity : Nat}
      (array : LiveArray runtime location cell elements capacity) :
      ExternalInputs runtime ``Array.size #[.erased, .object (.heap location)]
        (naturalAllocationBytes elements.size)
  | get {location : Location} {cell : HeapCell} {elements : Array Value}
      {capacity : Nat} {fallback indexValue : Value} {index : Nat}
      (array : LiveArray runtime location cell elements capacity)
      (indexInput : NatArgument runtime indexValue index)
      (fits : RetainFits runtime (elements[index]?.getD fallback))
      (objectLike : ∃ reference : ObjectRef,
        elements[index]?.getD fallback = .object reference) :
      ExternalInputs runtime ``Array.get!Internal
        #[.erased, fallback, .object (.heap location), indexValue] 0

private theorem retain_of_fit_object {value : Value}
    (fits : RetainFits runtime value)
    (objectLike : ∃ reference : ObjectRef, value = .object reference) :
    ∃ after, incValue runtime value 1 true = .ok after := by
  obtain ⟨reference, rfl⟩ := objectLike
  cases reference with
  | tagged tag => exact ⟨runtime, rfl⟩
  | heap location =>
    obtain ⟨cell, found, live, _⟩ := fits location rfl
    by_cases persistent : cell.persistent
    · refine ⟨runtime, ?_⟩
      change incLocation runtime location 1 = .ok runtime
      unfold incLocation
      rw [show getLiveCell runtime location = .ok cell by simp [getLiveCell, found, live]]
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure, persistent]
    · obtain ⟨after, write, _, _, _, _, _, _, _⟩ :=
        Fir.LeanIR.Impure.setCell_spec_of_find runtime location cell
          { cell with rc := cell.rc + 1 } found
      refine ⟨after, ?_⟩
      change incLocation runtime location 1 = .ok after
      unfold incLocation
      rw [show getLiveCell runtime location = .ok cell by simp [getLiveCell, found, live]]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_eq_right persistent]
      exact write

/-- Each independent input case determines one returning let execution with
the indexed allocation cost. Array push derives its heap update from liveness.
Array get derives the successful retain from its object and headroom premises. -/
theorem ExternalInputs.derive {program : ImpureProgram} {runtime : RuntimeState}
    {env : Env} {decl : LCNF.LetDecl .impure} {args : Array (LCNF.Arg .impure)}
    {target : LCNF.Decl .impure} {metadata : ExternAttrData}
    {values : Array Value} {cost : Nat}
    (input : ExternalInputs runtime target.name values cost)
    (source : decl.value = .fap target.name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? target.name = some target)
    (external : target.value = .extern metadata) :
    ∃ middle value, UnifiedLetExecution program runtime env decl middle value cost := by
  generalize nameEq : target.name = name at input
  cases input with
  | nat operation leftInput rightInput =>
    rw [← nameEq] at operation
    refine ⟨_, _, .natExternal source ?_ found external operation leftInput rightInput⟩
    simpa using operands
  | empty capacityInput =>
    refine ⟨_, _, .arrayExternal (op := .emptyWithCapacity) source operands found external
      (by rw [nameEq]; rfl) (by rw [nameEq]; exact .empty capacityInput)⟩
  | @push location cell elements capacity item array ordinary unique spare =>
    obtain ⟨after, changed, _, _, _, _, _, _, _⟩ :=
      Fir.LeanIR.Impure.setCell_spec_of_find runtime location cell
        { cell with object := .array (elements.push item) capacity } array.found
    refine ⟨_, _, .arrayExternal (op := .push) source operands found external
      (by rw [nameEq]; rfl) (by rw [nameEq]; exact .push array ordinary unique spare changed)⟩
  | size array =>
    refine ⟨_, _, .arrayExternal (op := .size) source operands found external
      (by rw [nameEq]; rfl) (by rw [nameEq]; exact .size array)⟩
  | get array indexInput fits objectLike =>
    obtain ⟨after, retained⟩ := retain_of_fit_object fits objectLike
    refine ⟨_, _, .arrayExternal (op := .get!Internal) source operands found external
      (by rw [nameEq]; rfl) (by rw [nameEq]; exact .get array indexInput fits retained)⟩

end FirBlueprint.Targets.UnifiedFragment
