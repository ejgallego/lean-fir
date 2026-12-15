import FirBlueprint.Targets.PairNumericCheck

/-! Physical operand-stack type-checking invariance for numeric count schedules
`ids.flatMap fun id => [.localGet 2, .call id]`.

In `Wasm.Program.checkTypes` with four `.i32` locals, `.localGet 2` does not
require `2 ∈ initialized` because `Wasm.ValueType.isDefaultable .i32 = true`;
it pushes `some .i32` onto the stack. Each `.call id` whose module signature is
`{ params := [.i32], results := [] }` then pops that `some .i32` via
`Wasm.Instruction.straightSig` and `Wasm.CheckState.applySig`, restoring the
exact `Wasm.CheckState` without ever bailing out to `none`. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem checkTypes_countStep
    {m : _root_.Wasm.Module} {id : Nat}
    (hSig : m.funcSig? id = some { params := [.i32], results := [] })
    (labels : List _root_.Wasm.LabelType)
    (rest : _root_.Wasm.Program)
    (state : _root_.Wasm.CheckState) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      (_root_.Wasm.Instruction.localGet 2 :: .call id :: rest) state =
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      rest state := by
  cases state with
  | mk stack unreachable transfers initialized =>
    rw [_root_.Wasm.Program.checkTypes.eq_def]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      _root_.Wasm.ValueType.isDefaultable, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte,
      _root_.Wasm.CheckState.applySig, List.forIn_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.cons_append,
      Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
    rw [_root_.Wasm.Program.checkTypes.eq_def]
    simp only [_root_.Wasm.Instruction.straightSig, hSig, Option.map_some,
      List.reverse_cons, List.reverse_nil, List.nil_append,
      _root_.Wasm.CheckState.applySig, List.forIn_cons, List.forIn_nil,
      _root_.Wasm.CheckState.popExpected, _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
      ↓reduceIte, List.map_nil,
      Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

/-- Prepending a numeric count schedule `ids.flatMap fun id => [.localGet 2, .call id]`
to any continuation `rest` leaves `Wasm.Program.checkTypes` unchanged whenever
every `id ∈ ids` has signature `[.i32] → []` in `m`. No initialization condition
on local `2` is needed because `.i32` is defaultable. -/
theorem physical_count_types
    {m : _root_.Wasm.Module} {ids : List Nat}
    {labels : List _root_.Wasm.LabelType} {initialized : List Nat}
    {rest : _root_.Wasm.Program}
    (hSigs : ∀ id ∈ ids, m.funcSig? id = some { params := [.i32], results := [] }) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      ((ids.flatMap fun id => [_root_.Wasm.Instruction.localGet 2, .call id]) ++ rest)
      { stack := [], initialized } =
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      rest { stack := [], initialized } := by
  induction ids with
  | nil =>
    rfl
  | cons id ids ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    rw [checkTypes_countStep (hSigs id List.mem_cons_self)]
    exact ih fun id' hMem => hSigs id' (List.mem_cons_of_mem _ hMem)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
