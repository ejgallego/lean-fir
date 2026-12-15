import FirBlueprint.Targets.PairNumericCheck

/-! Direct physical stack type-checking (`Wasm.Program.checkTypes`) for the
saturated closure-dispatch arm
`[.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]`
over arbitrary modules, label stacks, and initialized local sets. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- The saturated closure-dispatch arm extracts the captured field from local `2`,
passes it with argument local `1` to the target declaration, and writes the
`i32` result to local `3`, leaving an empty stack and recording local `3` as
initialized. -/
theorem physical_saturated_types
    {m : _root_.Wasm.Module} {fieldIdx declIdx : Nat}
    (hField : m.funcSig? fieldIdx = some { params := [.i32], results := [.i32] })
    (hDecl : m.funcSig? declIdx = some { params := [.i32, .i32], results := [.i32] })
    (labels : List _root_.Wasm.LabelType) (initialized : List Nat) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3]
      { stack := [], initialized } =
      .ok (some (({ stack := [], initialized } : _root_.Wasm.CheckState).initialize 3)) := by
  simp only [_root_.Wasm.Program.checkTypes, _root_.Wasm.Instruction.straightSig,
    _root_.Wasm.ValueType.isDefaultable, _root_.Wasm.CheckState.applySig,
    _root_.Wasm.CheckState.popExpected, _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
    hField, hDecl,
    List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil,
    List.forIn_cons, List.forIn_nil,
    Option.map_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
