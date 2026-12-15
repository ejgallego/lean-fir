import FirBlueprint.Targets.PairNumericCheck

/-! Direct physical `Wasm.Program.checkTypes` lemmas for the partial-application
arm `[.localGet 1, .call idx, .localSet 3]` and the terminal `[.unreachable]` arm
of the pair-program dispatch tape. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Type-checking the partial-application arm `[.localGet 1, .call idx, .localSet 3]`
for an arbitrary physical Wasm module `m` whose function `idx` has signature
`i32 → i32` preserves the empty operand stack, leaves reachability and transfers
unchanged, and records local `3` as initialized. -/
theorem physical_partial_types
    {m : _root_.Wasm.Module} {idx : Nat}
    (hSig : m.funcSig? idx = some { params := [.i32], results := [.i32] })
    (labels : List _root_.Wasm.LabelType) (initialized : List Nat) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      [.localGet 1, .call idx, .localSet 3] { stack := [], initialized } =
      .ok (some (({ stack := [], initialized } : _root_.Wasm.CheckState).initialize 3)) := by
  simp only [_root_.Wasm.Program.checkTypes, _root_.Wasm.Instruction.straightSig,
    hSig, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append,
    _root_.Wasm.ValueType.isDefaultable, _root_.Wasm.CheckState.applySig,
    _root_.Wasm.CheckState.popExpected, _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.forIn_cons, List.forIn_nil,
    List.map_cons, List.map_nil, List.cons_append,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]

/-- Type-checking the terminal `[.unreachable]` arm from the empty reachable state
yields the exact unreachable check state with empty stack, empty transfers, and
preserved `initialized` set. -/
theorem physical_unreachable_types
    (m : _root_.Wasm.Module)
    (labels : List _root_.Wasm.LabelType) (initialized : List Nat) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      [.unreachable] { stack := [], initialized } =
      .ok (some { stack := [], unreachable := true, initialized }) := by
  simp only [_root_.Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
