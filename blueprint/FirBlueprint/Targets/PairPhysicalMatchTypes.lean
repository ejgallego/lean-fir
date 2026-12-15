import FirBlueprint.Targets.PairNumericCheck

/-! Operand-stack type-checking reduction for the physical closure-dispatch
match step `[.localGet 2, .call idx, .iff 0 0 yes no]` on the four-`i32`
entry-local frame. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem emptyResultTypes
    (m : _root_.Wasm.Module) (state : _root_.Wasm.CheckState) (hEmpty : state.stack = []) :
    state.requireTypes m [] = .ok [] := by
  cases hUnreach : state.unreachable <;>
    simp [_root_.Wasm.CheckState.requireTypes, _root_.Wasm.CheckState.requireArity,
      hUnreach, hEmpty, Bind.bind, Except.bind, pure, Except.pure]

/-- Executing the physical match prefix `[.localGet 2, .call idx, .iff 0 0 yes no]`
against a unary `.i32 → .i32` callee in the four-`i32` local frame preserves the
empty-stack checker state `{ stack := [], initialized }` whenever both branch
bodies check to states with empty stacks and no outward transfers, regardless of
whether either branch ends unreachable or initializes additional locals. -/
theorem physical_match_types
    {m : _root_.Wasm.Module} {labels : List _root_.Wasm.LabelType} {initialized : List Nat}
    {yes no rest : _root_.Wasm.Program} {idx : Nat}
    {y n : _root_.Wasm.CheckState}
    (hSig : m.funcSig? idx = some { params := [.i32], results := [.i32] })
    (hYes : _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32]
      ((0, some []) :: labels) yes { stack := [], initialized } = .ok (some y))
    (hNo : _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32]
      ((0, some []) :: labels) no { stack := [], initialized } = .ok (some n))
    (hyStack : y.stack = []) (hyTransfers : y.transfers = [])
    (hnStack : n.stack = []) (hnTransfers : n.transfers = []) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      ([.localGet 2, .call idx, .iff 0 0 yes no] ++ rest) { stack := [], initialized } =
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
      rest { stack := [], initialized } := by
  simp only [List.cons_append, List.nil_append]
  rw [_root_.Wasm.Program.checkTypes.eq_def]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
    _root_.Wasm.ValueType.isDefaultable, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, _root_.Wasm.CheckState.applySig, List.forIn_nil,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append]
  rw [_root_.Wasm.Program.checkTypes.eq_def]
  simp only [_root_.Wasm.Instruction.straightSig, hSig, Option.map_some, List.reverse_singleton,
    _root_.Wasm.CheckState.applySig, _root_.Wasm.CheckState.popExpected,
    _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
    List.forIn_cons, List.forIn_nil, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    List.map_cons, List.map_nil, List.singleton_append]
  rw [_root_.Wasm.Program.checkTypes.eq_def]
  simp only [_root_.Wasm.CheckState.popExpected, _root_.Wasm.checkedCompat,
    _root_.Wasm.Module.vtCompat, ↓reduceIte, _root_.Wasm.declaredTypes?,
    List.length_nil, _root_.Wasm.CheckState.applySig, List.reverse_nil,
    List.forIn_nil, List.map_nil, List.nil_append, hYes, hNo,
    emptyResultTypes m y hyStack, emptyResultTypes m n hnStack,
    List.zip_nil_left, hyTransfers, hnTransfers, _root_.Wasm.lowerTransfers,
    List.filterMap_nil, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
