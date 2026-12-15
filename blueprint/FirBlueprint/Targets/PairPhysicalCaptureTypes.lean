import FirBlueprint.Targets.PairNumericCheck

/-! Exact physical `Wasm.Program.checkTypes` steps for the capture prefix
`[.localGet 0, .call idx, .localSet 2]` and the final return tail
`[.localGet 3, .localSet 3, .localGet 3, .ret]` of `ScheduleIndices.body`. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Checking the capture prefix `[.localGet 0, .call idx, .localSet 2]` against
four `i32` locals and `[.i32]` results advances `{ stack := [], initialized := [0, 1] }`
to `{ stack := [], initialized := [2, 0, 1] }` for arbitrary `m`, `labels`, and
continuation `rest`, whenever `idx` has signature `([.i32] → [.i32])`. -/
theorem physical_capture_types
    {m : _root_.Wasm.Module} {idx : Nat}
    (hSig : m.funcSig? idx = some { params := [.i32], results := [.i32] })
    (labels : List _root_.Wasm.LabelType) (rest : _root_.Wasm.Program) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
        ([.localGet 0, .call idx, .localSet 2] ++ rest)
        { stack := [], initialized := [0, 1] } =
      _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
        rest
        { stack := [], initialized := [2, 0, 1] } := by
  conv_lhs =>
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    rw [_root_.Wasm.Program.checkTypes.eq_def]
    simp [_root_.Wasm.ValueType.isDefaultable, _root_.Wasm.CheckState.applySig,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [_root_.Wasm.Program.checkTypes.eq_def]
    simp [_root_.Wasm.Instruction.straightSig, hSig,
      _root_.Wasm.CheckState.applySig, _root_.Wasm.CheckState.popExpected,
      _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
      Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [_root_.Wasm.Program.checkTypes.eq_def]
    simp [_root_.Wasm.CheckState.applySig, _root_.Wasm.CheckState.popExpected,
      _root_.Wasm.CheckState.initialize, _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Checking the final return tail `[.localGet 3, .localSet 3, .localGet 3, .ret]`
against four `i32` locals and `[.i32]` results from `{ stack := [], initialized := [2, 0, 1] }`
succeeds with exact final state `{ stack := [], initialized := [3, 2, 0, 1],
unreachable := true, transfers := [0] }` for arbitrary `m` and `labels`.
(`.i32` is defaultable so `.localGet 3` does not require `3 ∈ initialized`, and
`.ret` records transfer `0` independently of `labels`.) -/
theorem physical_return_tail_types
    (m : _root_.Wasm.Module) (labels : List _root_.Wasm.LabelType) :
    _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] labels
        [.localGet 3, .localSet 3, .localGet 3, .ret]
        { stack := [], initialized := [2, 0, 1] } =
      .ok (some { stack := [], initialized := [3, 2, 0, 1], unreachable := true, transfers := [0] }) := by
  simp [_root_.Wasm.Program.checkTypes, _root_.Wasm.ValueType.isDefaultable,
    _root_.Wasm.CheckState.applySig, _root_.Wasm.CheckState.popExpected,
    _root_.Wasm.CheckState.initialize, _root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
    Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
