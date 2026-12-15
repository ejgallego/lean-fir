import FirBlueprint.Targets.PairNumericCheck

/-! Exact straight-line type-check acceptance and rejection criteria for the
physical entry function `(q.physicalModule b).funcs[1]` given any concrete
`Wasm.Program.checkTypes` result `.ok (some final)` (never relying on the
unsupported-instruction `.ok none` fallback). -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem checkedCompat_i32_iff
    (m : _root_.Wasm.Module) (actual : _root_.Wasm.CheckedType) :
    _root_.Wasm.checkedCompat m actual .i32 = true ↔
      actual = none ∨ actual = some .i32 := by
  cases actual with
  | none =>
      simp [_root_.Wasm.checkedCompat]
  | some vt =>
      cases vt <;>
        simp [_root_.Wasm.checkedCompat, _root_.Wasm.Module.vtCompat,
          _root_.Wasm.ValueType.reference?]

private theorem physical_entry_straight_dichotomy
    (q : Invocation) (m : _root_.Wasm.Module) (b : _root_.Wasm.Program)
    {final : _root_.Wasm.CheckState}
    (hCheck :
      _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] [(1, some [.i32])] b
        { stack := [], initialized := [0, 1] } = .ok (some final)) :
    (((final.unreachable = true ∧ final.stack = []) ∨
        final.stack = [none] ∨ final.stack = [some .i32]) ∧
      m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) = .ok ()) ∨
    (¬ ((final.unreachable = true ∧ final.stack = []) ∨
        final.stack = [none] ∨ final.stack = [some .i32]) ∧
      m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) =
        .error "type mismatch") := by
  have hEval :
      m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) =
        (do
          let results ← final.requireArity 1
          for (actual, expected) in results.reverse.zip [.i32] do
            if !_root_.Wasm.checkedCompat m actual expected then
              throw "type mismatch") := by
    unfold _root_.Wasm.Module.checkFuncStraight
    change (do
      let some finalState ←
          _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32]
            [(1, some [.i32])] b { stack := [], initialized := [0, 1] }
        | return ()
      let results ← finalState.requireArity 1
      for (actual, expected) in results.reverse.zip [_root_.Wasm.ValueType.i32] do
        if !_root_.Wasm.checkedCompat m actual expected then
          throw "type mismatch") = _
    rw [hCheck]
    rfl
  rw [hEval]
  cases hStack : final.stack with
  | nil =>
      cases hUnreach : final.unreachable with
      | false =>
          right
          refine ⟨by simp, ?_⟩
          simp [_root_.Wasm.CheckState.requireArity, hStack, hUnreach,
            Bind.bind, Except.bind]
      | true =>
          left
          refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
          simp [_root_.Wasm.CheckState.requireArity, hStack, hUnreach,
            _root_.Wasm.checkedCompat, Bind.bind, Except.bind, pure, Except.pure]
  | cons actual rest =>
      cases rest with
      | nil =>
          have hReq : final.requireArity 1 = .ok [actual] := by
            cases hUnreach : final.unreachable <;>
              simp [_root_.Wasm.CheckState.requireArity, hStack, hUnreach]
          cases hCompat : _root_.Wasm.checkedCompat m actual .i32 with
          | true =>
              left
              have hType : actual = none ∨ actual = some .i32 :=
                (checkedCompat_i32_iff m actual).mp hCompat
              refine ⟨?_, ?_⟩
              · rcases hType with rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · simp [hReq, hCompat, Bind.bind, Except.bind, pure, Except.pure]
          | false =>
              right
              have hNot : ¬ (actual = none ∨ actual = some .i32) := by
                intro h
                have hTrue := (checkedCompat_i32_iff m actual).mpr h
                rw [hCompat] at hTrue
                cases hTrue
              refine ⟨?_, ?_⟩
              · simp [hNot]
              · simp [hReq, hCompat, Bind.bind, Except.bind, pure, Except.pure,
                  throw, throwThe, MonadExceptOf.throw]
      | cons second tail =>
          right
          refine ⟨by simp, ?_⟩
          cases hUnreach : final.unreachable <;>
            simp [_root_.Wasm.CheckState.requireArity, hStack, hUnreach,
              Bind.bind, Except.bind]

/-- Exact acceptance criterion for `m.checkFuncStraight` on the physical entry
function `(q.physicalModule b).funcs[1]` given any concrete `checkTypes` result
`.ok (some final)`. The checker accepts iff either the end of `b` is unreachable
with an empty stack, or the final stack has a single `.i32`-compatible operand
(`none` or `some .i32`), independent of `final.transfers` and `final.initialized`. -/
theorem physical_entry_straight_iff
    (q : Invocation) (m : _root_.Wasm.Module) (b : _root_.Wasm.Program)
    {final : _root_.Wasm.CheckState}
    (hCheck :
      _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] [(1, some [.i32])] b
        { stack := [], initialized := [0, 1] } = .ok (some final)) :
    m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) = .ok () ↔
      (final.unreachable = true ∧ final.stack = []) ∨
        final.stack = [none] ∨ final.stack = [some .i32] := by
  rcases physical_entry_straight_dichotomy q m b hCheck with ⟨hAcc, hOk⟩ | ⟨hRej, hErr⟩
  · exact ⟨fun _ => hAcc, fun _ => hOk⟩
  · refine ⟨fun hOk => ?_, fun hAcc => False.elim (hRej hAcc)⟩
    rw [hErr] at hOk
    cases hOk

/-- Exact rejection criterion for `m.checkFuncStraight` on the physical entry
function `(q.physicalModule b).funcs[1]` given any concrete `checkTypes` result
`.ok (some final)`: whenever acceptance fails, the checker rejects with
`.error "type mismatch"`. -/
theorem physical_entry_straight_reject_iff
    (q : Invocation) (m : _root_.Wasm.Module) (b : _root_.Wasm.Program)
    {final : _root_.Wasm.CheckState}
    (hCheck :
      _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] [(1, some [.i32])] b
        { stack := [], initialized := [0, 1] } = .ok (some final)) :
    m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) =
        .error "type mismatch" ↔
      ¬ ((final.unreachable = true ∧ final.stack = []) ∨
        final.stack = [none] ∨ final.stack = [some .i32]) := by
  rcases physical_entry_straight_dichotomy q m b hCheck with ⟨hAcc, hOk⟩ | ⟨hRej, hErr⟩
  · refine ⟨fun hErr => ?_, fun hNot => False.elim (hNot hAcc)⟩
    rw [hOk] at hErr
    cases hErr
  · exact ⟨fun _ => hRej, fun _ => hErr⟩

/-- If `Wasm.Program.checkTypes` finishes the physical entry body `b` in an
unreachable state with an empty stack, then `m.checkFuncStraight` accepts the
actual entry function of `q.physicalModule b`. -/
theorem physical_entry_straight
    (q : Invocation) (m : _root_.Wasm.Module) (b : _root_.Wasm.Program)
    {final : _root_.Wasm.CheckState}
    (hCheck :
      _root_.Wasm.Program.checkTypes m [.i32, .i32, .i32, .i32] [.i32] [(1, some [.i32])] b
        { stack := [], initialized := [0, 1] } = .ok (some final))
    (hStack : final.stack = [])
    (hUnreach : final.unreachable = true) :
    m.checkFuncStraight ((q.physicalModule b).funcs[1]'(Nat.lt_succ_self 1)) = .ok () :=
  (physical_entry_straight_iff q m b hCheck).mpr (Or.inl ⟨hUnreach, hStack⟩)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
