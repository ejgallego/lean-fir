import FirBlueprint.Targets.PairNumericCheck

/-! Unconditional branch-depth validation (`Wasm.Program.checkBranchDepth 0 i.body = .ok ()`)
for the numerically adapted `PairProgram` entry body across arbitrary reference-count schedules. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem checkBranchDepth_nil (depth : Nat) :
    _root_.Wasm.Program.checkBranchDepth depth [] = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def]
  rfl

private theorem checkBranchDepth_localGet (depth idx : Nat) (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.localGet idx :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_localSet (depth idx : Nat) (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.localSet idx :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_call (depth idx : Nat) (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.call idx :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_ret (depth : Nat) (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.ret :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_unreachable (depth : Nat) (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.unreachable :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_iff (depth a b : Nat) (thn els rest : _root_.Wasm.Program)
    (hThn : _root_.Wasm.Program.checkBranchDepth (depth + 1) thn = .ok ())
    (hEls : _root_.Wasm.Program.checkBranchDepth (depth + 1) els = .ok ())
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth (.iff a b thn els :: rest) = .ok () := by
  rw [_root_.Wasm.Program.checkBranchDepth.eq_def] at hRest ⊢
  simpa only [List.forIn'_cons, hThn, hEls, Bind.bind, Except.bind, pure, Except.pure] using hRest

private theorem checkBranchDepth_counts (depth : Nat) (counts : List Nat)
    (rest : _root_.Wasm.Program)
    (hRest : _root_.Wasm.Program.checkBranchDepth depth rest = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth
      (counts.flatMap (fun id => [_root_.Wasm.Instruction.localGet 2, .call id]) ++ rest) =
      .ok () := by
  induction counts with
  | nil => exact hRest
  | cons id ids ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    exact checkBranchDepth_localGet depth 2 _ (checkBranchDepth_call depth id _ ih)

private theorem checkBranchDepth_dispatchBranchTape
    (depth match0 partialIdx match1 fieldIdx declIdx : Nat)
    (armRest tail : _root_.Wasm.Program)
    (hArmRest : _root_.Wasm.Program.checkBranchDepth (depth + 2) armRest = .ok ())
    (hTail : _root_.Wasm.Program.checkBranchDepth depth tail = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth
      (dispatchBranchTape match0 partialIdx match1 fieldIdx declIdx armRest ++ tail) = .ok () := by
  unfold dispatchBranchTape
  simp only [List.cons_append, List.nil_append]
  have hOuterThen :
      _root_.Wasm.Program.checkBranchDepth (depth + 1)
        [.localGet 1, .call partialIdx, .localSet 3] = .ok () :=
    checkBranchDepth_localGet _ _ _ <|
    checkBranchDepth_call _ _ _ <|
    checkBranchDepth_localSet _ _ _ <|
    checkBranchDepth_nil _
  have hInnerThen :
      _root_.Wasm.Program.checkBranchDepth (depth + 2)
        [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3] = .ok () :=
    checkBranchDepth_localGet _ _ _ <|
    checkBranchDepth_call _ _ _ <|
    checkBranchDepth_localGet _ _ _ <|
    checkBranchDepth_call _ _ _ <|
    checkBranchDepth_localSet _ _ _ <|
    checkBranchDepth_nil _
  have hOuterElse :
      _root_.Wasm.Program.checkBranchDepth (depth + 1)
        [.localGet 2, .call match1,
         .iff 0 0 [.localGet 2, .call fieldIdx, .localGet 1, .call declIdx, .localSet 3] armRest] =
        .ok () :=
    checkBranchDepth_localGet _ _ _ <|
    checkBranchDepth_call _ _ _ <|
    checkBranchDepth_iff _ _ _ _ _ _ hInnerThen hArmRest (checkBranchDepth_nil _)
  exact
    checkBranchDepth_localGet _ _ _ <|
    checkBranchDepth_call _ _ _ <|
    checkBranchDepth_iff _ _ _ _ _ _ hOuterThen hOuterElse hTail

private theorem checkBranchDepth_dispatchTape
    (depth projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField importCount : Nat)
    (tail : _root_.Wasm.Program)
    (hTail : _root_.Wasm.Program.checkBranchDepth depth tail = .ok ()) :
    _root_.Wasm.Program.checkBranchDepth depth
      (dispatchTape projMatch0 projPartial projMatch1 projField
        mainMatch0 mainPartial mainMatch1 mainField importCount ++ tail) = .ok () := by
  unfold dispatchTape
  rw [List.append_assoc]
  have hTail' :
      _root_.Wasm.Program.checkBranchDepth depth ([_root_.Wasm.Instruction.localGet 3] ++ tail) =
        .ok () :=
    checkBranchDepth_localGet depth 3 tail hTail
  have hUnreach :
      _root_.Wasm.Program.checkBranchDepth (depth + 4) [.unreachable] = .ok () :=
    checkBranchDepth_unreachable _ _ (checkBranchDepth_nil _)
  have hInner :
      _root_.Wasm.Program.checkBranchDepth (depth + 2)
        (dispatchBranchTape mainMatch0 mainPartial mainMatch1 mainField (importCount + 1)
          [.unreachable]) = .ok () := by
    simpa only [List.append_nil] using
      checkBranchDepth_dispatchBranchTape (depth + 2)
        mainMatch0 mainPartial mainMatch1 mainField (importCount + 1)
        [.unreachable] [] hUnreach (checkBranchDepth_nil _)
  exact checkBranchDepth_dispatchBranchTape depth
    projMatch0 projPartial projMatch1 projField importCount
    _ _ hInner hTail'

/-- Physical branch-depth validation succeeds unconditionally for the numerically
adapted entry body of any `PairProgram` invocation and schedule. -/
theorem physical_depth (q : Invocation) (i : ScheduleIndices q) :
    Wasm.Program.checkBranchDepth 0 i.body = .ok () := by
  unfold ScheduleIndices.body
  rw [List.append_assoc, List.append_assoc]
  have hRet :
      _root_.Wasm.Program.checkBranchDepth 0 [.localSet 3, .localGet 3, .ret] = .ok () :=
    checkBranchDepth_localSet 0 3 _ <|
    checkBranchDepth_localGet 0 3 _ <|
    checkBranchDepth_ret 0 _ <|
    checkBranchDepth_nil 0
  have hDispatch :=
    checkBranchDepth_dispatchTape 0
      i.projMatch0 i.projPartial i.projMatch1 i.projField
      i.mainMatch0 i.mainPartial i.mainMatch1 i.mainField
      q.symbolicModule.imports.size
      [.localSet 3, .localGet 3, .ret] hRet
  have hCounts := checkBranchDepth_counts 0 i.counts _ hDispatch
  simp only [List.cons_append, List.nil_append]
  exact
    checkBranchDepth_localGet 0 0 _ <|
    checkBranchDepth_call 0 i.projPartial _ <|
    checkBranchDepth_localSet 0 2 _ hCounts

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
