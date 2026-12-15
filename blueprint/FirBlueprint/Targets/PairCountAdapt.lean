import FirBlueprint.Targets.PairInvariant
import FirTalos.Adapter

/-! Exact Wasm tape shape produced by adapting `countCode steps` in
`entryRow q.steps`, without assuming fixed import indices. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem instruction_localGet_c
    (sym : Fir.Wasm.Module) (steps0 : List (Bool × Nat)) (labels : FirTalos.LabelContext) :
    FirTalos.instruction sym (entryRow steps0) labels (.localGet c) =
      .ok (Wasm.Instruction.localGet 2) := by
  simp [FirTalos.instruction, entryRow, FirTalos.findFVar?, u, p, c, pure, Except.pure]

private theorem instruction_call_runtime_eq_ok
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {op : RuntimeOp} {w : Wasm.Instruction}
    (h : FirTalos.instruction sym fn labels (.call (.runtime op)) = .ok w) :
    ∃ k, FirTalos.callIndex? sym (.runtime op) = some k ∧ w = Wasm.Instruction.call k := by
  unfold FirTalos.instruction at h
  cases hIdx : FirTalos.callIndex? sym (.runtime op) with
  | none =>
      simp [hIdx] at h
  | some k =>
      simp [hIdx, pure, Except.pure] at h
      exact ⟨k, rfl, h.symm⟩

private theorem instructions_cons_eq_ok
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : FirTalos.LabelContext}
    {instr : Fir.Wasm.Instruction} {rest : List Fir.Wasm.Instruction}
    {tape : List Wasm.Instruction}
    (h : FirTalos.instructions sym fn labels (instr :: rest) = .ok tape) :
    ∃ w tail,
      FirTalos.instruction sym fn labels instr = .ok w ∧
      FirTalos.instructions sym fn labels rest = .ok tail ∧
      tape = w :: tail := by
  unfold FirTalos.instructions at h
  cases hHead : FirTalos.instruction sym fn labels instr with
  | error err =>
      simp [hHead, Bind.bind, Except.bind] at h
  | ok w =>
      cases hTail : FirTalos.instructions sym fn labels rest with
      | error err =>
          simp [hHead, hTail, Bind.bind, Except.bind] at h
      | ok tail =>
          simp [hHead, hTail, Bind.bind, Except.bind, pure, Except.pure] at h
          exact ⟨w, tail, rfl, rfl, h.symm⟩

variable (q : Invocation)

/-- Adapting an empty reference-count schedule produces the empty Wasm tape. -/
theorem countCode_adapt_nil
    {sym : Fir.Wasm.Module} {tape : List Wasm.Instruction}
    (adapted : FirTalos.instructions sym (entryRow q.steps) [] (countCode []) = .ok tape) :
    tape = [] := by
  simp [countCode, FirTalos.instructions, pure, Except.pure] at adapted
  exact adapted

/-- Adapting a non-empty reference-count schedule peels off `.localGet 2`
followed by `.call k`, where `k` is the runtime `callIndex?` of the leading
count operation, together with the adapted tail tape. -/
theorem countCode_adapt_cons
    {sym : Fir.Wasm.Module} {inc : Bool} {n : Nat} {rest : List (Bool × Nat)}
    {tape : List Wasm.Instruction}
    (adapted :
      FirTalos.instructions sym (entryRow q.steps) [] (countCode ((inc, n) :: rest)) = .ok tape) :
    ∃ k tail,
      FirTalos.callIndex? sym (.runtime (if inc then .inc n true else .dec n true none)) = some k ∧
      FirTalos.instructions sym (entryRow q.steps) [] (countCode rest) = .ok tail ∧
      tape = Wasm.Instruction.localGet 2 :: .call k :: tail := by
  have hCode :
      countCode ((inc, n) :: rest) =
        .localGet c ::
          .call (.runtime (if inc then .inc n true else .dec n true none)) ::
          countCode rest := by
    simp [countCode]
  rw [hCode] at adapted
  obtain ⟨w0, mid, h0, hMid, rfl⟩ := instructions_cons_eq_ok adapted
  rw [instruction_localGet_c] at h0
  cases h0
  obtain ⟨w1, tail, h1, hTail, rfl⟩ := instructions_cons_eq_ok hMid
  obtain ⟨k, hCall, rfl⟩ := instruction_call_runtime_eq_ok h1
  exact ⟨k, tail, hCall, hTail, rfl⟩

/-- Adapting `countCode steps` produces a Wasm tape of exact length
`2 * steps.length`. -/
theorem countCode_adapt_length
    {sym : Fir.Wasm.Module} {steps : List (Bool × Nat)} {tape : List Wasm.Instruction}
    (adapted : FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) = .ok tape) :
    tape.length = 2 * steps.length := by
  induction steps generalizing tape with
  | nil =>
      rw [q.countCode_adapt_nil adapted]
      rfl
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      obtain ⟨k, tail, _, hTail, rfl⟩ := q.countCode_adapt_cons adapted
      have hLen := ih hTail
      simp only [List.length_cons] at hLen ⊢
      omega

/-- At every index `i < steps.length`, the adapted count tape has `.localGet 2`
at `2 * i` and `.call k` at `2 * i + 1`, where `k` is the runtime `callIndex?`
of `steps[i]`. -/
theorem countCode_adapt_getElem?
    {sym : Fir.Wasm.Module} {steps : List (Bool × Nat)} {tape : List Wasm.Instruction}
    (adapted : FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) = .ok tape)
    (i : Nat) (hi : i < steps.length) :
    ∃ k,
      FirTalos.callIndex? sym
        (.runtime (if steps[i].1 then .inc steps[i].2 true else .dec steps[i].2 true none)) =
        some k ∧
      tape[2 * i]? = some (Wasm.Instruction.localGet 2) ∧
      tape[2 * i + 1]? = some (Wasm.Instruction.call k) := by
  induction steps generalizing tape i with
  | nil =>
      cases hi
  | cons step rest ih =>
      rcases step with ⟨inc, n⟩
      obtain ⟨k, tail, hCall, hTail, rfl⟩ := q.countCode_adapt_cons adapted
      cases i with
      | zero =>
          exact ⟨k, hCall, rfl, rfl⟩
      | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          obtain ⟨k', hCall', h0, h1⟩ := ih hTail j hj
          refine ⟨k', hCall', ?_, ?_⟩
          · have hIdx : 2 * (j + 1) = (2 * j) + 2 := by omega
            simpa [hIdx] using h0
          · have hIdx : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
            simpa [hIdx] using h1

/-- Indexed form of `countCode_adapt_getElem?` using total `getElem`. -/
theorem countCode_adapt_getElem
    {sym : Fir.Wasm.Module} {steps : List (Bool × Nat)} {tape : List Wasm.Instruction}
    (adapted : FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) = .ok tape)
    (i : Nat) (hi : i < steps.length) :
    ∃ k,
      FirTalos.callIndex? sym
        (.runtime (if steps[i].1 then .inc steps[i].2 true else .dec steps[i].2 true none)) =
        some k ∧
      tape[2 * i]'(by have := q.countCode_adapt_length adapted; omega) =
        Wasm.Instruction.localGet 2 ∧
      tape[2 * i + 1]'(by have := q.countCode_adapt_length adapted; omega) =
        Wasm.Instruction.call k := by
  have hLen := q.countCode_adapt_length adapted
  obtain ⟨k, hCall, h0, h1⟩ := q.countCode_adapt_getElem? adapted i hi
  rw [List.getElem?_eq_getElem (by omega)] at h0 h1
  exact ⟨k, hCall, Option.some.inj h0, Option.some.inj h1⟩

/-- Full characterization of a successfully adapted `countCode steps` tape:
its length is `2 * steps.length`, and every step `i < steps.length` occupies
slots `2 * i` (`.localGet 2`) and `2 * i + 1` (`.call k`) for the runtime
`callIndex?` of that count operation. -/
theorem countCode_adapt
    {sym : Fir.Wasm.Module} {steps : List (Bool × Nat)} {tape : List Wasm.Instruction}
    (adapted : FirTalos.instructions sym (entryRow q.steps) [] (countCode steps) = .ok tape) :
    tape.length = 2 * steps.length ∧
      ∀ (i : Nat) (hi : i < steps.length),
        ∃ k,
          FirTalos.callIndex? sym
            (.runtime (if steps[i].1 then .inc steps[i].2 true else .dec steps[i].2 true none)) =
            some k ∧
          tape[2 * i]? = some (Wasm.Instruction.localGet 2) ∧
          tape[2 * i + 1]? = some (Wasm.Instruction.call k) :=
  ⟨q.countCode_adapt_length adapted, fun i hi => q.countCode_adapt_getElem? adapted i hi⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
