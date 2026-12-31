module

public import Fir.Compiler.HeapHeadroom

/-!
# Literal bindings in the checked source and the mixed heap

A successful source step supplies the precise heap and binding used on
return. Compiling the same let determines the ABI and rules out erasure of
a tagged literal at its destination. Naturals and strings are the two
literal forms implemented by runtime calls. Other literals compile to
constants.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract

variable {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {lit : LCNF.LitValue}
  {mod : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
  {oracle : Spec.ExternalOracle .bits32} {st next : Spec.State .bits32}
  {sc : Spec.Scope .bits32} {tail : Spec.Code} {code : List Instruction}

/-- A successful let transition before decomposing its exact expression. -/
theorem evalLet_of_step (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next) :
    Spec.evalLet mod policy st sc decl tail = .ok next := by
  have run : Spec.advance mod policy oracle st = .ok (.inr next) := by
    unfold Spec.step at step
    split at step <;> cases step; assumption
  simp only [Spec.advance, ctrl, Spec.runCode] at run
  obtain ⟨_, eval, run⟩ := Spec.bind_ok run
  cases run
  exact eval

private theorem literal_compiled (literal : decl.value = .lit lit)
    (compiled : compileLetValue ctx decl = .ok code) :
    ∃ k, checkedAbiKind decl.type = .ok k ∧ k.acceptsLiteral lit = true ∧
      code = compileLiteral k lit := by
  unfold compileLetValue at compiled
  rw [literal] at compiled
  cases kind : letValueKind decl with
  | error => simp [kind, bind, Except.bind] at compiled
  | ok k =>
    simp only [kind, bind, Except.bind] at compiled
    have checked : checkedAbiKind decl.type = .ok k := by
      simpa only [letValueKind, literal] using kind
    split at compiled
    · rename_i accepted
      cases compiled
      exact ⟨k, checked, accepted, rfl⟩
    · contradiction

private theorem keeps_result {ty : Expr} {t : ImpureType} {k : AbiKind}
    (source : ImpureType.ofExpr? ty = some t)
    (abi : checkedAbiKind ty = .ok k) (accepts : k.acceptsLiteral lit = true) :
    (t == .erased || t == .void) = false := by
  unfold ImpureType.ofExpr? at source
  split at source <;> cases source <;> try rfl
  · have kind : checkedAbiKind (.const ``lcErased []) = .ok .erased := by
      simp only [checkedAbiKind, abiKind]
      rw [show abiKind? (.const ``lcErased []) = _ from abiKind?_erased]
      rfl
    rw [kind] at abi
    cases abi
    cases lit <;> contradiction
  · have none : ∃ e, checkedAbiKind (.const ``lcVoid []) = .error e := by
      simp only [checkedAbiKind, abiKind]
      rw [show abiKind? (.const ``lcVoid []) = _ from abiKind?_void]
      exact ⟨_, rfl⟩
    obtain ⟨e, none⟩ := none
    rw [none] at abi
    contradiction

theorem step_literal (literal : decl.value = .lit lit)
    (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code) :
    ∃ k v, code = compileLiteral k lit ∧ k.acceptsLiteral lit = true ∧
      Spec.literal st.rt.heap lit = .ok (next.rt.heap, v) ∧
      next = { st with rt.heap := next.rt.heap
                       control := .code { sc with env := (decl.fvarId, v) :: sc.env } tail } := by
  obtain ⟨k, abi, accepts, eq⟩ := literal_compiled literal compiled
  have eval := evalLet_of_step ctrl step
  unfold Spec.evalLet at eval
  obtain ⟨t, ty, eval⟩ := Spec.bind_ok eval
  have survives := keeps_result (Spec.need_ok ty) abi accepts
  dsimp only at eval
  rw [literal] at eval
  dsimp only at eval
  obtain ⟨⟨h, v⟩, value, eval⟩ := Spec.bind_ok eval
  simp only [Spec.continueLet, Spec.checkedValue, survives, Bool.false_eq_true, ↓reduceIte] at eval
  obtain ⟨_, ok, eval⟩ := Spec.bind_ok eval
  obtain ⟨_, _, ok⟩ := Spec.bind_ok ok
  cases ok
  cases eval
  exact ⟨k, v, eq, accepts, value, rfl⟩

/-- The two literal forms that the lowerer sends to a runtime import. -/
inductive RuntimeLiteral : LCNF.LitValue → Payload → Prop
  | nat (n : Nat) : RuntimeLiteral (.nat n) (.natural n)
  | str (text : String) : RuntimeLiteral (.str text) (.string text)

variable {tables : ClosureTables} {s : MemoryState} {m : AddrMap} {p : Payload}

theorem RuntimeLiteral.source (runtime : RuntimeLiteral lit p) (h : Spec.Heap .bits32) :
    p.source h = Spec.literal h lit := by
  cases runtime <;> rfl

theorem RuntimeLiteral.emitted (runtime : RuntimeLiteral lit p) (k : AbiKind) :
    compileLiteral k lit = [.call (.runtime (.literal lit k))] := by
  cases runtime <;> rfl

/-- From a real source let and production lowering to the precise runtime
call, result, destination binding and heap after the step. -/
theorem HeapRel.literal_call (rel : HeapRel tables st.rt.heap s m)
    (budget : WithinCharge s st.rt.heap) (runtime : RuntimeLiteral lit p)
    (literal : decl.value = .lit lit) (ctrl : st.control = .code sc (.let decl tail))
    (step : Spec.step mod policy oracle st = .inr next)
    (compiled : compileLetValue ctx decl = .ok code)
    (room : heapBase + heapBytes next.rt.heap ≤ wordModulus) :
    ∃ k t a m' v, code = [.call (.runtime (.literal lit k))] ∧
      p.run s = .ok (t, a) ∧ m.Extends m' ∧ HeapRel tables next.rt.heap t m' ∧
      WithinCharge t next.rt.heap ∧ SpecValueRel m' (.word32 a) v ∧
      next = { st with rt.heap := next.rt.heap
                       control := .code { sc with env := (decl.fvarId, v) :: sc.env } tail } := by
  obtain ⟨k, v, emitted, _, value, state⟩ := step_literal literal ctrl step compiled
  rw [← runtime.source] at value
  obtain ⟨t, a, m', ok, ext, image, result, within⟩ := p.run_of_charge rel budget value room
  exact ⟨k, t, a, m', v, emitted.trans (runtime.emitted k), ok, ext, image, within, result, state⟩

end Fir.Wasm.Concrete.SpecHeap
