import FirBlueprint.Targets.NatFragmentInvariant

/-! Local progress for every invariant state, with no return premise.
The charge occurs at a let, before the external call, even though its
source heap allocation appears only on resumption. -/

open FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source

variable {base : RuntimeState} {a b : Nat} {q : Shape program entryName}
  {steps cost : Nat} {s : MachineState} {impl : ExternalImpl}

def Advances (q : Shape program entryName) (base : RuntimeState) (a b : Nat)
    (impl : ExternalImpl) (steps cost : Nat) (s : MachineState) : Prop :=
  ∃ k price rest next, steps = k + 1 ∧ cost = price + rest ∧ localCharge? s = some price ∧
    executeStep impl s = .next next ∧ Invariant q base a b k rest next

def Complete (base : RuntimeState) (n : Nat) (impl : ExternalImpl)
    (steps cost : Nat) (s : MachineState) : Prop :=
  steps = 0 ∧ cost = 0 ∧ localCharge? s = some 0 ∧ Growth base s.runtime ∧
  ∃ value, executeStep impl s = .done (ReturnedObservation s.runtime value) ∧
    NatArgument s.runtime value n ∧ Local base value

theorem bodyProgress {forms}
    (pos : Position q produced code)
    (bindings : Bindings base q.paramsScope produced (specialize forms a b) rt env)
    (prediction : Predicts program entryName a b forms code) :
    Advances q base a b impl (advances code) ((analyze forms code).bytes a b)
      (bodyState program rt env code) := by
  cases pos.checked with
  | @ret _ id owned =>
    obtain ⟨v, read, arg⟩ := bindings.meaning.read id (List.mem_append_right _ owned)
    have typed : NatArgument rt v (result program entryName a b) := by
      rw [← prediction]
      exact arg
    let final : MachineState := { program, runtime := rt, env, control := .yielded v }
    have next : executeStep impl (bodyState program rt env (.return id)) =
        .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
    exact ⟨0, 0, 0, final, rfl, rfl, rfl, next,
      .finish bindings.frame typed (bindings.owned id owned v read)⟩
  | @literal _ decl tail n op bounded next =>
    let f : Form := ⟨0, 0, n⟩
    have eq : f.atPair a b = n := by simp [Form.atPair, f]
    have known := (bindings.grow (literalGrowth bindings.meaning.bounded n)).bind decl.fvarId
      (literalNatArgument rt n) (bindings.frame.localLiteral n)
    have after : Bindings base q.paramsScope (decl.fvarId.name :: produced)
        (specialize (writeForm forms decl.fvarId f) a b)
        (literal rt (.nat n)).1 (bind env decl.fvarId (literal rt (.nat n)).2) := by
      rw [specialize_write, eq]
      exact known
    have predicted : Predicts program entryName a b (writeForm forms decl.fvarId f) tail := by
      simpa only [Predicts, analyze, op, Formula.prepend, f] using prediction
    obtain ⟨step, price⟩ := materialize (impl := impl) (program := program) (env := env)
      (rt := rt) (code := tail) op
    refine ⟨_, _, _, _, by rw [advances, op], ?_, price, step, .body pos.tail after predicted⟩
    simp [analyze, op, Formula.prepend, Formula.bytes, f, Form.atPair]
  | @add _ decl tail x y op first second bounded next =>
    obtain ⟨u, readX, left⟩ := bindings.meaning.read x first
    obtain ⟨v, readY, right⟩ := bindings.meaning.read y second
    let f := (forms x.name).plus (forms y.name)
    have predicted : Predicts program entryName a b (writeForm forms decl.fvarId f) tail := by
      simpa only [Predicts, analyze, op, Formula.prepend, f] using prediction
    obtain ⟨step, price⟩ := q.prepare (impl := impl) (code := tail) op (operands readX readY) left right
    refine ⟨_, _, _, _, by rw [advances, op], ?_, price, step,
      .staged pos.tail bindings left right (Form.sum ..) predicted⟩
    simp [analyze, op, Formula.prepend, Formula.bytes, Form.sum, specialize]

theorem Invariant.progress (h : Invariant q base a b steps cost s) (provider : ProvidesAdd impl) :
    Advances q base a b impl steps cost s ∨
    Complete base (result program entryName a b) impl steps cost s := by
  cases h with
  | start bounded left right =>
    have predicted : Predicts program entryName a b (inputForms q.left.fvarId q.right.fvarId)
        q.body := by rw [Predicts, result, q.analysis]
    exact .inl ⟨_, 0, _, _, rfl, by rw [Nat.zero_add, q.analysis], rfl,
      q.enter, .body .start (Bindings.entry bounded left right) predicted⟩
  | body pos bindings prediction => exact .inl (bodyProgress pos bindings prediction)
  | @staged produced id tail forms rt env u v m n f pos bindings left right total prediction =>
    have g := addGrowth bindings.meaning.bounded u v (m + n)
    have active := (Denotes.pair q.different bindings.meaning.bounded left right).grow g
    have typed : NatArgument (additionRuntime rt u v (m + n))
        (literal rt (.nat (m + n))).2 (m + n) :=
      NatArgument.transportHeap (literalNatArgument rt _) rfl
    exact .inl ⟨_, 0, _, _, rfl, (Nat.zero_add _).symm, rfl,
      q.invoke provider left right, .resumed pos (bindings.grow g) active total typed
        (bindings.frame.localLiteral _) prediction⟩
  | @resumed produced id tail forms rt env external m n f value
      pos bindings active total typed created prediction =>
    have written : Bindings base q.paramsScope (id.name :: produced)
        (specialize (writeForm forms id f) a b) rt (bind env id value) := by
      rw [specialize_write, total]
      exact bindings.bind id typed created
    exact .inl ⟨_, 0, _, _, rfl, (Nat.zero_add _).symm, rfl, rfl, .body pos written prediction⟩
  | finish frame typed created => exact .inr ⟨rfl, rfl, rfl, frame, _, rfl, typed, created⟩

end Source

end FirBlueprint.Targets.NatFragment
