import FirBlueprint.Targets.NatFragmentValues

/-! Running the FIR interpreter and its unified meter against the
arithmetic computed by the affine analysis. -/

open FirBlueprint.Targets.UnifiedFragment
open private FirBlueprint.Targets.NatArgument.decode from FirBlueprint.Targets.NatAdd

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

variable {a b : Nat} {u v : Value} {values : Name → Form}

private theorem uniqueNat {value : Value} (x : NatArgument rt value a) (y : NatArgument rt value b) :
    a = b :=
  let req := additionRequest value value
  Except.ok.inj ((FirBlueprint.Targets.NatArgument.decode req x).symm.trans
    (FirBlueprint.Targets.NatArgument.decode req y))

private theorem computesAdd (p : EntryProfile program entryName)
    {decl : LCNF.LetDecl .impure} {x y : FVarId} {answer steps bytes : Nat}
    (op : decl.value = .fap ``Nat.add #[.fvar x, .fvar y])
    (readX : lookup env x = some u) (readY : lookup env y = some v)
    (left : NatArgument rt u a) (right : NatArgument rt v b)
    (tail : Computes (bodyState program (additionRuntime rt u v (a + b))
      (bind env decl.fvarId (literal rt (.nat (a + b))).2) code) answer steps bytes) :
    Computes (bodyState program rt env (.let decl code)) answer (steps + 3)
      (naturalAllocationBytes (a + b) + bytes) := by
  have operands : evalArgs env #[.fvar x, .fvar y] = .ok #[u, v] := by
    simp [evalArgs, evalArg, readX, readY, Bind.bind, Except.bind, pure, Except.pure,
      Functor.map, Except.map]
  have rest := tail
  obtain ⟨final, value, last, _, path, done, _⟩ := tail
  have returned : Returns (ReturnedObservation final value) (bodyState program rt env (.let decl code)) :=
    ⟨additionBodySteps p op readX readY left right ⟨_, last, path, done⟩, value, rfl⟩
  obtain ⟨l, r, m, n, staged, resumed, args, la, rb, stage, invoked, respond, yielded, restore⟩ :=
    p.replayAdd op returned
  have eq := Except.ok.inj (operands.symm.trans args)
  simp at eq
  obtain ⟨rfl, rfl⟩ := eq
  cases uniqueNat left la
  cases uniqueNat right rb
  have price : localCharge? (bodyState program rt env (.let decl code)) =
      some (naturalAllocationBytes (a + b)) := by
    simp only [localCharge?, bodyState, letCharge?, op, p.findExternal, p.externalValue, operands]
    exact externalCharge?_iff.mpr (ExternalInputs.nat (op := .add) rfl left right)
  have noStage : localCharge? staged = some 0 := by simp [localCharge?, invoked]
  have noResume : localCharge? resumed = some 0 := by simp [localCharge?, yielded]
  simpa only [Nat.zero_add] using Computes.prepend stage price
    (Computes.prepend respond noStage (Computes.prepend restore noResume rest))

theorem EntryProfile.computesBody (p : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code)
    (m : Meanings (borrowed ++ produced) values a b rt env) :
    Computes (bodyState program rt env code)
      ((analyze values code).answer.atPair a b) (advances code) ((analyze values code).bytes a b) := by
  induction valid generalizing values rt env with
  | @ret produced id owned =>
    obtain ⟨v, read, arg⟩ := m.read id (List.mem_append_right _ owned)
    let final : MachineState := { program, runtime := rt, env, control := .yielded v }
    have next : executeStep validationExternals (bodyState program rt env (.return id)) =
        .next final := by simp [executeStep, coreStep, bodyState, lookupValue, read, final]
    have done : executeStep validationExternals final = .done (ReturnedObservation rt v) := rfl
    refine ⟨_, _, _, arg, .step next (.refl final), done, ?_⟩
    rintro (_ | _ | rest) enough
    · contradiction
    · simp [advances] at enough
    · rw [SourceMeter.measure, next]
      simp [SourceMeter.measure, done, localCharge?, bodyState, analyze, Formula.bytes]
  | @literal produced decl tail n op fresh next ih =>
    let f : Form := ⟨0, 0, n⟩
    have eq : f.atPair a b = n := by simp [Form.atPair, f]
    have known := m.write (next := (literal rt (.nat (f.atPair a b))).1) decl.fvarId f rfl rfl
    rw [eq] at known
    have price : localCharge? (bodyState program rt env (.let decl tail)) =
        some (naturalAllocationBytes n) := by
      simp [localCharge?, bodyState, letCharge?, directCharge?, directLetAllocationCost, op]
    have got := Computes.prepend (literalBodyStep op) price (ih known)
    simpa only [analyze, advances, op, Formula.prepend, Formula.bytes, List.map_cons, List.sum_cons,
      eq, show Form.mk 0 0 n = f from rfl] using got
  | @add produced decl tail x y op first second fresh next ih =>
    obtain ⟨u, readX, left⟩ := m.read x first
    obtain ⟨v, readY, right⟩ := m.read y second
    let f := (values x.name).plus (values y.name)
    have known := m.write (next := additionRuntime rt u v (f.atPair a b)) decl.fvarId f rfl rfl
    simp only [f, Form.sum] at known
    have got := computesAdd p op readX readY left right (ih known)
    simpa only [analyze, advances, op, Formula.prepend, Formula.bytes, List.map_cons, List.sum_cons,
      Form.sum] using got

end FirBlueprint.Targets.NatFragment
