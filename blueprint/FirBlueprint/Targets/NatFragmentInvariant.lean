import FirBlueprint.Targets.NatFragmentStages

/-! A current-state invariant, indexed by remaining transitions and
charges. Its constructors contain no execution, admission or compilation
hypotheses. In particular the saved caller survives the external step. -/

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
  {u v : Value} {forms : Name → Form}

abbrev result (program : Fir.LeanIR.ImpureProgram) (entry : Name) (a b : Nat) :=
  (formula program entry).answer.atPair a b

def Predicts (program : Fir.LeanIR.ImpureProgram) (entry : Name) (a b : Nat)
    (forms : Name → Form) (code : LCNF.Code .impure) : Prop :=
  (analyze forms code).answer.atPair a b = result program entry a b

inductive Invariant (q : Shape program entryName) (base : RuntimeState) (a b : Nat) :
    Nat → Nat → MachineState → Prop where
  | start {u v : Value}
      (bounded : Below base) (left : NatArgument base u a) (right : NatArgument base v b) :
      Invariant q base a b (advances q.body + 1) ((formula program entryName).bytes a b)
        (initialState program entryName #[u, v] base)
  | body {produced : _} {code : _} {forms : _} {rt : _} {env : _}
      (pos : Position q produced code)
      (bindings : Bindings base q.paramsScope produced (specialize forms a b) rt env)
      (prediction : Predicts program entryName a b forms code) :
      Invariant q base a b (advances code) ((analyze forms code).bytes a b)
        (bodyState program rt env code)
  | staged {produced : _} {id : FVarId} {tail : _} {forms : _} {rt : _} {env : _}
      {u v : Value} {m n : Nat} {f : Form}
      (pos : Position q (id.name :: produced) tail)
      (bindings : Bindings base q.paramsScope produced (specialize forms a b) rt env)
      (left : NatArgument rt u m) (right : NatArgument rt v n)
      (total : f.atPair a b = m + n)
      (prediction : Predicts program entryName a b (writeForm forms id f) tail) :
      Invariant q base a b (advances tail + 2) ((analyze (writeForm forms id f) tail).bytes a b)
        (stage program rt env id tail u v)
  | resumed {produced : _} {id : FVarId} {tail : _} {forms : _} {rt : _} {env external : Env}
      {m n : Nat} {f : Form} {value : Value}
      (pos : Position q (id.name :: produced) tail)
      (bindings : Bindings base q.paramsScope produced (specialize forms a b) rt env)
      (active : Denotes [q.x.fvarId.name, q.y.fvarId.name]
        (inputNaturals q.x.fvarId q.y.fvarId m n) rt external)
      (total : f.atPair a b = m + n)
      (typed : NatArgument rt value (m + n))
      (created : Local base value)
      (prediction : Predicts program entryName a b (writeForm forms id f) tail) :
      Invariant q base a b (advances tail + 1) ((analyze (writeForm forms id f) tail).bytes a b)
        (resume program rt env external id tail value)
  | finish {rt : RuntimeState} {env : Env} {value : Value}
      (frame : Growth base rt) (typed : NatArgument rt value (result program entryName a b))
      (created : Local base value) :
      Invariant q base a b 0 0
        { program, runtime := rt, env, control := .yielded value }

theorem Shape.analysis (q : Shape program entryName) :
    formula program entryName = analyze (inputForms q.left.fvarId q.right.fvarId) q.body := by
  simp [formula, q.entryFound, q.params, q.code]

theorem Shape.fuel (q : Shape program entryName) :
    neededFuel program entryName = advances q.body + 2 := by
  simp [neededFuel, q.entryFound, q.code]

theorem Invariant.growth {steps cost s} (h : Invariant q base a b steps cost s) :
    Growth base s.runtime := by
  cases h with
  | start bounded _ _ => exact Growth.refl bounded
  | body _ bindings _ | staged _ bindings _ _ _ _ | resumed _ bindings _ _ _ _ _ =>
    exact bindings.frame
  | finish frame _ _ => exact frame

end Source

end FirBlueprint.Targets.NatFragment
