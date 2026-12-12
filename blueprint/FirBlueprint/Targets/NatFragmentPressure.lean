import FirBlueprint.Targets.NatFragmentResult

/-! Inspect the allocation expressions in binding order. A failure records
the cursor before the first unpaid request and the mathematical natural
whose materialization failed. -/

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

def firstUnpaid : Nat → List Nat → Option (Nat × Nat)
  | _, [] => none
  | cursor, n :: tail =>
    let next := cursor + naturalAllocationBytes n
    if next ≤ wordModulus then firstUnpaid next tail else some (cursor, n)

def Formula.demands (f : Formula) (a b : Nat) : List Nat :=
  f.allocations.map (fun row => row.atPair a b)

theorem firstUnpaid_none (xs : List Nat) (cursor : Nat) (valid : cursor ≤ wordModulus) :
    firstUnpaid cursor xs = none ↔ cursor + (xs.map naturalAllocationBytes).sum ≤ wordModulus := by
  induction xs generalizing cursor with
  | nil => simp [firstUnpaid, valid]
  | cons n xs ih =>
    rw [firstUnpaid]
    dsimp only
    split
    · rename_i fits
      rw [ih _ fits]
      simp [Nat.add_assoc]
    · simp
      omega

theorem Formula.fits (f : Formula) (a b cursor : Nat) (valid : cursor ≤ wordModulus) :
    firstUnpaid cursor (f.demands a b) = none ↔ cursor + f.bytes a b ≤ wordModulus := by
  simp [firstUnpaid_none _ _ valid, demands, bytes, List.map_map, Function.comp_def]

def unpaidPost (cursor n : Nat) (st : Wasm.Store Host) (_msg : String) : Prop :=
  st.host.runtime.heap.heapCursor = cursor ∧
  st.host.failure? = some (.runtime (ConcreteError.toTrap
    (.target (NatAddRun.failedRequest st.host.runtime.heap n))))

theorem wpUnpaid {m : Wasm.Module} {idx : Nat} {imp : Wasm.ImportDecl}
    {env : Wasm.HostEnv Host} {host : Wasm.HostFn Host} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {args : List Wasm.Value} {n : Nat} {tail : Wasm.Program}
    (imported : m.imports[idx]? = some imp)
    (installed : env.funcs[idx]? = some host)
    (arity : imp.params.length = args.length)
    (called : host.invoke st args =
      trap (clearFailure st) (.runtime (ConcreteError.toTrap
        (.target (NatAddRun.failedRequest st.host.runtime.heap n))))) :
    Wasm.wp m (.call idx :: tail)
      (ConcreteFunctionFaultPost (unpaidPost st.host.runtime.heap.heapCursor n))
      st {locals with values := args.reverse} env := by
  have eq : (args.reverse.take imp.params.length).reverse = args := by
    rw [arity, ← List.length_reverse (as := args), List.take_length, List.reverse_reverse]
  apply Wasm.wp_call_host_cons imported installed
  · intro returned final invocation
    change host.invoke st (args.reverse.take imp.params.length).reverse = .Return returned final at invocation
    rw [eq, called] at invocation
    contradiction
  · intro final msg invocation
    change host.invoke st (args.reverse.take imp.params.length).reverse = .Trap final msg at invocation
    rw [eq, called] at invocation
    cases invocation
    exact ⟨rfl, rfl⟩
  · intro final tag params invocation
    change host.invoke st (args.reverse.take imp.params.length).reverse = .Throw final tag params at invocation
    rw [eq, called] at invocation
    contradiction

end FirBlueprint.Targets.NatFragment
