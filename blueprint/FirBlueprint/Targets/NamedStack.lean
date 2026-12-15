import FirTalos.ConcreteSupportedExportCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- For any internal (non-import) Wasm function, appending an arbitrary caller
operand suffix `tail` below the exact parameter prefix preserves the body's
execution and appends `tail` to the returned operand stack.

Derived directly from `Wasm.run_eq`, explicitly accounting for every
`Wasm.Continuation` arm including `.ReturnCall` (whose `runTail` result is
truncated to `fn.results.length` before restoring `callerRemainder`) and
`.Throwing` (which yields `.Thrown`, contradicting `.Success`). -/
theorem internalRun_append_callerTail
    {α : Type} {env : Wasm.HostEnv α} {wasmModule : Wasm.Module}
    {id fuel : Nat} {fn : Wasm.Function}
    {initial final : Wasm.Store α} {parameters vs : List Wasm.Value}
    (notImport : wasmModule.imports[id]? = none)
    (found : wasmModule.funcs[id - wasmModule.imports.length]? = some fn)
    (arity : parameters.length = fn.numParams)
    (ran : Wasm.run fuel wasmModule id initial parameters env = .Success vs final)
    (tail : List Wasm.Value) :
    Wasm.run fuel wasmModule id initial (parameters ++ tail) env =
      .Success (vs ++ tail) final := by
  have takeExact : parameters.take fn.numParams = parameters := by
    rw [← arity, List.take_length]
  have dropExact : parameters.drop fn.numParams = [] := by
    rw [← arity, List.drop_length]
  have takeAppend : (parameters ++ tail).take fn.numParams = parameters := by
    rw [← arity, List.take_left]
  have dropAppend : (parameters ++ tail).drop fn.numParams = tail := by
    rw [← arity, List.drop_left]
  rw [Wasm.run_eq notImport, found] at ran ⊢
  dsimp only at ran ⊢
  rw [takeExact, dropExact] at ran
  rw [takeAppend, dropAppend]
  cases hExec : Wasm.exec fuel wasmModule initial
      (fn.toLocals parameters.reverse) fn.body env with
  | Fallthrough st s =>
      rw [hExec] at ran
      simp only [List.append_nil, Wasm.Result.Success.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      rfl
  | Return st rs =>
      rw [hExec] at ran
      simp only [List.append_nil, Wasm.Result.Success.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      rfl
  | Break n st s =>
      cases n with
      | zero =>
          rw [hExec] at ran
          simp only [List.append_nil, Wasm.Result.Success.injEq] at ran
          obtain ⟨rfl, rfl⟩ := ran
          rfl
      | succ k =>
          rw [hExec] at ran
          cases ran
  | Invalid msg =>
      rw [hExec] at ran
      cases ran
  | Trap st msg =>
      rw [hExec] at ran
      cases ran
  | OutOfFuel =>
      rw [hExec] at ran
      cases ran
  | Throwing tag targs st s =>
      rw [hExec] at ran
      cases ran
  | ReturnCall id' st' rs =>
      rw [hExec] at ran
      dsimp only at ran ⊢
      cases hTail : Wasm.runTail fuel wasmModule id' st' rs env with
      | Success vs2 st2 =>
          rw [hTail] at ran
          simp only [List.append_nil, Wasm.Result.Success.injEq] at ran
          obtain ⟨rfl, rfl⟩ := ran
          rfl
      | Trap st2 msg =>
          rw [hTail] at ran
          cases ran
      | Invalid msg =>
          rw [hTail] at ran
          cases ran
      | OutOfFuel =>
          rw [hTail] at ran
          cases ran
      | Thrown tag targs st2 =>
          rw [hTail] at ran
          cases ran

/-- Lift an internal export while preserving its exact final store. The
postcondition may also record resources such as the heap cursor. -/
theorem export_append_callerTail
    {env : Wasm.HostEnv Host} {m : Wasm.Module} {label : String}
    {idx : Nat} {fn : Wasm.Function} {initial : Wasm.Store Host}
    {parameters : List Wasm.Value} {P Q : Wasm.Store Host → List Wasm.Value → Prop}
    (exported : m.findExport label = some idx)
    (internal : m.imports[idx]? = none)
    (found : m.funcs[idx - m.imports.length]? = some fn)
    (arity : parameters.length = fn.numParams)
    (run : ConcreteExportTerminatesWith env m label initial parameters P)
    (tail : List Wasm.Value)
    (lift : ∀ last vs, P last vs → Q last (vs ++ tail)) :
    ConcreteExportTerminatesWith env m label initial (parameters ++ tail) Q := by
  obtain ⟨index, lookup, bound, runs⟩ := run
  have same : index = idx := Option.some.inj (lookup.symm.trans exported)
  subst index
  refine ⟨idx, exported, bound, ?_⟩
  intro fuel enough
  obtain ⟨vs, last, success, post⟩ := runs fuel enough
  exact ⟨vs ++ tail, last, internalRun_append_callerTail internal found arity success tail,
    lift last vs post⟩

theorem refinedReturnPost_append_tail
    {rt : RuntimeState} {value : Fir.LeanIR.Impure.Value} {kind : AbiKind}
    {final : Wasm.Store Host} {vs : List Wasm.Value}
    (post : RefinedReturnPost rt value kind [] final vs)
    (tail : List Wasm.Value) :
    RefinedReturnPost rt value kind tail final (vs ++ tail) := by
  obtain ⟨witness, physical, runtimeRel, failureClear, valueRel, resultsEq⟩ := post
  refine ⟨witness, physical, runtimeRel, failureClear, valueRel, ?_⟩
  simp [resultsEq]

/-- Caller-suffix transport for a supported concrete export at any ABI kind:
empty-tail termination lifts to termination with an arbitrary caller operand
suffix `tail` preserved beneath the returned value. -/
theorem exportCallerSuffixTransport_at
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {module : FirTalos.AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String}
    (spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction module hosts label)
    {initial : Wasm.Store Host}
    {parameters : List Wasm.Value}
    {rt : RuntimeState}
    {value : Fir.LeanIR.Impure.Value}
    {kind : AbiKind}
    (arity : parameters.length = spec.targetFunction.numParams)
    (terminates :
      ConcreteExportTerminatesWith hosts.env module.wasmModule label initial
        parameters (RefinedReturnPost rt value kind []))
    (tail : List Wasm.Value) :
    ConcreteExportTerminatesWith hosts.env module.wasmModule label initial
      (parameters ++ tail)
      (RefinedReturnPost rt value kind tail) := by
  exact export_append_callerTail spec.exported spec.notImport spec.targetFunctionFound
    arity terminates tail (fun _ _ post => refinedReturnPost_append_tail post tail)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
