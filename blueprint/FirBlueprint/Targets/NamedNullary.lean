import FirBlueprint.Targets.NamedCacheDomain
import FirBlueprint.Targets.NamedSteps
import FirBlueprint.Targets.CompiledPapRcCall

/-! Exact source-level named-entry boundary for nullary declarations
(`d.params.size = 0`, `args = #[]`) at arbitrary `RuntimeState`:
1. cache hit (`findGlobal? rt.globals name = some cached`): exact `run`
   threshold `2`, returning `cached` without entering any declaration body;
2. cache miss (`findGlobal? rt.globals name = none`): first `coreStep` enters
   `body` with empty `env`, empty `joins`, and singleton `[.cache name]` frame;
3. cache publication: yielding `v` with singleton `[.cache name]` frame
   publishes `rt.setGlobal name v`, empties `frames`, and returns
   `ReturnedObservation (rt.setGlobal name v) v` in one more step.

No claim is made about public Wasm export alignment for nullary calls. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem bindParams_nullary {params : Array (LCNF.Param .impure)}
    (nullary : params.size = 0) :
    bindParams params #[] = .ok [] := by
  have toListNil : params.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using nullary)
  simp [bindParams, nullary, toListNil]

private theorem exhausts {impl : ExternalImpl} {n fuel : Nat} {first last : MachineState}
    {obs : Observation} (steps : ExecSteps impl n first last)
    (done : executeStep impl last = .done obs) :
    (∃ st, run fuel impl first = .outOfFuel st) ↔ fuel < n + 1 := by
  induction steps generalizing fuel with
  | refl _ =>
    cases fuel <;> simp [run, done]
  | step step _ ih =>
    cases fuel with
    | zero => simp [run]
    | succ f => simpa only [run, step, Nat.succ_lt_succ_iff] using ih (fuel := f) done

/-- A warm call reads the cache and returns without consulting the code. -/
theorem nullary_cacheHit_run (p : ImpureProgram) (name : Name) (rt : RuntimeState)
    (cached : Value) (hit : findGlobal? rt.globals name = some cached) :
    coreStep (initialState p name #[] rt) =
      .next { initialState p name #[] rt with control := .yielded cached } ∧
    (∀ externals fuel obs,
      runProgram fuel externals p name #[] rt = .done obs ↔
        2 ≤ fuel ∧ obs = ReturnedObservation rt cached) ∧
    (∀ externals fuel,
      (∃ st, runProgram fuel externals p name #[] rt = .outOfFuel st) ↔
        fuel < 2) := by
  have step1 :
      coreStep (initialState p name #[] rt) =
        .next { initialState p name #[] rt with control := .yielded cached } := by
    simp [initialState, coreStep, hit]
  have path (impl : ExternalImpl) := ExecSteps.step (executeStep_of_coreStep_next impl step1)
    (ExecSteps.refl _)
  have done (impl : ExternalImpl) :
      executeStep impl { initialState p name #[] rt with control := .yielded cached } =
        .done (ReturnedObservation rt cached) := rfl
  exact ⟨step1, fun impl _ _ => SourceFuel.result_iff (path impl) (done impl),
    fun impl _ => exhausts (path impl) (done impl)⟩

/-- A cold call adds a cache frame to the empty continuation. -/
theorem nullary_cacheMiss_enter {p : ImpureProgram} {name : Name}
    {d : LCNF.Decl .impure} {body : LCNF.Code .impure} {rt : RuntimeState}
    (found : p.findDecl? name = some d)
    (bodyEq : d.value = .code body)
    (nullary : d.params.size = 0)
    (miss : findGlobal? rt.globals name = none) :
    let entered : MachineState :=
      { program := p, control := .code body, env := [], joins := [],
        frames := [.cache name], runtime := rt }
    coreStep (initialState p name #[] rt) = .next entered ∧
    (∀ externals fuel,
      runProgram (fuel + 1) externals p name #[] rt = run fuel externals entered) := by
  have paramsEmpty : d.params.isEmpty = true := by
    simp [Array.isEmpty, nullary]
  have bound : bindParams d.params #[] = .ok [] := bindParams_nullary nullary
  have step1 :
      coreStep (initialState p name #[] rt) =
        .next
          { program := p
            control := .code body
            env := []
            joins := []
            frames := [.cache name]
            runtime := rt } := by
    simp [initialState, coreStep, miss, invokeDecl, found, nullary,
      paramsEmpty, bound, bodyEq]
  refine ⟨step1, ?_⟩
  intro externals fuel
  simp [runProgram, run, executeStep, step1]

/-- A body path of length k under the cache frame needs k + 3 fuel
from the named start. The extra steps enter the body, publish the result
and inspect the terminal state. -/
theorem nullary_cacheMiss_publish_run {p : ImpureProgram} {name : Name}
    {d : LCNF.Decl .impure} {body : LCNF.Code .impure} {rt : RuntimeState}
    {externals : ExternalImpl} {k : Nat} {yielded : MachineState} {v : Value}
    (found : p.findDecl? name = some d)
    (bodyEq : d.value = .code body)
    (nullary : d.params.size = 0)
    (miss : findGlobal? rt.globals name = none)
    (bodySteps : ExecSteps externals k
      { program := p, control := .code body, env := [], joins := [],
        frames := [.cache name], runtime := rt }
      yielded)
    (atYield : yielded.control = .yielded v)
    (atCache : yielded.frames = [.cache name]) :
    let published := yielded.runtime.setGlobal name v
    (∀ fuel obs,
      runProgram fuel externals p name #[] rt = .done obs ↔
        k + 3 ≤ fuel ∧ obs = ReturnedObservation published v) ∧
    (∀ fuel,
      (∃ st, runProgram fuel externals p name #[] rt = .outOfFuel st) ↔
        fuel < k + 3) ∧
    findGlobal? published.globals name = some v := by
  let published := yielded.runtime.setGlobal name v
  let last : MachineState :=
    { yielded with runtime := published, frames := [], control := .yielded v }
  have publish : executeStep externals yielded = .next last := by
    simp [executeStep, coreStep, atYield, atCache, last, published]
  have done : executeStep externals last = .done (ReturnedObservation published v) := rfl
  have enter := (nullary_cacheMiss_enter found bodyEq nullary miss).1
  have path : ExecSteps externals (k + 2) (initialState p name #[] rt) last :=
    .step (executeStep_of_coreStep_next _ enter)
      (appendSourceSteps bodySteps (.step publish (.refl _)))
  exact ⟨fun _ _ => SourceFuel.result_iff path done, fun _ => exhausts path done,
    Nullary.published _ _ _⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
