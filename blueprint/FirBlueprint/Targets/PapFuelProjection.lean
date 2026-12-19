import FirBlueprint.Targets.PapProjectionRun
import FirBlueprint.Targets.PapResumeRead

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Under ordinary in-module function lookup, any projection declaration body
(`DeclarationBodyWP` for `.return id`) succeeds at every positive fuel
`fuel + 1`, returning its single physical result atop an arbitrary caller
operand `tail` and leaving the store at `finish` (`finish = start`). Any
terminal suffix after `.ret` is ignored. -/
theorem projection_run_succ
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {start finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {physical : Wasm.Value}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn start finish w
      args.reverse physical)
    {ix : Nat}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (tail : List Wasm.Value) (fuel : Nat) :
    Wasm.run (fuel + 1) m ix start (args.reverse ++ tail) host =
      .Success (physical :: tail) finish := by
  obtain ⟨same, len, j, rest, shape, read⟩ := projection_body_read wp
  subst finish
  exact run_return_local notImport found shape len wp.2.1 read (fuel + 1) start tail host

/-- Under the same ordinary in-module function lookup, any projection
declaration body runs out of fuel at fuel `0`. -/
theorem projection_run_zero
    {ctx : Fir.Wasm.Context} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {m : Wasm.Module} {host : Wasm.HostEnv Host} {rt : RuntimeState}
    {env : Env} {id : FVarId} {fn : Wasm.Function} {start finish : Wasm.Store Host}
    {w : RefinementWitness} {args : List Wasm.Value} {physical : Wasm.Value}
    (wp : DeclarationBodyWP ctx sm sf m host rt env (.return id) fn start finish w
      args.reverse physical)
    {ix : Nat}
    (notImport : m.imports[ix]? = none)
    (found : m.funcs[ix - m.imports.length]? = some fn)
    (tail : List Wasm.Value) :
    Wasm.run 0 m ix start (args.reverse ++ tail) host = .OutOfFuel := by
  obtain ⟨_, len, j, rest, shape, read⟩ := projection_body_read wp
  exact run_return_local notImport found shape len wp.2.1 read 0 start tail host

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
