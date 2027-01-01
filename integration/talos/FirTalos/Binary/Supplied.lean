module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkedRuns
public import FirTalos.HostedModel
public import FirTalos.HostedRuntimeLaws
public import FirTalos.TailCallRefinementSim
public import FirTalos.Binary.Supplied.Adapted
public import FirTalos.Binary.Supplied.Hosts
import all Fir.Wasm.Validate

/-!
# `Linking.Supplied` along reachable runs of validated, adapted modules

This file discharges the `enough : ∀ i s, atTime (p.step m env) a i = .inr s → Supplied m s`
premise of `FirTalos.Linking.Linked.runs` (Count 3b) for every validated and adapted
module (`FirTalos.adapt source spell = .ok target`):

1. A lightweight stack-height typing judgment (`InstOk`, `ProgOk`, `FuncsOk`) on
   adapted Talos `Wasm.Program`s using `AtomicStackEffect` (abstracting atomic
   instruction execution to pure `(pops, pushes)` stack-height laws) and a `List Bool`
   of branch-target reachability flags matching `Adapter.LabelContext`.
2. Frame-stack and state invariants (`FramesOk`, `StateOk`) preserved by every
   `StructuredWasmStep m env` under `FuncsOk m` and `ImportResultsExact m env`,
   immediately implying `Linking.Supplied m state` (`StateOk.supplied`).
3. Full soundness of `FirTalos.instructions` / `FirTalos.function` / `FirTalos.adapt`
   against `Fir.Wasm.validateModule` (`adapted_funcsOk`), covering every
   `Fir.Wasm.Instruction` constructor (including all scalar, float, memory, conversion,
   and structured-control instructions).
4. Unconditional `resolvedImportResultsExact` for every `resolveHostsIn reuse source = .ok hosts`
   across both `.frontier` and `.lists guard` hosting modes and all external imports.
5. Top-level theorems covering BOTH function-body entry (`entryFrame` /
   `functionEntry`: `supplied_of_adapted_run`, `supplied_of_adapted_functionEntry`,
   `supplied_of_hosted_run`) AND synthetic top-level call entry
   (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`, matching `Observer.start`:
   `topCall_stateOk`, `supplied_of_adapted_topCall_reaches`,
   `supplied_of_adapted_topCall_run`, `supplied_of_ideal_topCall_run`,
   `supplied_of_hosted_topCall_run`), with zero extra hypotheses beyond
   `adapt` / `resolveHostsIn`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical)

/-! ## 6. Top-level `Linking.Supplied` theorems -/

/-- Starting in any function `f ∈ target.wasmModule.funcs` with empty operand stack
(`locals.values = []`) and empty frame stack satisfies `StateOk`. -/
theorem adapted_entry_stateOk {H : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule}
    {f : Wasm.Function} {store : Wasm.Store H} {locals : Wasm.Locals}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hMem : f ∈ target.wasmModule.funcs)
    (hEmpty : locals.values = []) :
    StateOk target.wasmModule f.results.length ⟨store, .running locals f.body, []⟩ := by
  obtain ⟨hOut, hBodyOk, hRetEq⟩ := adapted_funcsOk adapted f hMem
  exact .running (by simpa [hEmpty] using hBodyOk) (.nil hRetEq)

/-- Every state reached at any time `i` by `targetStepWithTerminal` from an entry
of an adapted module satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_run {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {f : Wasm.Function} {store : Wasm.Store H} {locals : Wasm.Locals}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hMem : f ∈ target.wasmModule.funcs)
    (hEmpty : locals.values = []) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        ⟨store, .running locals f.body, []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  fun i s hAt =>
    ((adapted_entry_stateOk adapted hMem hEmpty).atTime_targetStep
      (adapted_funcsOk adapted) hImportRes hEmitted i s hAt).supplied

/-- Specialized corollary for `StructuredWasmState.functionEntry`. -/
theorem supplied_of_adapted_functionEntry {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hMem : f ∈ target.wasmModule.funcs) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        (StructuredWasmState.functionEntry f store args) i = .inr s →
      Supplied target.wasmModule s :=
  supplied_of_adapted_run adapted hEmitted hImportRes hMem rfl

/-- Direct Count 3b discharge for `Linking.Linked.runs` (`enough`) on the concrete
hosted `returnMachine` starting from `entryFrame store f init`, with ZERO extra
hypotheses beyond `resolveHostsIn reuse art.symbolic = .ok hosts` and
`f ∈ art.adapted.wasmModule.funcs`. -/
theorem supplied_of_hosted_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {f : Wasm.Function} {store : Wasm.Store Host} {init : TargetInit}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hMem : f ∈ art.adapted.wasmModule.funcs) :
    ∀ i s,
      atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
        (entryFrame store f init) i = .inr s →
      Supplied art.adapted.wasmModule s :=
  supplied_of_adapted_run art.adaptedFromSource
    (fun {i} h => by cases i <;> simp [hostedAtomic] at h <;> trivial)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    hMem rfl

/-- The entry body's final stack has the declared height even when the
function returns no values. This is the height used by an outer call frame. -/
theorem halted_length_of_hosted_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {f : Wasm.Function} {store final : Wasm.Store Host} {init : TargetInit}
    {i : Nat} {vs : List Wasm.Value}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hMem : f ∈ art.adapted.wasmModule.funcs)
    (at_ : atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
      (entryFrame store f init) i = .inr ⟨final, .halted vs, []⟩) :
    f.results.length = vs.length := by
  have start := adapted_entry_stateOk (store := store) (locals := entryLocals f init)
    art.adaptedFromSource hMem rfl
  have valid := start.atTime_targetStep (adapted_funcsOk art.adaptedFromSource)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    (isAtomic := hostedAtomic) (fun {j} h => by cases j <;> simp [hostedAtomic] at h <;> trivial)
    i _ at_
  cases valid with
  | halted eq => exact eq

/-- Starting at a synthetic top-level call `⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`
(matching `Observer.start`) satisfies `StateOk` whenever `exp` resolves to a
defined function `f` with `f.numParams ≤ args.length`. -/
theorem topCall_stateOk {H : Type} {m : Wasm.Module}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (hNotImp : m.imports[exp]? = none)
    (hFunc : m.funcs[exp - m.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    StateOk m (args.length - f.numParams + f.results.length)
      ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ :=
  .running (.cons (.callFunc hNotImp hFunc hArgs) .nil) (.nil (fun _ eq => Option.some.inj eq))

/-- Every state reachable by `StructuredWasmStep` from a synthetic top-level
`.call exp` satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_topCall_reaches {H : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    {s : StructuredWasmState H}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length)
    (hReach : FiniteReaches (StructuredWasmStep target.wasmModule env)
      ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ s) :
    Supplied target.wasmModule s :=
  ((topCall_stateOk hNotImp hFunc hArgs).reaches
    (adapted_funcsOk adapted) hImportRes hReach).supplied

/-- Every state reached at any time `i` by `targetStepWithTerminal` from a
synthetic top-level `.call exp` satisfies `Linking.Supplied`. -/
theorem supplied_of_adapted_topCall_run {H E R : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {isAtomic : Wasm.Instruction → Bool}
    {trace : Wasm.Store H → Array E}
    {terminal : Wasm.Store H → List Wasm.Value → Behavior E R ExhaustionWitness}
    {classify : Nat → Wasm.Store H → Behavior E R ExhaustionWitness}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, isAtomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (targetStepWithTerminal isAtomic trace terminal classify target.wasmModule env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  fun i s hAt =>
    ((topCall_stateOk hNotImp hFunc hArgs).atTime_targetStep
      (adapted_funcsOk adapted) hImportRes hEmitted i s hAt).supplied

/-- Direct `Linking.Ideal` Count 3b discharge (`enough`) starting from a synthetic
top-level `.call exp` (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`),
matching `Linking.Linked.runs` verbatim. -/
theorem supplied_of_ideal_topCall_run {H E₀ R₀ : Type} {source : Fir.Wasm.Module}
    {spell : Name → String} {target : AdaptedModule} {env : Wasm.HostEnv H}
    {p : Ideal H E₀ R₀}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store H} {args : List Wasm.Value}
    (adapted : FirTalos.adapt source spell = .ok target)
    (hEmitted : ∀ {i}, p.atomic i = true → IsEmittedAtomicInstruction i)
    (hImportRes : ImportResultsExact target.wasmModule env)
    (hNotImp : target.wasmModule.imports[exp]? = none)
    (hFunc : target.wasmModule.funcs[exp - target.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (p.step target.wasmModule env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied target.wasmModule s :=
  supplied_of_adapted_topCall_run adapted hEmitted hImportRes hNotImp hFunc hArgs

/-- Direct hosted Count 3b discharge (`enough`) on `returnMachine` starting from
a synthetic top-level `.call exp` (`⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩`),
with ZERO extra hypotheses beyond `resolveHostsIn reuse art.symbolic = .ok hosts`
and the export call typing (`hNotImp`, `hFunc`, `hArgs`). -/
theorem supplied_of_hosted_topCall_run {reuse : FirTalos.Concrete.Hosting}
    {art : HostedArtifact} {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {exp : Nat} {f : Wasm.Function} {store : Wasm.Store Host} {args : List Wasm.Value}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hNotImp : art.adapted.wasmModule.imports[exp]? = none)
    (hFunc : art.adapted.wasmModule.funcs[exp - art.adapted.wasmModule.imports.length]? = some f)
    (hArgs : f.numParams ≤ args.length) :
    ∀ i s,
      atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env)
        ⟨store, .running ⟨[], [], args⟩ [.call exp], []⟩ i = .inr s →
      Supplied art.adapted.wasmModule s :=
  supplied_of_adapted_topCall_run art.adaptedFromSource
    (fun {i} h => by cases i <;> simp [hostedAtomic] at h <;> trivial)
    (resolvedImportResultsExact art.adaptedFromSource resolved)
    hNotImp hFunc hArgs

end FirTalos.Linking
