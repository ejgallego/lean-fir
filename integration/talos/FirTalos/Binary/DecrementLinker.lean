module

public import FirTalos.Binary.DecrementResolve
public import Fir.Wasm.Emit.ResidentCallSite
import all Fir.Wasm.Emit.ResidentCallSite

/-!
# Leaving out decrements: the passes of the linker

`rawAt_linker` is the result for the first two passes of `linkModule`. The first
pass only makes kinds of locals more precise (`refined_locals`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.HostedSteps Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Emit.ResidentCallSite (RefinementState.function)
open Fir.Wasm.Emit.ResidentCallSite (RefinementState refineFunctionLocalsOnce)

theorem Refined.trans {f g h : Function} (a : Refined f g) (b : Refined g h) : Refined f h :=
  ⟨b.name.trans a.name, b.params.trans a.params, b.results.trans a.results, b.body.trans a.body,
    b.locals.trans a.locals⟩

theorem refines_type {a b : AbiKind} (h : a.refines b = true) : a.valueType = b.valueType := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem refined_once (rewrites : Array ResidentCallSite.Rewrite) (s : RefinementState) :
    Refined (RefinementState.function s) (RefinementState.function (refineFunctionLocalsOnce rewrites s)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp only [refineFunctionLocalsOnce, Array.toList_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  split
  · next kind first =>
    split
    · have mem := Array.mem_of_getElem? first
      rw [Array.mem_filterMap] at mem
      obtain ⟨_, _, ok⟩ := mem
      split at ok
      · next yes =>
        cases ok
        simp only [Bool.and_eq_true] at yes
        rw [refines_type yes.2]
      · cases ok
    · rfl
  · rfl

theorem refined_loop (rewrites : Array ResidentCallSite.Rewrite) (n : Nat) (s : RefinementState) :
    Refined (RefinementState.function s) (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rewrites n s)) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact refined_once rewrites s
    · exact (refined_once rewrites s).trans (ih _)

/-- The first pass changes kinds of locals, and neither code nor Wasm types. -/
theorem refined_locals (rewrites : Array ResidentCallSite.Rewrite) (f : Function) :
    Refined f (ResidentCallSite.refineFunctionLocals rewrites f) := by
  have start : ∀ n s, RefinementState.function s = f →
      Refined f (RefinementState.function (ResidentCallSite.refineFunctionLocals.loop rewrites n s)) :=
    fun n s e => e ▸ refined_loop rewrites n s
  unfold ResidentCallSite.refineFunctionLocals
  exact start _ _ rfl

variable {services : HostServices} {oracle : TargetOracle} {before after : HostedArtifact}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {symbol : HostedExport} {init : TargetInit} {store : Wasm.Store Host} {read : CacheProjection}

/-- As `rawAt_pass_resolved`. The hosts after the pass exist. -/
theorem rawAt_pass {g : Function → Function} (refined : ∀ f, Refined f (g f))
    (passed : after.symbolic = pass g before.symbolic)
    (resolved : FirTalos.Concrete.resolveHosts before.symbolic = .ok hosts)
    (empty : store.host.failure? = none)
    (tagged : ∀ {f w}, before.symbolic.functions[symbol.sourceIndex]? = some f →
      before.adapted.wasmModule.funcs[symbol.sourceIndex]? = some w →
      TaggedKinds g before.symbolic before.adapted.wasmModule
        (returnMachine read (services.trap oracle) before.adapted.wasmModule hosts.env) (entryFrame store w init) (g f))
    {new old : RawTargetBehavior} (run : rawAt services oracle after symbol init store read new)
    (run' : rawAt services oracle before symbol init store read old) :
    new = old ∨ ∃ n k st,
      new = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) n st) ∧
      old = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) k st) := by
  have adapted' := after.adaptedFromSource
  rw [passed] at adapted'
  obtain ⟨hosts', resolved'⟩ := pass_resolves (fun f => (refined f).body) before.adaptedFromSource adapted' resolved
  rw [← passed] at resolved'
  exact rawAt_pass_resolved refined passed resolved resolved' empty tagged run run'

/-- The module after the first two passes of `linkModule`, for any rewrites. -/
def linkerModule (rewrites : Array ResidentCallSite.Rewrite) (m : Module) : Module :=
  ResidentRelease.specializeCheckedDecrements
    { m with functions := m.functions.map (ResidentCallSite.refineFunctionLocals rewrites) }

/-- Hosted runs do not change in the first two passes of the linker, except for the
number of steps before a trap. The kinds in the premises are the refined ones. -/
theorem rawAt_linker (rewrites : Array ResidentCallSite.Rewrite)
    (passed : after.symbolic = linkerModule rewrites before.symbolic)
    (resolved : FirTalos.Concrete.resolveHosts before.symbolic = .ok hosts)
    (empty : store.host.failure? = none)
    (tagged : ∀ {f w}, before.symbolic.functions[symbol.sourceIndex]? = some f →
      before.adapted.wasmModule.funcs[symbol.sourceIndex]? = some w →
      TaggedKinds (ResidentCallSite.refineFunctionLocals rewrites) before.symbolic before.adapted.wasmModule
        (returnMachine read (services.trap oracle) before.adapted.wasmModule hosts.env) (entryFrame store w init)
        (ResidentCallSite.refineFunctionLocals rewrites f))
    {new old : RawTargetBehavior} (run : rawAt services oracle after symbol init store read new)
    (run' : rawAt services oracle before symbol init store read old) :
    new = old ∨ ∃ n k st,
      new = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) n st) ∧
      old = filterMapEvents (services.observe oracle) init.world
        (classifyHeapTrap (viewEvents id) (services.trap oracle) k st) :=
  rawAt_pass (refined_locals rewrites) passed resolved empty tagged run run'

end FirTalos.DecrementPass
