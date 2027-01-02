module

public import FirTalos.Binary.RuntimeDecrementBridge
public import FirTalos.Binary.RuntimeHeadroomTail
import all FirTalos.Binary.HostedInstanceRuns

/-!
# Cursor bounds across checked-decrement specialization

Each step on the specialized machine matches one or more source steps.
The matched stores have the same cursor. A finite source outcome under
the bound must be a return, which excludes the trap case of the match.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Headroom

open Lean Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.GenericTargetMachine
open Fir.Compiler Fir.Compiler.Contract
open FirTalos.Binary.Endless FirTalos.Binary.RuntimeDecrementBridge
open FirTalos.DecrementPass FirTalos.SilentRuns FirTalos.TailCallRefinement
open private same_atTime from FirTalos.Binary.HostedInstanceRuns

private theorem active_sameFallback
    {cache : CacheProjection} {fallback fallback' : Nat → Wasm.Store Host → HostedOutcome}
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {start : StructuredWasmState Host} {fns : Nat → Option Function} {f₀ : Function}
    {t : Nat} {fs : List Function}
    (active : Active fns m (returnMachine cache fallback m env) start f₀ t fs) :
    Active fns m (returnMachine cache fallback' m env) start f₀ t fs := by
  induction active with
  | start => exact .start
  | step active before after moves ih =>
    exact .step ih
      (same_atTime before (by intro k s h; cases h))
      (same_atTime after (by intro k s h; cases h)) moves

private theorem hostedClassify_not_terminates
    {tgt : TargetOracle} {n : Nat} {store : Wasm.Store Host}
    {trace : Array ConcreteExternalEvent} {world : Nat} {result : RawTargetResult} :
    classifyHeapTrap (viewEvents id) (hostedServices.trap tgt) n store ≠
      .terminates trace world result := by
  rcases classifyHeapTrap_cases (viewEvents id) (hostedServices.trap tgt) store with ordinary | ⟨witness, exhausted⟩
  · rw [ordinary n]
    exact hostedServices.failed tgt n store trace world result
  · rw [exhausted n]
    intro eq
    cases eq

private theorem behaviorMatch_bounded
    {tgt : TargetOracle} {post pre : HostedOutcome}
    (matched : BehaviorMatch (classifyHeapTrap (viewEvents id) (hostedServices.trap tgt)) post pre)
    (bounded : Bounded (.inl pre)) : Bounded (.inl post) := by
  rcases matched with rfl | ⟨nPost, nPre, store, postEq, preEq⟩
  · exact bounded
  · have preIsReturn : ∃ trace world result, pre = .terminates trace world result := by
      cases pre with
      | terminates trace world result => exact ⟨trace, world, result, rfl⟩
      | definedFail trace world failure => cases bounded
      | silentDiverges trace world => cases bounded
      | reacts events => cases bounded
      | goesWrong trace => cases bounded
      | exhausted trace world witness => cases bounded
    obtain ⟨trace, world, result, rfl⟩ := preIsReturn
    exact False.elim (hostedClassify_not_terminates (n := nPre) (store := store)
      (trace := trace) (world := world) (result := result) preEq.symm)

private theorem matched_bounded
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {start target : StructuredWasmState Host}
    {first second : SilentRuns.Step Host ConcreteExternalEvent RawTargetResult}
    {R : Nat → StructuredWasmState Host → StructuredWasmState Host → Prop}
    (matched : Matched first second start
      (BehaviorMatch (classifyHeapTrap (viewEvents id) fallback)) R)
    (initial : R 0 start target)
    (preBound : ∀ i, Bounded (atTime first start i))
    (endsBound : ∀ {post pre},
      BehaviorMatch (classifyHeapTrap (viewEvents id) fallback) post pre →
      Bounded (.inl pre) → Bounded (.inl post)) :
    ∀ i, Bounded (atTime second target i) := by
  have invariant : ∀ n,
      (∃ t a b, R t a b ∧ atTime first start t = .inr a ∧
        atTime second target n = .inr b) ∨
      (∃ outcome, atTime second target n = .inl outcome ∧ Bounded (.inl outcome)) := by
    intro n
    induction n with
    | zero =>
        exact Or.inl ⟨0, start, target, initial, by rw [atTime_zero], by rw [atTime_zero]⟩
    | succ n ih =>
        rcases ih with ⟨t, a, b, rel, preAt, postAt⟩ | ⟨outcome, postAt, bound⟩
        · obtain ⟨k, u, atU, _, stopped⟩ := matched.next rel
          rcases stopped with ⟨preOutcome, preEnd, postEnd⟩ |
            ⟨u', b', preNext, postNext, rel'⟩
          · obtain ⟨postOutcome, postStep, ends⟩ := postEnd n
            have postTerminal : atTime second target (n + 1) = .inl postOutcome := by
              rw [atTime_succ, postAt]
              exact postStep
            have preTerminal : atTime first start (t + k + 1) = .inl preOutcome := by
              rw [atTime_succ, atU]
              exact preEnd
            have preTerminalBound := preBound (t + k + 1)
            rw [preTerminal] at preTerminalBound
            exact Or.inr ⟨postOutcome, postTerminal, endsBound ends preTerminalBound⟩
          · have postState : atTime second target (n + 1) = .inr b' := by
              rw [atTime_succ, postAt]
              exact postNext n
            have preState : atTime first start (t + k + 1) = .inr u' := by
              rw [atTime_succ, atU]
              exact preNext
            exact Or.inl ⟨t + k + 1, u', b', rel', preState, postState⟩
        · rw [atTime_succ, postAt]
          exact Or.inr ⟨outcome, rfl, bound⟩
  intro n
  rcases invariant n with ⟨t, a, b, rel, preAt, postAt⟩ | ⟨outcome, postAt, bound⟩
  · have sourceBound := preBound t
    rw [preAt] at sourceBound
    obtain ⟨_, storeEq⟩ := matched.here rel
    rw [postAt]
    simpa [Bounded, storeEq] using sourceBound
  · rw [postAt]
    exact bound

/-- Transfer every cursor checkpoint across checked-decrement specialization.
The tagged-local premise uses a replay machine whose trap fallback is
`goesWrong`. A bounded run never reaches this fallback, so the same run
justifies each dropped decrement on the strict machine. -/
theorem decrement_bounded
    {m : Fir.Wasm.Module} {spell : Name → String}
    {pre post : AdaptedModule} {hosts hosts' : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {tgt : TargetOracle}
    {j : Nat} {f : Function} {w w' : Wasm.Function}
    {store : Wasm.Store Host} {init : TargetInit}
    (adapted : FirTalos.adapt m spell = .ok pre)
    (adapted' : FirTalos.adapt (DecrementPass.pass id m) spell = .ok post)
    (resolved : resolveHostsIn (.lists CallGuard.strict) m = .ok hosts)
    (resolved' : resolveHostsIn (.lists CallGuard.strict) (DecrementPass.pass id m) = .ok hosts')
    (empty : store.host.failure? = none)
    (hFnAt : m.functions[j]? = some f)
    (hWAt : pre.wasmModule.funcs[j]? = some w)
    (hW'At : post.wasmModule.funcs[j]? = some w')
    (kinds : TaggedKinds id m pre.wasmModule
      (returnMachine cache (fun _ a => .goesWrong a.host.runtime.trace)
        pre.wasmModule hosts.env)
      (entryFrame store w init) f)
    (preBound : ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) pre.wasmModule hosts.env)
      (entryFrame store w init) i)) :
    ∀ i, Bounded (atTime
      (returnMachine cache (hostedServices.trap tgt) post.wasmModule hosts'.env)
      (entryFrame store w' init) i) := by
  let start := entryFrame store w init
  let fallback : Nat → Wasm.Store Host → HostedOutcome := fun _ a => .goesWrong a.host.runtime.trace
  obtain ⟨out, run⟩ := HostedRuntimeLaws.resolvedHostedTraceRuns_total
    (terminal := readReturn cache)
    (classifyTrap := classifyHeapTrap (viewEvents id) (hostedServices.trap tgt))
    adapted resolved start
  have good : (match out with
    | .terminates .. | .silentDiverges .. | .reacts .. => True
    | _ => False) := by
    cases run with
    | @finite k _ h =>
      have fit := preBound k
      rw [h] at fit
      cases out <;> trivial
    | @infinite states _ path shown => cases out <;> trivial
  have safe : out.isSafe := by cases out <;> trivial
  have unused : ∀ i a, out ≠ hostedServices.trap tgt i a := by
    intro i a
    simp only [hostedServices]
    split <;> intro eq <;> subst out <;> exact good
  have replay := run_without_fallback (cache := cache) (fallback := hostedServices.trap tgt)
    (fallback' := fallback) run unused
  have wrongDrops : DropsHold (DecrementPass.rules m (DecrementPass.pass id m))
      (DecrementPass.source id m) pre.wasmModule hosts.env
      (returnMachine cache fallback pre.wasmModule hosts.env) start f :=
    tagged_drops_of_safe_strict (g := id) adapted resolved empty
      unsafeTrapFallback_goesWrong replay safe kinds
  have drops : DropsHold (DecrementPass.rules m (DecrementPass.pass id m))
      (DecrementPass.source id m) pre.wasmModule hosts.env
      (returnMachine cache (hostedServices.trap tgt) pre.wasmModule hosts.env) start f := by
    intro t s fn fs ls i k p now active at_ drop
    exact wrongDrops (same_atTime now (by intro n a eq; cases eq))
      (active_sameFallback active) at_ drop
  have refined : ∀ fn, DecrementPass.Refined fn (id fn) :=
    fun fn => DecrementPass.Refined.refl fn
  have L := adapted_linked_in (reuse := .lists CallGuard.strict) (g := id)
    refined adapted adapted' resolved resolved'
  have hSrc : DecrementPass.source id m j = some f := by
    simp [DecrementPass.source, hFnAt]
  obtain ⟨w0, w0', h0, h0', bodyCode⟩ := L.body hSrc
  rw [hWAt] at h0
  cases h0
  rw [hW'At] at h0'
  cases h0'
  have hLocals : entryLocals w' init = entryLocals w init := by
    simp only [entryLocals, Wasm.Function.toLocals, bodyCode.locals]
  have matched := DecrementPass.matched L drops
  have initial : DecrementPass.Now
      (DecrementPass.rules m (DecrementPass.pass id m))
      (DecrementPass.source id m) pre.wasmModule post.wasmModule
      hosts.env hosts'.env
      (returnMachine cache (hostedServices.trap tgt) pre.wasmModule hosts.env)
      start f 0 start (entryFrame store w' init) := by
    refine ⟨rfl, f, [], .start, rfl, ?_, .nil⟩
    change DecrementPass.Control (DecrementPass.rules m (DecrementPass.pass id m) f)
      pre.wasmModule post.wasmModule hosts.env hosts'.env store
      (.running (entryLocals w init) w.body)
      (.running (entryLocals w' init) w'.body)
    rw [hLocals]
    exact .running bodyCode.body
  exact matched_bounded matched initial preBound (fun h bound =>
    behaviorMatch_bounded h bound)

end FirTalos.Linking.Headroom
