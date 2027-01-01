module

public import FirTalos.ExportRoutingRefinement
public import FirTalos.TailCallRefinement

/-!
# Export routing followed by tail-call elimination

Translate the initial rows and the intermediate routed rows directly from
symbolic validation. Only the final artifact needs to pass Talos validation.
The protocol on the original rows and the final interpreter can simulate
each other. Their observations agree except for the indices of a trap,
where both machines must reach exactly the same store.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.TailCallRefinement

open Lean Fir.Wasm FirTalos.HostedSteps

theorem layout_of_checked (source : Fir.Wasm.Module) (spell : Name → String)
    (checked : validateModule source = .ok ()) :
    ∃ adapted : AdaptedModule, AdaptedLayout source spell adapted := by
  obtain ⟨functions, translated⟩ := functions_of_checked checked
  refine ⟨⟨adaptedWasmLayout source spell functions, adaptedSourceMap source⟩, ?_⟩
  exact ⟨functions, translated, rfl, rfl⟩

end FirTalos.TailCallRefinement

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.TailCall
open Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Correctness FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.GenericTargetMachine FirTalos.HostedTrace FirTalos.TailCallRefinement

theorem Tables.of_layout {m : Fir.Wasm.Module} {spell : Name → String} {a : AdaptedModule}
    (valid : validateModule m = .ok ()) (layout : AdaptedLayout m spell a) :
    Tables m a.wasmModule := by
  obtain ⟨_,rows,eq,_⟩ := layout
  rw [eq]
  exact ⟨valid,rfl,rows⟩

/-- Each side supplies a matching run for the other side. The last part
also relates arbitrary given runs, without a second determinism proof. -/
def MatchingRuns {α : Type} (matchOut : α → α → Prop) (post pre : α → Prop) : Prop :=
  (∀ b, post b → ∃ a, pre a ∧ matchOut b a) ∧
  (∀ a, pre a → ∃ b, post b ∧ matchOut b a) ∧
  (∀ b a, post b → pre a → matchOut b a)

private theorem stuck {α : Type} {r : α → α → Prop} {x : α} (refl : r x x) :
    MatchingRuns r (fun b => b = x) (fun a => a = x) := by
  exact ⟨fun _ e => ⟨x,rfl,e.symm ▸ refl⟩, fun _ e => ⟨x,rfl,by rw [e]; exact refl⟩,
    fun _ _ h k => by rw [h,k]; exact refl⟩

theorem MatchingRuns.map {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {post pre : α → Prop} (f : α → β) (map : ∀ b a, r b a → s (f b) (f a))
    (runs : MatchingRuns r post pre) :
    MatchingRuns s (fun b => ∃ x, post x ∧ b = f x) (fun a => ∃ y, pre y ∧ a = f y) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,h,rfl⟩
    obtain ⟨y,g,rel⟩ := runs.1 x h
    exact ⟨_,⟨y,g,rfl⟩,map x y rel⟩
  · rintro _ ⟨y,g,rfl⟩
    obtain ⟨x,h,rel⟩ := runs.2.1 y g
    exact ⟨_,⟨x,h,rfl⟩,map x y rel⟩
  · rintro _ _ ⟨x,h,rfl⟩ ⟨y,g,rfl⟩
    exact map x y (runs.2.2 x y h g)

/-- The trap policy can depend on the step count. In that case the entire
concrete state at the trap, including all events, still agrees. -/
def RawMatch (services : HostServices) (oracle : TargetOracle) (init : TargetInit) :
    RawTargetBehavior → RawTargetBehavior → Prop :=
  BehaviorMatch fun n (store : Wasm.Store Host) =>
    filterMapEvents (services.observe oracle) init.world
      (classifyHeapTrap (viewEvents id) (services.trap oracle) n store)

private theorem observe_match (services : HostServices) (oracle : TargetOracle)
    (init : TargetInit) (x y : HostedOutcome)
    (rel : BehaviorMatch (classifyHeapTrap (viewEvents id) (services.trap oracle)) x y) :
    RawMatch services oracle init
      (filterMapEvents (services.observe oracle) init.world x)
      (filterMapEvents (services.observe oracle) init.world y) := by
  rcases rel with rfl | ⟨n,k,s,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n,k,s,rfl,rfl⟩

variable {m n : Fir.Wasm.Module} {entries : Array Name} {res : Fir.Wasm.Emit.TailCall.Result}
  {pre : AdaptedModule} {after : HostedArtifact}

/-- Compare all outcomes from any selected definition, including a private
evaluator. A missing row or an unresolved host fails before both runs. -/
theorem route_tail_raw (reuse : FirTalos.Concrete.Hosting)
    (valid : validateModule m = .ok ())
    (routed : route m entries = .ok n)
    (elim : eliminateDirectSelfCalls n true = .ok res)
    (output : after.symbolic = res.module)
    (layout : AdaptedLayout m Fir.Wasm.Symbol.spelling pre)
    (services : HostServices) (oracle : TargetOracle) (symbol : HostedExport)
    (init : TargetInit) (store : Wasm.Store Host) (read : CacheProjection)
    (arity : ∀ f, n.functions[symbol.sourceIndex]? = some f → init.args.size = f.params.size) :
    MatchingRuns (RawMatch services oracle init)
      (rawAtIn reuse services oracle after symbol init store read)
      (protocolRawFromIn reuse (plan m entries) m pre.wasmModule symbol.sourceIndex
        services oracle init store read) := by
  obtain ⟨checked,_,_⟩ := eliminateDirectSelfCalls_module_eq elim
  obtain ⟨mid,rows⟩ := layout_of_checked n Fir.Wasm.Symbol.spelling checked
  have post : AdaptedLayout res.module Fir.Wasm.Symbol.spelling after.adapted := by
    rw [← output]
    exact layout_of_adapt after.adaptedFromSource
  have align := adapt_eliminateDirectSelfCalls_of_layout elim rows post
  have tables := Tables.of_layout checked rows
  have d := route_dispatch routed (Tables.of_layout valid layout) tables
  have hostsEq := (route_image valid routed).1.resolverIn reuse valid checked
  unfold rawAtIn protocolRawFromIn
  simp only [output, resolveHostsIn_eliminateDirectSelfCalls reuse elim, ← hostsEq, ← d.lookup]
  cases resolved : FirTalos.Concrete.resolveHostsIn reuse n with
  | error _ => exact stuck (Or.inl rfl)
  | ok hosts =>
    cases fn : n.functions[symbol.sourceIndex]? with
    | none =>
      have ge := Array.getElem?_eq_none_iff.mp fn
      have noneMid : mid.wasmModule.funcs[symbol.sourceIndex]? = none :=
        List.getElem?_eq_none (by rw [align.funcsLengthSrc]; exact ge)
      have nonePost : after.adapted.wasmModule.funcs[symbol.sourceIndex]? = none :=
        List.getElem?_eq_none (by rw [← align.funcsLengthEq,align.funcsLengthSrc]; exact ge)
      simp only [noneMid,nonePost]
      exact stuck (Or.inl rfl)
    | some f =>
      obtain ⟨beforeFn,afterFn,old,new,_⟩ := align.funcAligned symbol.sourceIndex f fn
      have sound : HostAritySound mid.wasmModule hosts.env :=
        resolvedHosts_aritySound_of_imports tables.imports resolved
      have length : (init.args.toList.map fun c => physicalOfLane c.toLaneValue).length =
          f.params.size := by simp [arity f fn]
      have runs := tailCall_traceRuns_match_of_layout elim rows post fn old new hosts.env sound
        hostedAtomic (hostedRestartAtomic _) (fun s => s.host.runtime.trace)
        (fun s => s.host.runtime.world) (readReturn read)
        (classifyHeapTrap (viewEvents id) (services.trap oracle)) store _ length
      simp only [old,new,← d.steps]
      exact MatchingRuns.map (filterMapEvents (services.observe oracle) init.world)
        (observe_match services oracle init) runs

end FirTalos.ExportRoutingRefinement
