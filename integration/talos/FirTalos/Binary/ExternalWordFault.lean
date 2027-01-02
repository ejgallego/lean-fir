module

public import FirTalos.Binary.ExternalArgumentBounds
public import FirTalos.Binary.ExternalGuardGrowth
public import FirTalos.Binary.LinkerFixedWidth
import all FirTalos.Binary.LinkerFixedWidth

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.LinkerFixedWidth

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.ExternalOracleBridge
open FirTalos.Linking
open private decodePhysicalLanes_not_runtime from FirTalos.Binary.LinkerFixedWidth

private theorem guardedTarget_not_exhausted (mod : Spec.Module) (check : ArgumentGuard)
    {decl : Name} (hPure : PureFixedWidthExt decl) (hPriv : (mod.metaOf decl).publicIO = false)
    (args : Array ConcreteValue) (mem : MemoryState) (world : Nat) (wit : ExhaustionWitness) :
    guardedTarget check (scalarExternalTarget mod) decl args mem world ≠ .exhausted wit := by
  by_cases pass : check decl args
  · have noEx := (withPublicHost_pureFixedWidth_reply mod
      (fun _ _ _ _ => .refuse "no public host") hPure hPriv args mem world).1 wit
    simpa [guardedTarget, scalarExternalTarget, pass] using noEx
  · simp [guardedTarget, pass]

private theorem guardedReply_not_exhausted (mod : Spec.Module) (check : ArgumentGuard)
    {decl : Name} (hPure : PureFixedWidthExt decl) (hPriv : (mod.metaOf decl).publicIO = false)
    (req : ConcreteExternalRequest) (nameEq : req.name = decl)
    (rt : ConcreteRuntimeState) (wit : ExhaustionWitness) :
    ExternalOracleReply (guardedTarget check (scalarExternalTarget mod)) req rt ≠ .exhausted wit := by
  simpa [ExternalOracleReply, nameEq] using
    guardedTarget_not_exhausted mod check hPure hPriv
      (req.args.map ConcreteValue.ofLaneValue) rt.heap rt.world wit

theorem hostedServices_guarded_pureFixedWidth_pureFollows (mod : Spec.Module)
    (check : ArgumentGuard) {decl : Name} {run : List Content → Option Content}
    (hPure : PureFixedWidthExt decl) (hPriv : (mod.metaOf decl).publicIO = false)
    (hTab : leafTable decl = some run) :
    PureFollows (hostedServices.externals
      (guardedTarget check (scalarExternalTarget mod))) decl run := by
  intro q rt a hName hNotPanic hCall
  have baseCall := call_of_guarded (check := check)
    (tgt := scalarExternalTarget mod) hCall
  exact hostedServices_pureFixedWidth_pureFollows mod
    (fun _ _ _ _ => .refuse "no public host") hPure hPriv hTab hName hNotPanic baseCall

theorem hostedServices_guarded_pureFixedWidth_readFault_of_scalarStore (mod : Spec.Module)
    (check : ArgumentGuard) {start g : Nat} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {op : ExternalOperation} {kind : AbiKind}
    (store : ScalarStore (guardedTarget check (scalarExternalTarget mod)) start g R ends)
    (hPure : PureFixedWidthExt op.name) (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false) :
    ReadFault R ends (externalFn op kind) := by
  intro a b args a' msg rel hTrap endAt
  have hExt := store.pinned rel
  have hEx := store.exhausted _ endAt
  simp only [externalFn, externalStep] at hTrap
  cases hLanes : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e =>
    rw [hLanes] at hTrap
    cases hTrap
    rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
    · simp only [Option.some.injEq] at hEq
      exact decodePhysicalLanes_not_runtime _ hLanes hEq
  | ok lanes =>
    rw [hLanes] at hTrap
    dsimp only at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    cases hCall : a.host.externals.call (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
    | error e =>
      rw [hCall] at hTrap
      cases hTrap
      rw [hExt] at hCall
      have hPC : (concreteExternalRequest op kind lanes.toArray).isPanicCore = false := hNotPanic
      simp only [hostedServices, hPC, Bool.false_eq_true, ↓reduceIte] at hCall
      cases hRep : ExternalOracleReply (guardedTarget check (scalarExternalTarget mod))
          (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
      | ok _ _ _ _ => rw [hRep] at hCall; cases hCall
      | refuse r =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | panic m =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | exhausted wit =>
        exact guardedReply_not_exhausted mod check hPure hPriv
          (concreteExternalRequest op kind lanes.toArray) rfl a.host.runtime wit hRep
    | ok resp =>
      rw [hCall] at hTrap
      simp only [bind, Except.bind, pure, Except.pure] at hTrap
      split at hTrap
      · cases hTrap
      · cases hTrap
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

end FirTalos.Binary.LinkerFixedWidth
