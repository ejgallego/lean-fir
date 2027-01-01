module

public import FirTalos.HostedReadControl

/-!
# Read-only correctness under the Tier 1 data guards

A failed projection, unbox or sharing test is a source data-shape fault.
It cannot produce a defined program failure or a visible event.
We use the contract's wrong-prefix case, preserving the independent
requirement that target exhaustion must be real.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open Fir.Compiler.Primitives

private theorem refines_empty_fault {out : TargetBehavior}
    {result : TargetResult → SourceResult → Prop}
    {cut : Array Observed → Nat → ExhaustionWitness → Prop}
    (ok : ∀ tr w ev, out ≠ .exhausted tr w ev) :
    Behavior.Refines Eq result cut out (.goesWrong #[] : SourceBehavior) := by
  cases out with
  | exhausted t z e => exact False.elim (ok t z e rfl)
  | _ => simp [Behavior.Refines, Behavior.MatchesWrongPrefix, TracePrefixRel, StreamPrefixRel]

variable {mod : Spec.Module} {entry : Name} {entries : Array Name}
  {oracle : Spec.ExternalOracle .bits32} {decl : Spec.Decl} {body : Spec.Code}
  {hosts : FirTalos.Concrete.ResolvedHosts} {ty : ImpureType} {count cost : Nat}

/-- Every accepted read-only entry with an immediate result meets the
contract in an arbitrary compiled module with resolved imports and no
initializer slots. No shape or spare-space assumption on inputs is needed. -/
theorem ReadBody.meetsContract
    (chain : ReadBody body count cost)
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    (accepted : Accepted mod entry) (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (found : mod.program.findDecl? entry = some decl)
    (regular : (mod.metaOf entry).initClass = .regular)
    (isCode : decl.value = .code body)
    (repr : ImpureType.ofExpr? decl.type = some ty) (lane : ImmediateReturn ty)
    (resolved : FirTalos.Concrete.resolveHosts art.artifact.symbolic = .ok hosts)
    (empty : art.artifact.symbolic.initializers = #[])
    (services : HostServices) (tgt : TargetOracle)
    (ordinary : OrdinaryTraps (services.trap tgt)) :
    MeetsContract (hostedModel services) art oracle tgt := by
  let tables := ClosureTables.ofModule art.artifact.symbolic
  apply (meets_contract_iff (H := HeapRel tables) (hostedModel services) art rfl oracle tgt).mpr
  have fits := fun {dst : TargetInit} =>
    chain.noExhaustion (init := dst) art accepted found regular isCode resolved empty
      services tgt ordinary
  refine ⟨⟨?_, ?_, ?_⟩,?_,?_⟩
  · intro src legal
    exact relatedStart_exists (fun h live => HeapRel.mapped h live) art src legal
  · intro src dst legal start
    obtain ⟨b,runs⟩ := (hostedModel services).total tgt art.artifact art.exportSymbol dst
    exact ⟨_,b,runs,rfl⟩
  · intro src dst legal start out run
    by_cases safe : NoLocalFault mod entry oracle src
    case neg =>
      unfold NoLocalFault at safe
      push Not at safe
      obtain ⟨n,fault⟩ := safe
      have wrong : SourceBehaves mod (Spec.stickyRcPolicy .bits32) oracle entry src
          (.goesWrong #[]) := by
        refine ⟨legal.trace,_,.finite fault,?_⟩
        simp [legal.trace, Spec.publicTrace]
      refine ⟨_,wrong,refines_empty_fault ?_⟩
      intro t z e eq
      subst out
      exact fits _ _ _ run
    obtain ⟨v,c,am,final,immediate,val,related,runs⟩ :=
      chain.behavior art accepted admissible found regular isCode repr lane resolved empty
        services tgt legal safe start
    obtain ⟨evidence⟩ := tier1Evidence_of_check (policy := Spec.stickyRcPolicy .bits32)
      accepted.1 legal.args legal.owned admissible
    have owned := owned_scalar_return evidence final rfl immediate
    rw [(runs out).mp run]
    refine ⟨_, source_of_owned_return legal.trace final owned, ?_, rfl, ?_⟩
    · simp [publicObservedTrace, legal.trace, Spec.publicTrace, TraceRel]
    · exact ResultRel.of_owned_return (init := dst) (out := dst.state) related.host
        (fun _ _ _ a => a) related.heap related.caches legal.caches owned val
  · intro src dst legal start _ tr w e exhausted
    exact fits _ _ _ exhausted
  · intro src dst legal start tr w e cut
    exact hostedModel.cut_real cut


end FirTalos.HostedSteps
