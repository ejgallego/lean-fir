module

public import FirTalos.Binary.RuntimeDecrementAdapt.DeletePair
public import FirTalos.Binary.RuntimeDecrementAdapt.Transport
public import FirTalos.Binary.RuntimeDecrementAdapt.VerifiedExit
public import FirTalos.Binary.RuntimeDecrementAdapt.NoFallFirst
public import FirTalos.HostedValidate.Artifact

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.RuntimeDecrementAdapt

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Wasm Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentRelease
open FirTalos.Renaming (Mod)
open FirTalos.Linking FirTalos.Linking.Headroom FirTalos.HostedValidate
open FirTalos.Binary.RuntimeDecrementBridge
open Fir.Wasm.Emit.TailCall (functionBodyFallsThrough)

private theorem noFall_binary {p : ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (compiled : compileBinaryArtifact p entries = .ok art) :
    ∀ f ∈ art.source.functions.toList, functionBodyFallsThrough f = false := by
  have low := compileBinaryArtifact_source compiled
  obtain ⟨raw, lower, _⟩ := Coverage.lowerWithTailCalls_preserves_module_tables low
  simp only [lowerWithTailCalls, lower, Except.mapError, Bind.bind, Except.bind] at low
  cases eq : TailCall.eliminateDirectSelfCalls raw true with
  | error e => rw [eq] at low; cases low
  | ok result =>
    rw [eq] at low
    simp only [pure, Except.pure, Except.ok.injEq] at low
    rw [← low, (FirTalos.TailCallRefinement.eliminateDirectSelfCalls_module_eq eq).2.2]
    intro g mem
    obtain ⟨f, h, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp mem)
    exact noFall_rewrite (TailCall.validateInput_of_eliminateDirectSelfCalls eq)
      (Array.mem_toList_iff.mpr h) (functionBodyFallsThrough_false_of_lower lower f (Array.mem_toList_iff.mpr h))

private def Ready (m : Mod) : Prop :=
  validateModule m = .ok () ∧ m.memory = none ∧
  (∀ f ∈ m.functions.toList, StrictFlow m f [] [] f.body []) ∧
  (∀ f ∈ m.functions.toList, functionBodyFallsThrough f = false)

private theorem Ready.front {m : Mod} (ready : Ready m)
    (runtime : RuntimeOnly m) (policy : ResidentLinker.Policy) :
    Ready (srcFrontBase policy m) := by
  unfold srcFrontBase
  split
  · obtain ⟨valid, mem, flows, exits⟩ := ready
    refine ⟨validateModule_specializeCheckedDecrements runtime valid, mem, ?_, ?_⟩
    · intro g hg
      apply transport_specialized runtime (Array.mem_toList_iff.mp hg)
      obtain ⟨f, h, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hg)
      exact specialized_body (flows f (Array.mem_toList_iff.mpr h))
    · intro g hg
      obtain ⟨f, h, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hg)
      exact noFall_specialize valid (Array.mem_toList_iff.mpr h) (exits f (Array.mem_toList_iff.mpr h))
  · exact ready

private theorem Ready.adapt {m : Mod} (ready : Ready m) (rewritten : Bool) :
    ∃ a, FirTalos.adapt (tailModule m rewritten) Fir.Wasm.Symbol.spelling = .ok a := by
  obtain ⟨valid, mem, flows, exits⟩ := ready
  cases rewritten with
  | false =>
    exact adapt_ok_of_validateModule_noMemory valid mem
      (fun _ _ h => Fir.Wasm.Symbol.spelling_inj h) (fun f hf => ⟨[], flows f hf⟩)
  | true =>
    obtain ⟨res, ok, eq, validOut⟩ := eliminateDirectSelfCalls_of_valid valid
    have same : tailModule m true = res.module := eq.symm
    rw [same]
    exact adapt_ok_of_validateModule_noMemory validOut (by rw [eq]; exact mem)
      (fun _ _ h => Fir.Wasm.Symbol.spelling_inj h)
      (fun f hf => ⟨[], strictFlow_of_tailCall valid ok flows exits f hf⟩)

/-- A checked binary with only runtime imports adapts before and after
the optional second self-tail transformation, including when a checked
decrement disappears. No hypothesis on the initializer table is needed. -/
theorem front_adaptations_of_checked_binary
    {mod : Spec.Module} {entries : Array Name} {art : BinaryArtifact}
    (policy : ResidentLinker.Policy)
    (compiled : compileBinaryArtifact mod.program entries = .ok art)
    (checked : Spec.checkModule .bits32 mod = true)
    (runtime : RuntimeOnly art.source) :
    (∃ a, FirTalos.adapt (srcFrontBase policy art.source) Fir.Wasm.Symbol.spelling = .ok a) ∧
    (∀ rewritten, ∃ a, FirTalos.adapt (postSource policy art.source rewritten)
      Fir.Wasm.Symbol.spelling = .ok a) := by
  have lowered := (FirTalos.Routed.compiled_inv compiled).2.2
  have ready : Ready art.source :=
    ⟨lowered.valid, lowered.memory, strictFlow_of_checked_binary compiled checked,
      noFall_binary compiled⟩
  have front := ready.front runtime policy
  exact ⟨front.adapt false, front.adapt⟩

end FirTalos.Binary.RuntimeDecrementAdapt
