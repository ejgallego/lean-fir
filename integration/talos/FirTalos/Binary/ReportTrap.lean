module

public import FirTalos.Binary.HostedAgrees
public import FirTalos.Binary.LinkedFault

/-! A trap can expose a sequence of reports. The trapping store determines
whether the decoder returns the entire sequence or a prefix with an
exhaustion witness. Every such witness is checked on the actual binary run. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless

variable {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
  {init : TargetInit} {tgt : TargetOracle} {exp : Nat} {raw : RawTargetBehavior}
  {observe : ConcreteExternalEvent → Option Observed} {g : Nat}
  {a : Store Host} {b : Store Unit}

/-- A reported exhaustion is valid because the run itself supplies the cut. -/
theorem validCut_of_binary_exhaustion {tr : Array Observed} {w : Nat} {e : ExhaustionWitness}
    (binary : binaryRuns tgt art exp init (.exhausted tr w e)) :
    binaryValidCut tgt art exp init tr w e := by
  unfold binaryRuns at binary
  unfold binaryValidCut
  split at binary
  · contradiction
  · exact binary

/-- At the trap, the source prefix must already be visible. A full
descriptor keeps the exact recorded prefix and its actual overflow cut. -/
theorem StoreView.reported_fault {trace : Array Observed} {k : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (view : StoreView (linkedReportFinish art.linked) g a b)
    (low : linkedReportFinish art.linked ≤ a.host.runtime.heap.heapCursor)
    (image : ReportImage (translated art.linked rows) observe b.mem.bytes a.host.runtime.trace)
    (events : a.host.runtime.trace.filterMap observe = trace)
    (trapped : raw = trappedBehavior (translated art.linked rows) init k b)
    (binary : binaryRuns tgt art exp init raw) :
    Behavior.MatchesWrongPrefix Eq (binaryValidCut tgt art exp init) raw trace := by
  obtain ⟨reports, overflow, read, pre, complete⟩ :=
    view.readReports low image (translatedReportDescriptor_bounds d).2.le
  rw [events] at pre complete
  unfold trappedBehavior at trapped
  rw [read] at trapped
  cases overflow with
  | true =>
    subst raw
    exact ⟨validCut_of_binary_exhaustion binary, .inl pre⟩
  | false =>
    have reverse : TracePrefixRel (fun s e => e = s) trace reports :=
      ⟨(complete rfl).symm.le, fun j h₁ h₂ => pre.2 j h₂ h₁⟩
    simp only [trapBehavior] at trapped
    split at trapped
    · subst raw
      exact ⟨validCut_of_binary_exhaustion binary, .inl pre⟩
    · subst raw
      exact reverse

/-- An explicit hosted trap reached after zero or more reports satisfies
the wrong-prefix clause on the decoded bytes. This handles both a full
report descriptor and earlier heap exhaustion. -/
theorem Linked.binary_unreachable
    {T : Table} {hosted : HostedArtifact}
    {env : HostEnv Host} {R : Store Host → Store Unit → Prop}
    {cache : CacheProjection} {fallback : Nat → Store Host → HostedOutcome}
    {s u : StructuredWasmState Host} {k : Nat} {locals : Locals} {rest : Program}
    (d : Decoded art.linked art.bytes rows decoded)
    (link : Linked T hosted.adapted.wasmModule (translated art.linked rows) env R
      (shows (observer (translated art.linked rows) (binarySlots art) init))
      (ReadableMarked (translated art.linked rows) g) HostedExhausted)
    (laws : (hostedIdeal cache fallback).Laws hosted.adapted.wasmModule env)
    (views : ∀ {a b}, R a b → ObserverView (translated art.linked rows) (binarySlots art)
      init observe cache (linkedReportFinish art.linked) g a b)
    (front : FrontierExport (translated art.linked rows) g)
    (fallbackUnsafe : UnsafeTrapFallback fallback)
    (entry : Related T hosted.adapted.wasmModule R s
      (Observer.start exp (binaryInitialStore (translated art.linked rows) (binarySlots art) init)
        (binaryEntryArgs init)))
    (enough : ∀ i < k, ∀ x, atTime (returnMachine cache fallback hosted.adapted.wasmModule env)
      s i = .inr x → Supplied hosted.adapted.wasmModule x)
    (reached : atTime (returnMachine cache fallback hosted.adapted.wasmModule env)
      s k = .inr u)
    (fault : u.control = .running locals (.unreachable :: rest))
    (binary : binaryRuns tgt art exp init raw) :
    Behavior.MatchesWrongPrefix Eq (binaryValidCut tgt art exp init) raw
      (u.store.host.runtime.trace.filterMap observe) := by
  have high := (translatedReportDescriptor_bounds d).2.le
  have agree := hostedAgrees views front high fallbackUnsafe
    (m := hosted.adapted.wasmModule) (env := env)
  have projected : atTime (((hostedIdeal cache fallback).project observe init.world).step
      hosted.adapted.wasmModule env) s k = .inr u := by
    rw [Ideal.project_atTime]
    change atTime ((hostedIdeal cache fallback).step hosted.adapted.wasmModule env) s k = .inr u
      at reached
    rw [reached]
    rfl
  have steps := (binaryRuns_eq_translated d tgt exp init raw).mp binary
  rcases link.unreachable laws.project agree (translated_emitted d) entry (Observer.start_fits ..)
      (fun i lt x at_ => enough i lt x (by
        rw [Ideal.project_atTime] at at_
        cases eq : atTime ((hostedIdeal cache fallback).step hosted.adapted.wasmModule env)
          s i <;> rw [eq] at at_ <;> cases at_
        exact eq)) projected fault steps with
    ⟨b, j, rel, last⟩ | ⟨tr, w, e, rfl, pre⟩
  · have view := views rel
    exact view.store.reported_fault d view.low view.reports rfl last binary
  · exact ⟨validCut_of_binary_exhaustion binary, .inl pre⟩

end FirTalos.Linking
