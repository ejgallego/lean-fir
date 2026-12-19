import FirBlueprint.Targets.ObjectCaptureHost
import FirBlueprint.Targets.WarmApplication
import FirBlueprint.Targets.ObjectCaptureAddress
import FirBlueprint.Targets.ObjectTagOnly
import FirBlueprint.Targets.ObjectHostPath
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (a b : UInt64)

/-- The host state reaches the projection with its closure already consumed.
Its saved field still contains the original first word, even if the second
input is different. No premise about the target execution is needed. -/
theorem host_path (provider : ConcreteExternalImpl) (ha : a.toNat ≤ maxImmediatePayload) :
    let start := initialStore s.symbolic (s.physical s.symbolic) provider
    ∃ (live final : Wasm.Store Host) (addr : Word32),
      let w := (initialWitness s.symbolic.closureDispatch s.symbolic.closureDescriptors).bindClosure
        0 addr `project 2 #[.tobject]
      HostPath (.i32 (UInt32.ofNat (a.toNat * 2 + 1))) start live final (.i32 (UInt32.ofNat addr.value))
        (.i32 (UInt32.ofNat (a.toNat * 2 + 1))) ∧
      addr.value = heapBase ∧ live.host.runtime.heap.heapCursor = heapBase + 40 ∧
      w.locations.lookup? 0 = some addr ∧
      ExecutionState provider ((pair a b).liveHeap 1) live w 0 ∧
      ConcreteRuntimeRel final.host.runtime w (pair a b).consumed ∧
      ClosureMatchStoreFrame live final ∧
      final.host.runtime.heap.heapCursor = live.host.runtime.heap.heapCursor := by
  obtain ⟨live, addr, w, capture, state, rfl⟩ := s.capture_host provider a b ha
  obtain ⟨base, cursor, mapped, _⟩ := s.capture_address (word := addr)
    (provider := provider) (args := [.i32 (UInt32.ofNat (a.toNat * 2 + 1))]) (live := live) capture
  obtain ⟨final, x, miss, hit, proj, repr, consumed, frame, same⟩ :=
    warm_application (a := a) (b := b) state mapped
  have hx := ((s.physicalValueRel_boundClosure_tagged_iff addr false x a).mp repr).2
  subst x
  exact ⟨live, final, addr, ⟨capture, miss, hit, proj⟩, base, cursor, mapped, state,
    consumed.related, frame, same⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
