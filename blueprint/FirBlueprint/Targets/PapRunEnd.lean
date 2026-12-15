import FirBlueprint.Targets.ScheduledHeader
import FirBlueprint.Targets.ScheduledStored
import FirBlueprint.Targets.ScheduledReadback

/-! Combined post-consumption end-state characterization for arbitrary
`PairProgram.Invocation` schedules without any import-width or compilation
premises.

Combines `consumed_header_cases`, `consumed_stored_capture`, and
`scheduled_readTag_readback` from an arbitrary post-consumption
`ExecutionState provider q.consumed final w' 0`, witness extension
`w.Extends w'`, and `.tobject` input/output witnesses. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram PairProgram.Invocation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Specialization of `PairProgram.Invocation.consumed_stored_capture` to an
explicit mapped address `addr` for location `0`. -/
theorem pap_consumed_stored_capture_at
    (q : PairProgram.Invocation) (shared : 1 < q.owners)
    {heap : MemoryState} {w' : RefinementWitness} {addr : Word32}
    (related : LiveHeapRel heap w' q.consumed)
    (mapped : w'.locations.lookup? 0 = some addr) :
    ∃ field : Word32,
      heap.memory.readWord32 (closureCaptureAddress addr.value 0) = .ok field ∧
      heap.memory.readUInt32 (addr.value + headerBytes) = .ok (UInt32.ofNat field.value) ∧
      heap.memory.readUInt32 (addr.value + headerBytes + 4) = .ok 0 ∧
      projectClosureCapture heap w'.closureDispatch w'.closureDescriptors
        addr `project 2 1 0 .tobject = .ok (.word32 field) ∧
      TaggedReferenceRel w' field q.a ∧
      (∀ flag : Bool,
        PhysicalValueRel w' (ObjectBoundary.Shape.kind flag)
          (.i32 (UInt32.ofNat field.value)) q.left) ∧
      readTag heap field = .ok q.a := by
  obtain ⟨addr', field, mapped', hWord, hLo, hHi, hProj, hTag, hPhys, hRead⟩ :=
    q.consumed_stored_capture shared related
  obtain rfl := Option.some.inj (mapped'.symm.trans mapped)
  exact ⟨field, hWord, hLo, hHi, hProj, hTag, hPhys, hRead⟩

/-- Combined end-state theorem at a mapped closure address `addr`, mirroring
`ScheduledExport.projection_prepared_returns` without any width or compilation
premises: yields exact `readTag` readback on both inputs and the returned word,
distinct-payload non-aliasing when `q.a ≠ q.b`, and the exact live/dead
closure header and stored-capture alternatives at `addr`. -/
theorem pap_run_end_state_at
    (q : PairProgram.Invocation)
    {provider : ConcreteExternalImpl} {final : Wasm.Store Host}
    {w w' : RefinementWitness} {addr : Word32}
    {lhs rhs out : Wasm.Value}
    (post : ExecutionState provider q.consumed final w' 0)
    (ext : w.Extends w')
    (mapped : w'.locations.lookup? 0 = some addr)
    (left : PhysicalValueRel w .tobject lhs q.left)
    (right : PhysicalValueRel w .tobject rhs q.right)
    (repr : PhysicalValueRel w' .tobject out q.answer) :
    let after := final.host.runtime.heap
    ∃ leftWord rightWord outWord : Word32,
      lhs = .i32 (UInt32.ofNat leftWord.value) ∧
      rhs = .i32 (UInt32.ofNat rightWord.value) ∧
      out = .i32 (UInt32.ofNat outWord.value) ∧
      readTag after leftWord = .ok q.a ∧
      readTag after rightWord = .ok q.b ∧
      readTag after outWord = .ok (if q.first then q.a else q.b) ∧
      (q.a ≠ q.b →
        outWord ≠ (if q.first then rightWord else leftWord) ∧
        out ≠ (if q.first then rhs else lhs)) ∧
      ((q.owners = 1 ∧
        DeadCellRel after addr ∧
        after.readLiveHeader addr = .error (.deadObject addr)) ∨
       (1 < q.owners ∧
        ∃ hdr field,
          after.readLiveHeader addr = .ok hdr ∧
          hdr.kind = .closure ∧
          hdr.live = true ∧
          hdr.persistent = false ∧
          hdr.refCount.toNat = q.owners - 1 ∧
          hdr.refCount = UInt32.ofNat (q.owners - 1) ∧
          after.memory.readWord32 (closureCaptureAddress addr.value 0) = .ok field ∧
          after.memory.readUInt32 (addr.value + headerBytes + 4) = .ok 0 ∧
          projectClosureCapture after w'.closureDispatch w'.closureDescriptors
            addr `project 2 1 0 .tobject = .ok (.word32 field) ∧
          readTag after field = .ok q.a)) := by
  dsimp only
  obtain ⟨leftWord, rightWord, outWord, hLhs, hRhs, hOut,
      hReadLeft, hReadRight, hReadOut, hDistinct⟩ :=
    q.scheduled_readTag_readback left right ext post.related.heap repr
  obtain ⟨addr', mapped', cases⟩ := q.consumed_header_cases post.related.heap
  obtain rfl := Option.some.inj (mapped'.symm.trans mapped)
  refine ⟨leftWord, rightWord, outWord, hLhs, hRhs, hOut,
    hReadLeft, hReadRight, hReadOut, hDistinct, ?_⟩
  rcases cases with ⟨hOne, hDead, hErr, _⟩ |
      ⟨hMore, hdr, _, hOk, hKind, hLive, hPers, hRcNat, hRcEq, _⟩
  · exact .inl ⟨hOne, hDead, hErr⟩
  · obtain ⟨field, hWord, _, hHi, hProj, _, _, hReadField⟩ :=
      pap_consumed_stored_capture_at q hMore post.related.heap mapped
    exact .inr ⟨hMore, hdr, field, hOk, hKind, hLive, hPers, hRcNat, hRcEq,
      hWord, hHi, hProj, hReadField⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
