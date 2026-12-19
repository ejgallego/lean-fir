import FirBlueprint.Targets.SourceFuel
import FirBlueprint.Targets.PhysicalWord
import FirBlueprint.Targets.PapPhysicalCheck
import FirBlueprint.Targets.PapPhysicalInitial
import FirBlueprint.Targets.PapRunExecution
import FirBlueprint.Targets.PapRunEnd
import FirBlueprint.Targets.PapRunSource

/-! A single filtered export for each selector and balanced schedule. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation ObjectBoundary.Shape

/-- Lower and adapt before choosing the two tags. The Talos interpreter
uses natural indices. This result makes no assertion about binary emission. -/
theorem filtered_projection_returns (first : Bool) (steps : List (Bool × Nat))
    {owners : Nat} (balance : rcBalance 1 steps = some owners) :
    let template : Invocation := ⟨first, steps, 0, 0, owners, balance⟩
    let m := pairModule template
    ∃ target hosts,
      Fir.Wasm.lowerSupportedWithClosureTargets template.source (targets template.source) = .ok m ∧
      FirTalos.adapt m = .ok target ∧
      resolveHosts m = .ok hosts ∧
      hosts.hosts.length = 4 + steps.eraseDups.length ∧
      target.wasmModule.findExport "main" = some (m.imports.size + 1) ∧
      ∀ a b : UInt64, let q : Invocation := ⟨first, steps, a, b, owners, balance⟩
      (∀ impl fuel obs, runProgram fuel impl q.source `main q.args {} = .done obs ↔
        steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
      (∀ impl fuel, (∃ s, runProgram fuel impl q.source `main q.args {} = .outOfFuel s) ↔
        fuel < steps.length + 8) ∧
      ∀ (provider : ConcreteExternalImpl) (share : Bool),
        let start := initialStore m target.wasmModule provider
        ∃ (heap : MemoryState) (x y addr : Word32) (final : Wasm.Store Host),
          let ready := replaceHeap start heap
          let ax := physicalOfLane (.word32 x)
          let bx := physicalOfLane (.word32 y)
          let out := if first then ax else bx
          let after := final.host.runtime.heap
          prepareTags start.host.runtime.heap share a b = .ok (heap, x, y) ∧
          (x = y ↔ a = b ∧ (share = true ∨ a.toNat ≤ maxImmediatePayload)) ∧
          addr.value = heapBase + inputBytes share a b ∧
          after.heapCursor = addr.value + 40 ∧
          (∃ app, final.host.closureApplication? = some app ∧
            ∃ lane, app.captures[0]? = some lane ∧ physicalOfLane lane = ax) ∧
          readTag after x = .ok a ∧ readTag after y = .ok b ∧
          ((owners = 1 ∧ after.readLiveHeader addr = .error (.deadObject addr)) ∨
            (1 < owners ∧ ∃ hdr, after.readLiveHeader addr = .ok hdr ∧
              hdr.kind = .closure ∧ hdr.refCount.toNat = owners - 1)) ∧
          (∀ tail, RefinedReturnPost q.consumed q.answer .tobject tail final (out :: tail)) ∧
          ∀ tail fuel, Wasm.run fuel target.wasmModule (m.imports.size + 1)
            ready (bx :: ax :: tail) hosts.env =
            if fuel < 4 then .OutOfFuel else .Success (out :: tail) final := by
  intro template m
  obtain ⟨_, target, hosts, lower, adapt, _, found, resolved, _, count, _⟩ :=
    filtered_accepted template
  refine ⟨target, hosts, lower, adapt, resolved, count, found, ?_⟩
  intro a b q
  refine ⟨fun impl _ _ => SourceFuel.result_iff (papRunSource_steps q impl)
      (papRunSource_terminal q impl),
    fun impl _ => SourceFuel.exhausted_exists_iff (papRunSource_steps q impl)
      (papRunSource_terminal q impl), ?_⟩
  intro provider share
  obtain ⟨i, target', _, _, adapt', same, _⟩ := filtered_accepted q
  have eq : target = target' := Except.ok.inj (adapt.symm.trans adapt')
  subst target'
  rw [same]
  obtain ⟨heap, x, y, w, prep, size, sharing, _, _, state, _, _, dispatch, desc,
    _, _, _, _, _, _, left, right, _⟩ :=
    filteredPhysical_prepareTags q (filteredBody q i) provider share
  obtain ⟨addr, final, w', base, cursor, consumed, ext, mapped, saved, repr, post, _, run⟩ :=
    filtered_run_ready q i resolved state dispatch desc left right
  obtain ⟨x', y', _, leftEq, rightEq, _, readX, readY, _, _, status⟩ :=
    pap_run_end_state_at q consumed ext mapped left right repr
  cases word32_of_i32_eq (x := x) leftEq
  cases word32_of_i32_eq (x := y) rightEq
  refine ⟨heap, x, y, addr, final, prep, sharing, base.trans size, cursor, saved,
    readX, readY, ?_, post, run⟩
  rcases status with ⟨last, _, dead⟩ | ⟨more, hdr, _, live, kind, _, _, refs, _⟩
  · exact .inl ⟨last, dead⟩
  · exact .inr ⟨more, hdr, live, kind, refs⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
