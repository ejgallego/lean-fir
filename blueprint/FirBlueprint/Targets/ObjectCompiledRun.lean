import FirBlueprint.Targets.ObjectAppliedPath
import FirBlueprint.Targets.ObjectPhysicalRun
import FirBlueprint.Targets.ObjectConsumedHeader
import FirBlueprint.Targets.ObjectConsumeFrame
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

variable (a b : UInt64)

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- The selected export executes with a sharp fuel cutoff. The one live
closure becomes a freed cell, even though its captured field was passed
to the projection. Hosts outside the four visited slots have no influence
on this invocation. -/
theorem compiled_run (ha : a.toNat ≤ maxImmediatePayload) (hb : b.toNat ≤ maxImmediatePayload)
    {compiled : UnifiedCompilation} (checked : checkUnifiedCompilation s.source = .ok compiled)
    (provider : ConcreteExternalImpl) :
    let m := compiled.target.wasmModule
    let start := initialStore compiled.symbolic m provider
    let result := Wasm.Value.i32 (UInt32.ofNat (b.toNat * 2 + 1))
    ∃ (final : Wasm.Store Host) (addr : Word32),
      m.findExport "main" = some (compiled.symbolic.imports.size + 1) ∧
      addr.value = heapBase ∧ final.host.runtime.heap.heapCursor = heapBase + 40 ∧
      DeadCellRel final.host.runtime.heap addr ∧
      final.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr) ∧
      readTag final.host.runtime.heap (Word32.encodeImmediate b.toNat hb) = .ok b ∧
      (∀ tail, RefinedReturnPost (pair a b).consumed (pair a b).answer (kind s.taggedBinder)
        tail final (result :: tail)) ∧
      ∀ (env : Wasm.HostEnv Host),
        (∀ i ∈ s.liveSlots, env.funcs[i]? = compiled.hosts.env.funcs[i]?) →
        ∀ tail fuel, Wasm.run fuel m (compiled.symbolic.imports.size + 1) start
          ((pair a b).inputs ++ tail) env =
          if fuel < 4 then .OutOfFuel else .Success (result :: tail) final := by
  obtain ⟨cl, found, sym, phys, _⟩ := s.accepted
  have eq : cl = compiled := Except.ok.inj (found.symm.trans checked)
  subst cl
  have resolved := (compilationEquations checked).2.2.2
  rw [sym] at resolved
  dsimp only
  rw [sym, phys]
  obtain ⟨live, final, addr, path, base, cursor, mapped, state, related, frame, same⟩ :=
    s.host_path a b provider ha
  have calls := s.numeric_path _ resolved path
  have consumed := consumed_executionState (a := a) (b := b) state frame same related
  obtain ⟨dead, released, _⟩ := consumed_closure_dead (a := a) (b := b) consumed mapped
  have post := fun tail => s.consumed_returnPost_of_executionState (a := a) hb tail consumed
  refine ⟨final, addr, s.physical_findExport_main, base, same.trans cursor, dead, released,
    (post []).2, fun tail => (post tail).1, ?_⟩
  intro env agree tail fuel
  exact s.physical_run _ (s.transfer_calls _ calls agree)
    (.i32 (UInt32.ofNat (b.toNat * 2 + 1))) tail fuel

/-- Compile once, then run either binder layout on any two encodable tags.
The result is related at the caller's effective ABI. No admission, target
execution or import-width premise is required. -/
theorem projection_returns :
    ∃ compiled, checkUnifiedCompilation s.source = .ok compiled ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      (∀ impl fuel obs, runProgram fuel impl s.source `main (pair a b).args = .done obs ↔
        8 ≤ fuel ∧ obs = ReturnedObservation (pair a b).consumed (.object (.tagged b))) ∧
      ∀ (provider : ConcreteExternalImpl) (tail : List Wasm.Value),
        ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
          (initialStore compiled.symbolic compiled.target.wasmModule provider)
          ((pair a b).inputs ++ tail)
          (fun final results =>
            RefinedReturnPost (pair a b).consumed (.object (.tagged b)) (kind s.taggedBinder)
              tail final results ∧
            results = .i32 (UInt32.ofNat (b.toNat * 2 + 1)) :: tail ∧
            final.host.runtime.heap.heapCursor = heapBase + 40 ∧
            ∃ addr : Word32, addr.value = heapBase ∧ DeadCellRel final.host.runtime.heap addr) := by
  obtain ⟨compiled, checked, _⟩ := s.accepted
  refine ⟨compiled, checked, ?_⟩
  intro a b ha hb
  refine ⟨fun impl fuel => (s.source_result a b impl fuel).1, ?_⟩
  intro provider tail
  obtain ⟨final, addr, found, base, cursor, dead, _, _, post, runs⟩ :=
    s.compiled_run a b ha hb checked provider
  refine ⟨_, found, 4, ?_⟩
  intro fuel enough
  have ran := runs compiled.hosts.env (fun _ _ => rfl) tail fuel
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ran
  exact ⟨_, final, ran, post tail, rfl, cursor, addr, base, dead⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
