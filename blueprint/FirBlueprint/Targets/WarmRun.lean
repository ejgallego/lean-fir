import FirBlueprint.Targets.WarmDistinct
import FirBlueprint.Targets.WarmCapture
import FirBlueprint.Targets.WarmCursor
import FirBlueprint.Targets.WarmApplication
import FirBlueprint.Targets.WarmPost
import FirBlueprint.Targets.ObjectPhysicalRun
import FirBlueprint.Targets.ObjectConsumedHeader
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- Any two represented tags work, including two large payloads sharing one
address. The saved field only needs to represent the capture. The result
is the exact second input word supplied by the caller. -/
theorem warm_run {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation s.source = .ok compiled)
    {provider : ConcreteExternalImpl} {start : Wasm.Store Host} {w : RefinementWitness}
    (state : ExecutionState provider {} start w 40)
    (dispatch : start.host.closureDispatch = #[`project, `main])
    (descriptors : start.host.closureDescriptors = #[#[.tobject]])
    (a b : UInt64) {ax bx : Wasm.Value}
    (left : PhysicalValueRel w .tobject ax (pair a b).left)
    (right : PhysicalValueRel w .tobject bx (.object (.tagged b))) :
    let m := compiled.target.wasmModule
    let cursor := start.host.runtime.heap.heapCursor
    ∃ (final : Wasm.Store Host) (addr : Word32),
      m.findExport "main" = some (compiled.symbolic.imports.size + 1) ∧
      addr.value = cursor ∧ final.host.runtime.heap.heapCursor = cursor + 40 ∧
      DeadCellRel final.host.runtime.heap addr ∧
      final.host.runtime.heap.readLiveHeader addr = .error (.deadObject addr) ∧
      (∃ word : Word32, ax = .i32 (UInt32.ofNat word.value) ∧
        word ≠ addr ∧ readTag final.host.runtime.heap word = .ok a) ∧
      (∃ word : Word32, bx = .i32 (UInt32.ofNat word.value) ∧
        word ≠ addr ∧ readTag final.host.runtime.heap word = .ok b) ∧
      (∀ tail, RefinedReturnPost (pair a b).consumed (.object (.tagged b)) (kind s.taggedBinder)
        tail final (bx :: tail)) ∧
      ∀ (env : Wasm.HostEnv Host),
        (∀ i ∈ s.liveSlots, env.funcs[i]? = compiled.hosts.env.funcs[i]?) →
        ∀ tail fuel, Wasm.run fuel m (compiled.symbolic.imports.size + 1) start
          (bx :: ax :: tail) env =
          if fuel < 4 then .OutOfFuel else .Success (bx :: tail) final := by
  obtain ⟨cl, found, sym, phys, _⟩ := s.accepted
  have eq : cl = compiled := Except.ok.inj (found.symm.trans checked)
  subst cl
  have resolved := (compilationEquations checked).2.2.2
  rw [sym] at resolved
  dsimp only
  rw [sym, phys]
  obtain ⟨live, addr, capture, allocated, ext⟩ :=
    warm_capture provider a b start w ax state dispatch descriptors left
  obtain ⟨base, cursor, mapped, _⟩ :=
    warm_cursor w (word := addr) state.related.heap.frontier capture
  obtain ⟨final, x, miss, hit, proj, _, consumed, _, same⟩ :=
    warm_application (a := a) (b := b) allocated mapped
  have path : HostPath ax start live final (.i32 (UInt32.ofNat addr.value)) x :=
    ⟨capture, miss, hit, proj⟩
  have calls := s.numeric_path _ resolved path
  obtain ⟨dead, released, _⟩ := consumed_closure_dead (a := a) (b := b) consumed mapped
  have post := fun tail => s.warm_post (a := a) (b := b) tail consumed
    (PhysicalValueRel.witnessExtension ext right)
  have retained (tag : UInt64) (v : Wasm.Value)
      (repr : PhysicalValueRel w .tobject v (.object (.tagged tag))) :
      ∃ word : Word32, v = .i32 (UInt32.ofNat word.value) ∧
        word ≠ addr ∧ readTag final.host.runtime.heap word = .ok tag := by
    have saved := PhysicalValueRel.witnessExtension ext repr
    obtain ⟨word, rfl, read⟩ :=
      physicalValueRel_tagged_readTag (flag := false) consumed.related.heap saved
    exact ⟨word, rfl, tagged_word_ne_mapped_location (flag := false)
      consumed.related.heap.witnessWellFormed mapped saved, read⟩
  refine ⟨final, addr, s.physical_findExport_main, base, same.trans cursor, dead, released,
    retained a ax left, retained b bx right, fun t => (post t).1, ?_⟩
  intro env agree tail fuel
  exact s.physical_run _ (s.transfer_calls _ calls agree) bx tail fuel

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
