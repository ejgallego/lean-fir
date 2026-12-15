import FirBlueprint.Targets.WarmRun
import FirBlueprint.Targets.WarmEntry
import FirBlueprint.Targets.WarmPreparation
import FirBlueprint.Targets.WarmInitial
import FirBlueprint.Targets.WarmCache
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

/-- From two arbitrary tags to a returned value. The embedding uses the
production encoder and may share equal inputs. All allocation, entry and
execution facts are consequences, including the exact fuel cutoffs. -/
theorem prepared_export :
    ∃ compiled, checkUnifiedCompilation s.source = .ok compiled ∧
    ∃ spec : ConcreteSupportedExport s.source s.ctx s.code compiled.symbolic s.callerRow
        compiled.target compiled.hosts "main",
      spec.sourceDeclaration = s.caller ∧ spec.sourceResultKind = kind s.taggedBinder ∧
      ∀ (share : Bool) (a b : UInt64),
      let start := initialStore compiled.symbolic compiled.target.wasmModule
      ∃ (heap : MemoryState) (x y : Word32) (w : RefinementWitness),
        let ax := Wasm.Value.i32 (UInt32.ofNat x.value)
        let bx := Wasm.Value.i32 (UInt32.ofNat y.value)
        let ready := replaceHeap start heap
        prepareTags start.host.runtime.heap share a b = .ok (heap, x, y) ∧
        heap.heapCursor = heapBase + inputBytes share a b ∧
        (x = y ↔ a = b ∧ (share = true ∨ a.toNat ≤ maxImmediatePayload)) ∧
        LCNFEntryCondition spec rejectExternals [] 40 {} (pair a b).parameters ready w [bx, ax] ∧
        (∀ impl fuel obs, runProgram fuel impl s.source `main (pair a b).args = .done obs ↔
          8 ≤ fuel ∧ obs = ReturnedObservation (pair a b).consumed (.object (.tagged b))) ∧
        ∃ (final : Wasm.Store Host) (addr : Word32),
          addr.value = heap.heapCursor ∧ DeadCellRel final.host.runtime.heap addr ∧
          final.host.runtime.heap.heapCursor = heapBase + inputBytes share a b + 40 ∧
          readTag final.host.runtime.heap x = .ok a ∧
          readTag final.host.runtime.heap y = .ok b ∧
          (∀ tail fuel, Wasm.run fuel compiled.target.wasmModule
            (compiled.symbolic.imports.size + 1) ready (bx :: ax :: tail) compiled.hosts.env =
              if fuel < 4 then .OutOfFuel else .Success (bx :: tail) final) ∧
          ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule
            "main" ready (bx :: ax :: tail)
            (fun store out => store = final ∧ out = bx :: tail ∧
              RefinedReturnPost (pair a b).consumed (.object (.tagged b)) spec.sourceResultKind
                tail store out) := by
  obtain ⟨compiled, checked, _⟩ := s.accepted
  obtain ⟨_, _, row, spec, _, decl, kindEq, _, rfl, rfl, entry⟩ := s.warm_entry_iff checked
  refine ⟨compiled, checked, spec, decl, kindEq, ?_⟩
  intro share a b
  have fit : heapBase + (inputBytes share a b + 40) ≤ wordModulus :=
    Nat.le_trans (Nat.add_le_add_left (input_cost share a b).1 _) (by decide)
  obtain ⟨initial, dispatch, descriptors, base, _, cache, aligned⟩ :=
    s.warm_initial checked rejectExternalImpl _ fit
  obtain ⟨heap, x, y, w, prep, cursor, same, ext, keep, ready, left, right⟩ :=
    prepare_tags share a b initial
  obtain ⟨cached, abi⟩ := warm_cache (heap := heap) cache aligned keep ext
  rw [base] at cursor
  refine ⟨heap, x, y, w, prep, cursor, same, ?_, fun impl fuel =>
    (s.source_result a b impl fuel).1, ?_⟩
  · apply (entry a b _ w _ _ rejectExternals).mpr
    refine ⟨left, right, ready, cached, abi, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ h
      contradiction
    · intro _ _ _ _ _ _ _ _ _ _ h
      contradiction
    · intro _ _ _ _ _ _ _ _ h
      contradiction
  obtain ⟨final, addr, found, whereAt, size, dead, _, ⟨u, ux, _, readX⟩,
      ⟨v, vy, _, readY⟩, post, run⟩ :=
    s.warm_run checked ready dispatch descriptors a b left right
  have convert (j k : Word32) (h : Wasm.Value.i32 (UInt32.ofNat j.value) =
      .i32 (UInt32.ofNat k.value)) : j = k := by
    simpa only [Word32.ofUInt32_ofNat_value] using
      congrArg Word32.ofUInt32 (Wasm.Value.i32.inj h)
  obtain rfl := convert x u ux
  obtain rfl := convert y v vy
  have runs := run compiled.hosts.env (fun _ _ => rfl)
  refine ⟨final, addr, whereAt, dead, size.trans (congrArg (· + 40) cursor),
    readX, readY, runs, ?_⟩
  intro tail
  refine ⟨_, found, 4, ?_⟩
  intro fuel enough
  have ran := runs tail fuel
  rw [ite_eq_right (Nat.not_lt.mpr enough)] at ran
  rw [kindEq]
  exact ⟨_, final, ran, rfl, rfl, post tail⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
