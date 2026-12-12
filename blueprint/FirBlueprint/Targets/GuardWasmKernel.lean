import FirBlueprint.Targets.UnifiedFailureExamples
import FirBlueprint.Targets.UnifiedReuseClosureExtension

/-! Concrete outcomes of diagnostic examples at the production Wasm export. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples
open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
set_option cbv.maxSteps 2000000

def start (symbolic : Fir.Wasm.Module) (wasm : Wasm.Module) : Wasm.Store Host :=
  replaceHeap (initialStore symbolic wasm unifiedProvider)
    { memory := Array.replicate (heapBase + 128) 0 }

private def message (failure : HostFailure) : String :=
  s!"FIR concrete host failure: {repr failure}"

attribute [local cbv_opaque] message FirTalos.Concrete.trap
@[local cbv_eval] private theorem trap_eq (st : Wasm.Store Host) (failure : HostFailure) :
    FirTalos.Concrete.trap st failure =
      .Trap { st with host := {st.host with failure? := some failure} } (message failure) := rfl

private def generated (test : Scenario) :
    { sym : Fir.Wasm.Module // lowerSupported (program test) = .ok sym } := by
  cases test <;> exact ⟨_, by conv_lhs => cbv⟩

private theorem valid (test : Scenario) : validateModule (generated test).1 = .ok () := by
  obtain ⟨_, _, _, _, _, _, _, lower, valid, _⟩ :=
    unifiedCompilerAcceptance_sourceOnly (admitted test)
  rw [Except.ok.inj ((generated test).2.symm.trans lower)]
  exact valid

def input : UInt64 := 4294967299

def charged : Scenario → Nat
  | .unbox | .increment => 40
  | .get => 72
  | .push => 80

def fault : Scenario → Option HostFailure
  | .unbox => none
  | .increment | .get =>
    some (.runtime (.target (.memory (.headerValueOverflow "reference count" UInt32.size))))
  | .push => some (.runtime (.source (.runtime .expectedObject)))

def Expected (test : Scenario) : Wasm.Result Host → Prop
  | .Success values after =>
    test = .unbox ∧ values = [.i64 input] ∧ after.host.failure? = none ∧
      after.host.runtime.heap.heapCursor = heapBase + charged test
  | .Trap after _ =>
    test ≠ .unbox ∧ after.host.failure? = fault test ∧
      after.host.runtime.heap.heapCursor = heapBase + charged test
  | _ => False

private def checkRun (test : Scenario) : Prop :=
  match checkUnifiedCompilation (program test) with
  | .error _ => False
  | .ok compiled =>
    let wasm := compiled.target.wasmModule
    let before := start compiled.symbolic wasm
    match wasm.findExport entry.toString with
    | none => False
    | some i =>
      Expected test (Wasm.run 64 wasm i before [.i64 input] compiled.hosts.env)

attribute [local cbv_opaque] Wasm.runTail Wasm.execOne Wasm.run Wasm.exec
  Wasm.Mem.empty LinearMemory.withPages
attribute [local cbv_eval] Wasm.run.eq_1 Wasm.exec.eq_1 Wasm.exec.eq_2 Wasm.execOne.eq_def

private theorem checkedRun (test : Scenario) : checkRun test := by
  simp only [checkRun, checkUnifiedCompilation, (generated test).2, FirTalos.adapt,
    resolveHosts, valid, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases test <;> cbv
  · exact ⟨rfl, trivial⟩
  all_goals simp

theorem computed (test : Scenario) :
    ∃ compiled i,
      checkUnifiedCompilation (program test) = .ok compiled ∧
      compiled.target.wasmModule.findExport entry.toString = some i ∧
      Expected test (Wasm.run 64 compiled.target.wasmModule i
        (start compiled.symbolic compiled.target.wasmModule) [.i64 input] compiled.hosts.env) := by
  have check := checkedRun test
  unfold checkRun at check
  split at check
  · contradiction
  · rename_i compiled ok
    dsimp only at check
    split at check
    · contradiction
    · exact ⟨_, _, ok, ‹_ = some _›, check⟩

end FirBlueprint.Targets.UnifiedFragment.Diagnostic.Examples
