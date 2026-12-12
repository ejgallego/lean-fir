import FirBlueprint.Targets.CapturedAffineExecutable
import FirBlueprint.Targets.NumericBodyDepth

/-! The captured affine body calls imports only. Its exact Talos
nesting requirement is independent of the two arguments. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ArrayExtension FirBlueprint.Targets.NumericBody
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

private def shallow (m : Wasm.Module) : Bool := Id.run do
  let some i := m.findExport (``sourceAffineNat).toString | return false
  if m.imports[i]?.isSome then return false
  let some f := m.funcs[i - m.imports.length]? | return false
  return singleDepth m f.body

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private def generated : {sym // lowerSupported capturedAffineNat = .ok sym} :=
  ⟨_, by conv_lhs => cbv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked {sym target hosts} (compiled : Compiles capturedAffineNat sym target hosts) :
    shallow target.wasmModule = true := by
  obtain ⟨lowered, valid, adapted, _⟩ := compiled
  cases Except.ok.inj (lowered.symm.trans generated.2)
  have ok : ((FirTalos.adapt generated.val).toOption.map
      (fun target => shallow target.wasmModule)) = some true := by
    simp only [FirTalos.adapt, valid, pure, Except.pure, Bind.bind, Except.bind]
    cbv
  rw [adapted] at ok
  exact Option.some.inj ok

private theorem depth {m : Wasm.Module} (ok : shallow m = true) :
    ∃ i f, m.findExport (``sourceAffineNat).toString = some i ∧
      m.imports[i]? = none ∧ m.funcs[i - m.imports.length]? = some f ∧
      singleDepth m f.body = true := by
  unfold shallow at ok
  cases found : m.findExport (``sourceAffineNat).toString with
  | none => simp [found] at ok
  | some i =>
    cases absent : m.imports[i]? with
    | some => simp [found, absent] at ok
    | none =>
      cases fn : m.funcs[i - m.imports.length]? with
      | none => simp [found, absent, fn] at ok
      | some f => exact ⟨_, _, rfl, absent, fn, by simpa [found, absent, fn] using ok⟩

theorem gas_eq {sym target hosts} (compiled : Compiles capturedAffineNat sym target hosts)
    (gas a b : Nat) :
    run? sym target hosts gas a b =
      if gas = 0 then none else run? sym target hosts 1 a b := by
  obtain ⟨i, f, found, absent, fn, flat⟩ := depth (checked compiled)
  have one := singleDepth_run absent fn flat
  simp only [run?, found, Bind.bind, Option.bind_some]
  cases gas with
  | zero =>
    simp only [ite_true, (one _ _ _ 0).2]
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, (one _ _ _ k).1]

/-- Compile a program and run the named affine export. Accept the program
as data so the executable can consume the reifier’s checked readback. -/
def evaluateNat? (program : Fir.LeanIR.ImpureProgram) (gas a b : Nat) : Option Nat := do
  let compiled ← (checkUnifiedCompilation program).toOption
  run? compiled.symbolic compiled.target compiled.hosts gas a b

theorem evaluateNat_eq (gas a b : Nat) (room : heapBase + totalBytes a b ≤ wordModulus) :
    evaluateNat? capturedAffineNat gas a b =
      if gas = 0 then none else some (sourceAffineNat a b) := by
  obtain ⟨sym, target, hosts, compiled, correct⟩ := arbitrary
  have check : checkUnifiedCompilation capturedAffineNat = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  simp only [evaluateNat?, check, Except.toOption, Bind.bind, Option.bind_some]
  obtain ⟨_, _, limit, _, _, _, exactRun⟩ :=
    correct a b room
  have large := (exactRun (limit + 1) _).mpr ⟨Nat.le_succ _, rfl⟩
  rw [gas_eq compiled, ite_eq_right (by omega)] at large
  rw [gas_eq compiled gas, large]

def evaluate? (program : Fir.LeanIR.ImpureProgram) (gas : Nat) (a b : UInt32) : Option Nat :=
  evaluateNat? program gas a.toNat b.toNat

/-- All input allocations and intermediate promotions fit. Exactly one
positive level of interpreter nesting is sufficient, including on the
largest operands. The mathematical output may exceed 32 bits. -/
theorem evaluate_eq (gas : Nat) (a b : UInt32) :
    evaluate? capturedAffineNat gas a b =
      if gas = 0 then none else some (sourceAffineNat a.toNat b.toNat) := by
  exact evaluateNat_eq gas a.toNat b.toNat
    (fits (Nat.le_of_lt_succ a.toNat_lt_size) (Nat.le_of_lt_succ b.toNat_lt_size))

theorem maximumInput : evaluate? capturedAffineNat 1 4294967295 4294967295 = some 12884901886 := by
  rw [evaluate_eq]
  decide +kernel

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
