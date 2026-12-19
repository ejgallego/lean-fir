import FirBlueprint.Targets.OriginCoverage
import FirTalos.ConcreteSourceValidation
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.PipelineFlow
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

theorem supported : WasmSupported q.source := by
  apply (wasmSupported_iff_closureFlowSafe_of_validateSupported
    (pair_validated q.first q.steps)).mpr
  apply projection_flow_program (target := project q.first) (pap := capture) (decl := applyPair)
    (fixed := #[.fvar u]) (args := #[.fvar p]) (steps := q.steps) rfl rfl rfl rfl rfl
  intro d mem code eq
  simp [program] at mem
  rcases mem with rfl | rfl
  · exact .inr ⟨_, (LCNF.DeclValue.code.inj eq).symm⟩
  · exact .inl (LCNF.DeclValue.code.inj eq).symm

private theorem no_capture_tail {fn : Name} (steps : List (Bool × Nat)) :
    ¬ PapSite fn (rcPrefix c steps (.let applyPair (.return r))) := by
  induction steps with
  | nil =>
    intro occurrence
    change PapSite fn (.let applyPair (.return r)) at occurrence
    cases occurrence with
    | here h => cases h
    | letTail h => cases h
  | cons step rest ih =>
    obtain ⟨inc, n⟩ := step
    intro occurrence
    cases inc
    · change PapSite fn (.dec c n true false none
        (rcPrefix c rest (.let applyPair (.return r)))) at occurrence
      cases occurrence with
      | dec inner => exact ih inner
    · change PapSite fn (.inc c n true false
        (rcPrefix c rest (.let applyPair (.return r)))) at occurrence
      cases occurrence with
      | inc inner => exact ih inner

/-- The selected names cover all partial applications exactly when they
include the actual callee. The caller itself need not be selected. -/
theorem coverage_iff (names : Array Name) :
    PapCoverage q.source (some names) ↔ `project ∈ names := by
  constructor
  · intro covers
    have entryMem : entry q.steps ∈ q.source.decls := by simp [source, program]
    have atHead : PapSite `project (body q.steps) := .here (args := #[.fvar u]) rfl
    exact Array.contains_iff_mem.mp (covers _ entryMem _ rfl _ atHead)
  · intro included d mem code eq fn occurrence
    simp [source, program] at mem
    rcases mem with rfl | rfl
    · change LCNF.DeclValue.code (.return _) = _ at eq
      cases eq
      cases occurrence
    · change LCNF.DeclValue.code (body q.steps) = _ at eq
      cases eq
      unfold body at occurrence
      cases occurrence with
      | here h =>
        have name : `project = fn := (LCNF.LetValue.pap.inj h).1
        subst fn
        exact Array.contains_iff_mem.mpr included
      | letTail tail => exact False.elim (no_capture_tail _ tail)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
