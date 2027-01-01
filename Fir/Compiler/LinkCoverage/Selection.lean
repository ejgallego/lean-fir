import Fir.Compiler.LinkCoverage.SourceRefusal
import Fir.Compiler.LinkCoverage.ExternalFamily

/-! # Operation selection before and after the first plan -/

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open CoreCoverage

def Selectable (op : RuntimeOp) : Prop :=
  EligibleOp op ∧ Selected op ∧
    ∀ s k, op = .literal (.str s) k → ResidentLiteral.isStringLiteral op = true

def Surface (m : Fir.Wasm.Module) : Prop :=
  ∀ op ∈ m.runtimeOperations, Selectable op

theorem preparedSurface {m : Spec.Module} {entry : Name} {lowered : Fir.Wasm.Module}
    (acc : Accepted m entry) (sup : ValidatedProgram m.program)
    (tail : lowerWithTailCalls m.program = .ok lowered) :
    Surface (BinaryNames.prepare lowered) := by
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup
  have valid := validateModule_ok_of_validated sup (Coverage.accepted_program_names_unique acc) low
  have parts := (moduleShapeFacts_iff _).mp (ecValidateModuleParts valid).1
  have pre : Surface lowered := by
    rw [Coverage.lowerWithTailCalls_eq_of_valid low valid] at tail
    cases tail
    intro op mem
    have trace := traced_validated acc sup low op mem
    have fit := (operations_validated acc sup low op mem).2
    refine ⟨?_,?_,?_⟩
    · cases op with
      | literal v => cases v <;> first | exact True.intro | exact fit True.intro
      | _ => first | exact True.intro | exact fit True.intro
    · cases op with
      | literal => exact trace.2.1
      | closureProj => exact trace.1
      | _ => trivial
    · rintro s k rfl
      exact ((validateOperations_iff _ _).mp parts.rtOpsValid _ (Array.mem_toList_iff.mpr mem)).1
  unfold BinaryNames.prepare
  dsimp only
  split
  · exact pre
  intro op mem
  simp only [BinaryNames.rewrite, Array.mem_map] at mem
  obtain ⟨orig,mo,rfl⟩ := mem
  have h := pre orig mo
  cases orig <;> first | exact h | exact ⟨h.1,h.2.1,by intros; contradiction⟩

theorem classify {op : RuntimeOp} {m : Fir.Wasm.Module}
    (origin : CoreLinkableRuntimeOp op ∨ (Selectable op ∧ StringChecks m))
    (keep : plan1Keep 13 op = true)
    (nocache : ResidentCache.isCacheSet op = false) :
    (rsbRuntimeName? op).isSome = true ∨
    ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
    (ResidentLiteral.isStringLiteral op = true ∧
      ((ResidentLiteral.literalFunction 0 op).isOk = true ∨ StringChecks m)) := by
  suffices CoreLinkableRuntimeOp op ∨
      (ResidentLiteral.isStringLiteral op = true ∧ StringChecks m) by
    rcases this with ok | ⟨str, checks⟩
    · exact (coreOp_post_cacheSets_classify op ok keep nocache).imp_right fun r =>
        r.imp_right fun h => ⟨h.1,.inl h.2⟩
    · exact .inr (.inr ⟨str,.inr checks⟩)
  rcases origin with ok | ⟨⟨eligible,selected,str⟩,checks⟩
  · exact .inl ok
  cases op with
  | partialApply => simp [plan1Keep, ResidentClosureAllocation.isPartialApplication] at keep
  | closureMatches => simp [plan1Keep, ResidentRuntime.isClosureMatch] at keep
  | closureProj =>
    simp only [Selected] at selected
    simp [plan1Keep, selected] at keep
  | literal v =>
    cases v with
    | nat =>
      simp only [Selected] at selected
      simp [plan1Keep, selected] at keep
    | str => exact .inr ⟨str _ _ rfl,checks⟩
    | _ => exact .inl eligible
  | _ => exact .inl eligible

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
