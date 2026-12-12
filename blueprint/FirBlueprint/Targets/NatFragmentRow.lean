import FirBlueprint.Targets.NatFragmentPreservation
import FirTalos.ConcreteSupportedPipeline

/-! The canonical Nat fragment has an exact effective result and a generated
context with the same object row at every let site. -/

open private straightLineResultKind? declaredParameterKinds? from Fir.Wasm.Lower
open private literalKind addKind from FirBlueprint.Targets.NatFragmentLowering

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}

private def Objects (locals : LocalKinds) : Prop :=
  ∀ row ∈ locals, row.2 = .tobject

private theorem Objects.insert {locals : LocalKinds} (ok : Objects locals) (id : FVarId) :
    Objects (insertLocal locals id .tobject) := by
  intro row mem
  rcases List.mem_cons.mp mem with rfl | old
  · rfl
  · exact ok row (List.mem_filter.mp old).1

private theorem Objects.read {locals : LocalKinds} {id : FVarId} {kind : AbiKind}
    (ok : Objects locals) (found : findLocalKind? locals id = some kind) :
    kind = .tobject := by
  induction locals with
  | nil => contradiction
  | cons row rest ih =>
    obtain ⟨var, ty⟩ := row
    rw [findLocalKind?] at found
    split at found
    · cases found
      exact ok _ (List.mem_cons_self ..)
    · exact ih (fun row mem => ok row (List.mem_cons_of_mem _ mem)) found

private theorem selectedObject (valid : SourceCode borrowed produced code)
    (typed : CanonicalTObjectCode code) {locals : LocalKinds}
    (ok : Objects locals) {kind : AbiKind}
    (selected : straightLineResultKind? locals code = some kind) :
    kind = .tobject := by
  induction valid generalizing locals with
  | ret => exact ok.read selected
  | literal value _ _ ih =>
    cases typed with
    | letBind ty rest =>
      rw [straightLineResultKind?, literalKind value ty] at selected
      exact ih rest (ok.insert _) selected
  | add value _ _ _ _ ih =>
    cases typed with
    | letBind ty rest =>
      rw [straightLineResultKind?, addKind value ty] at selected
      exact ih rest (ok.insert _) selected

theorem EntryProfile.resultKind (p : EntryProfile program entryName) :
    effectiveDeclarationResultKind? p.entry = some .tobject := by
  have params : declaredParameterKinds? p.entry =
      some (insertLocal (insertLocal [] p.left.fvarId .tobject) p.right.fvarId .tobject) := by
    simp [declaredParameterKinds?, p.entryParams, p.leftType, p.rightType, abiKind?_tobject]
  have ok : Objects [] := by simp [Objects]
  cases found : straightLineResultKind?
      (insertLocal (insertLocal [] p.left.fvarId .tobject) p.right.fvarId .tobject) p.code with
  | none => simp [effectiveDeclarationResultKind?, p.entryType, p.entryCode, abiKind?_tobject,
      params, found]
  | some k =>
    have eq := selectedObject p.sourceCode p.canonical ((ok.insert _).insert _) found
    subst k
    simp [effectiveDeclarationResultKind?, p.entryType, p.entryCode, abiKind?_tobject,
      params, found, AbiKind.refines]

theorem EntryProfile.generated (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (row : ConcreteGeneratedInternalDeclaration program p.entry ctx p.code sym fn target) :
    row.sourceResultKind = .tobject ∧ ctx.localKinds = p.bindings := by
  refine ⟨Option.some.inj (row.sourceResultSelected.symm.trans p.resultKind), ?_⟩
  obtain ⟨k, _, lowered⟩ := p.lowered
  have eq := Except.ok.inj (lower.symm.trans lowered)
  have found := row.sourceFunctionFound
  have mem := Array.mem_of_getElem? found
  rw [eq] at mem
  change fn ∈ #[p.symbolicFunction k] at mem
  simp at mem
  rw [row.localKindsExact, mem]
  simp [functionBindings, EntryProfile.symbolicFunction, objectRows]

end FirBlueprint.Targets.NatFragment
