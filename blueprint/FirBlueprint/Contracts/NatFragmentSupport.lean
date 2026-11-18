import FirBlueprint.Contracts.NatFragment
import Fir.Wasm.WellFormed

/-!
# Production static safety of the finite Nat fragment

The independent source rules imply the production closure-flow and
reuse-capacity checks. These results do not assume representation annotations,
declaration support, compilation, or execution.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Contracts.NatFragment

/-- Straight-line natural literals and named additions cannot apply a closure,
regardless of the production shape information at the current point. -/
theorem SourceCode.closureFlowSafe
    {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code)
    (program : Fir.LeanIR.ImpureProgram) (shapes : ClosureShapes) :
    closureFlowSafeCode program shapes code = true := by
  induction valid generalizing shapes with
  | ret owned => simp
  | literal value fresh next ih =>
    rw [closureFlowSafeCode_let]
    simp [value, closureApplicationSafe, ih]
  | add value leftScoped rightScoped fresh next ih =>
    rw [closureFlowSafeCode_let]
    simp [value, closureApplicationSafe, ih]

/-- Neither source production uses or creates reuse tokens, so arbitrary
incoming reuse-capacity facts suffice for the whole body. -/
theorem SourceCode.reuseCapacitySafe
    {borrowed produced : Scope} {code : LCNF.Code .impure}
    (valid : SourceCode borrowed produced code) (facts : ReuseCapacityFacts) :
    reuseCapacitySafeCode facts code = true := by
  induction valid generalizing facts with
  | ret owned => simp [reuseCapacitySafeCode]
  | literal value fresh next ih =>
    simp [reuseCapacitySafeCode, reuseCapacityLetFacts?, value, ih]
  | add value leftScoped rightScoped fresh next ih =>
    simp [reuseCapacitySafeCode, reuseCapacityLetFacts?, value, ih]

/-- Entry syntax supplies both production body checks without annotation or
declaration-support assumptions. -/
theorem EntrySourceFragment.staticSafety
    {entry : LCNF.Decl .impure} (valid : EntrySourceFragment entry)
    (program : Fir.LeanIR.ImpureProgram) :
    match entry.value with
    | .code body => closureFlowSafeCode program [] body = true ∧
        reuseCapacitySafeCode [] body = true
    | .extern _ => False := by
  unfold EntrySourceFragment at valid
  split at valid
  · rename_i left right body params value
    rw [value]
    exact ⟨valid.2.2.2.closureFlowSafe program [], valid.2.2.2.reuseCapacitySafe []⟩
  · exact False.elim valid

private theorem SourcePair.declarationSafety
    {entry external : LCNF.Decl .impure} {entryName : Name}
    (valid : SourcePair entry external entryName) (program : Fir.LeanIR.ImpureProgram)
    (declaration : LCNF.Decl .impure) (member : declaration ∈ [entry, external]) :
    (match declaration.value with
     | .code body => closureFlowSafeCode program [] body
     | .extern _ => true) = true ∧
    (match declaration.value with
     | .code body => reuseCapacitySafeCode [] body
     | .extern _ => true) = true := by
  rcases valid with ⟨_, _, _, _, _, _, _, _, _, entryValid, externalValid⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have safety := entryValid.staticSafety program
    cases value : declaration.value with
    | code body => simpa only [value] using safety
    | extern data => simp only [value] at safety
  · split at externalValid
    · rename_i left right data params value
      simp only [value, and_self]
    · exact False.elim externalValid

/-- Both production whole-program checks follow from the finite source
closure, independently of annotations and production declaration support. -/
theorem SourceProgram.staticSafety
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (valid : SourceProgram program entryName) :
    closureFlowSafeProgram program = true ∧ reuseCapacitySafeProgram program = true := by
  have declarations : ∀ declaration ∈ program.decls,
      (match declaration.value with
       | .code body => closureFlowSafeCode program [] body
       | .extern _ => true) = true ∧
      (match declaration.value with
       | .code body => reuseCapacitySafeCode [] body
       | .extern _ => true) = true := by
    intro declaration member
    have listMember : declaration ∈ program.decls.toList := by simpa using member
    unfold SourceProgram at valid
    split at valid
    · rename_i first second decls
      rw [decls] at listMember
      rcases valid with pair | pair
      · exact pair.declarationSafety program declaration listMember
      · apply pair.declarationSafety program declaration
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listMember ⊢
        exact listMember.elim Or.inr Or.inl
    · exact False.elim valid
  constructor
  · exact (closureFlowSafeProgram_iff program).mpr fun declaration member =>
      (declarations declaration member).1
  · unfold reuseCapacitySafeProgram
    exact Array.all_eq_true'.mpr fun declaration member =>
      (declarations declaration member).2

theorem SourceProgram.closureFlowSafe
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (valid : SourceProgram program entryName) : closureFlowSafeProgram program = true :=
  valid.staticSafety.1

theorem SourceProgram.reuseCapacitySafe
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (valid : SourceProgram program entryName) : reuseCapacitySafeProgram program = true :=
  valid.staticSafety.2

/-- On this source fragment the remaining production support gate is exactly
declaration support; closure-flow and reuse-capacity evidence is derived. -/
theorem SourceProgram.wasmSupported_iff_supportedDecls
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (valid : SourceProgram program entryName) :
    WasmSupported program ↔ program.decls.all (supportedDecl program) = true := by
  simp only [WasmSupported, supportedProgram, valid.closureFlowSafe,
    valid.reuseCapacitySafe, Bool.and_true]

end FirBlueprint.Contracts.NatFragment
