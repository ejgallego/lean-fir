import FirBlueprint.Targets.PipelineSlots
import FirBlueprint.Targets.PipelineActualKinds
import FirBlueprint.Targets.PipelineValidateArgs
import FirBlueprint.Targets.PipelineArgNames
import FirBlueprint.Targets.ReturnSupport
import FirBlueprint.Targets.PapCompileInversion
import FirTalos.ConcreteCompilerCorrectness

set_option autoImplicit false
open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The current validation table and the compiled slots agree. Keep the
local kinds visible so the next argument row can refer to earlier binders. -/
structure CheckedLocals (program : Fir.LeanIR.ImpureProgram) (context : Fir.Wasm.Context)
    (result : AbiKind) (locals : LocalKinds) (code : LCNF.Code .impure) : Prop where
  /-- The residual source code is accepted at this local table. -/
  focus : ∃ joins facts sharing,
    ConcreteStructuredValidationFocus program joins locals (some result) facts sharing code
  /-- Each current local has the same compiled kind. -/
  agrees : ConcreteStructuredValidationLocalsAgree context locals
  /-- The remaining binders have slots in the same compiler context. -/
  residual : ConcreteResidualLocalAlignment context program code

namespace CheckedLocals

variable {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
  {result : AbiKind} {locals : LocalKinds} {tail : LCNF.Code .impure}

/-- Recover the initial local table from a supported function. -/
theorem entry {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction program context tail sm sf target hosts) :
    ∃ ls, addSupportedDeclarationParams? program spec.sourceDeclaration = some ls ∧
      CheckedLocals program context spec.sourceResultKind ls tail := by
  obtain ⟨ls, added, focus⟩ := supported_validation_focus
    (supportedDecl_of_lowerSupported spec.lowered spec.sourceDeclarationFound) spec.sourceDeclarationBody
  rw [spec.sourceResultSelected] at focus
  exact ⟨ls, added, ⟨⟨_, _, _, focus⟩, validated_entry_locals spec added, spec.residualLocalAlignment⟩⟩

/-- A reference count schedule changes neither the table nor the slots. -/
theorem counts {x : FVarId} {steps : List (Bool × Nat)}
    (h : CheckedLocals program context result locals (rcPrefix x steps tail)) :
    CheckedLocals program context result locals tail := by
  obtain ⟨joins, facts, sharing, focus⟩ := h.focus
  exact ⟨⟨joins, facts, sharing, focus_of_rcPrefix focus⟩, h.agrees,
    rcPrefix_alignment h.residual⟩

/-- A successful binding exposes the validated kind, its compiled
destination and the table for the continuation. -/
theorem step {decl : LCNF.LetDecl .impure}
    (h : CheckedLocals program context result locals (.let decl tail)) :
    ∃ kind, supportedLetDeclKind? program locals decl = some kind ∧
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind) ∧
      CheckedLocals program context result (insertLocal locals decl.fvarId kind) tail := by
  obtain ⟨_, _, _, focus⟩ := h.focus
  obtain ⟨kind, valid, rest⟩ := focus.let_eq
  have effective := supportedLetDeclKind?_effectiveLetValueKind valid
  have slot := h.residual.letHead effective
  exact ⟨kind, valid, slot,
    ⟨⟨_, _, _, rest⟩, ConcreteStructuredValidationLocalsAgree.insert h.agrees slot, h.residual.letContinuation effective⟩⟩

/-- Classify a partial application in the table before its binder,
then expose the extended table for the remaining code. -/
theorem capture {decl : LCNF.LetDecl .impure} {name : Name} {args : Array (LCNF.Arg .impure)}
    (h : CheckedLocals program context result locals (.let decl tail))
    (producer : decl.value = .pap name args) :
    ∃ kind, checkedAbiKind decl.type = .ok kind ∧
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind) ∧
      (∃ raw, args.mapM (supportedArgKind? locals) = some raw) ∧
      CheckedLocals program context result (insertLocal locals decl.fvarId kind) tail := by
  obtain ⟨kind, valid, slot, next⟩ := h.step
  obtain ⟨declared, supported⟩ := supportedLetDeclKind?_pap_inv producer valid
  exact ⟨kind, checkedAbiKind_of_abiValueKind? declared, slot,
    supportedPartialApply_mapM_supportedArgKind? supported, next⟩

/-- Every validated call compiles its argument row with the source kinds.
The row is classified before the call destination is added. -/
theorem call {decl : LCNF.LetDecl .impure} {x : FVarId} {args : Array (LCNF.Arg .impure)}
    (h : CheckedLocals program context result locals (.let decl tail))
    (applied : decl.value = .fvar x args) :
    ∃ kind code row, checkedAbiKind decl.type = .ok kind ∧
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, kind) ∧
      args.mapM (supportedArgKind? locals) = some row ∧
      compileArgs context args = .ok (code, row) ∧
      CheckedLocals program context result (insertLocal locals decl.fvarId kind) tail := by
  obtain ⟨kind, valid, slot, next⟩ := h.step
  obtain ⟨declared, supported⟩ := supportedLetDeclKind?_fvar_inv applied valid
  obtain ⟨row, found⟩ := supportedClosureCall_mapM_supportedArgKind? supported
  obtain ⟨code, compiled⟩ := ConcreteStructuredValidationLocalsAgree.compileArgs_of_supported h.agrees found
  exact ⟨kind, code, row, checkedAbiKind_of_abiValueKind? declared, slot, found, compiled, next⟩

end CheckedLocals

/-- The initial partial application determines its normalized capture
code and strict prefix bound, independently of the continuation. -/
theorem compiled_capture {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap : LCNF.LetDecl .impure}
    {fixed : Array (LCNF.Arg .impure)} {tail : LCNF.Code .impure}
    (spec : ConcreteSupportedFunction program context (.let pap tail) sm sf module hosts)
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target) :
    ∃ code fields, compilePartialArguments context target fixed = .ok (code, fields) ∧
      fixed.size < target.params.size := by
  obtain ⟨_, _, _, _, _, compiled, _⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq spec.bodyAdapted
  obtain ⟨callee, _, code, fields, found, _, fits, fixedCompiled, _⟩ :=
    papCompile_invert producer compiled
  cases Option.some.inj (targetFound.symm.trans found)
  exact ⟨code, fields, fixedCompiled, fits⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
