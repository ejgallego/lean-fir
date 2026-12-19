import FirBlueprint.Targets.PapCompileInversion
import FirBlueprint.Targets.ClosureCompiledSite
import FirBlueprint.Targets.RcImportTrace
import FirBlueprint.Targets.PipelineSlots
import FirTalos.ConcreteCompilerCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Recover both local reads and both compiled argument rows from the
adapted body, including every intervening reference-count import. -/
theorem projection_compiled_operands
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {target : LCNF.Decl .impure} {pap decl : LCNF.LetDecl .impure}
    {fixed args : Array (LCNF.Arg .impure)}
    {steps : List (Bool × Nat)} {k : LCNF.Code .impure}
    {papKind callKind : AbiKind}
    (spec : ConcreteSupportedFunction program context
      (.let pap (rcPrefix pap.fvarId steps (.let decl k))) sm sf module hosts)
    (producer : pap.value = .pap target.name fixed)
    (targetFound : context.program.findDecl? target.name = some target)
    (call : decl.value = .fvar pap.fvarId args)
    (nonempty : args.isEmpty = false)
    (papType : checkedAbiKind pap.type = .ok papKind)
    (callType : checkedAbiKind decl.type = .ok callKind) :
    ∃ fixedCode fields newCode newKinds,
      getLocal context pap.fvarId = .ok (.localGet pap.fvarId, papKind) ∧
      compilePartialArguments context target fixed = .ok (fixedCode, fields) ∧
      getLocal context decl.fvarId = .ok (.localGet decl.fvarId, callKind) ∧
      compileArgs context args = .ok (newCode, newKinds) ∧
      fixed.size < target.params.size := by
  obtain ⟨papSlot, callSlot, _⟩ := projection_generated_slots spec producer call papType callType
  obtain ⟨_, bodySource, _, bodyCode, _, papCompiled, bodyCompiled, _,
      bodyAdapted, _, _⟩ := FirTalos.Concrete.CodeAdapted.let_eq spec.bodyAdapted
  obtain ⟨callee, _, fixedCode, fields, lookupTarget, _, fixedLt,
      fixedCompiled, _⟩ := papCompile_invert producer papCompiled
  cases Option.some.inj (targetFound.symm.trans lookupTarget)
  obtain ⟨_, _, callBody, _, _, callBodyAdapted, _⟩ :=
    rcImport_trace (steps := steps) (k := .let decl k) spec papSlot ⟨bodySource, bodyCompiled, bodyAdapted⟩
  obtain ⟨_, _, _, _, _, callCompiled, _, _, _, _, _⟩ :=
    FirTalos.Concrete.CodeAdapted.let_eq callBodyAdapted
  obtain ⟨_, _, newCode, newKinds, _, _, newCompiled, _⟩ :=
    compileLetValue_fvar_invert call nonempty callCompiled
  exact ⟨fixedCode, fields, newCode, newKinds,
    papSlot, fixedCompiled, callSlot, newCompiled, fixedLt⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
