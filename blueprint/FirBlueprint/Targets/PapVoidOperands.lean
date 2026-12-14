import FirBlueprint.Targets.CompiledPap
import FirBlueprint.Targets.PapVoidEnv
import FirBlueprint.Targets.PapVoidFold
import FirBlueprint.Targets.PapVoidCompile

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension


/-- Captures supplied to void parameters can be ordinary variables when
they evaluate to the erased value. The real compiler canonicalizes their
physical lanes. This proof changes only the argument row used for
operand assembly, never the source program or the generated module. -/
theorem papOperands_void
    {context : Fir.Wasm.Context} {target : LCNF.Decl .impure}
    {env : Env} {fixed : Array (LCNF.Arg .impure)} {captures : Array Value}
    {argCode : List Fir.Wasm.Instruction} {fields : Array AbiKind}
    (values : ∀ pair ∈ (target.params.extract 0 fixed.size).toList.zip fixed.toList,
      checkedAbiKind? pair.1.type = .ok none → evalArg env pair.2 = .ok .erased)
    (compiled : compilePartialArguments context target fixed = .ok (argCode, fields))
    (evaluated : evalArgs env fixed = .ok captures) :
    PapOperands context target fixed env captures fields := by
  intro code actual success fits
  cases Except.ok.inj (compiled.symm.trans success)
  let ps := (target.params.extract 0 fixed.size).toList
  let normalized := (normalizePapArgs ps fixed.toList).toArray
  have length : ps.length = fixed.toList.length := by
    simp only [ps, Array.length_toList, Array.size_extract]
    omega
  have size : normalized.size = fixed.size := by
    simp [normalized, normalizePapArgs_length, length]
  have same : evalArgs env normalized = .ok captures := by
    simpa [normalized, evaluated] using papVoid_eval_normalize env ps fixed.toList length values
  have normalizedOk : compilePartialArguments context target normalized = .ok (argCode, fields) :=
    papVoid_compile_normalize compiled
  obtain ⟨params, checked, _, paramSize⟩ := papParameters_of_partial compiled
  refine ⟨rfl, normalized, papArguments_erasedSafe normalizedOk checked
    (by rw [size]; exact fits) paramSize ?_, same⟩
  rw [size]
  simpa only [normalized, List.toList_toArray] using papVoid_normalize_erased ps fixed.toList


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
