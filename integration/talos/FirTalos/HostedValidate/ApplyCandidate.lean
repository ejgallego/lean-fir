module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.GeneralCoverage
import all Fir.Compiler.GeneralCoverage

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm
open private list_mapM_option_length from Fir.Compiler.GeneralCoverage

theorem applyArguments_size {expected kinds : Array AbiKind}
    {code : List Fir.Wasm.Instruction}
    (args : applyArguments expected = some (code, kinds)) :
    kinds.size = expected.size := by
  unfold applyArguments at args
  cases rows : expected.toList.zipIdx.mapM (fun (k,i) => applyArgument k i) with
  | none => simp [rows] at args
  | some pairs =>
    simp [rows] at args
    have len := list_mapM_option_length _ _ _ rows
    rw [← args.2]
    simpa using len

/-- The portion consumed before any recursive apply is a candidate of the
ordinary dispatch with just that prefix of the arguments. -/
theorem applyCandidate_mem {prog : ImpureProgram} {target : LCNF.Decl .impure}
    {pk kinds : Array AbiKind} {fixed taken : Nat}
    {code : List Fir.Wasm.Instruction} {declId closureId : FVarId} {resultKind : AbiKind}
    {base : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
    (hPK : declarationParameterKinds? prog target = some pk)
    (hArgs : applyArguments (pk.extract fixed (fixed + taken)) = some (code, kinds))
    (hTakenLe : fixed + taken ≤ pk.size) (hPos : 0 < taken)
    (hBase : compileClosureCandidateAt declId closureId resultKind code kinds target pk fixed =
      some base) :
    base ∈ compileClosureCandidatesForTarget prog declId closureId resultKind code kinds target := by
  have sz : kinds.size = taken := by
    rw [applyArguments_size hArgs, Array.size_extract, Nat.min_eq_left hTakenLe]
    omega
  have nonempty : kinds.isEmpty = false := by simp [Array.isEmpty, sz, Nat.ne_of_gt hPos]
  have le : kinds.size ≤ pk.size := by omega
  simp only [compileClosureCandidatesForTarget, hPK, nonempty, Nat.not_lt.mpr le,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_filterMap.mpr ⟨fixed, List.mem_range.mpr (by omega), hBase⟩

end FirTalos.HostedValidate
