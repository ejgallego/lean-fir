import Fir.Compiler.LinkCoverage.PartialSource
import Fir.Compiler.LinkCoverage.DispatchLimit
import Fir.Compiler.LinkCoverage.DescriptorLimit

/-!
# Table ID overflows are actual compiler failures

At exactly 2^32 entries the last ID is still representable. Each theorem
below uses an actual ID of 2^32, so there is no off-by-one assumption about
the strict inequalities in the sufficient linking criterion.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal
open PartialRequirements

private def unused (_ : ByteArray) (_ : Name) : Option (Unit × Unit) := none

namespace DispatchLimit

theorem compile_overflow {n : Nat} (over : UInt32.size < n) :
    LinkFailure (program n) #[`main] := by
  obtain ⟨acc,sup⟩ := admission unused n
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup.1.1
  change Fir.Wasm.lower (program n) = .ok raw at low
  refine PartialRequirements.failure (m := source n) (entry := `main)
    (lookup := unused) acc sup ?_ low ?_ ?_
  · intro d hd attr ext
    change d ∈ (program n).decls at hd
    simp only [program, List.mem_toArray, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | ⟨i,_,rfl⟩ <;> cases ext
  · apply Plain.of_ops
    intro o ho
    rw [operations low] at ho
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp ho)
    exact ⟨(by intro h; cases h),by intro h; cases h⟩
  · intro ready
    obtain ⟨hit,_⟩ := index_failure low over
    obtain ⟨id,found,bound⟩ := (ready _ _ _ _ _ hit).target
    rw [index low over] at found
    cases Option.some.inj found
    exact (Nat.lt_irrefl _ bound)

theorem admitted_failure {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    {n : Nat} (over : UInt32.size < n) :
    Accepted (source n) `main ∧ (binaryBackend lookup).Supported (program n) #[`main] ∧
    ∃ e : Source.CompileError,
      compileBinaryArtifact (program n) #[`main] = .error (binaryReportError (ResidentPanicReport.Error.linker e)) ∧
      (binaryBackend lookup).compile (program n) #[`main] =
        .error (binaryReportError (ResidentPanicReport.Error.linker e)) :=
  ⟨(admission lookup n).1,(admission lookup n).2,(compile_overflow over).both lookup⟩

end DispatchLimit

namespace DescriptorLimit

theorem compile_overflow {n : Nat} (last : n + 1 = UInt32.size) :
    LinkFailure (program (n+1)) #[`main] := by
  obtain ⟨acc,sup⟩ := admission unused (n+1)
  obtain ⟨raw,low⟩ := lower_ok_of_validated sup.1.1
  refine PartialRequirements.failure (m := source (n+1)) (entry := `main)
    (lookup := unused) acc sup ?_ low ?_ ?_
  · intro d hd attr ext
    change d ∈ (program (n+1)).decls at hd
    simp only [program, List.mem_toArray, List.mem_cons, List.mem_map] at hd
    rcases hd with rfl | rfl | ⟨i,_,rfl⟩ <;> cases ext
  · apply Plain.of_ops
    intro o ho
    rw [operations low (Nat.le_of_eq last)] at ho
    simp only [List.mem_toArray, List.mem_cons, List.mem_map] at ho
    rcases ho with rfl | ⟨i,_,rfl⟩ <;> exact ⟨(by intro h; cases h),by intro h; cases h⟩
  · intro ready
    obtain ⟨hit,_⟩ := index_failure low last 0
    obtain ⟨id,found,bound⟩ := (ready _ _ _ _ _ hit).descriptor
    rw [index low (Nat.le_of_eq last) (Nat.lt_succ_self n)] at found
    cases Option.some.inj found
    exact Nat.not_lt_of_le (Nat.le_of_eq last.symm) bound

theorem admitted_failure {Export Abi : Type} (lookup : ByteArray → Name → Option (Export × Abi))
    {n : Nat} (last : n + 1 = UInt32.size) :
    Accepted (source (n+1)) `main ∧ (binaryBackend lookup).Supported (program (n+1)) #[`main] ∧
    ∃ e : Source.CompileError,
      compileBinaryArtifact (program (n+1)) #[`main] = .error (binaryReportError (ResidentPanicReport.Error.linker e)) ∧
      (binaryBackend lookup).compile (program (n+1)) #[`main] =
        .error (binaryReportError (ResidentPanicReport.Error.linker e)) :=
  ⟨(admission lookup (n+1)).1,(admission lookup (n+1)).2,(compile_overflow last).both lookup⟩

end DescriptorLimit

end Fir.Compiler.LinkCoverageGeneral
