import FirBlueprint.Targets.PapFuelReturn
import FirBlueprint.Targets.PapFuelLocal

open FirTalos FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.Concrete
open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets


open Fir.LeanIR.InterpreterExamples PairProgram

/-- The actual two lowered entries differ only in their candidate chain.
Read the local projection budgets off those very rows. This equation
requires neither validation nor a host instance. -/
theorem resume_lowered_depths
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (fresh : `project ∉ extras.map Prod.fst) (cached : Array Name) :
    let prog := resumeFilteredProgram first steps extras
    let row := fun rows => { entryRow steps with
      body := [.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode steps ++ (compileClosureCandidateChain rows ++ [.localGet r]) ++
        [.localSet r, .localGet r, .ret] }
    let full := entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project]
    let small := projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]
    lowerDecl prog cached (entry steps) = .ok (some (row full)) ∧
    lowerDeclWithClosureCandidates prog cached (some (candidates prog)) (entry steps) =
      .ok (some (row small)) ∧
    projectionDepth `project 2 1 full = 2 * extras.length + 6 ∧
    projectionDepth `project 2 1 small = 4 := by
  have ne : ∀ e ∈ extras, e.1 ≠ `project :=
    fun e he eq => fresh (List.mem_map.mpr ⟨e, he, eq⟩)
  dsimp only
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [lowerDecl_entry_resumeFilteredProgram first steps extras fresh, resumeEntryRow,
      compileClosureDispatch_resumeFilteredProgram_unfiltered first steps extras ne _ rfl rfl]
  · rw [lowerDeclWithClosureCandidates_entry_resumeFilteredProgram first steps extras fresh,
      resumeEntryRow, compileClosureDispatch_resumeFilteredProgram_filtered first steps extras ne _ rfl rfl]
  · obtain ⟨rows, size, _, _, idx⟩ :=
      resumeFilteredProgram_unfiltered_prefix extras first steps ne
    rw [rows] at idx
    rw [projectionDepth, idx, List.length_append, size, List.length_singleton]
    omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
