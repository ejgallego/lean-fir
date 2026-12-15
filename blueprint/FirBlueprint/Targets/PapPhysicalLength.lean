import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PairPhysicalLength
import Batteries.Tactic.OpenPrivate

/-! Exact physical Wasm AST instruction-count formulas for `filteredBody` across
arbitrary reference-count schedules, and quantitative comparison against the
unfiltered entry body `ScheduleIndices.body`.

Throughout this file we measure static Wasm AST instruction counts — distinguishing
the top-level instruction list length (`List.length`) from the total recursive
static AST instruction count (`Wasm.Program.allInstrs.length`) — rather than
binary-encoded byte length.

Removing the unreachable `` `main `` closure-dispatch candidate eliminates a
nested two-arm dispatch block inside the `` `project `` dispatch `if`'s `else`
arm. Consequently, across every schedule `q.steps`:
* top-level instruction list length is unchanged (`10 + 2 * q.steps.length`),
* recursive static AST instruction count drops by an exact constant `14`
  (from `36 + 2 * q.steps.length` to `22 + 2 * q.steps.length`), and
* the adapted physical import list in `filteredPhysical` drops by an exact
  constant `4` (from `8 + q.steps.eraseDups.length` to
  `4 + q.steps.eraseDups.length`). -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open private numericTape from FirBlueprint.Targets.CoreFragmentAcceptance
open private allInstrs_append countTape_length countTape_allInstrs_length
  dispatchBranchTape_length dispatchBranchTape_allInstrs_length
  from FirBlueprint.Targets.PairPhysicalLength

private theorem pairDispatchTape_length
    (projMatch0 projPartial projMatch1 projField projDecl : Nat) :
    (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl).length = 4 := by
  unfold pairDispatchTape
  rw [List.length_append, dispatchBranchTape_length]
  rfl

private theorem pairDispatchTape_allInstrs_length
    (projMatch0 projPartial projMatch1 projField projDecl : Nat) :
    (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl).allInstrs.length = 16 := by
  unfold pairDispatchTape
  rw [allInstrs_append, List.length_append, dispatchBranchTape_allInstrs_length]
  have hUnreach :
      (_root_.Wasm.Program.allInstrs [_root_.Wasm.Instruction.unreachable]).length = 1 := by
    rw [numericTape]
    rfl
  have hGet3 :
      (_root_.Wasm.Program.allInstrs [_root_.Wasm.Instruction.localGet 3]).length = 1 := by
    rw [numericTape]
    rfl
  rw [hUnreach, hGet3]

/-- Exact top-level Wasm AST instruction list length of `filteredBody q i`
(distinct from recursive AST instruction count and binary byte length):
3 capture instructions + `2 * q.steps.length` count instructions +
4 top-level `pairDispatchTape` instructions + 3 return-tail instructions. -/
theorem filteredBody_length (q : Invocation) (i : ScheduleIndices q) :
    (filteredBody q i).length = 10 + 2 * q.steps.length := by
  unfold filteredBody
  simp only [List.length_append, countTape_length, pairDispatchTape_length,
    List.length_cons, List.length_nil]
  have hCounts : i.counts.length = q.steps.length := i.paired.length_eq.symm
  rw [hCounts]
  omega

/-- Exact recursive static Wasm AST instruction count `(filteredBody q i).allInstrs.length`
(distinct from binary byte length), accounting for the single retained `` `project ``
two-arm closure-dispatch block (`14` static instructions, plus `1` `unreachable`
fallback and `1` post-dispatch `localGet 3`, totaling `16` static instructions
for `pairDispatchTape`):
3 capture instructions + `2 * q.steps.length` count instructions +
16 static dispatch instructions + 3 return-tail instructions. -/
theorem filteredBody_allInstrs_length (q : Invocation) (i : ScheduleIndices q) :
    (filteredBody q i).allInstrs.length = 22 + 2 * q.steps.length := by
  unfold filteredBody
  rw [allInstrs_append, allInstrs_append, allInstrs_append]
  simp only [List.length_append, countTape_allInstrs_length, pairDispatchTape_allInstrs_length]
  have hCapture :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localGet 0, .call i.projPartial, .localSet 2]).length = 3 := by
    rw [numericTape]
    rfl
  have hTail :
      (_root_.Wasm.Program.allInstrs
        [_root_.Wasm.Instruction.localSet 3, .localGet 3, .ret]).length = 3 := by
    rw [numericTape]
    rfl
  have hCounts : i.counts.length = q.steps.length := i.paired.length_eq.symm
  rw [hCapture, hTail, hCounts]
  omega

/-- Filtering leaves the top-level Wasm AST instruction list length unchanged across
all schedules `q.steps`, because the eliminated `` `main `` dispatch block was
nested inside the `else` branch of the `` `project `` dispatch `if`. -/
theorem filteredBody_length_eq_body_length (q : Invocation) (i : ScheduleIndices q) :
    (filteredBody q i).length = i.body.length := by
  rw [filteredBody_length, i.body_length]

/-- Exact constant recursive static Wasm AST instruction-count gap between the
unfiltered entry body `i.body` and `filteredBody q i` across all schedules
`q.steps`: filtering eliminates exactly the `14` static AST instructions of the
nested `` `main `` two-arm closure-dispatch block. -/
theorem body_allInstrs_length_eq_filteredBody_add (q : Invocation) (i : ScheduleIndices q) :
    i.body.allInstrs.length = (filteredBody q i).allInstrs.length + 14 := by
  rw [i.body_allInstrs_length, filteredBody_allInstrs_length]
  omega

/-- Combined quantitative comparison between the filtered physical module
`filteredPhysical q (filteredBody q i)` and the ordinary physical module
`q.physicalModule i.body` for arbitrary schedules `q.steps` (measuring static
Wasm AST instruction counts and adapted import counts, not binary byte length):
* unchanged top-level entry instruction list length,
* exact `14`-instruction static AST reduction in `allInstrs.length`, and
* exact `4`-import reduction in physical adapted imports. -/
theorem filteredPhysical_quantitative_reduction (q : Invocation) (i : ScheduleIndices q) :
    (filteredBody q i).length = i.body.length ∧
      i.body.allInstrs.length = (filteredBody q i).allInstrs.length + 14 ∧
      (filteredBody q i).allInstrs.length < i.body.allInstrs.length ∧
      (q.physicalModule i.body).imports.length =
        (filteredPhysical q (filteredBody q i)).imports.length + 4 ∧
      (filteredPhysical q (filteredBody q i)).imports.length <
        (q.physicalModule i.body).imports.length := by
  have hOrigImp : (q.physicalModule i.body).imports.length = 8 + q.steps.eraseDups.length := by
    simp only [physicalModule, List.length_map, Array.length_toList, q.imports_size_eq]
  have hFiltImp :
      (filteredPhysical q (filteredBody q i)).imports.length = 4 + q.steps.eraseDups.length := by
    simpa [filteredPhysical] using pairModule_adaptedImports_length_eq q
  refine ⟨filteredBody_length_eq_body_length q i,
    body_allInstrs_length_eq_filteredBody_add q i,
    ?_, ?_, ?_⟩
  · rw [body_allInstrs_length_eq_filteredBody_add]
    omega
  · omega
  · omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
