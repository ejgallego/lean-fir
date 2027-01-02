module

public import FirTalos.Binary.ExternalNameFinish
public import FirTalos.Binary.ExternalWordRow
public import FirTalos.Binary.ExternalNameAllocation
public import FirTalos.Binary.ExternalNameArithmetic
public import FirTalos.Binary.ExternalNameArrays
public import FirTalos.Binary.ExternalNameCache
public import FirTalos.Binary.ExternalNameHash
public import FirTalos.Binary.ExternalNameMutation
public import FirTalos.Binary.ExternalNameNumbers
public import FirTalos.Binary.ExternalNameRead
public import FirTalos.Binary.ExternalNameShift
public import FirTalos.Binary.ExternalNameStrings
public import FirTalos.Binary.ExternalNameWords
import all Fir.LeanIR.FloatPrimitives

/-!
# The closed application policy preserves hierarchical external names

The common prefix can omit singleton operations. Every remaining step
introduces only flat names, whereas primitive word names are hierarchical.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary

open Lean (Name)
open Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Linker
open Fir.Wasm.Emit.ResidentLinker (applyStep)

theorem ExternalWords.WordRow.not_flat {n : Name} {ts : List ScalarType} {r : ScalarType}
    (row : ExternalWords.WordRow n ts r) : ¬ ExternalNames.Flat n := by
  rintro ⟨s, rfl⟩
  have miss : FloatPrimitives.find? (.str .anonymous s) = none := by
    apply List.find?_eq_none.mpr
    intro op _
    rw [beq_iff_eq]
    cases op <;> intro eq <;> cases eq
  have empty : leafTable (.str .anonymous s) = none := by
    unfold leafTable
    rw [miss]
    rfl
  cases row with
  | unary _ table | binary _ table => rw [empty] at table; cases table

namespace ExternalNames

theorem tail : StepGrows .directSelfTailCallsAvailable := by
  intro m out ok
  unfold applyStep at ok
  dsimp only at ok
  obtain ⟨r, first, last⟩ := bind_ok ok
  cases last
  have rewritten := CompiledAbi.mapError_ok first
  have mapped : r.module.functions = m.functions.map fun f => (TailCall.rewriteFunction f).1 := by
    unfold TailCall.eliminateDirectSelfCalls at rewritten
    cases rewritten
    exact Fir.Compiler.Coverage.tailCall_fold_function_table m.functions
  rw [mapped]
  exact (Growth.refl _).map _ tail_name

set_option maxHeartbeats 1200000 in
theorem closed_steps (art : BinaryArtifact) (entries : Array Name)
    (s : ResidentLinker.Step) (mem : s ∈ (artifactFrontPolicy art entries).steps.toList) :
    StepGrows s := by
  change s ∈ (ResidentLinker.availableCommonSteps (BinaryNames.prepare art.source) ++
    ResidentLinker.closedApplicationFamilySteps).toList at mem
  rcases Array.mem_append.mp (Array.mem_toList_iff.mp mem) with common | family
  · have present := (Array.mem_filter.mp common).1
    simp [ResidentLinker.commonSteps] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · intro m; unfold applyStep; exact HelperExports.transform_post (getTag m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (isShared m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (getObjTagNatAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (readProjections m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (allocator m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (closureProjections m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (closureMatches m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (constructors m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (immediateNaturals m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (partialApplications m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (setters m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (increments m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (releases m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (tagSetters m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (cacheSets m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (scalarBoxesAvailable m)
  · simp [ResidentLinker.closedApplicationFamilySteps] at family
    rcases family with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · intro m; unfold applyStep; exact HelperExports.transform_post (numeric_available m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (big_numeric m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (natArithmeticAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (fixedWidthAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (floatAvailable m)
    · exact arraysTrustedAvailable
    · exact byteArraysTrustedAvailable
    · intro m; unfold applyStep; exact HelperExports.transform_post (natModAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (natShiftAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (platformAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (usizeAvailable m)
    · intro m; unfold applyStep; exact HelperExports.transform_post (stringOperationsAvailable m)
    · exact hashAvailable
    · exact nameAvailable
    · exact stringLiterals
    · exact fallbacksAvailable
    · exact tail

end ExternalNames
end FirTalos.Binary
