import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointArrayAllocCore
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerByteArray
import FirTalos.Binary.ByteArrayEmptyService

/-!
# Installation and shipping of `ByteArray.emptyWithCapacity` helpers

Proves that `.byteArraysTrustedAvailable` installs `ResidentByteArray.emptyWithCapacityFunction`
alongside its three internal callees (`expectedAllocation`, `allocate`, `retypeObject`)
and that all four ship intact in `art.linked.functions` whenever `ByteArray.emptyWithCapacity`
is imported, independent of whether `ByteArray.mk` is also imported.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayEmpty

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringRead
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.CompiledAbi (mapError_ok)
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open FirTalos.Binary.HelperExports FirTalos.Binary.CoreHelperStays
open FirTalos.Binary.LinkerStringRead
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentAllocator (allocateName allocateFunction oomTrapName oomTrapFunction)

open private applyStep isTailCallStep transform from Fir.Wasm.Emit.ResidentLinker
open private internalizeSelected functionsFor selectedInternalHelperNames trustedCalls
  from Fir.Wasm.Emit.ResidentByteArray
open private scalarBox_slots_id byteArray_selected_slots byteArray_selected_has
  outsideOtherFamilies_of_check string_selected_slots not_contains_of_not_mem not_contains_filter
  from FirTalos.Binary.LinkerStringRead
open private still_of_noGlobals free_of_name isHelper_of_name
  from FirTalos.Binary.LinkerStringPosRaw
open private arraysTrustedAvailable_keeps_import transform_ok from FirTalos.Binary.JointStringRead

/-- The four `ResidentByteArray` functions required to execute `ByteArray.emptyWithCapacity`. -/
def byteArrayEmptyHelpers : List FwFunction := [
  ResidentByteArray.emptyWithCapacityFunction,
  ResidentByteArray.allocateFunction,
  ResidentByteArray.expectedAllocationFunction,
  ResidentByteArray.retypeObjectFunction]

/-- A call to `ByteArray.emptyWithCapacity` becomes a call to its resident helper. -/
def byteArrayEmptyMake : Make := fun _ t p fs =>
  t = .declaration ``ByteArray.emptyWithCapacity ∧
    p = [.call (.declaration ResidentByteArray.emptyWithCapacityFunction.name)] ∧
    fs = [ResidentByteArray.emptyWithCapacityFunction]

theorem emptyWithCapacity_name :
    ResidentByteArray.emptyWithCapacityFunction.name = `fir_ext_ByteArray_emptyWithCapacity :=
  byteArrayExtName_emptyWithCapacity

theorem byteArrayEmptyHelpers_invariants :
    ∀ f ∈ byteArrayEmptyHelpers, ReadHelperInvariants f := by
  have hFree : ∀ f ∈ byteArrayEmptyHelpers, Linker.Free f.name := by
    intro f hf
    simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact free_allSixHelpers.2.2.2.2.2.2.2
    · exact free_of_name _ "fir_byte_array_allocate" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_retype_object" rfl (by decide) (by decide) (by decide)
  have hStill : ∀ f ∈ byteArrayEmptyHelpers, Still f.body := by
    intro f hf
    simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact still_allSixHelpers.2.2.2.2.2.2.2
    · exact still_of_noGlobals _ (by decide)
    · exact still_of_noGlobals _ (by decide)
    · exact still_of_noGlobals _ (by decide)
  have hHelper : ∀ f ∈ byteArrayEmptyHelpers, isHelper f.name = true := by
    intro f hf
    simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact isHelper_allSixHelpers.2.2.2.2.2.2.2
    · exact isHelper_of_name _ "fir_byte_array_allocate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_retype_object" rfl (by decide) (by decide)
  have hGrp := byteArrayEmptyWithCapacityGroup_group 0
  intro f hf
  have hMemGrp : f ∈ byteArrayEmptyWithCapacityGroup 0 := by
    simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [byteArrayEmptyWithCapacityGroup]
  have hReal : f.body ≠ [] := by
    simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hStill f hf, (hGrp f hMemGrp).1, hHelper f hf, hFree f hf, hReal⟩

private theorem byteArrayEmpty_rooted_of_selected {m out : FwModule} {ds : Array Name}
    (hIn : ds.contains ``ByteArray.emptyWithCapacity = true)
    (ok : internalizeSelected m ds trustedCalls false = .ok out) :
    (∀ f ∈ byteArrayEmptyHelpers, Rooted out.functions f) ∧
      Slots ``ByteArray.emptyWithCapacity ResidentByteArray.emptyWithCapacityFunction.name
        m.functions out.functions := by
  have hCheck : Post (fun r =>
      (∃ g ∈ r.functions, g.name = allocateName) ∧
      (∃ g ∈ r.functions, g.name = oomTrapName))
      (internalizeSelected m ds trustedCalls false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      have hAlloc : (m.functions.any (·.name == allocateName) &&
          m.functions.any (·.name == ResidentAllocator.recycleName) &&
          m.functions.any (·.name == oomTrapName)) = true := by assumption
      have hA : m.functions.any (·.name == allocateName) = true := by
        simp only [Bool.and_eq_true] at hAlloc; exact hAlloc.1.1
      have hO : m.functions.any (·.name == oomTrapName) = true := by
        simp only [Bool.and_eq_true] at hAlloc; exact hAlloc.2
      have ofAny : ∀ {nm : Name}, m.functions.any (·.name == nm) = true →
          ∃ g ∈ (m.functions.map fun fn =>
              { fn with body := fn.body.map (Instruction.mapCalls
                  (fun n => if ds.contains n then ResidentByteArray.externalName n else n)
                  (fun _ => none)) }) ++
            ((functionsFor trustedCalls).filter fun fn =>
              (selectedInternalHelperNames ds trustedCalls ++
                ds.map ResidentByteArray.externalName).contains fn.name),
            g.name = nm := by
        intro nm hAny
        obtain ⟨i, lt, hEq⟩ := Array.any_eq_true.mp hAny
        refine ⟨_, Array.mem_append_left _ (Array.mem_map_of_mem (Array.getElem_mem lt)), ?_⟩
        exact eq_of_beq hEq
      exact ⟨ofAny hA, ofAny hO⟩
  obtain ⟨hHasAlloc, hHasOom⟩ := hCheck out ok
  obtain ⟨hSlots, hExp, hAlloc, hRetype, hEmpty⟩ :=
    byteArray_internalizeSelected_emptyWithCapacity hIn ok
  have hGrp := byteArrayEmptyWithCapacityGroup_group 0
  have hCalls : ∀ f ∈ byteArrayEmptyHelpers,
      Calls (fun nm => ∃ g ∈ out.functions, g.name = nm) f.body := by
    intro f hf
    have hMemGrp : f ∈ byteArrayEmptyWithCapacityGroup 0 := by
      simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp [byteArrayEmptyWithCapacityGroup]
    exact Calls.imp (fun nm hNm => by
      obtain ⟨h, hMem, rfl⟩ := hNm
      simp only [byteArrayEmptyWithCapacityGroup, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hHasAlloc
      · exact hHasOom
      · exact ⟨_, hExp, rfl⟩
      · exact ⟨_, hAlloc, rfl⟩
      · exact ⟨_, hRetype, rfl⟩
      · exact ⟨_, hEmpty, rfl⟩) _ (hGrp f hMemGrp).2
  refine ⟨fun f hf => ?_, ?_⟩
  · have hInv := byteArrayEmptyHelpers_invariants f hf
    have hMemOut : f ∈ out.functions := by
      simp only [byteArrayEmptyHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> assumption
    exact ⟨⟨f, hMemOut, .refl _⟩, hInv.settled, hCalls f hf, hInv.helper, hInv.real⟩
  · exact hSlots

/-- Step-level installation theorem for `ByteArray.emptyWithCapacity` across every non-cache,
non-tail, non-`.byteArraysAvailable` step. -/
theorem byteArrayEmpty_step_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoCheckedBA : s ≠ .byteArraysAvailable)
    (hNoTail : isTailCallStep s = false)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    Slots ``ByteArray.emptyWithCapacity ``ByteArray.emptyWithCapacity m.functions out.functions ∨
    ((∀ f ∈ byteArrayEmptyHelpers, Rooted out.functions f) ∧
     Slots ``ByteArray.emptyWithCapacity ResidentByteArray.emptyWithCapacityFunction.name
       m.functions out.functions) := by
  have hOut : OutsideOtherFamilies ``ByteArray.emptyWithCapacity :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotStr : ``ByteArray.emptyWithCapacity ∉ ResidentString.externalDeclarations.toList ∧
      ``ByteArray.emptyWithCapacity ∉ ResidentString.availableExternalDeclarations.toList := by
    have hCheck : (!ResidentString.externalDeclarations.contains ``ByteArray.emptyWithCapacity &&
        !ResidentString.availableExternalDeclarations.contains ``ByteArray.emptyWithCapacity) = true := by
      decide +kernel
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCheck
    refine ⟨?_, ?_⟩
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr
        ⟨``ByteArray.emptyWithCapacity, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.1
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr
        ⟨``ByteArray.emptyWithCapacity, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.2
  by_cases hStr1 : s = .stringOperations
  · subst hStr1
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := mapError_ok ok
    unfold ResidentString.internalize at ok'
    have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m ResidentString.externalDeclarations out ok'
    rwa [not_contains_of_not_mem hNotStr.1] at hSl
  by_cases hStr2 : s = .stringOperationsAvailable
  · subst hStr2
    left
    unfold applyStep at ok; dsimp only at ok
    have ok' := mapError_ok ok
    unfold ResidentString.internalizeAvailable at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .refl _ _
    · have hSl := string_selected_slots hOut.2.2.2.2.2.2.1 m _ out ok'
      rwa [not_contains_filter hNotStr.2] at hSl
  by_cases hBA : s = .byteArraysTrustedAvailable
  · subst hBA
    unfold applyStep at ok; dsimp only at ok
    have ok' := mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    split at ok'
    · cases ok'; exact .inl (.refl _ _)
    · set ds := ResidentByteArray.externalDeclarations.filter
        (fun d => m.imports.any (·.declaration? == some d))
      have hStep : ∃ mid,
          Slots ``ByteArray.emptyWithCapacity ``ByteArray.emptyWithCapacity m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      cases hIn : ds.contains ``ByteArray.emptyWithCapacity with
      | false =>
        left
        have hSl := byteArray_selected_slots (n := ``ByteArray.emptyWithCapacity) mid ds trustedCalls out hSelOk
        rw [hIn] at hSl
        exact hMidSlots.trans hSl
      | true =>
        right
        obtain ⟨hRoot, hSl⟩ := byteArrayEmpty_rooted_of_selected hIn hSelOk
        exact ⟨hRoot, hMidSlots.trans hSl⟩
  · exact .inl (other_step_slots_id hOut hNoCache hNoTail hStr1 hStr2 hNoCheckedBA hBA ok)

/-- Complete `HelperInstalled` for `ByteArray.emptyWithCapacity` over
`closedApplicationAvailablePolicy`. -/
def byteArrayEmptyInstalled :
    HelperInstalled (fun t => t = .declaration ``ByteArray.emptyWithCapacity)
      byteArrayEmptyMake :=
  .of_steps NoCheckedByteArrayStep (fun _ _ _ => True) noCheckedByteArrayStep_invariant (fun _ => .any)
    (fun ok install front => ⟨noCheckedByteArrayStep_start ok install front, trivial⟩)
    (by
      rintro source _ rfl s nc light ss m out ready run
      have hNoChecked : s ≠ .byteArraysAvailable := ready s (by simp)
      rcases byteArrayEmpty_step_installs nc hNoChecked light run with hId | ⟨hRoot, hSl⟩
      · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩
      · refine ⟨_, .inr ⟨[ResidentByteArray.emptyWithCapacityFunction], ⟨rfl, rfl, rfl⟩,
          by simpa using hRoot ResidentByteArray.emptyWithCapacityFunction (by simp [byteArrayEmptyHelpers]),
          by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (by rintro _ _ _ _ _ _ ⟨_, _, rfl⟩ _ there; exact there _ rfl)

private def PreByteArrayStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ResidentLinker.commonSteps.toList ∨ PreArrayFamilyStep s ∨ s = .arraysTrustedAvailable

private theorem byteArrayEmpty_plan :
    ImportPlan ``ByteArray.emptyWithCapacity byteArrayEmptyHelpers
      .byteArraysTrustedAvailable PreByteArrayStep where
  plain := rfl
  uncached := nofun
  keep := by
    intro step before m out imp ok
    rcases before with earlier | earlier | rfl
    · exact common_keeps_import (by unfold OutsideCommon; decide) earlier imp ok
    · exact preArrayFamily_keeps_import (by unfold OutsideNumeric; decide +kernel) earlier imp ok
    · unfold applyStep at ok; dsimp only at ok
      exact arraysTrustedAvailable_keeps_import (by decide +kernel) imp (transform_ok ok)
  install := by
    intro m out imp ok
    obtain ⟨row, inside, key⟩ := imp
    obtain ⟨i, lt, rfl⟩ := Array.mem_iff_getElem.mp inside
    have hImp : m.imports.any (·.declaration? == some ``ByteArray.emptyWithCapacity) = true :=
      Array.any_eq_true.mpr ⟨i, lt, by simp [Fir.Wasm.Import.declaration?, key]⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    set ds := ResidentByteArray.externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d))
    have hIn : ds.contains ``ByteArray.emptyWithCapacity = true :=
      Array.contains_iff_mem.mpr (Array.mem_filter.mpr
        ⟨by simp [ResidentByteArray.externalDeclarations], hImp⟩)
    have hNonEmpty : ds.isEmpty = false := by
      rw [Bool.eq_false_iff]; intro hE
      rw [Array.isEmpty_iff] at hE
      have hm := Array.contains_iff_mem.mp hIn
      rw [hE] at hm; simp at hm
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at ok'
    have hSel : ∃ mid, internalizeSelected mid ds trustedCalls false = .ok out := by
      split at ok'
      · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
        cases hPure; exact ⟨m, hSelOk⟩
      · obtain ⟨mid, _, hSelOk⟩ := bind_ok ok'
        exact ⟨mid, hSelOk⟩
    obtain ⟨mid, hSelOk⟩ := hSel
    exact (byteArrayEmpty_rooted_of_selected hIn hSelOk).1

/-- Whenever `ByteArray.emptyWithCapacity` is imported, all four `byteArrayEmptyHelpers`
ship intact (`Kept`) in `art.linked.functions`. -/
theorem compiled_byteArrayEmptyHelpers_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``ByteArray.emptyWithCapacity)
    (hNotPanic : ResidentPanicReport.isPanicImport row = false) :
    Kept art.linked.functions byteArrayEmptyHelpers := by
  have hSplit : (ResidentLinker.closedApplicationAvailablePolicy (prepare art.source)
      (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList =
      ((ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
        [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
         .floatAvailable, .arraysTrustedAvailable]) ++
      .byteArraysTrustedAvailable ::
      [.natModAvailable, .natShiftAvailable, .platformAvailable,
       .usizeAvailable, .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.closedApplicationFamilySteps,
      Array.toList_append, List.append_assoc]
  have hPreAll : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare art.source)).toList ++
      [.numericAvailable, .bigNumeric, .natArithmeticAvailable, .fixedWidthAvailable,
       .floatAvailable, .arraysTrustedAvailable],
      PreByteArrayStep st := by
    intro st hst
    rcases List.mem_append.mp hst with hC | hF
    · left
      unfold ResidentLinker.availableCommonSteps at hC
      exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hC)).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inr (.inl (by simp [PreArrayFamilyStep]))
      · exact .inr (.inl (by simp [PreArrayFamilyStep]))
      · exact .inr (.inl (by simp [PreArrayFamilyStep]))
      · exact .inr (.inl (by simp [PreArrayFamilyStep]))
      · exact .inr (.inl (by simp [PreArrayFamilyStep]))
      · exact .inr (.inr rfl)
  exact byteArrayEmpty_plan.compiled byteArrayEmptyHelpers_invariants hNotPanic
    ⟨_, _, hSplit, hPreAll⟩ compiled srcAt key

end FirTalos.Linking.Joint.ByteArrayEmpty
