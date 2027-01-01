import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointArrayAllocCore
import FirTalos.Binary.JointStringRead
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.LinkerByteArray
import FirTalos.Binary.ByteArrayPushService

/-!
# Installation and shipping of `ByteArray.push` helpers

Proves that `.byteArraysTrustedAvailable` installs `pushTrusted`
(`ResidentByteArray.pushFunctionFor .trusted`) together with its five internal
callees (`expectedAllocation`, `allocate`, `retypeObject`, `copyBytes`,
`releaseConsumedTrusted`), and that all six ship intact in `art.linked.functions`
whenever `ByteArray.push` is imported, independent of whether `ByteArray.mk` is
also imported.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ByteArrayPush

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
open Fir.Wasm.Emit.ResidentAllocator (allocateName recycleName oomTrapName)

open private applyStep isTailCallStep transform from Fir.Wasm.Emit.ResidentLinker
open private internalizeSelected functionsFor selectedInternalHelperNames trustedCalls
  from Fir.Wasm.Emit.ResidentByteArray
open private scalarBox_slots_id byteArray_selected_slots byteArray_selected_has
  outsideOtherFamilies_of_check string_selected_slots not_contains_of_not_mem not_contains_filter
  from FirTalos.Binary.LinkerStringRead
open private still_of_noGlobals free_of_name isHelper_of_name
  from FirTalos.Binary.LinkerStringPosRaw
open private arraysTrustedAvailable_keeps_import transform_ok from FirTalos.Binary.JointStringRead
open private byteArrayExtName_eq from FirTalos.Binary.LinkerByteArray
open private arraysTrustedAvailable_keeps_import transform_ok from FirTalos.Binary.JointStringRead
open private byteArrayExtName_eq from FirTalos.Binary.LinkerByteArray

/-- The six `ResidentByteArray` functions required to execute `ByteArray.push`. -/
def byteArrayPushHelpers : List FwFunction := [
  pushTrusted,
  ResidentByteArray.allocateFunction,
  ResidentByteArray.expectedAllocationFunction,
  ResidentByteArray.retypeObjectFunction,
  ResidentByteArray.copyBytesFunction,
  releaseConsumedTrusted]

/-- A call to `ByteArray.push` becomes a call to `pushTrusted`. -/
def byteArrayPushMake : Make := fun _ t p fs =>
  t = .declaration ``ByteArray.push ∧
    p = [.call (.declaration pushTrusted.name)] ∧
    fs = [pushTrusted]

theorem pushTrusted_name : pushTrusted.name = `fir_ext_ByteArray_push :=
  byteArrayExtName_eq "push" (by decide) (by decide) (by decide) (by decide) (by decide)

theorem byteArrayPushHelpers_invariants :
    ∀ f ∈ byteArrayPushHelpers, ReadHelperInvariants f := by
  have hFree : ∀ f ∈ byteArrayPushHelpers, Linker.Free f.name := by
    intro f hf
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact free_of_name _ "fir_ext_ByteArray_push" pushTrusted_name (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_allocate" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_retype_object" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_copy_bytes" rfl (by decide) (by decide) (by decide)
    · exact free_of_name _ "fir_byte_array_release_consumed"
        (by rfl : releaseConsumedTrusted.name = `fir_byte_array_release_consumed)
        (by decide) (by decide) (by decide)
  have hStill : ∀ f ∈ byteArrayPushHelpers, Still f.body := by
    intro f hf
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> exact still_of_noGlobals _ (by decide)
  have hHelper : ∀ f ∈ byteArrayPushHelpers, isHelper f.name = true := by
    intro f hf
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isHelper_of_name _ "fir_ext_ByteArray_push" pushTrusted_name (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_allocate" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_expected_allocation" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_retype_object" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_copy_bytes" rfl (by decide) (by decide)
    · exact isHelper_of_name _ "fir_byte_array_release_consumed"
        (by rfl : releaseConsumedTrusted.name = `fir_byte_array_release_consumed)
        (by decide) (by decide)
  have hGrp := byteArrayMutGroup_group 0
  intro f hf
  have hMemGrp : f ∈ byteArrayMutGroup 0 := by
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [byteArrayMutGroup, byteArrayCoreGroup]
  have hReal : f.body ≠ [] := by
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hStill f hf, (hGrp f hMemGrp).1, hHelper f hf, hFree f hf, hReal⟩

private theorem byteArrayPush_rooted_of_selected {m out : FwModule} {ds : Array Name}
    (hIn : ds.contains ``ByteArray.push = true)
    (ok : internalizeSelected m ds trustedCalls false = .ok out) :
    (∀ f ∈ byteArrayPushHelpers, Rooted out.functions f) ∧
      Slots ``ByteArray.push pushTrusted.name m.functions out.functions := by
  have hCheck : Post (fun r =>
      (∃ g ∈ r.functions, g.name = allocateName) ∧
      (∃ g ∈ r.functions, g.name = recycleName) ∧
      (∃ g ∈ r.functions, g.name = oomTrapName))
      (internalizeSelected m ds trustedCalls false) := by
    unfold internalizeSelected
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals
      have hAlloc : (m.functions.any (·.name == allocateName) &&
          m.functions.any (·.name == recycleName) &&
          m.functions.any (·.name == oomTrapName)) = true := by assumption
      have hA : m.functions.any (·.name == allocateName) = true := by
        simp only [Bool.and_eq_true] at hAlloc; exact hAlloc.1.1
      have hR : m.functions.any (·.name == recycleName) = true := by
        simp only [Bool.and_eq_true] at hAlloc; exact hAlloc.1.2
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
      exact ⟨ofAny hA, ofAny hR, ofAny hO⟩
  obtain ⟨hHasAlloc, hHasRec, hHasOom⟩ := hCheck out ok
  have hDecl : ByteArrayOpDecl ``ByteArray.push := by simp [ByteArrayOpDecl]
  obtain ⟨hSlots, hPush, hDeps⟩ := byteArray_internalizeSelected_trusted hDecl hIn ok
  have hPushMem : pushTrusted ∈ out.functions := hPush
  have hExp : ResidentByteArray.expectedAllocationFunction ∈ out.functions :=
    hDeps _ (by simp [byteArrayOpInternalDeps])
  have hAlloc : ResidentByteArray.allocateFunction ∈ out.functions :=
    hDeps _ (by simp [byteArrayOpInternalDeps])
  have hRetype : ResidentByteArray.retypeObjectFunction ∈ out.functions :=
    hDeps _ (by simp [byteArrayOpInternalDeps])
  have hCopy : ResidentByteArray.copyBytesFunction ∈ out.functions :=
    hDeps _ (by simp [byteArrayOpInternalDeps])
  have hRel : releaseConsumedTrusted ∈ out.functions :=
    hDeps _ (by simp [byteArrayOpInternalDeps])
  have hCore := byteArrayCoreGroup_group 0
  have hCoreOut : ∀ g ∈ byteArrayCoreGroup 0, ∃ h ∈ out.functions, h.name = g.name := by
    intro g hg
    simp only [byteArrayCoreGroup, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hHasAlloc
    · exact hHasRec
    · exact hHasOom
    · exact ⟨_, hExp, rfl⟩
    · exact ⟨_, hAlloc, rfl⟩
    · exact ⟨_, hRetype, rfl⟩
    · exact ⟨_, hCopy, rfl⟩
    · exact ⟨_, hRel, rfl⟩
  have hCalls : ∀ f ∈ byteArrayPushHelpers,
      Calls (fun nm => ∃ g ∈ out.functions, g.name = nm) f.body := by
    intro f hf
    simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pushTrusted_invariants.2.2.2.imp (fun nm h => by
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact hHasOom
        · exact ⟨_, hAlloc, rfl⟩
        · exact ⟨_, hCopy, rfl⟩
        · exact ⟨_, hRel, rfl⟩
        · exact ⟨_, hRetype, rfl⟩) _
    · exact (hCore _ (by simp [byteArrayCoreGroup])).2.imp (fun nm h => by
        obtain ⟨g, hg, rfl⟩ := h; exact hCoreOut g hg) _
    · exact (hCore _ (by simp [byteArrayCoreGroup])).2.imp (fun nm h => by
        obtain ⟨g, hg, rfl⟩ := h; exact hCoreOut g hg) _
    · exact (hCore _ (by simp [byteArrayCoreGroup])).2.imp (fun nm h => by
        obtain ⟨g, hg, rfl⟩ := h; exact hCoreOut g hg) _
    · exact (hCore _ (by simp [byteArrayCoreGroup])).2.imp (fun nm h => by
        obtain ⟨g, hg, rfl⟩ := h; exact hCoreOut g hg) _
    · exact (hCore _ (by simp [byteArrayCoreGroup])).2.imp (fun nm h => by
        obtain ⟨g, hg, rfl⟩ := h; exact hCoreOut g hg) _
  refine ⟨fun f hf => ?_, ?_⟩
  · have hInv := byteArrayPushHelpers_invariants f hf
    have hMemOut : f ∈ out.functions := by
      simp only [byteArrayPushHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact ⟨⟨f, hMemOut, .refl _⟩, hInv.settled, hCalls f hf, hInv.helper, hInv.real⟩
  · exact hSlots

/-- Step-level installation theorem for `ByteArray.push` across every non-cache,
non-tail, non-`.byteArraysAvailable` step. -/
theorem byteArrayPush_step_installs {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoCheckedBA : s ≠ .byteArraysAvailable)
    (hNoTail : isTailCallStep s = false)
    {m out : FwModule} (ok : applyStep false s m = .ok out) :
    Slots ``ByteArray.push ``ByteArray.push m.functions out.functions ∨
    ((∀ f ∈ byteArrayPushHelpers, Rooted out.functions f) ∧
     Slots ``ByteArray.push pushTrusted.name m.functions out.functions) := by
  have hOut : OutsideOtherFamilies ``ByteArray.push :=
    outsideOtherFamilies_of_check (fun _ h => by cases h) (by decide +kernel)
  have hNotStr : ``ByteArray.push ∉ ResidentString.externalDeclarations.toList ∧
      ``ByteArray.push ∉ ResidentString.availableExternalDeclarations.toList := by
    have hCheck : (!ResidentString.externalDeclarations.contains ``ByteArray.push &&
        !ResidentString.availableExternalDeclarations.contains ``ByteArray.push) = true := by
      decide +kernel
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCheck
    refine ⟨?_, ?_⟩
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr
        ⟨``ByteArray.push, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
      rw [hYes] at hCheck; cases hCheck.1
    · intro hm
      have hYes := Array.contains_iff_exists_mem_beq.mpr
        ⟨``ByteArray.push, Array.mem_toList_iff.mp hm, beq_self_eq_true _⟩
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
          Slots ``ByteArray.push ``ByteArray.push m.functions mid.functions ∧
          internalizeSelected mid ds trustedCalls false = .ok out := by
        split at ok'
        · obtain ⟨mid, hPure, hSelOk⟩ := bind_ok ok'
          cases hPure
          exact ⟨m, .refl _ _, hSelOk⟩
        · obtain ⟨mid, hMid, hSelOk⟩ := bind_ok ok'
          exact ⟨mid, scalarBox_slots_id hOut.2.2.2.2.2.2.1 m #[.unbox .uint8] mid
            (mapError_ok hMid), hSelOk⟩
      obtain ⟨mid, hMidSlots, hSelOk⟩ := hStep
      cases hIn : ds.contains ``ByteArray.push with
      | false =>
        left
        have hSl := byteArray_selected_slots (n := ``ByteArray.push) mid ds trustedCalls out hSelOk
        rw [hIn] at hSl
        exact hMidSlots.trans hSl
      | true =>
        right
        obtain ⟨hRoot, hSl⟩ := byteArrayPush_rooted_of_selected hIn hSelOk
        exact ⟨hRoot, hMidSlots.trans hSl⟩
  · exact .inl (other_step_slots_id hOut hNoCache hNoTail hStr1 hStr2 hNoCheckedBA hBA ok)

/-- Complete `HelperInstalled` for `ByteArray.push` over `closedApplicationAvailablePolicy`. -/
def byteArrayPushInstalled :
    HelperInstalled (fun t => t = .declaration ``ByteArray.push)
      byteArrayPushMake :=
  .of_steps NoCheckedByteArrayStep (fun _ _ _ => True) noCheckedByteArrayStep_invariant (fun _ => .any)
    (fun ok install front => ⟨noCheckedByteArrayStep_start ok install front, trivial⟩)
    (by
      rintro source _ rfl s nc light ss m out ready run
      have hNoChecked : s ≠ .byteArraysAvailable := ready s (by simp)
      rcases byteArrayPush_step_installs nc hNoChecked light run with hId | ⟨hRoot, hSl⟩
      · refine ⟨_, .inl rfl, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hId i f at_
        exact ⟨g, there, (slot cells).2⟩
      · refine ⟨_, .inr ⟨[pushTrusted], ⟨rfl, rfl, rfl⟩,
          by simpa using hRoot pushTrusted (by simp [byteArrayPushHelpers]),
          by simp [Calls, CallsOne]⟩, fun i f at_ cells => ?_⟩
        obtain ⟨g, there, slot⟩ := hSl i f at_
        exact ⟨g, there, (slot cells).2⟩)
    (by rintro _ _ _ _ _ _ ⟨_, _, rfl⟩ _ there; exact there _ rfl)

private def PreByteArrayStep (s : ResidentLinker.Step) : Prop :=
  s ∈ ResidentLinker.commonSteps.toList ∨ PreArrayFamilyStep s ∨ s = .arraysTrustedAvailable

private theorem byteArrayPush_plan :
    ImportPlan ``ByteArray.push byteArrayPushHelpers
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
    have hImp : m.imports.any (·.declaration? == some ``ByteArray.push) = true :=
      Array.any_eq_true.mpr ⟨i, lt, by simp [Fir.Wasm.Import.declaration?, key]⟩
    unfold applyStep at ok; dsimp only at ok
    have ok' := mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'
    dsimp only at ok'
    set ds := ResidentByteArray.externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d))
    have hIn : ds.contains ``ByteArray.push = true :=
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
    exact (byteArrayPush_rooted_of_selected hIn hSelOk).1

/-- Whenever `ByteArray.push` is imported, all six `byteArrayPushHelpers`
ship intact (`Kept`) in `art.linked.functions`. -/
theorem compiled_byteArrayPushHelpers_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {l : Nat} {row : Fir.Wasm.Import}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (srcAt : art.source.imports[l]? = some row)
    (key : row.key = .external ``ByteArray.push)
    (hNotPanic : ResidentPanicReport.isPanicImport row = false) :
    Kept art.linked.functions byteArrayPushHelpers := by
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
  exact byteArrayPush_plan.compiled byteArrayPushHelpers_invariants hNotPanic
    ⟨_, _, hSplit, hPreAll⟩ compiled srcAt key

end FirTalos.Linking.Joint.ByteArrayPush
