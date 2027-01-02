import FirTalos.Binary.NatDivOrder

/-! # Probe slots for division and remainder

Specialize the arithmetic and other-step slot proofs to both division
declarations. The standalone remainder step uses the order invariant. -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots FirTalos.Binary.HelperExports
open FirTalos.Binary.LinkerNatArith FirTalos.Linking.Joint
open FirTalos.Linker (bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep isTailCallStep)
open private rewriteInstruction from Fir.Wasm.Emit.ResidentNatArithmetic
open private callSite_slots callTarget_ne_of_beq_false from FirTalos.Binary.LinkerNatArith
open private getTag_slots_id isShared_slots_id
  getObjTagNat_slots_id readProj_slots_id closureProj_slots_id closureMatch_slots_id
  allocator_slots_id constructors_slots_id literals_slots_id partialApps_slots_id
  setters_slots_id tagSetters_slots_id inc_slots_id releases_slots_id scalarBox_slots_id
  numericStrict_slots_id numericAvailable_slots_id bigNumeric_slots_id fixedWidth_slots_id
  hash_slots_id name_slots_id fallbacks_slots_id fallbacksAvailable_slots_id
  floatStrict_slots_id floatAvailable_slots_id arraysStrict_slots_id
  arraysTrustedStrict_slots_id arraysAvailable_slots_id arraysTrustedAvailable_slots_id
  natShift_slots_id platform_slots_id
  usize_slots_id string_selected_slots byteArray_selected_slots not_contains_filter
  from FirTalos.Binary.LinkerStringRead
open private checkedCalls from Fir.Wasm.Emit.ResidentByteArray
open Fir.Wasm.Emit.ResidentByteArray (internalizeSelected trustedCalls)

set_option maxHeartbeats 1300000 in
theorem other_slots (q : Bool) {s : ResidentLinker.Step}
    (hNoCache : s ≠ .cacheSets)
    (hNoTail : isTailCallStep s = false)
    (hNoArith : s ≠ .natArithmeticAvailable)
    {m out : FwModule} {ss : List Step} (plan : modReady (s :: ss) m) (ok : applyStep false s m = .ok out) :
    Slots (decl q) (decl q) m.functions out.functions := by
  have hNonFlat : ∀ str : String, ((decl q) : Name) ≠ .str .anonymous str := fun _ h => by cases q <;> cases h
  have hNotBox : ((decl q) : Name) ∉ ResidentScalarBox.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotNum : ((decl q) : Name) ∉ ResidentNumeric.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotFW : ((decl q) : Name) ∉ ResidentFixedWidth.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotHash : ((decl q) : Name) ∉ ResidentHash.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotName : ((decl q) : Name) ≠ ResidentName.declaration := by cases q <;> decide +kernel
  have hNotFall : ((decl q) : Name) ∉ ResidentFallback.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotFloat : ((decl q) : Name) ∉ ResidentFloat.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotArr : ((decl q) : Name) ∉ ResidentArray.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotArrAv : ((decl q) : Name) ∉ ResidentArray.availableExternalDeclarations.toList := by cases q <;> decide +kernel
  have hNotPlat : ((decl q) : Name) ≠ ResidentPlatform.declaration := by cases q <;> decide +kernel
  have hNotUSize : ((decl q) : Name) ∉ ResidentUSize.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotStr : ((decl q) : Name) ∉ ResidentString.externalDeclarations.toList := by cases q <;> decide +kernel
  have hNotStrAv : ((decl q) : Name) ∉ ResidentString.availableExternalDeclarations.toList := by cases q <;> decide +kernel
  have hNotBA : ((decl q) : Name) ∉ ResidentByteArray.externalDeclarations.toList := by cases q <;> decide +kernel
  have hCTNe : ∀ a b : CallTarget, (a == b) = false → a ≠ b := fun a b h hEq => by
    subst hEq; cases a <;> simp at h
  have hRtCS : ∀ x ∈ ResidentRuntime.callSiteRewrites.toList, x.target ≠ .declaration (decl q) := by
    intro x hx; simp only [ResidentRuntime.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hCTNe _ _ (by cases q <;> decide +kernel)
  have hArrCS : ∀ x ∈ ResidentArray.trustedCallSiteRewrites.toList, x.target ≠ .declaration (decl q) := by
    intro x hx; simp only [ResidentArray.trustedCallSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hCTNe _ _ (by cases q <;> decide +kernel)
  have hUSizeCS : ∀ x ∈ ResidentUSize.callSiteRewrites.toList, x.target ≠ .declaration (decl q) := by
    intro x hx; simp only [ResidentUSize.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hCTNe _ _ (by cases q <;> decide +kernel)
  have hShiftCS : ∀ x ∈ ResidentNatShift.callSiteRewrites.toList, x.target ≠ .declaration (decl q) := by
    intro x hx; simp only [ResidentNatShift.callSiteRewrites, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hCTNe _ _ (by cases q <;> decide +kernel)
  have hPost : Post (fun y => Slots (decl q) (decl q) m.functions y.functions) (applyStep false s m) := by
    cases s
    case cacheSets => exact absurd rfl hNoCache
    case natArithmeticAvailable => exact absurd rfl hNoArith
    case directSelfTailCallsRequired => simp [isTailCallStep] at hNoTail
    case directSelfTailCallsAvailable => simp [isTailCallStep] at hNoTail
    case getTag => unfold applyStep; dsimp only; exact HelperExports.transform_post (getTag_slots_id hRtCS m)
    case isShared => unfold applyStep; dsimp only; exact HelperExports.transform_post (isShared_slots_id m)
    case getObjTagNatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (getObjTagNat_slots_id m)
    case readProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (readProj_slots_id m)
    case closureProjections => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureProj_slots_id m)
    case closureMatches => unfold applyStep; dsimp only; exact HelperExports.transform_post (closureMatch_slots_id m)
    case allocator => unfold applyStep; dsimp only; exact HelperExports.transform_post (allocator_slots_id m)
    case constructors => unfold applyStep; dsimp only; exact HelperExports.transform_post (constructors_slots_id m)
    case immediateNaturals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case stringLiterals => unfold applyStep; dsimp only; exact HelperExports.transform_post (literals_slots_id _ m)
    case partialApplications => unfold applyStep; dsimp only; exact HelperExports.transform_post (partialApps_slots_id m)
    case setters => unfold applyStep; dsimp only; exact HelperExports.transform_post (setters_slots_id m)
    case tagSetters => unfold applyStep; dsimp only; exact HelperExports.transform_post (tagSetters_slots_id m)
    case increments => unfold applyStep; dsimp only; exact HelperExports.transform_post (inc_slots_id m)
    case releases => unfold applyStep; dsimp only; exact HelperExports.transform_post (releases_slots_id m)
    case scalarBoxesAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (scalarBox_slots_id hNotBox m _)
    case numericStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericStrict_slots_id hNotNum m)
    case numericAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (numericAvailable_slots_id hNotNum m)
    case bigNumeric => unfold applyStep; dsimp only; exact HelperExports.transform_post (bigNumeric_slots_id hNonFlat m)
    case fixedWidthAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fixedWidth_slots_id hNotFW m)
    case hashAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (hash_slots_id hNotHash m)
    case nameAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (name_slots_id hNotName m)
    case fallbacks => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacks_slots_id hNotFall m)
    case fallbacksAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (fallbacksAvailable_slots_id hNotFall m)
    case floatStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatStrict_slots_id hNotFloat m)
    case floatAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (floatAvailable_slots_id hNotFloat m)
    case arraysStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysStrict_slots_id hNotArr hArrCS m)
    case arraysTrustedStrict => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedStrict_slots_id hNotArr hArrCS m)
    case arraysAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysAvailable_slots_id hNotArrAv hArrCS m)
    case arraysTrustedAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (arraysTrustedAvailable_slots_id hNotArrAv hArrCS m)
    case natModStrict => exact absurd rfl (no_strict plan)
    case natModAvailable =>
      intro y hy
      rw [unchanged plan hy]
      exact .refl _ _
    case natShiftAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (natShift_slots_id (by cases q <;> decide +kernel) (by cases q <;> decide +kernel) hShiftCS m)
    case platformAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (platform_slots_id hNotPlat m)
    case usizeAvailable => unfold applyStep; dsimp only; exact HelperExports.transform_post (usize_slots_id hNotUSize hUSizeCS m)
    case stringOperations =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hSl := string_selected_slots (n := (decl q)) hNotBox m ResidentString.externalDeclarations y
        (CompiledAbi.mapError_ok hy)
      have hF : ResidentString.externalDeclarations.contains (decl q) = false := by cases q <;> decide +kernel
      rw [hF] at hSl; exact hSl
    case stringOperationsAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentString.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · have hSl := string_selected_slots (n := (decl q)) hNotBox m _ y hy'
        rw [not_contains_filter hNotStrAv] at hSl; exact hSl
    case byteArraysAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailable at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots (decl q) (decl q) m.functions mid.functions ∧
            internalizeSelected mid ds checkedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := (decl q)) mid ds checkedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
    case byteArraysTrustedAvailable =>
      intro y hy; unfold applyStep at hy; dsimp only at hy
      have hy' := CompiledAbi.mapError_ok hy
      unfold ResidentByteArray.internalizeAvailableTrusted at hy'; dsimp only at hy'
      split at hy'
      · cases hy'; exact .refl _ _
      · set ds := ResidentByteArray.externalDeclarations.filter
          (fun d => m.imports.any (·.declaration? == some d))
        have hStep : ∃ mid, Slots (decl q) (decl q) m.functions mid.functions ∧
            internalizeSelected mid ds trustedCalls false = .ok y := by
          split at hy'
          · obtain ⟨mid, hP, hS⟩ := bind_ok hy'; cases hP; exact ⟨m, .refl _ _, hS⟩
          · obtain ⟨mid, hM, hS⟩ := bind_ok hy'
            exact ⟨mid, scalarBox_slots_id hNotBox m #[.unbox .uint8] mid
              (CompiledAbi.mapError_ok hM), hS⟩
        obtain ⟨mid, hMid, hSel⟩ := hStep
        have hSl := byteArray_selected_slots (n := (decl q)) mid ds trustedCalls y hSel
        rw [not_contains_filter hNotBA] at hSl; exact hMid.trans hSl
  exact hPost out ok

theorem div_slots
    {m out : Fir.Wasm.Module} (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    Slots ``Nat.div ``Nat.div m.functions out.functions ∨
    (m.imports.any (·.declaration? == some ``Nat.div) = true ∧
     Slots ``Nat.div (ResidentNatArithmetic.externalName ``Nat.div) m.functions out.functions) := by
  unfold applyStep at ok; dsimp only at ok
  have run := CompiledAbi.mapError_ok ok
  unfold ResidentNatArithmetic.internalizeAvailable at run
  simp only [Bool.false_eq_true, ite_false] at run
  cases hMem : (m.memory == some ResidentRuntime.residentMemory) with
  | false => simp [hMem, Bind.bind, Except.bind] at run
  | true =>
    simp only [hMem, ite_true] at run
    cases hEmpty : (ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)).isEmpty with
    | true =>
      simp only [hEmpty, ite_true, Bind.bind, Except.bind, pure, Except.pure] at run
      cases run; exact .inl (.refl _ _)
    | false =>
      simp only [hEmpty, Bool.false_eq_true, ite_false] at run
      obtain ⟨_, _, rest⟩ := bind_ok run
      obtain ⟨_, _, rest⟩ := bind_ok rest
      obtain ⟨_, _, rest⟩ := bind_ok rest
      obtain ⟨fs, rewriteRun, finish⟩ := bind_ok rest
      cases finish
      set present := ResidentNatArithmetic.externalDeclarations.filter fun d =>
        m.imports.any (·.declaration? == some d)
      have hAway : ∀ x ∈ (ResidentNatArithmetic.callSiteRewrites.filter fun rw =>
          match rw.target with
          | .declaration d => present.contains d
          | .runtime _ => false), x.target ≠ .declaration ``Nat.div := by
        intro x hx
        have hM := (Array.mem_filter.mp hx).1
        simp only [ResidentNatArithmetic.callSiteRewrites, Array.mem_def,
          List.mem_cons, List.not_mem_nil, or_false] at hM
        (rcases hM with rfl | rfl | rfl <;> exact callTarget_ne_of_beq_false (by decide +kernel))
      have hS1 := callSite_slots hAway (CompiledAbi.mapError_ok rewriteRun)
      cases hCont : present.contains ``Nat.div with
      | false =>
        left
        have hS2 : Slots ``Nat.div ``Nat.div fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          Slots.map (Slot.map (φ := rewriteInstruction present) (Rewriter.mapCalls _ _).block (by
            rw [rewriteInstruction, Instruction.mapCalls, hCont]; rfl))
        exact Slots.append _ (Slots.append _ (hS1.trans hS2))
      | true =>
        right
        have hS2 : Slots ``Nat.div (ResidentNatArithmetic.externalName ``Nat.div) fs
            (fs.map fun fn => { fn with body := fn.body.map (rewriteInstruction present) }) :=
          Slots.map (Slot.map (φ := rewriteInstruction present) (Rewriter.mapCalls _ _).block (by
            rw [rewriteInstruction, Instruction.mapCalls, hCont]; rfl))
        exact ⟨(Array.mem_filter.mp (Array.mem_of_contains_eq_true hCont)).2,
          Slots.append _ (Slots.append _ (hS1.trans hS2))⟩

end FirTalos.Binary.NatDivGeneric
