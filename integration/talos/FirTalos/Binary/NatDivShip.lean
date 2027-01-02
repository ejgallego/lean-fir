import FirTalos.Binary.NatDivInstalled

/-! # The division workers survive installation, tail calls and pruning

The linker's pre-arithmetic import argument follows JointNatMul. Both workers
share a single proof, split at the arithmetic pass in the final planned batch. -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivGeneric

open Lean Fir.LeanIR Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.CompiledDecode FirTalos.Binary.HelperExports
open FirTalos.Linking.Joint FirTalos.Linking.NatMulDiv Fir.Compiler.Contract
open FirTalos.Binary.NatDivTransfer (worker)
open Fir.Wasm.Emit.BinaryNames (prepare)
open FirTalos.Linker (PlanResult persistentPlan probeModule bind_ok
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps
  prune_shape place)

open private callSitePolicyForStep from Fir.Wasm.Emit.ResidentLinker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies helperTailCalls callSiteRewritesForStep)
open private internalizeOperation internalizeOperationWithCallSiteRewrites validateInput
  installClosureApplicationGlobals from Fir.Wasm.Emit.ResidentRuntime
open Fir.Wasm.Emit.ResidentRuntime (internalizeOperationUnchecked internalizeOperationsUnchecked
  validateOutput)
open Fir.Wasm.Emit.ResidentLiteral (internalizeMatching)
open private hasExtImport_of_runtime_filter hasExtImport_of_decl_filter
  from FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatDecisionContract (HasExtImport)
open Fir.Wasm.Emit.BinaryNames (rewrite)
open FirTalos.Linking.Joint.StringPosRaw (HasNonPanicExtImport)
open private applyPersistentPlan_extImport_iff hasExtImport_of_installFunctions
  hasExtImport_of_front hasExtImport_of_runtime_filter_back
  hasExtImport_of_runtime_u32_filter hasExtImport_of_filter_back
  hasExtImport_of_notContains_filter mutation_bindings_imports_iff
  cacheAwareRewind_imports bigNumeric_imports_eq
  from FirTalos.Binary.JointStringPosRaw

def decl (q : Bool) : Name := if q then ``Nat.div else ``Nat.mod

theorem worker_mem (q : Bool) : worker q ∈ natMulDivHelpers := by
  cases q <;> simp [worker, natMulDivHelpers]

variable {q : Bool}

private theorem preArithmetic_preserves_division_import {s : ResidentLinker.Step}
    (hPre : s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric)
    {m out : FwModule} (ok : applyStep false s m = .ok out)
    (hImp : HasExtImport m (decl q)) :
    HasExtImport out (decl q) := by
  have hNotGetObj : ((decl q) : Name) ≠ ResidentRuntime.getObjTagNatDeclaration := by cases q <;> decide +kernel
  have hNotU32 : ((decl q) : Name) ≠ `UInt32.decEq := by cases q <;> decide +kernel
  have hNotNum : ResidentNumeric.externalDeclarations.contains (decl q) = false := by cases q <;> decide +kernel
  have hFltNot : ∀ {a : Array Name} (p : Name → Bool), a.contains (decl q) = false →
      (a.filter p).contains (decl q) = false := by
    intro a p h; rw [Bool.eq_false_iff]; intro hm
    have := (Array.mem_filter.mp (Array.contains_iff_mem.mp hm)).1
    rw [Array.contains_iff_mem.mpr this] at h; cases h
  have hRtIff : ∀ {m0 m1 : FwModule} {ops : Array RuntimeOp},
      m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++ m0.imports.filter (·.operation?.isNone) →
      (HasExtImport m1 (decl q) ↔ HasExtImport m0 (decl q)) := by
    intro m0 m1 ops hEq; unfold HasExtImport; rw [hEq]
    exact ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩
  have hOpUnchk : ∀ op nm fn m0,
      Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m0 (decl q))
        (internalizeOperationUnchecked op nm fn m0) := by
    intro op nm fn m0; unfold internalizeOperationUnchecked; post
    all_goals exact hRtIff rfl
  have hOpsUnchk : ∀ bs m0,
      Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m0 (decl q))
        (internalizeOperationsUnchecked bs m0) := by
    intro bs m0; unfold internalizeOperationsUnchecked; post
    all_goals first | exact Iff.rfl | exact hRtIff rfl
  have hBoxIff : ∀ m0 ops,
      Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m0 (decl q))
        (ResidentScalarBox.internalizeOperations m0 ops false) := by
    intro m0 ops; unfold ResidentScalarBox.internalizeOperations; simp only [Bool.false_eq_true, ite_false]; post
    all_goals exact hasExtImport_of_runtime_u32_filter hNotU32 rfl
  have hLit : ∀ pred m0,
      Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m0 (decl q))
        (internalizeMatching pred m0 false) := by
    intro pred m0; unfold internalizeMatching; simp only [Bool.false_eq_true, ite_false]; post
    exact hRtIff rfl
  have hIff : HasExtImport out (decl q) ↔ HasExtImport m (decl q) := by
    have hS : s = .getTag ∨ s = .isShared ∨ s = .getObjTagNatAvailable ∨ s = .readProjections ∨
        s = .allocator ∨ s = .closureProjections ∨ s = .closureMatches ∨ s = .constructors ∨
        s = .immediateNaturals ∨ s = .partialApplications ∨ s = .setters ∨ s = .increments ∨
        s = .releases ∨ s = .tagSetters ∨ s = .cacheSets ∨ s = .scalarBoxesAvailable ∨
        s = .numericAvailable ∨ s = .bigNumeric := by
      rcases hPre with hC | rfl | rfl
      · simp only [ResidentLinker.commonSteps, List.mem_cons, List.not_mem_nil, or_false] at hC; tauto
      · tauto
      · tauto
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeGetTag m false) := by
        unfold ResidentRuntime.internalizeGetTag internalizeOperationWithCallSiteRewrites
          validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        have h := hOpUnchk _ _ _ _ _ ‹_›; exact h
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeIsShared m false) := by
        unfold ResidentRuntime.internalizeIsShared internalizeOperation validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        exact hOpUnchk _ _ _ _ _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeGetObjTagNat m false) := by
        unfold ResidentRuntime.internalizeGetObjTagNat validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        all_goals first
          | exact Iff.rfl
          | exact ⟨hasExtImport_of_filter_back, hasExtImport_of_decl_filter hNotGetObj⟩
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeReadProjections m false) := by
        unfold ResidentRuntime.internalizeReadProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        exact hOpsUnchk _ _ _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentAllocator.install m false) := by
        unfold ResidentAllocator.install; simp only [Bool.false_eq_true, ite_false]; post
        all_goals exact Iff.rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeClosureProjections m false) := by
        unfold ResidentRuntime.internalizeClosureProjections validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        have h1 := hOpsUnchk _ _ _ ‹_›
        split at h1
        · simpa [installClosureApplicationGlobals, HasExtImport] using h1
        · exact h1
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRuntime.internalizeClosureMatches m false) := by
        unfold ResidentRuntime.internalizeClosureMatches validateInput validateOutput
        simp only [Bool.false_eq_true, ite_false]; post
        all_goals first | exact Iff.rfl | (have h := hOpsUnchk _ _ _ ‹_›; exact h)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentConstructor.internalizeConstructors m false) := by
        unfold ResidentConstructor.internalizeConstructors; simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      exact hLit _ _ out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentClosureAllocation.internalizePartialApplications m false) := by
        unfold ResidentClosureAllocation.internalizePartialApplications
        simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentMutation.internalizeSetters m false) := by
        unfold ResidentMutation.internalizeSetters; simp only [Bool.false_eq_true, ite_false]; post
        exact mutation_bindings_imports_iff _ m _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentReferenceCount.internalizeIncrements m false) := by
        unfold ResidentReferenceCount.internalizeIncrements; simp only [Bool.false_eq_true, ite_false]; post
        exact hRtIff rfl
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentRelease.internalizeReleases m false) := by
        unfold ResidentRelease.internalizeReleases; simp only [Bool.false_eq_true, ite_false]; post
        exact (hRtIff rfl).trans (hRtIff rfl)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentMutation.internalizeTagSetters m false) := by
        unfold ResidentMutation.internalizeTagSetters; simp only [Bool.false_eq_true, ite_false]; post
        exact mutation_bindings_imports_iff _ m _ ‹_›
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentCache.internalizeCacheSets m false) := by
        unfold ResidentCache.internalizeCacheSets; simp only [Bool.false_eq_true, ite_false]; post
        all_goals first
          | exact Iff.rfl
          | exact hRtIff rfl
          | (have hEq := cacheAwareRewind_imports _ _ _ ‹_›; exact hRtIff hEq)
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      exact hBoxIff m _ out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hP : Post (fun r => HasExtImport r (decl q) ↔ HasExtImport m (decl q))
          (ResidentNumeric.internalizeAvailable m false) := by
        unfold ResidentNumeric.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
        exact ⟨hasExtImport_of_filter_back, hasExtImport_of_notContains_filter (hFltNot _ hNotNum)⟩
      exact hP out (CompiledAbi.mapError_ok ok)
    · unfold applyStep at ok; dsimp only at ok
      have hEq := bigNumeric_imports_eq m out (CompiledAbi.mapError_ok ok)
      simp only [HasExtImport, hEq]
  exact hIff.mpr hImp

private theorem applySteps_preserves_division_import :
    ∀ (xs : List ResidentLinker.Step) (m out : FwModule),
      (∀ s ∈ xs, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric) →
      applySteps false xs m = .ok out →
      HasExtImport m (decl q) → HasExtImport out (decl q)
  | [], m, out, _, ok, hImp => by simp [applySteps, pure, Except.pure] at ok; subst ok; exact hImp
  | s :: xs, m, out, hPre, ok, hImp => by
    rw [applySteps] at ok
    obtain ⟨mid, h1, h2⟩ := bind_ok ok
    exact applySteps_preserves_division_import xs mid out (fun x hx => hPre x (by simp [hx])) h2
      (preArithmetic_preserves_division_import (hPre s (by simp)) h1 hImp)

private theorem applyPersistentPlan_preserves_division_import {xs : Array ResidentLinker.Step}
    {m out : FwModule}
    (hPre : ∀ s ∈ xs.toList, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric)
    (ok : applyPersistentPlan xs m = .ok out)
    (hImp : HasExtImport m (decl q)) :
    HasExtImport out (decl q) := by
  rcases applyPersistentPlan_extImport_iff (n := (decl q)) ok with rfl | ⟨p, hSteps, hIff⟩
  · exact hImp
  · exact hIff.mpr (applySteps_preserves_division_import xs.toList (probeModule m) p hPre hSteps
      (by simpa [HasExtImport, probeModule] using hImp))


private theorem through_arithmetic (xs ys : List ResidentLinker.Step)
    {m out : FwModule}
    (pre : ∀ s ∈ xs, s ∈ ResidentLinker.commonSteps.toList ∨ s = .numericAvailable ∨ s = .bigNumeric)
    (imp : HasExtImport m (decl q))
    (ok : applySteps false (xs ++ .natArithmeticAvailable :: ys) m = .ok out) :
    Has out.functions [worker q] := by
  induction xs generalizing m with
  | nil =>
    rw [List.nil_append,applySteps] at ok
    obtain ⟨mid, step, rest⟩ := bind_ok ok
    have mem : worker q ∈ mid.functions := by
      cases q
      · exact (natArithmeticAvailable_installs_op .mod imp step).2.2.2.2.1 rfl
      · exact (natArithmeticAvailable_installs_op .div imp step).2.2.2.1 rfl
    intro f hf
    cases List.mem_singleton.mp hf
    exact steps_keeps_natMulDivHelper (worker_mem q) mem (.refl _) rest
  | cons s xs ih =>
    rw [List.cons_append,applySteps] at ok
    obtain ⟨mid, step, rest⟩ := bind_ok ok
    exact ih (fun z hz => pre z (by simp [hz]))
      (preArithmetic_preserves_division_import (pre s (by simp)) step imp) rest

private theorem walkPre_division_import (nFuncs : Nat) (x : FwModule) :
    ∀ (pre0 rest : List ResidentLinker.Step)
      (pending : Array ResidentLinker.Step) (m : FwModule),
      (∀ st ∈ pre0, st ∈ ResidentLinker.commonSteps.toList) →
      (∀ st ∈ pending.toList, st ∈ ResidentLinker.commonSteps.toList) →
      HasExtImport m (decl q) →
      applyStepsPlanned nFuncs (pre0 ++ rest) pending m = .ok x →
      ∃ pending' m',
        (∀ st ∈ pending'.toList, st ∈ ResidentLinker.commonSteps.toList) ∧
        HasExtImport m' (decl q) ∧
        applyStepsPlanned nFuncs rest pending' m' = .ok x
  | [], rest, pending, m, _, hPend, hI, hRun => ⟨pending, m, hPend, hI, hRun⟩
  | st :: pre0, rest, pending, m, hPre, hPend, hI, hRun => by
    rw [List.cons_append, applyStepsPlanned] at hRun
    split at hRun
    · obtain ⟨a, hPlan, hRun'⟩ := bind_ok hRun
      have hIa := applyPersistentPlan_preserves_division_import (fun z hz => .inl (hPend z hz)) hPlan hI
      exact walkPre_division_import nFuncs x pre0 rest #[] (helperTailCalls nFuncs a)
        (fun z hz => hPre z (by simp [hz])) (by simp)
        (by simpa [HasExtImport, helperTailCalls] using hIa) hRun'
    · split at hRun
      · obtain ⟨a, hPlan, hMore⟩ := bind_ok hRun
        obtain ⟨b, hStep, hRun'⟩ := bind_ok hMore
        have hIa := applyPersistentPlan_preserves_division_import (fun z hz => .inl (hPend z hz)) hPlan hI
        have hIb := preArithmetic_preserves_division_import (.inl (hPre st (by simp))) hStep hIa
        exact walkPre_division_import nFuncs x pre0 rest #[] b
          (fun z hz => hPre z (by simp [hz])) (by simp) hIb hRun'
      · exact walkPre_division_import nFuncs x pre0 rest (pending.push st) m
          (fun z hz => hPre z (by simp [hz]))
          (fun z hz => by
            simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hz
            rcases hz with h1 | rfl
            · exact hPend z h1
            · exact hPre z (by simp)) hI hRun

private theorem tailRun (nFuncs : Nat) (m' x : FwModule) :
    ∀ (tl : List ResidentLinker.Step) (pend : Array ResidentLinker.Step),
      (∀ st ∈ tl, isTailCallStep st = false ∧ requiresMaterializedBodies st = false) →
      applyStepsPlanned nFuncs (tl ++ [.directSelfTailCallsAvailable]) pend m' = .ok x →
      ∃ a, applyPersistentPlan (pend ++ tl.toArray) m' = .ok a ∧
        x = helperTailCalls nFuncs a
  | [], pend, _, hR => by
    rw [List.nil_append, applyStepsPlanned] at hR
    simp only [isTailCallStep, ↓reduceIte] at hR
    obtain ⟨a, hPlan, hEnd⟩ := bind_ok hR
    rw [applyStepsPlanned] at hEnd
    simp only [applyPersistentPlan, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at hEnd
    exact ⟨a, by simpa using hPlan, hEnd.symm⟩
  | st :: tl, pend, hNB, hR => by
    have ⟨hNT, hNM⟩ := hNB st (by simp)
    rw [List.cons_append, applyStepsPlanned] at hR
    simp only [hNT, hNM, Bool.false_eq_true, ↓reduceIte] at hR
    obtain ⟨a, hPlan, hEq⟩ := tailRun nFuncs m' x tl (pend.push st)
      (fun z hz => hNB z (by simp [hz])) hR
    have hArrEq : pend.push st ++ tl.toArray = pend ++ (st :: tl).toArray := by
      apply Array.toList_inj.mp; simp
    rw [hArrEq] at hPlan; exact ⟨a, hPlan, hEq⟩

private theorem worker_has_of_steps {nFuncs : Nat} {s x : FwModule}
    {pre tail : List ResidentLinker.Step}
    (hPreSub : ∀ st ∈ pre, st ∈ ResidentLinker.commonSteps.toList)
    (hTailDef : tail = ResidentLinker.closedApplicationFamilySteps.toList.dropLast)
    (hImpS : HasExtImport s (decl q))
    (hSteps : applyStepsPlanned nFuncs (pre ++ (tail ++ [.directSelfTailCallsAvailable])) #[] s = .ok x) :
    Has x.functions [worker q] := by
  have hInTail : .natArithmeticAvailable ∈ tail := by
    rw [hTailDef]; simp [ResidentLinker.closedApplicationFamilySteps]
  have hTailPlain : ∀ st ∈ tail,
      isTailCallStep st = false ∧ requiresMaterializedBodies st = false := by
    rw [hTailDef]; decide +kernel
  obtain ⟨pending', m', hPend', hIm', hRest⟩ :=
    walkPre_division_import nFuncs x pre (tail ++ [.directSelfTailCallsAvailable])
      #[] s hPreSub (by simp) hImpS hSteps
  obtain ⟨a, hPlan, hEqX⟩ := tailRun nFuncs m' x tail pending' hTailPlain hRest
  rcases persistentPlan _ m' a hPlan with ⟨hEmpty, _⟩ | ⟨pPlan, _, r⟩
  · have hPos : 0 < (pending' ++ tail.toArray).size := by
      have : 0 < tail.length := List.length_pos_of_mem hInTail
      simp; omega
    have hZ := Array.isEmpty_iff_size_eq_zero.mp hEmpty; omega
  · have hHasP : Has pPlan.functions [worker q] := by
      have hTailExp : ResidentLinker.closedApplicationFamilySteps.toList.dropLast =
          [.numericAvailable, .bigNumeric] ++ .natArithmeticAvailable ::
          [.fixedWidthAvailable, .floatAvailable, .arraysTrustedAvailable,
           .byteArraysTrustedAvailable, .natModAvailable, .natShiftAvailable,
           .platformAvailable, .usizeAvailable, .stringOperationsAvailable,
           .hashAvailable, .nameAvailable, .stringLiterals, .fallbacksAvailable] := rfl
      have run := r.steps
      rw [Array.toList_append, List.toList_toArray, hTailDef, hTailExp, ← List.append_assoc] at run
      apply through_arithmetic _ _ _ (by simpa [HasExtImport, probeModule] using hIm') run
      intro st hst
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with hC | rfl | rfl
      · exact .inl (hPend' st hC)
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    have hHasA : Has a.functions [worker q] :=
      plan_new r hHasP (fun f hf => by
        cases List.mem_singleton.mp hf
        exact ⟨natMulDivHelpers_nonempty _ (worker_mem q), natMulDivHelpers_isHelper _ (worker_mem q)⟩)
    rw [hEqX]
    have hStayT := tails_stay nFuncs a
    intro f hf
    obtain ⟨g, hg, hSame⟩ := hHasA f hf
    obtain ⟨h, hh, hSame'⟩ := hStayT g hg (hSame.settled (by
      cases List.mem_singleton.mp hf; exact natMulDivHelpers_settled _ (worker_mem q)))
    exact ⟨h, hh, hSame.trans hSame'⟩


/-- A live worker name in the linked module resolves to the original worker. -/
theorem compiled_worker_ships {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hImpSrc : HasNonPanicExtImport art.source (decl q)) :
    Kept art.linked.functions [worker q] := by
  unfold compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok; dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hEqs : art.source = source ∧ art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    exact ⟨rfl, rfl⟩
  rw [hEqs.1] at hImpSrc; rw [hEqs.2]
  have hImpPrep : HasNonPanicExtImport (prepare source) (decl q) := by
    unfold HasNonPanicExtImport prepare rewrite; dsimp only
    split
    · exact hImpSrc
    · obtain ⟨i, hi, hBoth⟩ := Array.any_eq_true'.mp hImpSrc
      have hDecl : i.declaration? = some (decl q) :=
        beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hBoth).1
      cases hK : i.key with
      | runtime _ => simp [Fir.Wasm.Import.declaration?, hK] at hDecl
      | external d =>
        refine Array.any_eq_true'.mpr ⟨i, Array.mem_map.mpr ⟨i, hi, by simp [hK]⟩, hBoth⟩
  have hLink := CompiledAbi.mapError_ok hMade
  unfold ResidentPanicReport.link at hLink
  obtain ⟨⟨p, d'⟩, hInstPR, hLink⟩ := bind_ok hLink; dsimp only at hLink
  obtain ⟨l, hLM, hLink⟩ := bind_ok hLink
  obtain ⟨r, hLast, hLink⟩ := bind_ok hLink
  cases hLink
  have hImpP : HasExtImport p (decl q) :=
    (hasExtImport_of_installFunctions hInstPR).mpr hImpPrep
  set policy := ResidentLinker.closedApplicationAvailablePolicy (prepare source)
    (entries.map Fir.Wasm.Symbol.binaryName)
  have hLM' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l :=
    CompiledAbi.mapError_ok hLM
  have hKeptL : Kept l.functions [worker q] := by
    unfold ResidentLinker.linkModule at hLM'
    have hOnce : policy.validateEachStep = false := rfl
    simp only [hOnce, Bool.false_eq_true, ↓reduceIte] at hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    split at hLM'
    case h_2 => cases hLM'
    have hPub : policy.publicExports = some (entries.map Fir.Wasm.Symbol.binaryName ++
        ResidentLinker.allocatorExports) := rfl
    simp only [hPub, Option.map_some] at hLM'
    obtain ⟨routed, hRoute, hLM'⟩ := bind_ok hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    obtain ⟨s, hTailSrc, hLM'⟩ := bind_ok hLM'
    split at hLM'
    case h_2 => cases hLM'
    rename_i hValS
    obtain ⟨x, hSteps, hLM'⟩ := bind_ok hLM'
    obtain ⟨y, hPruned, hLM'⟩ := bind_ok hLM'
    obtain ⟨_, _, hLM'⟩ := bind_ok hLM'
    cases hLM'
    have hImpS : HasExtImport s (decl q) := by
      have hFront : Linker.Front { policy with
          publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s :=
        ⟨routed, by simpa [hPub] using hRoute, hTailSrc, hValS⟩
      exact (hasExtImport_of_front hFront).mpr hImpP
    have hPolSteps : policy.steps.toList =
        (ResidentLinker.availableCommonSteps (prepare source)).toList ++
        (ResidentLinker.closedApplicationFamilySteps.toList.dropLast ++
          [.directSelfTailCallsAvailable]) := by
      simp only [policy, ResidentLinker.closedApplicationAvailablePolicy, Array.toList_append]
      congr 1
    have hPreSub : ∀ st ∈ (ResidentLinker.availableCommonSteps (prepare source)).toList,
        st ∈ ResidentLinker.commonSteps.toList := by
      intro st hst
      have := Array.mem_filter.mp (Array.mem_toList_iff.mp hst)
      exact Array.mem_toList_iff.mpr this.1
    have hHasX : Has x.functions [worker q] :=
      worker_has_of_steps hPreSub rfl hImpS (hPolSteps ▸ hSteps)
    intro f hf ⟨h, hThere, hName⟩
    obtain ⟨k, hIn, hSame⟩ := hHasX f hf
    cases List.mem_singleton.mp hf
    exact prune_keeps_natMulDivHelper (worker_mem q) hIn hSame hThere hName
      (CompiledAbi.mapError_ok hPruned)
  intro f hf ⟨h, hAt, hName⟩
  have hF : Linker.Free f.name := by cases List.mem_singleton.mp hf; exact natMulDivHelpers_free _ (worker_mem q)
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Linker.Free k.name := hSame.name ▸ hF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

end FirTalos.Binary.NatDivGeneric
