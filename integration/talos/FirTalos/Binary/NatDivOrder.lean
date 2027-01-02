import FirTalos.Binary.NatDivShip

/-! # The later standalone remainder pass is inactive

Track the missing import from the arithmetic pass through the four
intervening steps, including when a batch runs on the linker's probe. -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivGeneric
open Lean Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays FirTalos.Binary.HelperExports
open FirTalos.Linking.Joint FirTalos.Linking.NatMulDiv
open FirTalos.Linker (bind_ok probeModule)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyPersistentPlan isTailCallStep helperTailCalls)
open private hasExtImport_of_runtime_filter from FirTalos.Binary.NatDecisionContract
open FirTalos.Binary.NatDecisionContract (HasExtImport)
open private hasExtImport_of_filter_back hasExtImport_of_runtime_filter_back
  hasExtImport_of_runtime_u32_filter hasExtImport_of_notContains_filter
  byteArray_selected_imports_iff array_trustedAvailable_imports_iff fixedWidth_selected_imports_iff
  from FirTalos.Binary.JointStringPosRaw
open Fir.Wasm.Emit.ResidentFloat (internalizeRuntime internalizeRuntimeOne)
open Fir.Wasm.Emit.ResidentByteArray (trustedCalls)

abbrev Step := ResidentLinker.Step

private def between (s : Step) : Prop :=
  s = .fixedWidthAvailable ∨ s = .floatAvailable ∨
  s = .arraysTrustedAvailable ∨ s = .byteArraysTrustedAvailable

variable {m out : FwModule} {s : Step} {ss : List Step}

private theorem middle (h : between s) (ok : applyStep false s m = .ok out) :
    HasExtImport out ``Nat.mod ↔ HasExtImport m ``Nat.mod := by
  let n := ``Nat.mod
  have hNotU32 : n ≠ `UInt32.decEq := by decide +kernel
  have hNotFixed : ResidentFixedWidth.externalDeclarations.contains n = false := by decide +kernel
  have hNotFloat : ResidentFloat.externalDeclarations.contains n = false := by decide +kernel
  have hNotArrAv : ResidentArray.availableExternalDeclarations.contains n = false := by decide +kernel
  have hNotBA : ResidentByteArray.externalDeclarations.contains n = false := by decide +kernel
  have hFltNot : ∀ {a : Array Name} (p : Name → Bool), a.contains n = false → (a.filter p).contains n = false := by
    intro a p h; rw [Bool.eq_false_iff]; intro hm
    have := (Array.mem_filter.mp (Array.contains_iff_mem.mp hm)).1
    rw [Array.contains_iff_mem.mpr this] at h; cases h
  have hRtIff : ∀ {m0 m1 : FwModule} {ops : Array RuntimeOp},
      m1.imports = ops.mapIdx Fir.Wasm.runtimeImport ++ m0.imports.filter (·.operation?.isNone) →
      (HasExtImport m1 n ↔ HasExtImport m0 n) := by
    intro m0 m1 ops hEq
    unfold HasExtImport; rw [hEq]
    exact ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩
  have hBoxIff : ∀ m0 ops,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (ResidentScalarBox.internalizeOperations m0 ops false) := by
    intro m0 ops
    unfold ResidentScalarBox.internalizeOperations; simp only [Bool.false_eq_true, ite_false]; post
    all_goals exact hasExtImport_of_runtime_u32_filter hNotU32 rfl
  have hBA := @byteArray_selected_imports_iff n
  have hFltRtOne : ∀ m0 op,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeRuntimeOne m0 op) := by
    intro m0 op; unfold internalizeRuntimeOne; post
    exact hRtIff rfl
  have hFltRt : ∀ m0,
      Post (fun r => HasExtImport r n ↔ HasExtImport m0 n) (internalizeRuntime m0) := by
    intro m0 r hr
    unfold internalizeRuntime at hr
    rw [← Array.foldlM_toList] at hr
    generalize (m0.runtimeOperations.filter _).toList = ops at hr
    induction ops generalizing m0 with
    | nil => cases hr; exact Iff.rfl
    | cons op ops ih =>
      rw [List.foldlM_cons] at hr
      obtain ⟨mid, h1, h2⟩ := Linker.bind_ok hr
      exact (ih mid h2).trans (hFltRtOne m0 op mid h1)
  rcases h with rfl | rfl | rfl | rfl
  · unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentFixedWidth.internalizeAvailable at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · exact fixedWidth_selected_imports_iff m _ (hFltNot _ hNotFixed) out ok'
  · unfold applyStep at ok; dsimp only at ok
    have hP : Post (fun r => HasExtImport r n ↔ HasExtImport m n)
        (ResidentFloat.internalizeAvailable m false) := by
      unfold ResidentFloat.internalizeAvailable; simp only [Bool.false_eq_true, ite_false]; post
      all_goals first
        | exact Iff.rfl
        | (have hMid := hFltRt m _ ‹_›
           exact Iff.trans ⟨hasExtImport_of_filter_back,
             hasExtImport_of_notContains_filter (hFltNot _ hNotFloat)⟩ hMid)
    exact hP out (CompiledAbi.mapError_ok ok)
  · unfold applyStep at ok; dsimp only at ok
    exact array_trustedAvailable_imports_iff m (hFltNot _ hNotArrAv) out (CompiledAbi.mapError_ok ok)
  · unfold applyStep at ok; dsimp only at ok
    have ok' := CompiledAbi.mapError_ok ok
    unfold ResidentByteArray.internalizeAvailableTrusted at ok'; dsimp only at ok'
    split at ok'
    · cases ok'; exact Iff.rfl
    · split at ok'
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'; cases hm
        exact hBA m _ trustedCalls (hFltNot _ hNotBA) out sel
      · obtain ⟨mid, hm, sel⟩ := Linker.bind_ok ok'
        exact (hBA mid _ trustedCalls (hFltNot _ hNotBA) out sel).trans
          (hBoxIff m #[.unbox .uint8] mid (CompiledAbi.mapError_ok hm))

private theorem arithmetic (ok : applyStep false .natArithmeticAvailable m = .ok out) :
    ¬ HasExtImport out ``Nat.mod := by
  by_cases h : HasExtImport m ``Nat.mod
  · exact Bool.eq_false_iff.mp (natArithmeticAvailable_installs_op .mod h ok).2.1
  unfold applyStep at ok
  have back : Post (fun r => HasExtImport r ``Nat.mod → HasExtImport m ``Nat.mod)
      (ResidentNatArithmetic.internalizeAvailable m false) := by
    unfold ResidentNatArithmetic.internalizeAvailable
    simp only [Bool.false_eq_true, ite_false]
    post
    all_goals first | exact id | exact hasExtImport_of_filter_back
  exact fun present => h (back _ (CompiledAbi.mapError_ok ok) present)

private def schedule : List Step → Prop → Prop
  | [], _ => True
  | a :: xs, absent =>
    a ≠ .natModStrict ∧ (a = .natModAvailable → absent) ∧
      schedule xs (a = .natArithmeticAvailable ∨ between a ∧ absent)

private theorem mono {p r : Prop} (imp : p → r) (h : schedule ss p) : schedule ss r := by
  induction ss generalizing p r with
  | nil => trivial
  | cons a xs ih =>
    rw [schedule] at h ⊢
    exact ⟨h.1,imp ∘ h.2.1,ih (Or.imp id (And.imp id imp)) h.2.2⟩

def modReady (ss : List Step) (m : FwModule) : Prop := schedule ss (¬ HasExtImport m ``Nat.mod)

private theorem advance (h : modReady (s :: ss) m) (ok : applyStep false s m = .ok out) :
    modReady ss out := by
  unfold modReady at *
  rw [schedule] at h
  refine mono ?_ h.2.2
  rintro (rfl | ⟨mid, before⟩)
  · exact arithmetic ok
  · exact fun present => before ((middle mid ok).mp present)

private theorem batch {xs : List Step} (h : modReady (xs ++ ss) m)
    (ok : applySteps false xs m = .ok out) : modReady ss out := by
  induction xs generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact h
  | cons a xs ih =>
    rw [applySteps] at ok
    obtain ⟨mid,step,rest⟩ := bind_ok ok
    exact ih (advance h step) rest

theorem ready_invariant : PlanInvariant modReady where
  probe h := h
  step _ h ok := advance h ok
  tails {a xs m} _ tail h := by
    unfold modReady at *
    rw [schedule] at h
    refine mono ?_ h.2.2
    rintro (rfl | ⟨mid,_⟩)
    · contradiction
    · rcases mid with rfl | rfl | rfl | rfl <;> contradiction
  plan {xs ss m out} _ h ok := by
    cases emp : xs.isEmpty with
    | true =>
      unfold applyPersistentPlan at ok
      simp only [emp, ↓reduceIte,pure,Except.pure,Except.ok.injEq] at ok
      cases ok
      have eq := Array.isEmpty_iff_size_eq_zero.mp emp
      simpa [Array.eq_empty_of_size_eq_zero eq] using h
    | false =>
      have result : Post (fun r => ∃ p, applySteps false xs.toList (probeModule m) = .ok p ∧
          (HasExtImport r ``Nat.mod ↔ HasExtImport p ``Nat.mod)) (applyPersistentPlan xs m) := by
        unfold applyPersistentPlan
        simp only [emp, Bool.false_eq_true, ↓reduceIte]
        post
        exact ⟨_, ‹_›, ⟨hasExtImport_of_runtime_filter_back, hasExtImport_of_runtime_filter⟩⟩
      obtain ⟨p,hp,equiv⟩ := result out ok
      exact mono (mt equiv.mp) (batch (m := probeModule m) h hp)

theorem scheduled (source m : FwModule) :
    modReady ((ResidentLinker.availableCommonSteps source).toList ++
      ResidentLinker.closedApplicationFamilySteps.toList) m := by
  suffices ∀ xs : List Step, (∀ a ∈ xs, a ∈ ResidentLinker.commonSteps.toList) →
      ∀ p : Prop, schedule (xs ++ ResidentLinker.closedApplicationFamilySteps.toList) p by
    exact this _ (fun _ ha => Array.mem_toList_iff.mpr (Array.mem_filter.mp
      (Array.mem_toList_iff.mp ha)).1) _
  intro xs
  induction xs with
  | nil => simp [ResidentLinker.closedApplicationFamilySteps, schedule, between]
  | cons a xs ih =>
    intro sub p
    have ne : a ≠ .natModStrict ∧ a ≠ .natModAvailable := by
      have mem := sub a (by simp)
      simp [ResidentLinker.commonSteps] at mem
      grind
    rw [List.cons_append,schedule]
    exact ⟨ne.1,fun e => False.elim (ne.2 e), ih (fun z hz => sub z (by simp [hz])) _⟩

theorem no_strict (h : modReady (s :: ss) m) : s ≠ .natModStrict := by
  unfold modReady at h
  rw [schedule] at h
  exact h.1

theorem unchanged (h : modReady (.natModAvailable :: ss) m)
    (ok : applyStep false .natModAvailable m = .ok out) : out = m := by
  unfold modReady at h
  rw [schedule] at h
  exact natModAvailable_noop_of_no_import (Bool.eq_false_iff.mpr (h.2.1 rfl)) ok

end FirTalos.Binary.NatDivGeneric
