import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch1

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

/-! ### Part 5.4: Phase B (`.cacheSets`), Phase C (`plan2Batch`), and Phase D (Full Linker + Panic Report) -/

theorem cacheGlobalBacked_of_noCacheGlobal (m : Fir.Wasm.Module) (fnName : Name)
    (calls : List Name) (xs : List Instruction) :
    NoCacheGlobalAccessInInstrs m.cacheGlobalCount xs →
    CacheGlobalIndicesBackedInInstrs m fnName calls xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hNo
      cases xs with
      | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
      | cons i rest =>
          unfold NoCacheGlobalAccessInInstrs at hNo
          unfold CacheGlobalIndicesBackedInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hNo.2⟩
          cases i with
          | globalGet idx _ | globalSet idx _ =>
              intro hLt; exact absurd hLt (Nat.not_lt.mpr hNo.1)
          | block _ b | loop _ b =>
              exact ih (sizeOf b) (by simp +arith) b rfl hNo.1
          | ifElse t e =>
              exact ⟨ih (sizeOf t) (by simp +arith) t rfl hNo.1.1,
                     ih (sizeOf e) (by simp +arith) e rfl hNo.1.2⟩
          | _ => trivial

theorem mem_foldl_instructionCalls_of_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f) (xs : List Instruction) (c : Name) :
    c ∈ xs.foldl instructionCalls [] → c ∈ (xs.map f).foldl instructionCalls [] := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => intro h; cases h
      | cons i rest =>
          intro hMem
          simp only [List.foldl_cons, List.map_cons] at hMem ⊢
          rw [foldl_instructionCalls_append, List.mem_append] at hMem ⊢
          rcases hMem with hR | hI
          · exact Or.inl (ih (sizeOf rest) (by simp +arith) rest rfl hR)
          · refine Or.inr ?_
            have hFi := hf i
            cases i with
            | call t =>
                cases t with
                | declaration d =>
                    dsimp only at hFi; rw [hFi]; exact hI
                | runtime op =>
                    unfold instructionCalls at hI; cases hI
            | block lbl b =>
                dsimp only at hFi; rw [hFi]; unfold instructionCalls at hI ⊢
                exact ih (sizeOf b) (by simp +arith) b rfl hI
            | loop lbl b =>
                dsimp only at hFi; rw [hFi]; unfold instructionCalls at hI ⊢
                exact ih (sizeOf b) (by simp +arith) b rfl hI
            | ifElse t e =>
                dsimp only at hFi; rw [hFi]; unfold instructionCalls at hI ⊢
                rw [foldl_instructionCalls_append, List.mem_append] at hI ⊢
                rcases hI with hE | hT
                · exact Or.inl (ih (sizeOf e) (by simp +arith) e rfl hE)
                · exact Or.inr (ih (sizeOf t) (by simp +arith) t rfl hT)
            | _ =>
                unfold instructionCalls at hI; cases hI

theorem cacheGlobalBacked_map_runtimeCallMap
    (lookup : RuntimeOp → Option Name) (f : Instruction → Instruction)
    (hf : IsRuntimeCallMap lookup f)
    (m1 m2 : Fir.Wasm.Module) (fnName : Name) (calls1 calls2 : List Name) (xs : List Instruction)
    (hInit : m2.initializers = m1.initializers)
    (hCalls : ∀ c ∈ calls1, c ∈ calls2) :
    CacheGlobalIndicesBackedInInstrs m1 fnName calls1 xs →
    CacheGlobalIndicesBackedInInstrs m2 fnName calls2 (xs.map f) := by
  have hCC : m2.cacheGlobalCount = m1.cacheGlobalCount := by
    simp [Module.cacheGlobalCount, hInit]
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hB
      cases xs with
      | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
      | cons i rest =>
          unfold CacheGlobalIndicesBackedInInstrs at hB
          simp only [List.map_cons]
          unfold CacheGlobalIndicesBackedInInstrs
          refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hB.2⟩
          have hFi := hf i
          cases i with
          | globalGet idx k =>
              dsimp only at hFi; rw [hFi]
              intro hLt
              obtain ⟨nm, hNm, hOr⟩ := hB.1 (hCC ▸ hLt)
              exact ⟨nm, hInit ▸ hNm, hOr.imp_right (hCalls nm)⟩
          | globalSet idx k =>
              dsimp only at hFi; rw [hFi]
              intro hLt
              obtain ⟨nm, hNm, hOr⟩ := hB.1 (hCC ▸ hLt)
              exact ⟨nm, hInit ▸ hNm, hOr.imp_right (hCalls nm)⟩
          | block lbl b =>
              dsimp only at hFi; rw [hFi]
              exact ih (sizeOf b) (by simp +arith) b rfl hB.1
          | loop lbl b =>
              dsimp only at hFi; rw [hFi]
              exact ih (sizeOf b) (by simp +arith) b rfl hB.1
          | ifElse t e =>
              dsimp only at hFi; rw [hFi]
              exact ⟨ih (sizeOf t) (by simp +arith) t rfl hB.1.1,
                     ih (sizeOf e) (by simp +arith) e rfl hB.1.2⟩
          | call t =>
              cases t with
              | declaration d => dsimp only at hFi; rw [hFi]; trivial
              | runtime op =>
                  dsimp only at hFi
                  cases hL : lookup op <;> (rw [hL] at hFi; rw [hFi]; trivial)
          | _ =>
              dsimp only at hFi; rw [hFi]; trivial

theorem markPersistent_ok_and_meta (descs : Array (Array AbiKind)) (c : Nat)
    (hD : descs.size < UInt32.size)
    (hDS : ∀ d ∈ descs, d.size < UInt32.size) :
    ∃ fn,
      rcaMarkPersistentFn descs = .ok fn ∧
      fn.name = rcaMarkPersistentName ∧
      fn.params = #[(⟨`object⟩, .tobject)] ∧
      fn.results = #[] ∧
      (∀ i ∈ fn.body, NoRuntimeOpInstr i) ∧
      NoCacheGlobalAccessInInstrs c fn.body := by
  have hDescBody : ∀ (i : Nat),
      ∃ body, rcaDescriptorBody descs i = .ok body ∧
        (∀ x ∈ body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs c body := by
    intro i
    induction hRem : descs.size - i using Nat.strongRecOn generalizing i with
    | _ rem ih =>
        subst hRem
        unfold rcaDescriptorBody
        split
        · next hLt =>
            have hNotOvf : (UInt32.size ≤ i || UInt32.size ≤ descs[i].size) = false := by
              have h1 : ¬ UInt32.size ≤ i := by omega
              have h2 : ¬ UInt32.size ≤ descs[i].size := Nat.not_le.mpr (hDS descs[i] (Array.getElem_mem hLt))
              simp [h1, h2]
            obtain ⟨rest, hRest, hRestNR, hRestNC⟩ := ih (descs.size - (i + 1)) (by omega) (i + 1) rfl
            simp only [hNotOvf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
              pure, Except.pure, hRest]
            have hOwnedNR : ∀ x ∈ rcaDescriptorOwnedFields descs[i], NoRuntimeOpInstr x := by
              intro x hx
              unfold rcaDescriptorOwnedFields at hx
              obtain ⟨⟨k, idx⟩, _, hIn⟩ := List.mem_flatMap.mp hx
              dsimp only at hIn
              split at hIn
              · unfold rcaMarkCaptureChild at hIn
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
                rcases hIn with rfl | rfl | rfl <;> simp [NoRuntimeOpInstr]
              · cases hIn
            have hOwnedNC : NoCacheGlobalAccessInInstrs c (rcaDescriptorOwnedFields descs[i]) := by
              unfold rcaDescriptorOwnedFields
              refine noCacheGlobal_flatMap c _ _ fun ⟨k, idx⟩ _ => ?_
              dsimp only
              split
              · unfold rcaMarkCaptureChild; repeat (unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩)
                unfold NoCacheGlobalAccessInInstrs; trivial
              · unfold NoCacheGlobalAccessInInstrs; trivial
            refine ⟨_, rfl, ?_, ?_⟩
            · intro x hx
              simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (rfl | rfl | rfl) | rfl
              · simp [NoRuntimeOpInstr]
              · simp [NoRuntimeOpInstr]
              · simp [NoRuntimeOpInstr]
              · simp only [NoRuntimeOpInstr]; refine ⟨?_, hRestNR⟩
                intro y hy
                simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with (rfl | rfl | rfl) | rfl
                · simp [NoRuntimeOpInstr]
                · simp [NoRuntimeOpInstr]
                · simp [NoRuntimeOpInstr]
                · simp only [NoRuntimeOpInstr]
                  refine ⟨?_, fun z hz => by simp at hz; subst hz; simp [NoRuntimeOpInstr]⟩
                  intro z hz
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
                  rcases hz with hO | rfl
                  · exact hOwnedNR z hO
                  · simp [NoRuntimeOpInstr]
            · refine noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ ?_ ?_) ?_
              · unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
              · unfold rcaEqualsConst; repeat (unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩)
                unfold NoCacheGlobalAccessInInstrs; trivial
              · unfold NoCacheGlobalAccessInInstrs
                refine ⟨⟨?_, hRestNC⟩, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
                refine noCacheGlobal_append c _ _ (noCacheGlobal_append c _ _ ?_ ?_) ?_
                · unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩
                · unfold rcaEqualsConst; repeat (unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩)
                  unfold NoCacheGlobalAccessInInstrs; trivial
                · unfold NoCacheGlobalAccessInInstrs
                  refine ⟨⟨noCacheGlobal_append c _ _ hOwnedNC (by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩),
                    by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩⟩,
                    by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        · exact ⟨[.unreachable], rfl,
            fun x hx => by simp at hx; subst hx; simp [NoRuntimeOpInstr],
            by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩⟩
  obtain ⟨descB, hDB, hDBNR, hDBNC⟩ := hDescBody 0
  have hNotOvf : ¬ UInt32.size ≤ descs.size := Nat.not_le.mpr hD
  unfold rcaMarkPersistentFn rcaAlignedBody rcaLiveBody rcaOwnedBody
  simp only [hNotOvf, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, hDB]
  have hSlotsNR : ∀ x ∈ rcaMarkSlots rcaConstructorLoop, NoRuntimeOpInstr x :=
    fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x hx)
  have hSlotsNC : NoCacheGlobalAccessInInstrs c (rcaMarkSlots rcaConstructorLoop) :=
    noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
  have hOpaqueNR : ∀ x ∈ rcaOpaqueBody, NoRuntimeOpInstr x :=
    fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x hx)
  have hOpaqueNC : NoCacheGlobalAccessInInstrs c rcaOpaqueBody :=
    noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
  have hFreedNR : ∀ x ∈ rcaCanonicalFreedBody, NoRuntimeOpInstr x :=
    fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x hx)
  have hFreedNC : NoCacheGlobalAccessInInstrs c rcaCanonicalFreedBody :=
    noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
  have hOwnedNR : ∀ x ∈ ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.constructor.code ++
      [.ifElse (rcaMarkSlots rcaConstructorLoop)
        ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.closure.code ++
          [.ifElse descB
            ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse rcaOpaqueBody [.ret]])])]), NoRuntimeOpInstr x := by
    intro x hx
    simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | rfl
    · simp [NoRuntimeOpInstr]
    · simp [NoRuntimeOpInstr]
    · simp [NoRuntimeOpInstr]
    · simp only [NoRuntimeOpInstr]; refine ⟨hSlotsNR, ?_⟩
      intro y hy
      simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (rfl | rfl | rfl) | rfl
      · simp [NoRuntimeOpInstr]
      · simp [NoRuntimeOpInstr]
      · simp [NoRuntimeOpInstr]
      · simp only [NoRuntimeOpInstr]; refine ⟨hDBNR, ?_⟩
        intro z hz
        simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (rfl | rfl | rfl) | rfl
        · simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
        · simp only [NoRuntimeOpInstr]
          exact ⟨hOpaqueNR, fun w hw => by simp at hw; subst hw; simp [NoRuntimeOpInstr]⟩
  have hOwnedNC : NoCacheGlobalAccessInInstrs c
      ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.constructor.code ++
      [.ifElse (rcaMarkSlots rcaConstructorLoop)
        ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.closure.code ++
          [.ifElse descB
            ([.localGet ⟨`kind⟩] ++ rcaEqualsConst .uint32 Concrete.ObjectKind.opaque.code ++
              [.ifElse rcaOpaqueBody [.ret]])])]) := by
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨hSlotsNC, noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨hDBNC, noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    unfold NoCacheGlobalAccessInInstrs
    exact ⟨⟨hOpaqueNC, by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
  have hNR_of : ∀ {xs : List Instruction} {x : Instruction},
      x ∈ xs → xs.all noRuntimeOpBool = true → NoRuntimeOpInstr x :=
    fun hx h => noRuntimeOp_of_bool _ (List.all_eq_true.mp h _ hx)
  refine ⟨_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [NoRuntimeOpInstr]
    · simp [NoRuntimeOpInstr]
    · simp [NoRuntimeOpInstr]
    · simp only [NoRuntimeOpInstr]
      refine ⟨fun y hy => by simp at hy; subst hy; simp [NoRuntimeOpInstr], ?_⟩
      intro y hy
      simp only [rcaEqualsConst, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (rfl | rfl | rfl) | rfl
      · simp [NoRuntimeOpInstr]
      · simp [NoRuntimeOpInstr]
      · simp [NoRuntimeOpInstr]
      · simp only [NoRuntimeOpInstr]
        refine ⟨fun z hz => by simp at hz; subst hz; simp [NoRuntimeOpInstr], ?_⟩
        intro z hz
        simp only [List.mem_append] at hz
        rcases hz with (hP1 | hP2) | ((hA1 | hA2) | hA3)
        · exact hNR_of hP1 (by decide +kernel)
        · exact hNR_of hP2 (by decide +kernel)
        · exact hNR_of hA1 (by decide +kernel)
        · exact hNR_of hA2 (by decide +kernel)
        · simp only [List.mem_singleton] at hA3; subst hA3
          simp only [NoRuntimeOpInstr]; refine ⟨?_, ?_⟩
          · intro w hw
            simp only [List.mem_append] at hw
            rcases hw with (hL1 | hL2) | hL3
            · exact hNR_of hL1 (by decide +kernel)
            · exact hNR_of hL2 (by decide +kernel)
            · simp only [List.mem_singleton] at hL3; subst hL3
              simp only [NoRuntimeOpInstr]
              refine ⟨fun u hu => by simp at hu; subst hu; simp [NoRuntimeOpInstr], ?_⟩
              intro u hu
              simp only [List.mem_append] at hu
              rcases hu with (hPre1 | hPre2) | hOw
              · exact hNR_of hPre1 (by decide +kernel)
              · exact hNR_of hPre2 (by decide +kernel)
              · exact hOwnedNR u (by
                  unfold rcaEqualsConst
                  simp only [List.mem_append]
                  exact hOw)
          · intro w hw
            simp only [List.mem_append] at hw
            rcases hw with hPre | hFr
            · exact hNR_of hPre (by decide +kernel)
            · exact hFreedNR w hFr
  · repeat (unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩)
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩, ?_⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩, ?_⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨?_, noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) hFreedNC⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩
    refine noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) ?_
    unfold NoCacheGlobalAccessInInstrs
    refine ⟨⟨by unfold NoCacheGlobalAccessInInstrs; exact ⟨trivial, by unfold NoCacheGlobalAccessInInstrs; trivial⟩,
      noCacheGlobal_append c _ _ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)) hOwnedNC⟩,
      by unfold NoCacheGlobalAccessInInstrs; trivial⟩

theorem cacheSet_ok_and_meta (ord c : Nat) (initName : Name) (val : AbiKind)
    (floorIdx? : Option Nat)
    (hWf : (RuntimeOp.cacheSet initName val).abiWellFormed = true)
    (hFl : ∀ idx, floorIdx? = some idx → c ≤ idx) :
    ∃ fn,
      rcaCacheSetFn ord (.cacheSet initName val) floorIdx? = .ok fn ∧
      fn.name = ResidentCache.cacheSetName ord ∧
      fn.signature = (RuntimeOp.cacheSet initName val).signature ∧
      (∀ i ∈ fn.body, NoRuntimeOpInstr i) ∧
      NoCacheGlobalAccessInInstrs c fn.body := by
  unfold rcaCacheSetFn
  simp only [hWf, ↓reduceIte, pure, Except.pure]
  refine ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature], ?_, ?_⟩
  · intro x hx
    cases floorIdx? with
    | none =>
        cases hObj : val.isObjectLike <;> simp only [hObj, Bool.false_eq_true, ↓reduceIte,
          List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        · rcases hx with rfl | rfl <;> simp [NoRuntimeOpInstr]
        · rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp [NoRuntimeOpInstr]
    | some idx =>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl)
        · simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
        · simp only [NoRuntimeOpInstr]; refine ⟨?_, ?_⟩
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp [NoRuntimeOpInstr]
            · simp [NoRuntimeOpInstr]
            · simp [NoRuntimeOpInstr]
            · simp [NoRuntimeOpInstr]
            · simp [NoRuntimeOpInstr]
            · simp [NoRuntimeOpInstr]
            · simp only [NoRuntimeOpInstr]
              exact ⟨(fun _ h => by cases h), (fun z hz => by simp at hz; subst hz; simp [NoRuntimeOpInstr])⟩
          · intro y hy
            cases hObj : val.isObjectLike with
            | false =>
                simp only [hObj, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                  List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl <;> simp [NoRuntimeOpInstr]
            | true =>
                simp only [hObj, ↓reduceIte, List.mem_append,
                  List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with (rfl | rfl) | (rfl | rfl) <;> simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
        · simp [NoRuntimeOpInstr]
  · cases hF : floorIdx? with
    | none =>
        cases hObj : val.isObjectLike <;> simp only [hObj, Bool.false_eq_true, ↓reduceIte]
        · exact noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
        · exact noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
    | some idx =>
        have hGe := hFl idx hF
        refine noCacheGlobal_append c _ _ ?_ (noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel))
        repeat (unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩)
        unfold NoCacheGlobalAccessInInstrs
        refine ⟨⟨noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel), ?_⟩,
          by unfold NoCacheGlobalAccessInInstrs; trivial⟩
        refine noCacheGlobal_append c _ _ ?_ ?_
        · cases hObj : val.isObjectLike <;> simp only [hObj, Bool.false_eq_true, ↓reduceIte]
          · unfold NoCacheGlobalAccessInInstrs; trivial
          · exact noCacheGlobal_of_noGlobalAccess c _ (by decide +kernel)
        · unfold NoCacheGlobalAccessInInstrs; refine ⟨trivial, ?_⟩
          unfold NoCacheGlobalAccessInInstrs; refine ⟨hGe, by unfold NoCacheGlobalAccessInInstrs; trivial⟩

theorem cacheAwareRewind_noRt_noCacheGlob (frontIdx floorIdx c : Nat)
    (h1 : c ≤ frontIdx) (h2 : c ≤ floorIdx) :
    (∀ i ∈ (ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx).body, NoRuntimeOpInstr i) ∧
    NoCacheGlobalAccessInInstrs c (ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx).body := by
  have hNorm : normRemapInstrs id (ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx).body =
      normRemapInstrs (fun k => if k == 0 then frontIdx else floorIdx)
        (ResidentAllocator.cacheAwareRewindFunction 0 1).body := rfl
  refine ⟨fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp
      (noRuntimeOp_of_normRemap_eq (fun k => if k == 0 then frontIdx else floorIdx) _ _ hNorm (by decide +kernel)) i hi),
    noCacheGlobal_of_normRemap_eq (fun k => if k == 0 then frontIdx else floorIdx) c _ _ hNorm
      (fun k => by split <;> omega)⟩

/-- Phase B: `rlApplyStep false .cacheSets` succeeds on the post-Plan-1 module `m2`,
eliminating every `.cacheSet` runtime op, installing `fir_mark_persistent` / `fir_cache_set_*`
and (when a retained object cache exists) the persistent-floor global and `cacheAwareRewindFunction`,
while preserving `validateModule`, `CacheGlobalsBacked`, allocator/ownership helpers,
and all non-rewind `NoRuntimeOpInstr` functions verbatim. -/
theorem internalizeCacheSets_ok_of_post_plan1
    (m2 : Fir.Wasm.Module) (frontPos : Nat)
    (hVal : validateModule m2 = .ok ())
    (hCache : CacheGlobalsBacked m2)
    (hMem : m2.memory = some ResidentRuntime.residentMemory)
    (hImps : m2.imports = m2.runtimeOperations.mapIdx runtimeImport)
    (hFamFns : ∀ fn ∈ m2.functions.toList, coreFamilyOfName fn.name ≤ 13)
    (hFamExps : ∀ e ∈ m2.exports.toList, coreFamilyOfName e ≤ 13)
    (hCD : m2.closureDescriptors.size < UInt32.size)
    (hCDS : ∀ d ∈ m2.closureDescriptors, d.size < UInt32.size)
    (hFrontLt : frontPos < m2.globals.size)
    (hFrontGlob : m2.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocIn : ∀ f ∈ (ResidentAllocator.functions (m2.cacheGlobalKinds.size + frontPos)).toList,
      f ∈ m2.functions.toList)
    (hOnceIn : rrcIncOnceFn ∈ m2.functions.toList)
    (hDecIn : ∃ df ∈ m2.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
      df.signature = { params := #[.tobject, .uint32], results := #[] }) :
    ∃ (m3 : Fir.Wasm.Module) (floorPos? : Option Nat),
      rlApplyStep false .cacheSets m2 = .ok m3 ∧
      validateModule m3 = .ok () ∧
      CacheGlobalsBacked m3 ∧
      m3.memory = some ResidentRuntime.residentMemory ∧
      m3.imports = m3.runtimeOperations.mapIdx runtimeImport ∧
      m3.initializers = m2.initializers ∧
      m3.closureDispatch = m2.closureDispatch ∧
      m3.closureDescriptors = m2.closureDescriptors ∧
      m3.dataSegments = m2.dataSegments ∧
      m3.functions.size ≥ m2.functions.size ∧
      (∀ i (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
        (m2.functions[i].name ≠ ResidentAllocator.rewindName →
          (∀ j ∈ m2.functions[i].body, NoRuntimeOpInstr j) → m3.functions[i] = m2.functions[i])) ∧
      (∀ i (h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
        1 ≤ coreFamilyOfName m3.functions[i].name) ∧
      (∀ e ∈ m2.exports.toList, e ∈ m3.exports.toList) ∧
      (∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14) ∧
      (∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14) ∧
      (∀ op ∈ m3.runtimeOperations.toList, op ∈ m2.runtimeOperations.toList ∧ ResidentCache.isCacheSet op = false) ∧
      m3.runtimeOperations.toList.Nodup ∧
      frontPos < m3.globals.size ∧
      m3.globals[frontPos]? = some rprHeapStartGlobal ∧
      ResidentAllocator.frontierFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.setFrontierFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.allocateFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.recycleFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      ResidentAllocator.oomTrapFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList ∧
      rrcIncOnceFn ∈ m3.functions.toList ∧
      (∃ df ∈ m3.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
        df.signature = { params := #[.tobject, .uint32], results := #[] }) ∧
      (match floorPos? with
       | none => ResidentAllocator.rewindFunction (m3.cacheGlobalKinds.size + frontPos) ∈ m3.functions.toList
       | some floorPos =>
           floorPos < m3.globals.size ∧ floorPos ≠ frontPos ∧
           m3.globals[floorPos]? = some rprHeapStartGlobal ∧
           ResidentAllocator.cacheAwareRewindFunction
             (m3.cacheGlobalKinds.size + frontPos) (m3.cacheGlobalKinds.size + floorPos) ∈ m3.functions.toList) := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m2 := (moduleShapeFacts_iff m2).mp hParts.1
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.fnNamesNodup
  have hM2RtNd : m2.runtimeOperations.toList.Nodup := by
    have hK := firstDuplicateIndexed?_none_nodup _ hFacts.importKeysNodup
    rw [hImps] at hK
    have hMap : ((m2.runtimeOperations.mapIdx runtimeImport).map (·.key)).toList =
        m2.runtimeOperations.toList.map ImportKey.runtime := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp [runtimeImport]
    rw [hMap] at hK
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hK)
    have hNe := hPw a b (by simpa using ha) (by simpa using hb) hlt
    simp only [List.getElem_map] at hNe
    exact hNe (congrArg ImportKey.runtime hEq)
  have hM2Cover := (runtimeOperationsCover_iff m2.runtimeOperations (collectRuntimeOps m2.functions)).mp hFacts.rtOpsCover
  have hM2RtMem := (collectRuntimeOps_nodup_and_mem m2.functions).2
  have ⟨hM2IdxRt, hM2IdxDecl, hM2Call⟩ := checkIndex_eq_of_runtimeImports m2 hImps hM2FnNd
  have hCKSz2 : m2.cacheGlobalKinds.size = m2.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hVal
  have hFrontFnIn : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hSetFrontFnIn : ResidentAllocator.setFrontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hRewindFnIn : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hAllocFnIn : ResidentAllocator.allocateFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hRecFnIn : ResidentAllocator.recycleFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  have hOomFnIn : ResidentAllocator.oomTrapFunction (m2.cacheGlobalKinds.size + frontPos) ∈ m2.functions.toList :=
    hAllocIn _ (by unfold ResidentAllocator.functions; simp)
  let ops := m2.runtimeOperations.filter ResidentCache.isCacheSet
  by_cases hEmp : ops.isEmpty = true
  · refine ⟨m2, none, ?_, hVal, hCache, hMem, hImps, rfl, rfl, rfl, rfl, Nat.le_refl _,
      fun _ _ _ => ⟨rfl, rfl, fun _ _ => rfl⟩,
      fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2),
      fun _ h => h,
      fun fn hfn => Nat.le_trans (hFamFns fn hfn) (by omega),
      fun e he => Nat.le_trans (hFamExps e he) (by omega),
      fun op hop => ⟨hop, ?_⟩, hM2RtNd, hFrontLt, hFrontGlob,
      hFrontFnIn, hSetFrontFnIn, hAllocFnIn, hRecFnIn, hOomFnIn, hOnceIn, hDecIn, hRewindFnIn⟩
    · have hInt : ResidentCache.internalizeCacheSets m2 false = .ok m2 := by
        unfold ResidentCache.internalizeCacheSets
        have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
        have hE : (m2.runtimeOperations.filter ResidentCache.isCacheSet).isEmpty = true := hEmp
        simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, Bool.not_true, hE,
          Bind.bind, Except.bind, pure, Except.pure]
      unfold rlApplyStep rlTransform; dsimp only; rw [hInt]; rfl
    · cases hC : ResidentCache.isCacheSet op with
      | false => rfl
      | true =>
          have hIn : op ∈ ops.toList := by
            simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hop, hC⟩
          have hSz : ops.size = 0 := by simpa [Array.isEmpty] using hEmp
          have hLen : ops.toList.length = 0 := by simpa using hSz
          rw [List.eq_nil_of_length_eq_zero hLen] at hIn; cases hIn
  · have hEmpF : ops.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    let needsPersistence := ops.any fun op => match op with | .cacheSet _ v => v.isObjectLike | _ => false
    let needsPersistentFloor := ops.any (rcaRetainedObjCache m2)
    let persistentFloorIndex : Option Nat :=
      if needsPersistentFloor then some (m2.cacheGlobalCount + m2.globals.size) else none
    let rewrites : List (RuntimeOp × Name) := ops.toList.zipIdx.map fun (op, ord) => (op, ResidentCache.cacheSetName ord)
    let reservedNames : List Name := (if needsPersistence then [rcaMarkPersistentName] else []) ++ rewrites.map (·.2)
    have hFrontAny : m2.functions.any (·.name == ResidentAllocator.frontierName) = true := by
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFrontFnIn)
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; dsimp only [ResidentAllocator.frontierFunction]; exact beq_self_eq_true _⟩
    have hNotRes : ∀ nm, coreFamilyOfName nm = 14 → rcaReserved m2 nm = false := by
      intro nm hFam14
      unfold rcaReserved
      have hImpF : m2.imports.any (·.declaration? == some nm) = false := by
        cases hA : m2.imports.any (·.declaration? == some nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hD : m2.imports[i] ∈ m2.runtimeOperations.mapIdx runtimeImport := hImps ▸ Array.getElem_mem hi
            obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp hD
            have hDecl : (m2.runtimeOperations.mapIdx runtimeImport)[k].declaration? = none := by
              simp [runtimeImport, Import.declaration?]
            rw [← hAt, hDecl] at hEq; cases hEq
      have hFnF : m2.functions.any (·.name == nm) = false := by
        cases hA : m2.functions.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hLe := hFamFns _ (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
            rw [beq_iff_eq.mp hEq, hFam14] at hLe; omega
      have hExpF : m2.exports.contains nm = false := by
        cases hC : m2.exports.contains nm with
        | false => rfl
        | true =>
            have hLe := hFamExps nm ((array_contains_iff_mem _ _).mp hC)
            rw [hFam14] at hLe; omega
      simp only [hImpF, hFnF, hExpF, Bool.or_false]
    have hResNone : reservedNames.find? (rcaReserved m2) = none := by
      rw [List.find?_eq_none]; intro nm hnm
      simp only [reservedNames, List.mem_append, List.mem_map] at hnm
      have hF14 : coreFamilyOfName nm = 14 := by
        rcases hnm with hMP | ⟨⟨op, nm'⟩, hIn, rfl⟩
        · split at hMP
          · simp only [List.mem_singleton] at hMP; subst hMP; exact coreFamilyOfName_markPersistent
          · cases hMP
        · simp only [rewrites, List.mem_map] at hIn
          obtain ⟨⟨op', ord⟩, _, hEq⟩ := hIn
          have hNmEq : nm' = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
          rw [hNmEq]; exact coreFamilyOfName_cacheSet ord
      rw [hNotRes nm hF14]; decide
    have hFloorImpliesPers : needsPersistentFloor = true → needsPersistence = true := by
      intro hFl
      obtain ⟨i, hi, hAt⟩ := Array.any_eq_true.mp hFl
      refine Array.any_eq_true.mpr ⟨i, hi, ?_⟩
      unfold rcaRetainedObjCache at hAt
      cases hOp : ops[i] with
      | cacheSet init k =>
          rw [hOp] at hAt; simp only [Bool.and_eq_true] at hAt; exact hAt.1
      | _ => rw [hOp] at hAt; cases hAt
    have hOpsSpec : ∀ op ∈ ops.toList, ∃ init val, op = .cacheSet init val ∧
        op ∈ m2.runtimeOperations.toList ∧ op.abiWellFormed = true := by
      intro op hop
      simp only [ops, Array.toList_filter, List.mem_filter] at hop
      obtain ⟨hInM2, hIsCS⟩ := hop
      have hWf : op.abiWellFormed = true := ((validateOperations_iff _ 0).mp hFacts.rtOpsValid op hInM2).1
      cases op with
      | cacheSet init val => exact ⟨init, val, rfl, hInM2, hWf⟩
      | _ => unfold ResidentCache.isCacheSet at hIsCS; cases hIsCS
    have hWrappers : ∃ ws : List Function,
        (ops.toList.zipIdx.mapM fun (op, ord) =>
          rcaCacheSetFn ord op (if rcaRetainedObjCache m2 op then persistentFloorIndex else none)) = .ok ws ∧
        ws.length = ops.size ∧
        (∀ (k : Nat) (hk1 : k < ops.size) (hk2 : k < ws.length),
          ws[k].name = ResidentCache.cacheSetName k ∧
          ws[k].signature = ops[k].signature ∧
          (∀ x ∈ ws[k].body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs m2.cacheGlobalCount ws[k].body ∧
          rcaCacheSetFn k ops[k] (if rcaRetainedObjCache m2 ops[k] then persistentFloorIndex else none) = .ok ws[k]) := by
      have hEach : ∀ p ∈ ops.toList.zipIdx, ∃ fn,
          rcaCacheSetFn p.2 p.1 (if rcaRetainedObjCache m2 p.1 then persistentFloorIndex else none) = .ok fn ∧
          fn.name = ResidentCache.cacheSetName p.2 ∧
          fn.signature = p.1.signature ∧
          (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs m2.cacheGlobalCount fn.body := by
        intro ⟨op, ord⟩ hp
        obtain ⟨init, val, rfl, _, hWf⟩ := hOpsSpec op (mem_fst_of_mem_zipIdx hp)
        exact cacheSet_ok_and_meta ord m2.cacheGlobalCount init val _ hWf (fun idx hIdx => by
          split at hIdx
          · simp only [persistentFloorIndex] at hIdx
            split at hIdx
            · injection hIdx with hEq; omega
            · cases hIdx
          · cases hIdx)
      have hGen : ∀ (ps : List (RuntimeOp × Nat)),
          (∀ p ∈ ps, ∃ fn,
            rcaCacheSetFn p.2 p.1 (if rcaRetainedObjCache m2 p.1 then persistentFloorIndex else none) = .ok fn ∧
            fn.name = ResidentCache.cacheSetName p.2 ∧
            fn.signature = p.1.signature ∧
            (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
            NoCacheGlobalAccessInInstrs m2.cacheGlobalCount fn.body) →
          ∃ ws : List Function,
            (ps.mapM fun (op, ord) =>
              rcaCacheSetFn ord op (if rcaRetainedObjCache m2 op then persistentFloorIndex else none)) = .ok ws ∧
            ws.length = ps.length ∧
            ∀ (k : Nat) (hk1 : k < ps.length) (hk2 : k < ws.length),
              ws[k].name = ResidentCache.cacheSetName ps[k].2 ∧
              ws[k].signature = ps[k].1.signature ∧
              (∀ x ∈ ws[k].body, NoRuntimeOpInstr x) ∧
              NoCacheGlobalAccessInInstrs m2.cacheGlobalCount ws[k].body ∧
              rcaCacheSetFn ps[k].2 ps[k].1 (if rcaRetainedObjCache m2 ps[k].1 then persistentFloorIndex else none) = .ok ws[k] := by
        intro ps; induction ps with
        | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
        | cons p tl ih =>
            intro hAll
            obtain ⟨fn, hOk, hNm, hSig, hNR, hNC⟩ := hAll p List.mem_cons_self
            obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := ih fun q hq => hAll q (List.mem_cons_of_mem _ hq)
            refine ⟨fn :: ws, ?_, by simp [hWsLen], fun k hk1 hk2 => ?_⟩
            · simp only [List.mapM_cons, hOk, hWsOk, Bind.bind, Except.bind, pure, Except.pure]
            · cases k with
              | zero => exact ⟨hNm, hSig, hNR, hNC, hOk⟩
              | succ k' => exact hWsAt k' (by simpa using hk1) (by simpa using hk2)
      obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := hGen ops.toList.zipIdx hEach
      refine ⟨ws, hWsOk, by simpa using hWsLen, fun k hk1 hk2 => ?_⟩
      have hZ := hWsAt k (by simpa using hk1) hk2
      simp only [List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList] at hZ
      exact hZ
    obtain ⟨ws, hWsOk, hWsLen, hWsAt⟩ := hWrappers
    obtain ⟨mpFn, hMpOk, hMpNm, hMpP, hMpR, hMpNR, hMpNC⟩ := markPersistent_ok_and_meta m2.closureDescriptors m2.cacheGlobalCount hCD hCDS
    let persistence : Array Function := if needsPersistence then #[mpFn] else #[]
    have hPersOk : (if needsPersistence = true then do let x ← rcaMarkPersistentFn m2.closureDescriptors; pure #[x] else pure #[]) =
        Except.ok persistence := by
      cases hNP : needsPersistence <;> simp [persistence, hNP, hMpOk, Bind.bind, Except.bind, pure, Except.pure]
    let fns1 := (m2.functions.map (rcaRewriteFn rewrites)) ++ persistence ++ ws.toArray
    let rtOps1 := collectRuntimeOps fns1
    let extImps1 := m2.imports.filter (·.operation?.isNone)
    let exps1 := rewrites.foldl (init := m2.exports) fun es (_, nm) => addUnique es nm
    let res1 : Fir.Wasm.Module := {
      m2 with
      imports := rtOps1.mapIdx runtimeImport ++ extImps1
      functions := fns1
      exports := exps1
      runtimeOperations := rtOps1
      globals := if needsPersistentFloor then m2.globals.push rprHeapStartGlobal else m2.globals }
    have hExtEmp : extImps1 = #[] := by
      apply Array.filter_eq_empty_iff.mpr; intro imp himp
      rw [hImps] at himp; obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp himp
      rw [← hAt]; simp [runtimeImport, Import.operation?]
    have hMapRca : IsRuntimeCallMap (fun op => (rewrites.find? (·.1 == op)).map Prod.snd) (rcaRewriteInstr rewrites) :=
      instruction_mapCalls_isRuntimeCallMap _
    have hRewFind : ∀ op, (rewrites.find? (·.1 == op)).map Prod.snd =
        if h : op ∈ ops.toList then
          some (ResidentCache.cacheSetName (ops.toList.idxOf op))
        else none := by
      have hOpsNd : ops.toList.Nodup := by
        rw [Array.toList_filter]; exact hM2RtNd.filter _
      intro op
      have hZ : ∀ (xs : List RuntimeOp) (off : Nat), xs.Nodup →
          ((xs.zipIdx off).map (fun (o, i) => (o, ResidentCache.cacheSetName i))).find? (·.1 == op) =
            if h : op ∈ xs then some (op, ResidentCache.cacheSetName (off + xs.idxOf op)) else none := by
        intro xs; induction xs with
        | nil => intro _ _; simp
        | cons hd tl ih =>
            intro off hNd
            have ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hNd
            simp only [List.zipIdx_cons, List.map_cons, List.find?_cons]
            by_cases hEq : hd = op
            · subst hEq
              simp [List.idxOf_cons_self]
            · have hBeqF : (hd == op) = false := beq_false_of_ne hEq
              simp only [hBeqF]
              rw [ih (off + 1) hTlNd]
              by_cases hIn : op ∈ tl
              · have hInC : op ∈ hd :: tl := List.mem_cons_of_mem _ hIn
                have hIdxEq : (hd :: tl).idxOf op = tl.idxOf op + 1 := by
                  simp [List.idxOf_cons, hBeqF]
                simp only [hIn, hInC, ↓reduceDIte, hIdxEq]
                congr 1; congr 1; congr 1; omega
              · have hNotC : op ∉ hd :: tl := fun h => by
                  rcases List.mem_cons.mp h with rfl | hT
                  · exact hEq rfl
                  · exact hIn hT
                simp [hIn, hNotC]
      have h0 := hZ ops.toList 0 hOpsNd
      rw [h0]; split <;> simp
    have hAddedNR : ∀ f ∈ (persistence ++ ws.toArray).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
      intro f hf
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with hP | hW
      · simp only [persistence] at hP
        split at hP
        · simp only [List.toList_toArray, List.mem_singleton] at hP; subst hP; exact hMpNR
        · simp at hP
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (by simpa using hW)
        exact (hWsAt k (by omega) hk).2.2.1
    have hRt1Spec : ∀ op ∈ rtOps1.toList, op ∈ m2.runtimeOperations.toList ∧ ResidentCache.isCacheSet op = false := by
      intro op hop
      have hHas := ((collectRuntimeOps_nodup_and_mem fns1).2 op).mp hop
      obtain ⟨fn, hFnIn, i, hIIn, hHasI⟩ := hHas
      have hFnIn' : fn ∈ (m2.functions.map (rcaRewriteFn rewrites)).toList ∨ fn ∈ (persistence ++ ws.toArray).toList := by
        simpa [fns1, Array.append_assoc, Array.toList_append, List.mem_append] using hFnIn
      rcases hFnIn' with hM | hA
      · rw [Array.toList_map] at hM
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
        have ⟨hNone, hOrig⟩ := (hasRuntimeOp_map_runtimeCallMap_iff _ _ hMapRca op g.body).mp ⟨i, hIIn, hHasI⟩
        have hInM2 : op ∈ m2.runtimeOperations.toList :=
          Array.mem_toList_iff.mpr ((hM2Cover op).mp (Array.mem_toList_iff.mp ((hM2RtMem op).mpr ⟨g, hg, hOrig⟩)))
        refine ⟨hInM2, ?_⟩
        cases hCS : ResidentCache.isCacheSet op with
        | false => rfl
        | true =>
            have hInOps : op ∈ ops.toList := by
              simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hInM2, hCS⟩
            have hRF := hRewFind op
            simp only [hInOps, ↓reduceDIte] at hRF
            rw [hRF] at hNone; cases hNone
      · exact False.elim (noRuntimeOp_not_hasRuntimeOp i (hAddedNR fn hA i hIIn) op hHasI)
    -- Function name Nodup of `fns1`
    have hAddedNames : ∀ f ∈ (persistence ++ ws.toArray).toList, coreFamilyOfName f.name = 14 := by
      intro f hf
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with hP | hW
      · simp only [persistence] at hP
        split at hP
        · simp only [List.toList_toArray, List.mem_singleton] at hP; subst hP; rw [hMpNm]; exact coreFamilyOfName_markPersistent
        · simp at hP
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (by simpa using hW)
        rw [(hWsAt k (by omega) hk).1]; exact coreFamilyOfName_cacheSet k
    have hWsNd : (ws.map (·.name)).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro a b ha hb hlt
      simp only [List.length_map] at ha hb
      simp only [List.getElem_map, (hWsAt a (by omega) ha).1, (hWsAt b (by omega) hb).1]
      intro hEq
      have hInj : ∀ m n, ResidentCache.cacheSetName m = ResidentCache.cacheSetName n → m = n := by
        intro m n h
        unfold ResidentCache.cacheSetName Name.mkSimple at h
        have hS : s!"fir_cache_set_{m}" = s!"fir_cache_set_{n}" := by injection h
        have hR : toString m = toString n := by
          have hL := congrArg String.toList hS
          simp only [String.toList_append] at hL
          exact String.ext (List.append_cancel_left hL)
        exact nat_toString_inj hR
      exact Nat.ne_of_lt hlt (hInj a b hEq)
    have hFns1Nd : (fns1.map (·.name)).toList.Nodup := by
      have hMapNm : ((m2.functions.map (rcaRewriteFn rewrites)).map (·.name)).toList =
          (m2.functions.map (·.name)).toList := by
        simp only [Array.toList_map, List.map_map]; apply List.map_congr_left; intro f _; rfl
      have hPersWsNd : ((persistence ++ ws.toArray).map (·.name)).toList.Nodup := by
        simp only [Array.map_append, Array.toList_append, Array.toList_map, List.toList_toArray]
        apply List.nodup_append.mpr
        refine ⟨?_, hWsNd, ?_⟩
        · simp only [persistence]; split <;> simp
        · intro a ha b hb hEq
          simp only [persistence] at ha
          split at ha
          · simp only [List.toList_toArray, List.map_cons, List.map_nil, List.mem_singleton] at ha
            subst ha; rw [hMpNm] at hEq
            obtain ⟨g, hg, hG⟩ := List.mem_map.mp hb
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
            rw [(hWsAt k (by omega) hk).1] at hG
            rw [← hG] at hEq
            unfold rcaMarkPersistentName ResidentCache.cacheSetName Name.mkSimple at hEq
            have hS : "fir_mark_persistent" = s!"fir_cache_set_{k}" := by injection hEq
            have hC := congrArg (fun s => s.toList.take 5) hS
            simp [String.toList_append, toString] at hC
          · simp at ha
      rw [show fns1 = m2.functions.map (rcaRewriteFn rewrites) ++ (persistence ++ ws.toArray) from Array.append_assoc,
          Array.map_append, Array.toList_append, hMapNm]
      apply List.nodup_append.mpr
      refine ⟨hM2FnNd, hPersWsNd, fun a ha b hb hEq => ?_⟩
      subst hEq
      rw [Array.toList_map] at ha hb
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.mp ha
      obtain ⟨f2, hf2, hF2⟩ := List.mem_map.mp hb
      have hLe := hFamFns f1 hf1
      have h14 := hAddedNames f2 hf2
      rw [hF2] at h14; omega
    -- Compute `m3` (with or without `rcaInstallCacheAwareRewind`)
    have hFrontInRes1 : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈ fns1.toList := by
      have hNR := allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
        (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) (by unfold ResidentAllocator.functions; simp)
      have hFix : rcaRewriteFn rewrites (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) =
          ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) := by
        unfold rcaRewriteFn
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
      have hInM : ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos) ∈
          (m2.functions.map (rcaRewriteFn rewrites)).toList := by
        rw [Array.toList_map, List.mem_map]; exact ⟨_, hFrontFnIn, hFix⟩
      simpa [fns1, Array.toList_append, List.mem_append] using Or.inl hInM
    have hRewindInRes1 : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈ fns1.toList := by
      have hNR := allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
        (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos)) (by unfold ResidentAllocator.functions; simp)
      have hFix : rcaRewriteFn rewrites (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos)) =
          ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) := by
        unfold rcaRewriteFn
        rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
      have hInM : ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos) ∈
          (m2.functions.map (rcaRewriteFn rewrites)).toList := by
        rw [Array.toList_map, List.mem_map]; exact ⟨_, hRewindFnIn, hFix⟩
      simpa [fns1, Array.toList_append, List.mem_append] using Or.inl hInM
    have hFindFrontRes1 : fns1.find? (·.name == ResidentAllocator.frontierName) =
        some (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) := by
      rw [← Array.find?_toList]
      cases hF : fns1.toList.find? (·.name == ResidentAllocator.frontierName) with
      | none =>
          have hAll := List.find?_eq_none.mp hF _ hFrontInRes1
          simp [ResidentAllocator.frontierFunction] at hAll
      | some f =>
          have hMem := List.mem_of_find?_eq_some hF
          have hNm := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == ResidentAllocator.frontierName) hF)
          congr 1
          exact fn_eq_of_name_eq_of_nodup hFns1Nd (Array.mem_toList_iff.mp hMem)
            (Array.mem_toList_iff.mp hFrontInRes1) hNm
    have hRewindAnyRes1 : fns1.any (·.name == ResidentAllocator.rewindName) = true := by
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRewindInRes1)
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; rfl⟩
    let floorPos? : Option Nat := if needsPersistentFloor then some m2.globals.size else none
    let m3 : Fir.Wasm.Module :=
      if needsPersistentFloor then
        { res1 with
          functions := res1.functions.map fun f =>
            if f.name == ResidentAllocator.rewindName then
              ResidentAllocator.cacheAwareRewindFunction
                (m2.cacheGlobalKinds.size + frontPos) (m2.cacheGlobalCount + m2.globals.size)
            else f }
      else res1
    have hStepOk : rlApplyStep false .cacheSets m2 = .ok m3 := by
      have hInt : ResidentCache.internalizeCacheSets m2 false = .ok m3 := by
        unfold ResidentCache.internalizeCacheSets
        have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
        simp only [Bool.false_eq_true, ↓reduceIte, hMem, hMemBeq, Bool.not_true,
          Bind.bind, Except.bind, pure, Except.pure]
        change (if ops.isEmpty = true then _ else _) = _
        rw [hEmpF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hNP : (needsPersistence && !m2.functions.any (·.name == ResidentAllocator.frontierName)) = false := by
          rw [hFrontAny]; simp
        change (if (needsPersistence && !m2.functions.any (·.name == ResidentAllocator.frontierName)) = true then _ else _) = _
        rw [hNP]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i name hFind
          cases hResNone.symm.trans hFind
        split
        · rename_i err hErr
          have hM : List.mapM (fun x : RuntimeOp × Nat =>
              rcaCacheSetFn x.2 x.1 (if rcaRetainedObjCache m2 x.1 = true then persistentFloorIndex else none))
              ops.toList.zipIdx = .error err := hErr
          rw [hWsOk] at hM; cases hM
        · rename_i v hOk
          have hM : List.mapM (fun x : RuntimeOp × Nat =>
              rcaCacheSetFn x.2 x.1 (if rcaRetainedObjCache m2 x.1 = true then persistentFloorIndex else none))
              ops.toList.zipIdx = .ok v := hOk
          rw [hWsOk] at hM; injection hM with hV; subst hV
          by_cases hNPers : needsPersistence = true
          · have hPersOk' : rcaMarkPersistentFn m2.closureDescriptors = .ok mpFn := hMpOk
            change (if needsPersistence = true then _ else _) = _
            simp only [hNPers, ↓reduceIte, hPersOk']
            by_cases hNPF : needsPersistentFloor = true
            · have hPFI : persistentFloorIndex = some (m2.cacheGlobalCount + m2.globals.size) := by
                simp [persistentFloorIndex, hNPF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              simp only [hPFI, m3, res1, hNPF, hNPers, ↓reduceIte, fns1, persistence, rtOps1, extImps1, exps1,
                rcaInstallCacheAwareRewind, rcaAllocFrontierIdx?,
                Bind.bind, Except.bind, pure, Except.pure]
              have hFF : Array.find? (fun x => x.name == ResidentAllocator.frontierName)
                  (Array.map (rcaRewriteFn (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                    (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).toList.zipIdx)) m2.functions ++
                    #[mpFn] ++ ws.toArray) =
                  some (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos)) := by
                simpa [fns1, persistence, hNPers, rewrites, ops] using hFindFrontRes1
              have hRA : (Array.map (rcaRewriteFn (List.map (fun x => (x.1, ResidentCache.cacheSetName x.2))
                    (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).toList.zipIdx)) m2.functions ++
                    #[mpFn] ++ ws.toArray).any (fun x => x.name == ResidentAllocator.rewindName) = true := by
                simpa [fns1, persistence, hNPers, rewrites, ops] using hRewindAnyRes1
              have hNPF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = true := hNPF
              rw [hFF, hRA]
              simp only [ResidentAllocator.frontierFunction, Option.bind_some, ↓reduceIte, hMem, hNPF']
              rfl
            · have hNPFF : needsPersistentFloor = false := Bool.eq_false_iff.mpr hNPF
              have hPFI : persistentFloorIndex = none := by simp [persistentFloorIndex, hNPFF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              have hNPFF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = false := hNPFF
              simp only [hPFI, m3, res1, hNPFF, hNPers, Bool.false_eq_true, ↓reduceIte,
                fns1, persistence, rtOps1, extImps1, exps1, pure, Except.pure, hMem, hNPFF']
              rfl
          · have hNPersF : needsPersistence = false := Bool.eq_false_iff.mpr hNPers
            change (if needsPersistence = true then _ else _) = _
            simp only [hNPersF, Bool.false_eq_true, ↓reduceIte]
            by_cases hNPF : needsPersistentFloor = true
            · exact absurd (hFloorImpliesPers hNPF) hNPers
            · have hNPFF : needsPersistentFloor = false := Bool.eq_false_iff.mpr hNPF
              have hPFI : persistentFloorIndex = none := by simp [persistentFloorIndex, hNPFF]
              change (match persistentFloorIndex with | some _ => _ | none => _) = _
              have hNPFF' : (Array.filter ResidentCache.isCacheSet m2.runtimeOperations).any
                  (rcaRetainedObjCache m2) = false := hNPFF
              simp only [hPFI, m3, res1, hNPFF, hNPersF, Bool.false_eq_true, ↓reduceIte,
                fns1, persistence, rtOps1, extImps1, exps1, pure, Except.pure, hMem, hNPFF']
              rfl
      unfold rlApplyStep rlTransform; dsimp only; rw [hInt]; rfl
    -- Now prove all postconditions on `m3`!
    have hM3FnsSz : m3.functions.size = fns1.size := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsMap : ∀ (i : Nat) (h1 : i < fns1.size) (h2 : i < m3.functions.size),
        m3.functions[i] =
          if needsPersistentFloor && fns1[i].name == ResidentAllocator.rewindName then
            ResidentAllocator.cacheAwareRewindFunction (m2.cacheGlobalKinds.size + frontPos) (m2.cacheGlobalCount + m2.globals.size)
          else fns1[i] := by
      intro i h1 h2
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsNames : m3.functions.map (·.name) = fns1.map (·.name) := by
      apply Array.ext (by simp [hM3FnsSz])
      intro i h1 h2
      simp only [Array.getElem_map]
      rw [hM3FnsMap i (by simpa [hM3FnsSz] using h1) (by simpa using h1)]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          rw [hCond.2]; rfl
      · rfl
    have hM3FnsSigs : ∀ (i : Nat) (h1 : i < fns1.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = fns1[i].name ∧ m3.functions[i].signature = fns1[i].signature := by
      intro i h1 h2
      rw [hM3FnsMap i h1 h2]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hEqR := fn_eq_of_name_eq_of_nodup hFns1Nd (Array.getElem_mem h1)
            (Array.mem_toList_iff.mp hRewindInRes1) hCond.2
          rw [hEqR]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    have hM3Mem : m3.memory = some ResidentRuntime.residentMemory := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF, hMem]
    have hM3Init : m3.initializers = m2.initializers := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3CD : m3.closureDispatch = m2.closureDispatch := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3CDesc : m3.closureDescriptors = m2.closureDescriptors := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3DS : m3.dataSegments = m2.dataSegments := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3Rt : m3.runtimeOperations = rtOps1 := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3Imps : m3.imports = rtOps1.mapIdx runtimeImport := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF, hExtEmp]
    have hM3Exps : m3.exports = exps1 := by
      by_cases hNPF : needsPersistentFloor = true <;> simp [m3, res1, hNPF]
    have hM3FnsGe : m2.functions.size ≤ m3.functions.size := by
      rw [hM3FnsSz]; simp [fns1]
    have hM3Pref : ∀ (i : Nat) (h1 : i < m2.functions.size) (h2 : i < m3.functions.size),
        m3.functions[i].name = m2.functions[i].name ∧ m3.functions[i].signature = m2.functions[i].signature ∧
        (m2.functions[i].name ≠ ResidentAllocator.rewindName →
          (∀ j ∈ m2.functions[i].body, NoRuntimeOpInstr j) → m3.functions[i] = m2.functions[i]) := by
      intro i h1 h2
      have h1' : i < fns1.size := by rw [← hM3FnsSz]; exact h2
      have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
        simp only [fns1, Array.append_assoc]
        rw [Array.getElem_append_left (by simp [h1]), Array.getElem_map]
      obtain ⟨hNm, hSig⟩ := hM3FnsSigs i h1' h2
      rw [hFns1At] at hNm hSig
      refine ⟨hNm, hSig, fun hNeR hNR => ?_⟩
      rw [hM3FnsMap i h1' h2, hFns1At]
      have hNeB : ((rcaRewriteFn rewrites m2.functions[i]).name == ResidentAllocator.rewindName) = false :=
        beq_false_of_ne hNeR
      simp only [hNeB, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      unfold rcaRewriteFn
      rw [noRuntimeOp_map_runtimeCallMap_id _ _ hMapRca _ hNR]
    have hM3NoRtPres : ∀ f ∈ m2.functions.toList, f.name ≠ ResidentAllocator.rewindName →
        (∀ j ∈ f.body, NoRuntimeOpInstr j) → f ∈ m3.functions.toList := by
      intro f hf hNeR hNR
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
      have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
      rw [← (hM3Pref i hi hi3).2.2 hNeR hNR]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem hi3)
    have hM3RtCover : runtimeOperationsCover m3.runtimeOperations (collectRuntimeOps m3.functions) = true := by
      rw [runtimeOperationsCover_iff]
      intro op
      rw [hM3Rt]
      constructor
      · intro hop
        have hHas := ((collectRuntimeOps_nodup_and_mem m3.functions).2 op).mp (Array.mem_toList_iff.mpr hop)
        obtain ⟨fn, hFnIn, i, hi, hHasI⟩ := hHas
        obtain ⟨idx, hIdx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFnIn)
        have hIdx1 : idx < fns1.size := hM3FnsSz ▸ hIdx
        rw [hM3FnsMap idx hIdx1 hIdx] at hi
        split at hi
        · exact False.elim (noRuntimeOp_not_hasRuntimeOp i
            ((cacheAwareRewind_noRt_noCacheGlob _ _ 0 (Nat.zero_le _) (Nat.zero_le _)).1 i hi) op hHasI)
        · exact Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem fns1).2 op).mpr
            ⟨fns1[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx1), i, hi, hHasI⟩)
      · intro hop
        have hHas := ((collectRuntimeOps_nodup_and_mem fns1).2 op).mp (Array.mem_toList_iff.mpr hop)
        obtain ⟨fn, hFnIn, i, hi, hHasI⟩ := hHas
        obtain ⟨idx, hIdx1, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hFnIn)
        have hIdx3 : idx < m3.functions.size := hM3FnsSz.symm ▸ hIdx1
        have hAt := hM3FnsMap idx hIdx1 hIdx3
        cases hC : (needsPersistentFloor && (fns1[idx].name == ResidentAllocator.rewindName)) with
        | true =>
            have hEqR := fn_eq_of_name_eq_of_nodup hFns1Nd (Array.getElem_mem hIdx1)
              (Array.mem_toList_iff.mp hRewindInRes1) (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hC).2)
            rw [hEqR] at hi
            exact False.elim (noRuntimeOp_not_hasRuntimeOp i
              (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
                (ResidentAllocator.rewindFunction (m2.cacheGlobalKinds.size + frontPos))
                (by unfold ResidentAllocator.functions; simp) i hi) op hHasI)
        | false =>
            rw [hC] at hAt; simp only [Bool.false_eq_true, ↓reduceIte] at hAt
            exact Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem m3.functions).2 op).mpr
              ⟨m3.functions[idx], Array.mem_toList_iff.mpr (Array.getElem_mem hIdx3), i, hAt.symm ▸ hi, hHasI⟩)
    have hM3ExpSpec : firstDuplicateIndexed? m3.exports = none ∧
        ∀ e, e ∈ m3.exports.toList ↔ e ∈ m2.exports.toList ∨ e ∈ rewrites.map (·.2) := by
      rw [hM3Exps]
      have hEq : exps1 = (rewrites.map (·.2)).foldl addUnique m2.exports := by
        simp only [exps1, List.foldl_map]
      rw [hEq]
      exact foldl_addUnique_nodup_and_mem (rewrites.map (·.2)) m2.exports hFacts.exportsNodup
    have hM3ExpSub : ∀ e ∈ m2.exports.toList, e ∈ m3.exports.toList :=
      fun e he => (hM3ExpSpec.2 e).mpr (Or.inl he)
    have hM3ExpMem := hM3ExpSpec.2
    have hM3FamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14 := by
      intro fn hfn
      have hInNm : fn.name ∈ (m3.functions.map (·.name)).toList :=
        by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hfn, rfl⟩
      rw [hM3FnsNames, Array.toList_map] at hInNm
      obtain ⟨g, hg, hNmEq⟩ := List.mem_map.mp hInNm
      rw [← hNmEq]
      have hg' : g ∈ (m2.functions.map (rcaRewriteFn rewrites)).toList ∨ g ∈ (persistence ++ ws.toArray).toList := by
        simpa [fns1, Array.append_assoc, Array.toList_append, List.mem_append] using hg
      rcases hg' with hM | hA
      · rw [Array.toList_map] at hM
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hM
        exact Nat.le_trans (hFamFns f0 hf0) (by omega)
      · exact Nat.le_of_eq (hAddedNames g hA)
    have hM3FamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14 := by
      intro e he
      rcases (hM3ExpMem e).mp he with hOld | hNew
      · exact Nat.le_trans (hFamExps e hOld) (by omega)
      · obtain ⟨⟨op, nm⟩, hIn, rfl⟩ := List.mem_map.mp hNew
        obtain ⟨⟨op', ord⟩, _, hEq⟩ := List.mem_map.mp hIn
        have hNmEq : nm = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
        rw [hNmEq]; exact Nat.le_of_eq (coreFamilyOfName_cacheSet ord)
    -- Call signatures & globals of `m3`
    have hM3FnsNd : (m3.functions.map (·.name)).toList.Nodup := by
      rw [hM3FnsNames]; exact hFns1Nd
    have ⟨hM3IdxRt, hM3IdxDecl, hM3Call⟩ := checkIndex_eq_of_runtimeImports m3 (hM3Rt ▸ hM3Imps) hM3FnsNd
    have hM3DeclSig : ∀ fn ∈ m3.functions.toList,
        m3.checkIndex.callSignature? (.declaration fn.name) = some fn.signature := by
      intro fn hfn
      rw [hM3IdxDecl, ← Array.find?_toList]
      cases hF : m3.functions.toList.find? (·.name == fn.name) with
      | none =>
          have hFalse := List.find?_eq_none.mp hF fn hfn; simp at hFalse
      | some g =>
          have hGMem := List.mem_of_find?_eq_some hF
          have hGNm : g.name = fn.name := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == fn.name) hF)
          have hGEq := fn_eq_of_name_eq_of_nodup hM3FnsNd
            (Array.mem_toList_iff.mp hGMem) (Array.mem_toList_iff.mp hfn) hGNm
          rw [hGEq]; rfl
    have hM3DeclMono : ∀ c s, m2.checkIndex.callSignature? (.declaration c) = some s →
        m3.checkIndex.callSignature? (.declaration c) = some s := by
      intro c s hc
      rw [hM2IdxDecl, ← Array.find?_toList] at hc
      cases hF : m2.functions.toList.find? (·.name == c) with
      | none => simp [hF] at hc
      | some g =>
          simp only [hF, Option.map_some, Option.some.injEq] at hc
          have hGNm : g.name = c := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == c) hF)
          obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF))
          have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
          have hP := hM3Pref i hi hi3
          rw [← hGNm, ← hAt, ← hP.1, ← hc, ← hAt, ← hP.2.1]
          exact hM3DeclSig m3.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi3))
    have hM3InitValid : m3.lazyCacheInitializersValid = true := by
      have hV := lazyCacheInitializersValid_of_validateModule hVal
      unfold Module.lazyCacheInitializersValid at hV ⊢
      rw [hM3Init]
      simp only [Bool.and_eq_true] at hV ⊢
      refine ⟨hV.1, ?_⟩
      rw [← Array.all_toList, List.all_eq_true] at hV ⊢
      intro init hInit
      have h2 := hV.2 init hInit
      cases hS2 : m2.callSignature? (.declaration init) with
      | none => rw [hS2] at h2; cases h2
      | some sig =>
          rw [hS2] at h2
          have hS2' : m2.checkIndex.callSignature? (.declaration init) = some sig := by
            rw [← hM2Call]; exact hS2
          have hS3' := hM3DeclMono init sig hS2'
          have hS3 : m3.callSignature? (.declaration init) = some sig := by
            rw [hM3Call]; exact hS3'
          rw [hS3]; exact h2
    have hM3CK : m3.cacheGlobalKinds = m2.cacheGlobalKinds := by
      rw [cacheGlobalKinds_eq_foldl m3, cacheGlobalKinds_eq_foldl m2, hM3Init]
      have hEqFn : ∀ init ∈ m2.initializers.toList,
          m3.callSignature? (.declaration init) = m2.callSignature? (.declaration init) := by
        intro init hInit
        obtain ⟨sig, hS2', _, _⟩ := hFacts.initializersValid init hInit
        have hS2 : m2.callSignature? (.declaration init) = some sig := by
          rw [hM2Call]; exact hS2'
        have hS3 : m3.callSignature? (.declaration init) = some sig := by
          rw [hM3Call]; exact hM3DeclMono init sig hS2'
        rw [hS2, hS3]
      have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
          (∀ init ∈ xs, m3.callSignature? (.declaration init) = m2.callSignature? (.declaration init)) →
          xs.foldl (fun ks init => match m3.callSignature? (.declaration init) with
            | some sig => match sig.results[0]? with | some k => (ks.push .uint32).push k | none => ks
            | none => ks) acc =
          xs.foldl (fun ks init => match m2.callSignature? (.declaration init) with
            | some sig => match sig.results[0]? with | some k => (ks.push .uint32).push k | none => ks
            | none => ks) acc := by
        intro xs; induction xs with
        | nil => intro acc _; rfl
        | cons hd tl ih =>
            intro acc hE
            simp only [List.foldl_cons, hE hd List.mem_cons_self]
            exact ih _ fun z hz => hE z (List.mem_cons_of_mem _ hz)
      exact hGo m2.initializers.toList #[] hEqFn
    have hM3GlobMono : ∀ (idx : Nat) (k : AbiKind),
        m2.globalKinds[idx]? = some k → m3.globalKinds[idx]? = some k := by
      intro idx k hG
      unfold Module.globalKinds at hG ⊢
      rw [hM3CK]
      have hGM : ∀ j, j < m2.globals.size → m3.globals[j]? = m2.globals[j]? := by
        intro j hj
        by_cases hNPF : needsPersistentFloor = true
        · simp only [m3, res1, hNPF, ↓reduceIte, Array.getElem?_push_lt hj, Array.getElem?_eq_getElem hj]
        · simp only [m3, res1, hNPF, Bool.false_eq_true, ↓reduceIte]
      simp only [Array.getElem?_append] at hG ⊢
      split at hG
      · next hLt => simp only [hLt, ↓reduceIte]; exact hG
      · next hGe =>
          simp only [hGe, ↓reduceIte, Array.getElem?_map] at hG ⊢
          cases hJ : m2.globals[idx - m2.cacheGlobalKinds.size]? with
          | none => rw [hJ] at hG; cases hG
          | some g =>
              rw [hGM _ (Array.getElem?_eq_some_iff.mp hJ).1, hJ]
              simpa [hJ] using hG
    -- Shape validation of `m3`
    have hM3Shape : validateModuleShapeWithIndex m3.checkIndex m3 = .ok () := by
      apply (moduleShapeFacts_iff m3).mpr
      have hFnNamesNoDup : firstDuplicateIndexed? (m3.functions.map (·.name)) = none :=
        firstDuplicateIndexed?_none_of_nodup_poly _ hM3FnsNd
      have hM3GlobsValid : ∀ g ∈ m3.globals.toList, g.kind.valueType = g.init.valueType := by
        intro g hg
        have hg' : g ∈ m2.globals.toList ∨ g = rprHeapStartGlobal := by
          by_cases hNPF : needsPersistentFloor = true
          · simp only [m3, res1, hNPF, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hg
            exact hg
          · simp only [m3, res1, hNPF, ↓reduceIte] at hg; exact Or.inl hg
        rcases hg' with hOld | rfl
        · exact hFacts.globalsValid g hOld
        · rfl
      refine ⟨hFnNamesNoDup,
        (by rw [hM3CD]; exact hFacts.closureDispatchNodup),
        (by rw [hM3CDesc]; exact hFacts.closureDescriptorsNodup),
        (fun op hop => by rw [hM3CD, hM3CDesc]; exact hFacts.rtOpsClosures op (hRt1Spec op (hM3Rt ▸ hop)).1),
        hM3RtCover,
        (validateOperations_iff _ 0).mpr (fun op hop => (validateOperations_iff _ 0).mp hFacts.rtOpsValid op (hRt1Spec op (hM3Rt ▸ hop)).1),
        (by rw [hM3Imps, hM3Rt]; exact validateImportPrefix_runtime_refl _),
        (by rw [hM3Imps]; exact runtimeImports_keys_nodup _ (collectRuntimeOps_nodup_and_mem fns1).1),
        (by rw [hM3Imps]; exact runtimeImports_names_nodup _),
        (by rw [hM3Imps, runtimeImports_filterMap_decl, Array.empty_append]; exact hFnNamesNoDup),
        hM3ExpSpec.1, ?_,
        (by rw [hM3Mem]; intro h; cases h),
        ?_,
        (by rw [hM3Init]; exact hFacts.initializersNodup),
        (fun init hInit => by
          rw [hM3Init] at hInit
          obtain ⟨sig, hS, hP, hR⟩ := hFacts.initializersValid init hInit
          exact ⟨sig, hM3DeclMono init sig hS, hP, hR⟩),
        hM3GlobsValid⟩
      · intro e he
        rcases (hM3ExpMem e).mp he with hOld | hNew
        · have hIn2 := hFacts.exportsInFns e hOld
          obtain ⟨f, hf, hNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn2)
          obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
          have hi3 : i < m3.functions.size := Nat.lt_of_lt_of_le hi hM3FnsGe
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨m3.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi3), (hM3Pref i hi hi3).1 ▸ hNm⟩
        · obtain ⟨⟨op, nm⟩, hIn, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨⟨op', ord⟩, hZIn, hEq⟩ := List.mem_map.mp hIn
          have hNmEq : nm = ResidentCache.cacheSetName ord := (Prod.mk.inj hEq).2.symm
          obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hZIn
          have hk' : k < ops.size := by simpa using hk
          rw [List.getElem_zipIdx] at hAt
          have hOrdEq : ord = k := by simpa using (Prod.mk.inj hAt).2.symm
          have hIdxLt : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < fns1.size := by
            simp only [fns1, Array.size_append, List.size_toArray]; omega
          have hIdxLt3 : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < m3.functions.size :=
            hM3FnsSz ▸ hIdxLt
          rw [Array.toList_map]
          refine List.mem_map.mpr ⟨m3.functions[(m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k],
            Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3), ?_⟩
          rw [(hM3FnsSigs _ hIdxLt hIdxLt3).1]
          simp only [fns1, Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          rw [List.getElem_toArray, (hWsAt k hk' (by omega)).1, hNmEq, hOrdEq]
      · intro mem hMemEq
        rw [hM3Mem] at hMemEq; injection hMemEq with hEqM; subst hEqM
        have hM2MemV := hFacts.memValid ResidentRuntime.residentMemory hMem
        refine ⟨hM2MemV.1, hM2MemV.2.1, ?_, fun seg hseg => hM2MemV.2.2.2 seg (hM3DS ▸ hseg)⟩
        intro en hEn
        have hEnEq : en = "memory" := by
          unfold ResidentRuntime.residentMemory at hEn; injection hEn with h; exact h.symm
        subst hEnEq
        cases hA : m3.exports.any (·.toString == "memory") with
        | false => rfl
        | true =>
            obtain ⟨idx, hIdx, hEq⟩ := Array.any_eq_true.mp hA
            rcases (hM3ExpMem m3.exports[idx]).mp (Array.mem_toList_iff.mpr (Array.getElem_mem hIdx)) with hOld | hNew
            · have h2F := hM2MemV.2.2.1 "memory" rfl
              obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hOld)
              have hT : m2.exports.any (·.toString == "memory") = true :=
                Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEq⟩
              rw [hT] at h2F; cases h2F
            · obtain ⟨⟨op, nm⟩, hIn, hNm⟩ := List.mem_map.mp hNew
              obtain ⟨⟨op', ord⟩, _, hP⟩ := List.mem_map.mp hIn
              have hNmEq : m3.exports[idx] = ResidentCache.cacheSetName ord := by
                rw [← hNm]; exact (Prod.mk.inj hP).2.symm
              exact False.elim (coreFamilyOfName_ne_memory
                (by rw [hNmEq, coreFamilyOfName_cacheSet ord]; omega) (beq_iff_eq.mp hEq))
    -- Function validation of `m3`
    have hM3FnsVal : ∀ fn ∈ m3.functions.toList, validateFunctionWithIndex m3.checkIndex m3 fn = .ok () := by
      intro fn hfn
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
      have hi1 : i < fns1.size := hM3FnsSz ▸ hi
      rw [hM3FnsMap i hi1 hi]
      split
      · next hCond =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          have hNPF : needsPersistentFloor = true := hCond.1
          have hFrontG3 : m3.globalKinds[m2.cacheGlobalKinds.size + frontPos]? = some .uint32 := by
            apply hM3GlobMono
            unfold Module.globalKinds
            rw [Array.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                Array.getElem?_map, hFrontGlob]; rfl
          have hFloorG3 : m3.globalKinds[m2.cacheGlobalCount + m2.globals.size]? = some .uint32 := by
            unfold Module.globalKinds
            rw [hM3CK, Array.getElem?_append_right (by rw [hCKSz2]; exact Nat.le_add_right _ _)]
            simp only [hCKSz2, Nat.add_sub_cancel_left, Array.getElem?_map, m3, res1, hNPF, ↓reduceIte,
              Array.getElem?_push, Nat.lt_irrefl, beq_self_eq_true]; rfl
          exact validateFunction_cacheAwareRewind m3 (m2.cacheGlobalKinds.size + frontPos)
            (m2.cacheGlobalCount + m2.globals.size) (by rw [hM3Mem]; rfl) hFrontG3 hFloorG3
      · next hNotCond =>
        by_cases hLtM2 : i < m2.functions.size
        · have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
            simp only [fns1, Array.append_assoc]
            rw [Array.getElem_append_left (by simp [hLtM2]), Array.getElem_map]
          rw [hFns1At]
          apply validateFunction_runtimeCallMap _ _ hMapRca m2 m3 m2.functions[i]
          · intro _; rw [hM3Mem]; rfl
          · exact hM3GlobMono
          · exact hM3DeclMono
          · intro op s hHas hNone hSig2
            have hInM2 : op ∈ m2.runtimeOperations.toList :=
              Array.mem_toList_iff.mpr ((hM2Cover op).mp (Array.mem_toList_iff.mp ((hM2RtMem op).mpr
                ⟨m2.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hLtM2), hHas⟩)))
            have hInM3 : op ∈ m3.runtimeOperations.toList := by
              rw [hM3Rt]
              exact ((collectRuntimeOps_nodup_and_mem fns1).2 op).mpr
                ⟨fns1[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi1),
                  by rw [hFns1At]; exact (hasRuntimeOp_map_runtimeCallMap_iff _ _ hMapRca op m2.functions[i].body).mpr ⟨hNone, hHas⟩⟩
            rw [hM2IdxRt] at hSig2; simp only [hInM2, ↓reduceIte, Option.some.injEq] at hSig2
            rw [hM3IdxRt]; simp [hInM3, hSig2]
          · intro op nm s hHas hSome hSig2
            have hInM2 : op ∈ m2.runtimeOperations.toList :=
              Array.mem_toList_iff.mpr ((hM2Cover op).mp (Array.mem_toList_iff.mp ((hM2RtMem op).mpr
                ⟨m2.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem hLtM2), hHas⟩)))
            rw [hM2IdxRt] at hSig2; simp only [hInM2, ↓reduceIte, Option.some.injEq] at hSig2
            rw [hRewFind op] at hSome
            split at hSome
            · next hInOps =>
                have hNmEq : nm = ResidentCache.cacheSetName (ops.toList.idxOf op) := (Option.some.inj hSome).symm
                let k := ops.toList.idxOf op
                have hk : k < ops.size := by simpa [k] using List.idxOf_lt_length_iff.mpr hInOps
                have hOpsK : ops[k] = op :=
                  (Array.getElem_toList hk).symm.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hInOps))
                have hIdxLt : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < fns1.size := by
                  simp only [fns1, Array.size_append, List.size_toArray]; omega
                have hIdxLt3 : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k < m3.functions.size :=
                  hM3FnsSz ▸ hIdxLt
                have hS := hM3DeclSig m3.functions[(m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + k]
                  (Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3))
                obtain ⟨hNm3, hSig3⟩ := hM3FnsSigs _ hIdxLt hIdxLt3
                rw [hNm3, hSig3] at hS
                simp only [fns1, Array.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                  List.getElem_toArray] at hS
                rw [(hWsAt k hk (by omega)).1, (hWsAt k hk (by omega)).2.1, hOpsK] at hS
                rw [hNmEq, ← hSig2]; exact hS
            · cases hSome
          · exact validateFunction_ok_of_validateModule m2 m2.functions[i] hVal (Array.getElem_mem_toList hLtM2)
        · have hFrontSig3 : m3.checkIndex.callSignature? (.declaration ResidentAllocator.frontierName) =
              some (ResidentAllocator.frontierFunction 0).signature := by
            have hIn3 := hM3NoRtPres _ hFrontFnIn (by dsimp only [ResidentAllocator.frontierFunction]; decide)
              (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
                (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos))
                (by unfold ResidentAllocator.functions; simp))
            exact hM3DeclSig _ hIn3
          have hMpSig3 : needsPersistence = true →
              m3.checkIndex.callSignature? (.declaration rcaMarkPersistentName) =
                some { params := #[.tobject], results := #[] } := by
            intro hNP
            have hIdxLt : m2.functions.size < fns1.size := by
              simp only [fns1, persistence, hNP, ↓reduceIte, Array.size_append, Array.size_map, List.size_toArray,
                List.length_cons, List.length_nil]
              omega
            have hIdxLt3 : m2.functions.size < m3.functions.size := hM3FnsSz ▸ hIdxLt
            have hS := hM3DeclSig m3.functions[m2.functions.size] (Array.mem_toList_iff.mpr (Array.getElem_mem hIdxLt3))
            obtain ⟨hNm3, hSig3⟩ := hM3FnsSigs _ hIdxLt hIdxLt3
            rw [hNm3, hSig3] at hS
            have hAt : fns1[m2.functions.size] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte]
              rw [Array.getElem_append_left (by simp), Array.getElem_append_right (by simp)]
              simp
            rw [hAt, hMpNm] at hS
            have hSigEq : mpFn.signature = { params := #[.tobject], results := #[] } := by
              simp [Function.signature, hMpP, hMpR]
            rw [hSigEq] at hS; exact hS
          by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
          · have hNP : needsPersistence = true := by
              cases hN : needsPersistence with
              | true => rfl
              | false => simp [persistence, hN] at hLtP; omega
            have hFns1At : fns1[i] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
              rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by simp; omega)]
              have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by simp at hLtP ⊢; omega
              simp [hEq0]
            rw [hFns1At]
            exact validateFunction_markPersistent m3 m2.closureDescriptors mpFn
              (by rw [hM3Mem]; rfl) (hMpSig3 hNP) hFrontSig3 hMpOk
          · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
            have hk : k < ops.size := by
              have hSz1 : fns1.size = (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + ws.length := by
                simp only [fns1, Array.size_append, List.size_toArray]
              omega
            have hFns1At : fns1[i] = ws[k]'(by omega) := by
              simp only [fns1]
              rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
            rw [hFns1At]
            obtain ⟨initName, val, hOpEq, _, _⟩ := hOpsSpec ops[k] (Array.mem_toList_iff.mpr (Array.getElem_mem hk))
            have hWsK := (hWsAt k hk (by omega)).2.2.2.2
            have hWsK' : rcaCacheSetFn k (.cacheSet initName val)
                (if rcaRetainedObjCache m2 ops[k] then persistentFloorIndex else none) = .ok (ws[k]'(by omega)) := by
              simpa [hOpEq] using hWsK
            refine validateFunction_cacheSet m3 k initName val _ _ (by rw [hM3Mem]; rfl) ?_ ?_ ?_ hWsK'
            · intro hSome
              split at hSome
              · next hRet =>
                  unfold rcaRetainedObjCache at hRet; rw [hOpEq] at hRet
                  exact (Bool.and_eq_true _ _ |>.mp hRet).1
              · cases hSome
            · intro hObj
              have hNP : needsPersistence = true :=
                Array.any_eq_true.mpr ⟨k, hk, by rw [hOpEq]; exact hObj⟩
              exact hMpSig3 hNP
            · intro idx hIdx
              split at hIdx
              · next hRet =>
                  simp only [persistentFloorIndex] at hIdx
                  split at hIdx
                  · next hNPF =>
                      have hIdxEq : idx = m2.cacheGlobalCount + m2.globals.size := (Option.some.inj hIdx).symm
                      subst hIdxEq
                      refine ⟨hFrontSig3, ?_⟩
                      unfold Module.globalKinds
                      rw [hM3CK, Array.getElem?_append_right (by rw [hCKSz2]; exact Nat.le_add_right _ _)]
                      simp only [hCKSz2, Nat.add_sub_cancel_left, Array.getElem?_map, m3, res1, hNPF, ↓reduceIte,
                        Array.getElem?_push, Nat.lt_irrefl, beq_self_eq_true]; rfl
                  · cases hIdx
              · cases hIdx
    have hM3Val : validateModule m3 = .ok () := by
      unfold validateModule
      simp only [Bind.bind, Except.bind, hM3Shape]
      have hInitOk : validateLazyCacheInitializers m3 = .ok () := by
        unfold validateLazyCacheInitializers; simp [hM3InitValid, pure, Except.pure]
      rw [hInitOk]; dsimp only
      have hGo : ∀ (xs : List Function),
          (∀ fn ∈ xs, validateFunctionWithIndex m3.checkIndex m3 fn = .ok ()) →
          xs.foldlM (fun _ fn => validateFunctionWithIndex m3.checkIndex m3 fn) PUnit.unit = .ok PUnit.unit := by
        intro xs hX; induction xs with
        | nil => rfl
        | cons a tl ih =>
            rw [List.foldlM_cons, hX a List.mem_cons_self]
            exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
      simpa [Array.forM, Array.foldlM_toList] using hGo m3.functions.toList hM3FnsVal
    -- `CacheGlobalsBacked m3`
    have hM3Cache : CacheGlobalsBacked m3 := by
      intro fn hfn
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
      have hi1 : i < fns1.size := hM3FnsSz ▸ hi
      rw [hM3FnsMap i hi1 hi]
      split
      · apply cacheGlobalBacked_of_noCacheGlobal
        have hCC3 : m3.cacheGlobalCount = m2.cacheGlobalCount := by simp [Module.cacheGlobalCount, hM3Init]
        rw [hCC3]
        exact (cacheAwareRewind_noRt_noCacheGlob _ _ _ (by omega) (by omega)).2
      · by_cases hLtM2 : i < m2.functions.size
        · have hFns1At : fns1[i] = rcaRewriteFn rewrites m2.functions[i] := by
            simp only [fns1, Array.append_assoc]
            rw [Array.getElem_append_left (by simp [hLtM2]), Array.getElem_map]
          rw [hFns1At]
          exact cacheGlobalBacked_map_runtimeCallMap _ _ hMapRca m2 m3 m2.functions[i].name
            (functionCalls m2.functions[i] []) (functionCalls (rcaRewriteFn rewrites m2.functions[i]) [])
            m2.functions[i].body hM3Init
            (fun c hc => mem_foldl_instructionCalls_of_runtimeCallMap _ _ hMapRca m2.functions[i].body c hc)
            (hCache m2.functions[i] (Array.getElem_mem hLtM2))
        · apply cacheGlobalBacked_of_noCacheGlobal
          have hCC3 : m3.cacheGlobalCount = m2.cacheGlobalCount := by simp [Module.cacheGlobalCount, hM3Init]
          rw [hCC3]
          by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
          · have hNP : needsPersistence = true := by
              cases hN : needsPersistence with
              | true => rfl
              | false => simp [persistence, hN] at hLtP; omega
            have hFns1At : fns1[i] = mpFn := by
              simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
              rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by simp; omega)]
              have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by simp at hLtP ⊢; omega
              simp [hEq0]
            rw [hFns1At]; exact hMpNC
          · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
            have hk : k < ops.size := by
              have hSz1 : fns1.size = (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size + ws.length := by
                simp only [fns1, Array.size_append, List.size_toArray]
              omega
            have hFns1At : fns1[i] = ws[k]'(by omega) := by
              simp only [fns1]
              rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
            rw [hFns1At]; exact (hWsAt k hk (by omega)).2.2.2.1
    have hM3FrontLt : frontPos < m3.globals.size := by
      by_cases hNPF : needsPersistentFloor = true
      · simp [m3, res1, hNPF]; omega
      · simp [m3, res1, hNPF, hFrontLt]
    have hM3FrontGlob : m3.globals[frontPos]? = some rprHeapStartGlobal := by
      by_cases hNPF : needsPersistentFloor = true
      · simp only [m3, res1, hNPF, ↓reduceIte, Array.getElem?_push_lt hFrontLt]
        rw [← Array.getElem?_eq_getElem hFrontLt]; exact hFrontGlob
      · simp only [m3, res1, hNPF, Bool.false_eq_true, ↓reduceIte, hFrontGlob]
    have hOnceNoRt : ∀ x ∈ rrcIncOnceFn.body, NoRuntimeOpInstr x :=
      fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp (by decide +kernel) x hx)
    obtain ⟨df, hDfIn2, hDfNm, hDfSig⟩ := hDecIn
    obtain ⟨dfI, hDfI, hDfAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hDfIn2)
    have hDfIn3 : ∃ df' ∈ m3.functions.toList, df'.name = ResidentRelease.decrementOnceName ∧
        df'.signature = { params := #[.tobject, .uint32], results := #[] } := by
      have hi3 : dfI < m3.functions.size := Nat.lt_of_lt_of_le hDfI hM3FnsGe
      exact ⟨m3.functions[dfI], Array.mem_toList_iff.mpr (Array.getElem_mem hi3),
        by rw [(hM3Pref dfI hDfI hi3).1, hDfAt, hDfNm],
        by rw [(hM3Pref dfI hDfI hi3).2.1, hDfAt, hDfSig]⟩
    have hM3NewFam : ∀ i (h1 : m2.functions.size ≤ i) (h2 : i < m3.functions.size),
        1 ≤ coreFamilyOfName m3.functions[i].name := by
      intro i h1 h2
      have hi1 : i < fns1.size := hM3FnsSz ▸ h2
      rw [(hM3FnsSigs i hi1 h2).1]
      by_cases hLtP : i < (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
      · have hNP : needsPersistence = true := by
          cases hN : needsPersistence with
          | true => rfl
          | false => simp [persistence, hN] at hLtP; omega
        have hAt : fns1[i] = mpFn := by
          have hMapSz : (m2.functions.map (rcaRewriteFn rewrites)).size = m2.functions.size := Array.size_map ..
          simp only [fns1, persistence, hNP, ↓reduceIte] at hLtP ⊢
          rw [Array.getElem_append_left hLtP, Array.getElem_append_right (by omega)]
          have hEq0 : i - (m2.functions.map (rcaRewriteFn rewrites)).size = 0 := by
            simp only [Array.size_append, List.size_toArray, List.length_singleton] at hLtP
            omega
          simp [hEq0]
        rw [hAt, hMpNm]; show 1 ≤ coreFamilyOfName rcaMarkPersistentName; decide +kernel
      · let k := i - (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size
        have hWL := hWsLen
        have hMSz : (m2.functions.map (rcaRewriteFn rewrites) ++ persistence).size =
            (m2.functions.map (rcaRewriteFn rewrites)).size + persistence.size := Array.size_append ..
        have hk : k < ops.size := by
          simp only [fns1, Array.size_append, List.size_toArray] at hi1; omega
        have hAt : fns1[i] = ws[k]'(by omega) := by
          simp only [fns1]; rw [Array.getElem_append_right (Nat.le_of_not_lt hLtP), List.getElem_toArray]
        rw [hAt, (hWsAt k hk (by omega)).1, coreFamilyOfName_cacheSet k]; omega
    refine ⟨m3, floorPos?, hStepOk, hM3Val, hM3Cache, hM3Mem, hM3Rt ▸ hM3Imps, hM3Init, hM3CD, hM3CDesc, hM3DS,
      hM3FnsGe, hM3Pref, hM3NewFam, hM3ExpSub, hM3FamFns, hM3FamExps, hM3Rt ▸ hRt1Spec,
      hM3Rt ▸ (collectRuntimeOps_nodup_and_mem fns1).1, hM3FrontLt, hM3FrontGlob, ?_, ?_, ?_, ?_, ?_, ?_, hDfIn3, ?_⟩
    · rw [hM3CK]; exact hM3NoRtPres _ hFrontFnIn (by dsimp only [ResidentAllocator.frontierFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.frontierFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hSetFrontFnIn (by dsimp only [ResidentAllocator.setFrontierFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.setFrontierFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hAllocFnIn (by dsimp only [ResidentAllocator.allocateFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.allocateFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hRecFnIn (by dsimp only [ResidentAllocator.recycleFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.recycleFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · rw [hM3CK]; exact hM3NoRtPres _ hOomFnIn (by dsimp only [ResidentAllocator.oomTrapFunction]; decide)
        (allocator_functions_noRuntimeOp (m2.cacheGlobalKinds.size + frontPos)
          (ResidentAllocator.oomTrapFunction (m2.cacheGlobalKinds.size + frontPos))
          (by unfold ResidentAllocator.functions; simp))
    · exact hM3NoRtPres _ hOnceIn (by decide) hOnceNoRt
    · simp only [floorPos?]
      by_cases hNPF : needsPersistentFloor = true
      · simp only [hNPF, ↓reduceIte]
        refine ⟨by simp [m3, res1, hNPF], Nat.ne_of_gt hFrontLt,
          by simp [m3, res1, hNPF, Array.getElem?_push], ?_⟩
        rw [hM3CK, hCKSz2]
        obtain ⟨ri, hRi, hRiAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hRewindInRes1)
        have hRi3 : ri < m3.functions.size := hM3FnsSz ▸ hRi
        have hAt3 := hM3FnsMap ri hRi hRi3
        rw [hRiAt] at hAt3
        simp only [hNPF, ResidentAllocator.rewindFunction, beq_self_eq_true,
          Bool.and_self, ↓reduceIte, hCKSz2] at hAt3
        rw [← hAt3]
        exact Array.mem_toList_iff.mpr (Array.getElem_mem hRi3)
      · simp only [hNPF, ↓reduceIte]
        have hM3Eq : m3 = res1 := by simp [m3, hNPF]
        rw [hM3CK, hM3Eq]
        exact hRewindInRes1

/-! ### Phase C: `plan2Batch` (Scalar Boxes, Numeric, BigNumeric, Float Box/Unbox, String Literals) -/

section Plan2Aliases

open Lean Elab Command in
local elab "open_priv2 " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rnumExt_eval as lcRnumExtEval
open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rbnExt_eval as lcRbnExtEval
open_priv2 Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rcsRefine_empty_body as lcRcsRefineEmptyBody
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natAddCallSiteRewriteFor as rbnNatAddCSFor
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natSubCallSiteRewriteFor as rbnNatSubCSFor
open_priv2 Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.natDecisionCallSiteRewriteFor as rbnNatDecCSFor
open_priv2 Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.retypeRawResult as rnumRetypeRawResult
open_priv2 Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.Binding.name as rsbBNameProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.operation as rlitBOpProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.name as rlitBNmProj
open_priv2 Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.function as rlitBFnProj

end Plan2Aliases

def plan2Batch : Array ResidentLinker.Step := #[
  .scalarBoxesAvailable,
  .numericAvailable,
  .bigNumeric,
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable]

def rnumAllFns : Array Function :=
  ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions

def rnumIntNegSuccLit : Function := {
  ResidentNumeric.intNegSuccFunction with
  name := `fir_ext_Int_negSucc
  body := [
    .localGet ⟨`value⟩,
    .i32Const .tobject 3,
    .call (.declaration `fir_ext_Nat_add),
    .localSet ⟨`naturalValue⟩,
    .localGet ⟨`naturalValue⟩,
    .call (.declaration `fir_ext_Int_ofNat),
    .localSet ⟨`integerValue⟩,
    .i32Const .tobject 1,
    .localGet ⟨`integerValue⟩,
    .i32Const .uint32 1,
    .call (.declaration ResidentNumeric.integerCombineName),
    .localSet ⟨`raw⟩] ++
    ResidentRelease.checkedDecrementLocal ⟨`integerValue⟩ ++
    ResidentRelease.checkedDecrementLocal ⟨`value⟩ ++ [
    .localGet ⟨`raw⟩] ++
    rnumRetypeRawResult .tobject }

def rnumExtFnsLit : Array Function := #[
  { ResidentNumeric.intOfNatFunction with name := `fir_ext_Int_ofNat },
  rnumIntNegSuccLit,
  { ResidentNumeric.intNegFunction with name := `fir_ext_Int_neg },
  { ResidentNumeric.intDecEqFunction with name := `fir_ext_Int_decEq },
  { ResidentNumeric.intDecLtFunction with name := `fir_ext_Int_decLt },
  { ResidentNumeric.intDecLeFunction with name := `fir_ext_Int_decLe },
  { ResidentNumeric.intNatAbsFunction with name := `fir_ext_Int_natAbs },
  { ResidentNumeric.intSubFunction with name := `fir_ext_Int_sub },
  { ResidentNumeric.natAddFunction with name := `fir_ext_Nat_add },
  { ResidentNumeric.natDecEqFunction with name := `fir_ext_Nat_decEq },
  { ResidentNumeric.natSubFunction with name := `fir_ext_Nat_sub },
  { ResidentNumeric.intAddFunction with name := `fir_ext_Int_add },
  { ResidentNumeric.natDecLtFunction with name := `fir_ext_Nat_decLt },
  { ResidentNumeric.natDecLeFunction with name := `fir_ext_Nat_decLe }]

def rnumAllFnsLit : Array Function :=
  ResidentNumeric.internalFunctions ++ rnumExtFnsLit

theorem rnumAllFns_eq_lit : rnumAllFns = rnumAllFnsLit := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  have hNS : ResidentNumeric.intNegSuccFunction = rnumIntNegSuccLit := by
    unfold rnumIntNegSuccLit
    cases hF : ResidentNumeric.intNegSuccFunction with
    | mk nm ps rs ls bd =>
        have hNm : nm = `fir_ext_Int_negSucc := by
          have := congrArg Function.name hF.symm
          simpa [ResidentNumeric.intNegSuccFunction, r11] using this
        have hBd : bd = [
            .localGet ⟨`value⟩, .i32Const .tobject 3,
            .call (.declaration `fir_ext_Nat_add), .localSet ⟨`naturalValue⟩,
            .localGet ⟨`naturalValue⟩, .call (.declaration `fir_ext_Int_ofNat),
            .localSet ⟨`integerValue⟩, .i32Const .tobject 1, .localGet ⟨`integerValue⟩,
            .i32Const .uint32 1, .call (.declaration ResidentNumeric.integerCombineName),
            .localSet ⟨`raw⟩] ++
            ResidentRelease.checkedDecrementLocal ⟨`integerValue⟩ ++
            ResidentRelease.checkedDecrementLocal ⟨`value⟩ ++ [
            .localGet ⟨`raw⟩] ++ rnumRetypeRawResult .tobject := by
          have := congrArg Function.body hF.symm
          simp only [ResidentNumeric.intNegSuccFunction, r1, r5] at this
          exact this
        simp only [hNm, hBd]
  simp only [rnumAllFns, rnumAllFnsLit, ResidentNumeric.externalFunctions, rnumExtFnsLit, hNS]
  congr 1
  simp only [ResidentNumeric.intOfNatFunction, ResidentNumeric.intNegFunction,
    ResidentNumeric.intDecEqFunction, ResidentNumeric.intDecLtFunction,
    ResidentNumeric.intDecLeFunction, ResidentNumeric.intNatAbsFunction,
    ResidentNumeric.intSubFunction, ResidentNumeric.natAddFunction,
    ResidentNumeric.natDecEqFunction, ResidentNumeric.natSubFunction,
    ResidentNumeric.intAddFunction, ResidentNumeric.natDecLtFunction,
    ResidentNumeric.natDecLeFunction,
    r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

def rbnExtFnsLit : Array Function := #[
  { ResidentBigNumeric.intOfNatFunction with name := `fir_big_ext_Int_ofNat },
  { ResidentBigNumeric.intNegSuccFunction with name := `fir_big_ext_Int_negSucc },
  { ResidentBigNumeric.intNegFunction with name := `fir_big_ext_Int_neg },
  { ResidentBigNumeric.intDecEqFunction with name := `fir_big_ext_Int_decEq },
  { ResidentBigNumeric.intDecLtFunction with name := `fir_big_ext_Int_decLt },
  { ResidentBigNumeric.intDecLeFunction with name := `fir_big_ext_Int_decLe },
  { ResidentBigNumeric.intNatAbsFunction with name := `fir_big_ext_Int_natAbs },
  { ResidentBigNumeric.intSubFunction with name := `fir_big_ext_Int_sub },
  { ResidentBigNumeric.natAddFunction with name := `fir_big_ext_Nat_add },
  { ResidentBigNumeric.natDecEqFunction with name := `fir_big_ext_Nat_decEq },
  { ResidentBigNumeric.natSubFunction with name := `fir_big_ext_Nat_sub },
  { ResidentBigNumeric.intAddFunction with name := `fir_big_ext_Int_add },
  { ResidentBigNumeric.natDecLtFunction with name := `fir_big_ext_Nat_decLt },
  { ResidentBigNumeric.natDecLeFunction with name := `fir_big_ext_Nat_decLe }]

theorem rbnExtFns_eq_lit : ResidentBigNumeric.externalFunctions = rbnExtFnsLit := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  simp only [ResidentBigNumeric.externalFunctions, rbnExtFnsLit,
    ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNegSuccFunction,
    ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intDecEqFunction,
    ResidentBigNumeric.intDecLtFunction, ResidentBigNumeric.intDecLeFunction,
    ResidentBigNumeric.intNatAbsFunction, ResidentBigNumeric.intSubFunction,
    ResidentBigNumeric.natAddFunction, ResidentBigNumeric.natDecEqFunction,
    ResidentBigNumeric.natSubFunction, ResidentBigNumeric.intAddFunction,
    ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction,
    b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]

def rbnIntRewLit : Array ResidentCallSite.Rewrite := #[
  rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add,
  rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub,
  rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq,
  rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU,
  rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU]

theorem rbnIntRew_eq_lit : rbnIntRew = rbnIntRewLit := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  simp only [rbnIntRew, rbnIntRewLit, r5, r6, r7, r9, r10, b5, b6, b7, b9, b10]

def rbnReplPairsLit : List (Name × Name) := [
  (`fir_ext_Int_ofNat, `fir_big_ext_Int_ofNat),
  (`fir_ext_Int_decLt, `fir_big_ext_Int_decLt),
  (`fir_ext_Int_natAbs, `fir_big_ext_Int_natAbs),
  (`fir_ext_Int_sub, `fir_big_ext_Int_sub),
  (`fir_ext_Nat_add, `fir_big_ext_Nat_add),
  (`fir_ext_Nat_decEq, `fir_big_ext_Nat_decEq),
  (`fir_ext_Nat_sub, `fir_big_ext_Nat_sub),
  (`fir_ext_Int_add, `fir_big_ext_Int_add),
  (`fir_ext_Nat_decLt, `fir_big_ext_Nat_decLt),
  (`fir_ext_Nat_decLe, `fir_big_ext_Nat_decLe),
  (`fir_ext_Int_negSucc, `fir_big_ext_Int_negSucc),
  (`fir_ext_Int_neg, `fir_big_ext_Int_neg),
  (`fir_ext_Int_decEq, `fir_big_ext_Int_decEq),
  (`fir_ext_Int_decLe, `fir_big_ext_Int_decLe)]

def rbnReplLookup (n : Name) : Name :=
  match rbnReplPairsLit.find? (·.1 == n) with
  | some (_, v) => v
  | none => n

theorem rbnReplLookup_eq_getD (n : Name) :
    (rbnReplacementNames.get? n).getD n = rbnReplLookup n := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := lcRnumExtEval
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := lcRbnExtEval
  have hMap : rbnReplacementNames = rbnReplPairsLit.foldl
      (init := Std.HashMap.emptyWithCapacity ResidentNumeric.externalDeclarations.size)
      fun m p => m.insert p.1 p.2 := by
    unfold rbnReplacementNames rbnReplPairsLit
    rw [← Array.foldl_toList]
    have hED : ResidentNumeric.externalDeclarations.toList = [
        `Int.ofNat, `Int.decLt, `Int.natAbs, `Int.sub, `Nat.add, `Nat.decEq,
        `Nat.sub, `Int.add, `Nat.decLt, `Nat.decLe, `Int.negSucc, `Int.neg,
        `Int.decEq, `Int.decLe] := rfl
    rw [hED]
    simp only [List.foldl_cons, List.foldl_nil,
      r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
      b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  have hFold : ∀ (xs : List (Name × Name)) (acc : Std.HashMap Name Name),
      (xs.map (·.1)).Nodup →
      ((xs.foldl (fun m p => m.insert p.1 p.2) acc).get? n) =
        match xs.find? (·.1 == n) with
        | some (_, v) => some v
        | none => acc.get? n := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons p tl ih =>
        intro acc hNd
        rw [List.map_cons, List.nodup_cons] at hNd
        simp only [List.foldl_cons, List.find?_cons]
        rw [ih _ hNd.2]
        by_cases hEq : (p.1 == n) = true
        · have hPEq : p.1 = n := beq_iff_eq.mp hEq
          have hNone : tl.find? (·.1 == n) = none := by
            rw [List.find?_eq_none]
            intro q hq hQ
            exact hNd.1 (hPEq.symm ▸ (beq_iff_eq.mp hQ) ▸ List.mem_map_of_mem hq)
          simp only [hEq, hNone, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
            ↓reduceIte]
        · have hF : (p.1 == n) = false := Bool.eq_false_iff.mpr hEq
          simp only [hF]
          cases tl.find? (·.1 == n) with
          | some q => rfl
          | none =>
              simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hF,
                Bool.false_eq_true, ↓reduceIte]
  rw [hMap, hFold rbnReplPairsLit _ (of_decide_eq_true (by decide +kernel))]
  unfold rbnReplLookup
  cases rbnReplPairsLit.find? (·.1 == n) with
  | some p => rfl
  | none => simp [Std.HashMap.get?_eq_getElem?]

def plan2NumRew : Array Function :=
  match rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit) with
  | .ok fns => fns
  | .error _ => #[]

theorem plan2NumRew_ok :
    rnumAllFns.mapM (rcsRewriteFn rbnIntRew) = .ok plan2NumRew := by
  rw [rnumAllFns_eq_lit, rbnIntRew_eq_lit]
  have h : (rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit)).isOk = true := by decide +kernel
  unfold plan2NumRew
  cases hM : rnumAllFnsLit.mapM (rcsRewriteFn rbnIntRewLit) with
  | ok fns => rfl
  | error _ => rw [hM] at h; cases h

def rbnRewriteInstrLit : Instruction → Instruction :=
  Instruction.mapCalls rbnReplLookup (fun _ => none)

theorem rbnRewriteInstr_eq_lit (i : Instruction) :
    rbnRewriteInstr rbnReplacementNames i = rbnRewriteInstrLit i := by
  unfold rbnRewriteInstr rbnRewriteInstrLit
  have hFun : (fun n => (rbnReplacementNames.get? n).getD n) = rbnReplLookup :=
    funext rbnReplLookup_eq_getD
  rw [hFun]

def rbnRewriteFnLit (f : Function) : Function :=
  { f with body := f.body.map rbnRewriteInstrLit }

theorem rbnRewriteFn_eq_lit (f : Function) : rbnRewriteFn f = rbnRewriteFnLit f := by
  unfold rbnRewriteFn rbnRewriteFnLit
  congr 1; exact List.map_congr_left fun x _ => rbnRewriteInstr_eq_lit x

def plan2BigHelpers : Array Function :=
  plan2NumRew.map rbnRewriteFnLit ++
    ResidentBigNumeric.internalFunctions ++ rbnExtFnsLit

theorem plan2BigHelpers_eq_actual :
    plan2NumRew.map rbnRewriteFn ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
      plan2BigHelpers := by
  unfold plan2BigHelpers
  rw [rbnExtFns_eq_lit]
  congr 2; apply Array.ext (by simp); intro i _ _; simp [rbnRewriteFn_eq_lit]

def decOnceStub : Function := {
  name := ResidentRelease.decrementOnceName
  params := #[(⟨`object⟩, .tobject), (⟨`check⟩, .uint32)]
  results := #[]
  locals := #[]
  body := [.ret] }

def plan2BigStubs : Array Function :=
  (rnumAllFnsLit ++ ResidentBigNumeric.internalFunctions ++ rbnExtFnsLit).map fun f =>
    { name := f.name, params := f.params, results := f.results, locals := #[], body := [] }

def plan2RefMod : Fir.Wasm.Module := {
  coreMemRefModule with
  functions := #[
    { name := ResidentAllocator.allocateName, params := #[(⟨`bytes⟩, .uint32)], results := #[.uint32], locals := #[], body := [] },
    { name := ResidentAllocator.oomTrapName, params := #[], results := #[], locals := #[], body := [] },
    decOnceStub] ++ plan2BigStubs }

theorem plan2BigStubs_sigs_match :
    (plan2BigStubs.toList.all fun s =>
      plan2BigHelpers.any fun g => g.name == s.name && g.params == s.params && g.results == s.results) = true := by
  decide +kernel

theorem plan2BigHelpers_check_num :
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_check_bigInt :
    (ResidentBigNumeric.internalFunctions.toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_check_bigExt :
    (rbnExtFnsLit.toList.all fun f => checkNoneOk plan2RefMod f) = true := by
  decide +kernel

theorem plan2BigHelpers_aux_num :
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    ((plan2NumRew.map rbnRewriteFnLit).toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_aux_bigInt :
    (ResidentBigNumeric.internalFunctions.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_aux_bigExt :
    (rbnExtFnsLit.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (rbnExtFnsLit.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (rbnExtFnsLit.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (rbnExtFnsLit.toList.all fun f => f.body.all noGlobalAccessBool) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem plan2BigHelpers_names_facts :
    (plan2BigHelpers.map (·.name)).toList.Nodup ∧
    (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => rnumAllFnsLit.any (·.name == nm)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => !(rnumAllFnsLit.any (·.name == nm))) = true := by
  have hNumRewNames : plan2NumRew.toList.map Function.name = rnumAllFnsLit.toList.map Function.name := by
    decide +kernel
  have hRnumSub : (lcRnumHelperNamesLit.all fun nm => (rnumAllFnsLit.toList.map Function.name).contains nm) = true := by
    decide +kernel
  have hDisj : (lcRbnHelperNamesLit.all fun nm => !((rnumAllFnsLit.toList.map Function.name).contains nm)) = true := by
    decide +kernel
  have hBigNamesEq : (plan2BigHelpers.map (·.name)).toList =
      rnumAllFnsLit.toList.map Function.name ++
      ResidentBigNumeric.internalFunctions.toList.map Function.name ++
      rbnExtFnsLit.toList.map Function.name := by
    simp only [plan2BigHelpers, Array.toList_map, Array.toList_append, List.map_append, List.map_map]
    have hEq1 : List.map (Function.name ∘ rbnRewriteFnLit) plan2NumRew.toList = plan2NumRew.toList.map Function.name := by
      apply List.map_congr_left; intro f _; rfl
    rw [hEq1, hNumRewNames]
  have hRbnSub : (lcRbnHelperNamesLit.all fun nm =>
      (ResidentBigNumeric.internalFunctions.toList.map Function.name ++ rbnExtFnsLit.toList.map Function.name).contains nm) = true := by
    decide +kernel
  have hNd : (plan2BigHelpers.map (·.name)).toList.Nodup := by
    rw [hBigNamesEq]; exact of_decide_eq_true (by decide +kernel)
  have hFamL : ((rnumAllFnsLit.toList.map Function.name ++
      ResidentBigNumeric.internalFunctions.toList.map Function.name ++
      rbnExtFnsLit.toList.map Function.name).all fun nm =>
        decide (16 ≤ coreFamilyOfName nm ∧ coreFamilyOfName nm ≤ 17)) = true := by
    decide +kernel
  have hFam : (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true := by
    rw [List.all_eq_true]; intro f hf
    have hMem : f.name ∈ (plan2BigHelpers.map (·.name)).toList := by
      rw [Array.toList_map]; exact List.mem_map_of_mem hf
    rw [hBigNamesEq] at hMem
    exact List.all_eq_true.mp hFamL f.name hMem
  have hAnyOfContains : ∀ (arr : Array Function) (nm : Name),
      (arr.toList.map Function.name).contains nm = true → arr.any (·.name == nm) = true := by
    intro arr nm hC
    obtain ⟨f, hf, hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp hC)
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact beq_iff_eq.mpr hEq⟩
  refine ⟨hNd, hFam, ?_, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]; intro nm hnm
    exact hAnyOfContains rnumAllFnsLit nm (List.all_eq_true.mp hRnumSub nm hnm)
  · rw [List.all_eq_true]; intro nm hnm
    apply hAnyOfContains plan2BigHelpers nm
    rw [← Array.toList_map, hBigNamesEq, List.contains_iff_mem]
    exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp hRnumSub nm hnm)))
  · rw [List.all_eq_true]; intro nm hnm
    apply hAnyOfContains plan2BigHelpers nm
    rw [← Array.toList_map, hBigNamesEq, List.append_assoc, List.contains_iff_mem]
    exact List.mem_append_right _ (List.contains_iff_mem.mp (List.all_eq_true.mp hRbnSub nm hnm))
  · rw [List.all_eq_true]; intro nm hnm
    have hD := List.all_eq_true.mp hDisj nm hnm
    rw [Bool.not_eq_true'] at hD ⊢
    cases hA : rnumAllFnsLit.any (·.name == nm) with
    | false => rfl
    | true =>
        obtain ⟨j, hj, hEq⟩ := Array.any_eq_true.mp hA
        have hC : (rnumAllFnsLit.toList.map Function.name).contains nm = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨rnumAllFnsLit[j], Array.mem_toList_iff.mpr (Array.getElem_mem hj), beq_iff_eq.mp hEq⟩)
        rw [hC] at hD; cases hD

theorem plan2BigHelpers_facts :
    (plan2BigHelpers.toList.all fun f => checkNoneOk plan2RefMod f) = true ∧
    (plan2BigHelpers.toList.all fun f => decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup) = true ∧
    (plan2BigHelpers.toList.all fun f => decide ((collectLabels f.body).map (·.name)).Nodup) = true ∧
    (plan2BigHelpers.toList.all fun f => f.body.all noRuntimeOpBool) = true ∧
    (plan2BigHelpers.toList.all fun f => f.body.all noGlobalAccessBool) = true ∧
    (plan2BigHelpers.map (·.name)).toList.Nodup ∧
    (plan2BigHelpers.toList.all fun f => decide (16 ≤ coreFamilyOfName f.name ∧ coreFamilyOfName f.name ≤ 17)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => rnumAllFnsLit.any (·.name == nm)) = true ∧
    (lcRnumHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => plan2BigHelpers.any (·.name == nm)) = true ∧
    (lcRbnHelperNamesLit.all fun nm => !(rnumAllFnsLit.any (·.name == nm))) = true := by
  have h1 := plan2BigHelpers_aux_num
  have h2 := plan2BigHelpers_aux_bigInt
  have h3 := plan2BigHelpers_aux_bigExt
  have hN := plan2BigHelpers_names_facts
  refine ⟨?_, ?_, ?_, ?_, ?_, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2.1, hN.2.2.2.2.2⟩
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append,
      plan2BigHelpers_check_num, plan2BigHelpers_check_bigInt, plan2BigHelpers_check_bigExt, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.1, h2.1, h3.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.1, h2.2.1, h3.2.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.2.1, h2.2.2.1, h3.2.2.1, Bool.and_self]
  · simp only [plan2BigHelpers, Array.toList_append, List.all_append, h1.2.2.2, h2.2.2.2, h3.2.2.2, Bool.and_self]

theorem validateFunction_plan2BigHelper (res : Fir.Wasm.Module)
    (f : Function) (hf : f ∈ plan2BigHelpers.toList)
    (hMem : res.memory.isSome = true)
    (hAlloc : res.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature)
    (hOom : res.checkIndex.callSignature? (.declaration ResidentAllocator.oomTrapName) =
      some (ResidentAllocator.oomTrapFunction 0).signature)
    (hDec : res.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some decOnceStub.signature)
    (hHelpers : ∀ g ∈ plan2BigHelpers.toList,
      res.checkIndex.callSignature? (.declaration g.name) = some g.signature) :
    validateFunctionWithIndex res.checkIndex res f = .ok () := by
  have hFacts := plan2BigHelpers_facts
  have hC := List.all_eq_true.mp hFacts.1 f hf
  have hLD := of_decide_eq_true (List.all_eq_true.mp hFacts.2.1 f hf)
  have hLab := of_decide_eq_true (List.all_eq_true.mp hFacts.2.2.1 f hf)
  have hCalls : ∀ t s, plan2RefMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s := by
    apply refMod_calls_of_fns plan2RefMod res rfl
    intro g hg
    simp only [plan2RefMod, Array.toList_append, List.toList_toArray, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl | rfl) | hIn
    · simpa [Function.signature, ResidentAllocator.allocateFunction] using hAlloc
    · simpa [Function.signature, ResidentAllocator.oomTrapFunction] using hOom
    · exact hDec
    · have hS := List.all_eq_true.mp plan2BigStubs_sigs_match g hIn
      obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hS
      simp only [Bool.and_eq_true, beq_iff_eq] at hEq
      have hG := hHelpers plan2BigHelpers[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
      rw [hEq.1.1] at hG
      have hSig : plan2BigHelpers[i].signature = g.signature := by
        unfold Function.signature; rw [hEq.1.2, hEq.2]
      rw [hSig] at hG; exact hG
  exact validateFunction_of_normRemap_none id plan2RefMod res f f
    hLD hLab rfl rfl rfl (fun _ => hMem)
    (fun idx k hG => by simp [Module.globalKinds, plan2RefMod, coreMemRefModule, Module.cacheGlobalKinds] at hG)
    hCalls hC

theorem rbn_targets_fam16 :
    ∀ r ∈ rbnIntRew.toList, ∃ nm, r.target = .declaration nm ∧ coreFamilyOfName nm = 16 := by
  rw [rbnIntRew_eq_lit]
  have hAll : (rbnIntRewLit.toList.all fun r =>
      match r.target with
      | .declaration nm => coreFamilyOfName nm == 16
      | .runtime _ => false) = true := by decide +kernel
  intro r hr
  have h := List.all_eq_true.mp hAll r hr
  cases hT : r.target with
  | runtime _ => rw [hT] at h; cases h
  | declaration nm => rw [hT] at h; exact ⟨nm, rfl, beq_iff_eq.mp h⟩

theorem rbn_replacementNames_none_of_ne16 (n : Name) (hNe : coreFamilyOfName n ≠ 16) :
    rbnReplLookup n = n := by
  have hPairs : ∀ p ∈ rbnReplPairsLit, coreFamilyOfName p.1 = 16 := by
    have hAll : (rbnReplPairsLit.all fun p => coreFamilyOfName p.1 == 16) = true := by decide +kernel
    intro p hp; exact beq_iff_eq.mp (List.all_eq_true.mp hAll p hp)
  unfold rbnReplLookup
  cases hF : rbnReplPairsLit.find? (·.1 == n) with
  | none => rfl
  | some p =>
      have hMem := List.mem_of_find?_eq_some hF
      have hEq : p.1 = n := beq_iff_eq.mp (List.find?_some (p := fun x : Name × Name => x.1 == n) hF)
      exact absurd (hEq ▸ hPairs p hMem) hNe

theorem rbn_rewrites_id_of_no_fam16_instrs (xs : List Instruction)
    (hNo16 : ∀ c ∈ xs.foldl instructionCalls [], coreFamilyOfName c ≠ 16) :
    (∀ r ∈ rbnIntRew.toList, xs.any (rcsInstructionCalls r.target) = false) ∧
    rcsRewriteInstrs rbnIntRew xs = xs ∧
    xs.map (rbnRewriteInstr rbnReplacementNames) = xs := by
  have hCallsFalse : ∀ (r : ResidentCallSite.Rewrite), r ∈ rbnIntRew.toList →
      ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      l.any (rcsInstructionCalls r.target) = false := by
    intro r hr l
    obtain ⟨nm, hT, h16⟩ := rbn_targets_fam16 r hr
    rw [hT]
    induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            simp only [List.any_cons, ih (sizeOf tl) (by simp +arith) tl rfl hTail, Bool.or_false]
            cases hd with
            | call t =>
                cases t with
                | runtime _ => unfold rcsInstructionCalls; rfl
                | declaration d =>
                    unfold rcsInstructionCalls
                    have hNe : d ≠ nm := fun hEq => hHead d (by simp [instructionCalls]) (hEq ▸ h16)
                    simp [beq_false_of_ne hNe, hNe]
            | block _ b | loop _ b =>
                unfold rcsInstructionCalls
                exact ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)
            | ifElse t e =>
                unfold rcsInstructionCalls
                have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                simp [ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
            | _ => unfold rcsInstructionCalls; rfl
  have hRcsId : ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      rcsRewriteInstrs rbnIntRew l = l := by
    intro l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => unfold rcsRewriteInstrs; rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            have hSp : rcsRewriteInstrs rbnIntRew (hd :: tl) =
                rcsRewriteInstr rbnIntRew hd ++ rcsRewriteInstrs rbnIntRew tl := by
              unfold rcsRewriteInstrs; rw [List.flatMap_cons]
            rw [hSp, ih (sizeOf tl) (by simp +arith) tl rfl hTail]
            have hHd : rcsRewriteInstr rbnIntRew hd = [hd] := by
              cases hd with
              | call t =>
                  unfold rcsRewriteInstr
                  cases t with
                  | runtime op =>
                      have hF : rbnIntRew.find? (fun r => r.target == .runtime op) = none := by
                        rw [← Array.find?_toList, List.find?_eq_none]
                        intro r hr; obtain ⟨nm, hT, _⟩ := rbn_targets_fam16 r hr; rw [hT]
                        intro hEq; have := beq_iff_eq.mp hEq; cases this
                      rw [hF]
                  | declaration d =>
                      have hF : rbnIntRew.find? (fun r => r.target == .declaration d) = none := by
                        rw [← Array.find?_toList, List.find?_eq_none]
                        intro r hr; obtain ⟨nm, hT, h16⟩ := rbn_targets_fam16 r hr
                        rw [hT]; intro hEq
                        have hDeq : nm = d := by injection (beq_iff_eq.mp hEq)
                        exact hHead d (by simp [instructionCalls]) (hDeq ▸ h16)
                      rw [hF]
              | block lbl b =>
                  unfold rcsRewriteInstr
                  rw [ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
              | loop lbl b =>
                  unfold rcsRewriteInstr
                  rw [ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
              | ifElse t e =>
                  unfold rcsRewriteInstr
                  have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                    hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                  have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                    hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                  rw [ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
              | _ => unfold rcsRewriteInstr; rfl
            rw [hHd]; rfl
  have hMapId : ∀ (l : List Instruction), (∀ c ∈ l.foldl instructionCalls [], coreFamilyOfName c ≠ 16) →
      l.map (rbnRewriteInstr rbnReplacementNames) = l := by
    intro l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
    | _ sz ih =>
        subst hSz; intro hL
        cases l with
        | nil => rfl
        | cons hd tl =>
            have hHead : ∀ c ∈ instructionCalls [] hd, coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
            have hTail : ∀ c ∈ tl.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
              hL c (by rw [List.foldl_cons, foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
            rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl hTail]
            congr 1
            cases hd with
            | call t =>
                cases t with
                | runtime op => unfold rbnRewriteInstr Instruction.mapCalls; rfl
                | declaration d =>
                    unfold rbnRewriteInstr Instruction.mapCalls
                    rw [rbnReplLookup_eq_getD, rbn_replacementNames_none_of_ne16 d (hHead d (by simp [instructionCalls]))]
            | block lbl b =>
                unfold rbnRewriteInstr Instruction.mapCalls
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) b =
                  b.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
            | loop lbl b =>
                unfold rbnRewriteInstr Instruction.mapCalls
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) b =
                  b.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf b) (by simp +arith) b rfl (by simpa [instructionCalls] using hHead)]
            | ifElse t e =>
                unfold rbnRewriteInstr Instruction.mapCalls
                have hT' : ∀ c ∈ t.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inr hc)
                have hE' : ∀ c ∈ e.foldl instructionCalls [], coreFamilyOfName c ≠ 16 := fun c hc =>
                  hHead c (by unfold instructionCalls; rw [foldl_instructionCalls_append, List.mem_append]; exact Or.inl hc)
                rw [show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) t =
                  t.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  show List.map (Instruction.mapCalls (fun n => (rbnReplacementNames.get? n).getD n) (fun _ => none)) e =
                  e.map (rbnRewriteInstr rbnReplacementNames) from rfl,
                  ih (sizeOf t) (by simp +arith) t rfl hT', ih (sizeOf e) (by simp +arith) e rfl hE']
            | _ => unfold rbnRewriteInstr Instruction.mapCalls; rfl
  exact ⟨fun r hr => hCallsFalse r hr xs hNo16, hRcsId xs hNo16, hMapId xs hNo16⟩

theorem rcsReserveLocals_id_of_no_call (rws : Array ResidentCallSite.Rewrite) (f : Function)
    (hNo : ∀ r ∈ rws.toList, f.body.any (rcsInstructionCalls r.target) = false) :
    ResidentCallSite.reserveLocals rws f = .ok f := by
  have hForIn : ∀ (xs : List ResidentCallSite.Rewrite) (acc : Array (FVarId × AbiKind))
      (body : ResidentCallSite.Rewrite → Array (FVarId × AbiKind) →
        Except ResidentCallSite.Error (ForInStep (Array (FVarId × AbiKind)))),
      (∀ r ∈ xs, f.body.any (rcsInstructionCalls r.target) = false) →
      ForIn.forIn (m := Except ResidentCallSite.Error) xs acc
        (fun rewrite __s =>
          have required := __s
          if f.body.any (rcsInstructionCalls rewrite.target) = true then body rewrite required
          else pure (ForInStep.yield required)) = .ok acc := by
    intro xs; induction xs with
    | nil => intro acc _ _; rfl
    | cons r tl ih =>
        intro acc body hR
        rw [List.forIn_cons]
        have hF := hR r List.mem_cons_self
        simp only [hF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
        exact ih acc body fun x hx => hR x (List.mem_cons_of_mem _ hx)
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList, hForIn rws.toList #[] _ hNo]
  simp only [Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]

theorem rbn_rewrites_id_of_empty_body (f : Function) (hBody : f.body = []) :
    rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f := by
  have hRef : ResidentCallSite.refineFunctionLocals rbnIntRew f = f :=
    lcRcsRefineEmptyBody rbnIntRew f hBody
  have ⟨hNoCall, hRcsI, hMapI⟩ := rbn_rewrites_id_of_no_fam16_instrs f.body (by rw [hBody]; intro _ h; cases h)
  constructor
  · unfold rcsRewriteFn
    dsimp only; rw [hRef, rcsReserveLocals_id_of_no_call rbnIntRew f hNoCall]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hRcsI]
  · unfold rbnRewriteFn; rw [hMapI]

theorem rbn_rewrites_id_of_no_locals_no_fam16 (f : Function)
    (hLocs : f.locals = #[])
    (hNo16 : ∀ c ∈ functionCalls f [], coreFamilyOfName c ≠ 16) :
    rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f := by
  have hRef : ResidentCallSite.refineFunctionLocals rbnIntRew f = f := by
    unfold ResidentCallSite.refineFunctionLocals
    simp [hLocs, ResidentCallSite.refineFunctionLocals.loop]
  have ⟨hNoCall, hRcsI, hMapI⟩ := rbn_rewrites_id_of_no_fam16_instrs f.body hNo16
  constructor
  · unfold rcsRewriteFn
    dsimp only; rw [hRef, rcsReserveLocals_id_of_no_call rbnIntRew f hNoCall]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hRcsI]
  · unfold rbnRewriteFn; rw [hMapI]

theorem sig_eq_of_beq (s1 s2 : Signature) (h : (s1 == s2) = true) : s1 = s2 := by
  rcases s1 with ⟨p1, r1⟩; rcases s2 with ⟨p2, r2⟩
  have h' : (p1 == p2 && r1 == r2) = true := h
  rw [Bool.and_eq_true] at h'
  rw [beq_iff_eq.mp h'.1, beq_iff_eq.mp h'.2]

theorem rbn_rewrites_id_scalarBox (c : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : rsbRuntimeFn op = .ok fn) :
    rcsRewriteFn rbnIntRew fn = .ok fn ∧ rbnRewriteFn fn = fn ∧
    (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c fn.body ∧
    fn.signature = op.signature := by
  have hCheck : ∀ (f : Function),
      (match rcsRewriteFn rbnIntRewLit f with | .ok g => g == f | .error _ => false) = true →
      (rbnRewriteFnLit f == f) = true →
      f.body.all noRuntimeOpBool = true →
      f.body.all noGlobalAccessBool = true →
      rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f ∧
      (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c f.body := by
    intro f h1 h2 h3 h4
    refine ⟨?_, ?_, fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h3 x hx),
      noCacheGlobal_of_noGlobalAccess c _ h4⟩
    · rw [rbnIntRew_eq_lit]
      cases hR : rcsRewriteFn rbnIntRewLit f with
      | error _ => rw [hR] at h1; cases h1
      | ok g => rw [hR] at h1; rw [beq_iff_eq.mp h1]
    · rw [rbnRewriteFn_eq_lit]; exact beq_iff_eq.mp h2
  cases op with
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sig_eq_of_beq _ _ (by decide +kernel)⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  | unbox sk =>
      cases sk <;>
        (unfold rsbRuntimeFn at hFn; simp only [pure, Except.pure, Except.ok.injEq] at hFn; try cases hFn)
      all_goals
        refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, sig_eq_of_beq _ _ (by decide +kernel)⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  | _ => unfold rsbRuntimeFn at hFn; cases hFn

theorem rsbRuntimeName?_facts (op : RuntimeOp) (nm : Name)
    (hNm : rsbRuntimeName? op = some nm) :
    coreFamilyOfName nm = 15 ∧
    ∃ fn, rsbRuntimeFn op = .ok fn ∧ fn.name = nm ∧ fn.signature = op.signature := by
  cases op with
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rsbRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        exact ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel)⟩
  | unbox sk =>
      cases sk <;>
        (unfold rsbRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        exact ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel)⟩
  | _ => unfold rsbRuntimeName? at hNm; cases hNm

def rsbOpList : List RuntimeOp := [
  .box .uint8 .tagged, .box .uint16 .tobject, .box .uint16 .tagged,
  .box .uint32 .tobject, .box .uint64 .tobject, .box .uint64 .object,
  .box .usize .tobject, .unbox .uint8, .unbox .uint16, .unbox .uint32,
  .unbox .uint64, .unbox .usize]

theorem rsbRuntimeName?_inj (o1 o2 : RuntimeOp) (nm : Name)
    (h1 : rsbRuntimeName? o1 = some nm) (h2 : rsbRuntimeName? o2 = some nm) : o1 = o2 := by
  have hMem : ∀ op, (rsbRuntimeName? op).isSome = true → op ∈ rsbOpList := by
    intro op hop
    cases op with
    | box sk rk =>
        cases sk <;> cases rk <;> (unfold rsbRuntimeName? at hop; try cases hop) <;> simp [rsbOpList]
    | unbox sk =>
        cases sk <;> (unfold rsbRuntimeName? at hop; try cases hop) <;> simp [rsbOpList]
    | _ => unfold rsbRuntimeName? at hop; cases hop
  have hAll : (rsbOpList.all fun a => rsbOpList.all fun b =>
      !(rsbRuntimeName? a == rsbRuntimeName? b) || (a == b)) = true := by decide +kernel
  have hM1 := hMem o1 (by rw [h1]; rfl)
  have hM2 := hMem o2 (by rw [h2]; rfl)
  have hOk := List.all_eq_true.mp (List.all_eq_true.mp hAll o1 hM1) o2 hM2
  rw [h1, h2, beq_self_eq_true] at hOk
  exact beq_iff_eq.mp (by simpa using hOk)

theorem rfRuntimeName?_facts (c : Nat) (op : RuntimeOp) (nm : Name)
    (hNotSproj : ∀ w o k, op ≠ .scalarProj w o k)
    (hNm : rfRuntimeName? op = some nm) :
    coreFamilyOfName nm = 18 ∧
    ∃ fn, rfRuntimeFn op = .ok fn ∧ fn.name = nm ∧ fn.signature = op.signature ∧
      (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c fn.body := by
  have hCheck : ∀ (f : Function),
      f.body.all noRuntimeOpBool = true → f.body.all noGlobalAccessBool = true →
      (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs c f.body :=
    fun f h1 h2 => ⟨fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h1 x hx),
      noCacheGlobal_of_noGlobalAccess c _ h2⟩
  cases op with
  | scalarProj w o k => exact absurd rfl (hNotSproj w o k)
  | box sk rk =>
      cases sk <;> cases rk <;>
        (unfold rfRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        refine (fun h => ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel), h.1, h.2⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel))
  | unbox sk =>
      cases sk <;>
        (unfold rfRuntimeName? at hNm; simp only [Option.some.injEq] at hNm; try cases hNm)
      all_goals
        refine (fun h => ⟨by decide +kernel, _, rfl, rfl, sig_eq_of_beq _ _ (by decide +kernel), h.1, h.2⟩)
          (hCheck _ (by decide +kernel) (by decide +kernel))
  | _ => unfold rfRuntimeName? at hNm; cases hNm

def rfOpList : List RuntimeOp := [
  .box .float32 .object, .box .float .object, .unbox .float32, .unbox .float]

theorem rfRuntimeName?_inj (o1 o2 : RuntimeOp) (nm : Name)
    (hNS1 : ∀ w o k, o1 ≠ .scalarProj w o k) (hNS2 : ∀ w o k, o2 ≠ .scalarProj w o k)
    (h1 : rfRuntimeName? o1 = some nm) (h2 : rfRuntimeName? o2 = some nm) : o1 = o2 := by
  have hMem : ∀ op, (∀ w o k, op ≠ .scalarProj w o k) → (rfRuntimeName? op).isSome = true → op ∈ rfOpList := by
    intro op hNS hop
    cases op with
    | scalarProj w o k => exact absurd rfl (hNS w o k)
    | box sk rk =>
        cases sk <;> cases rk <;> (unfold rfRuntimeName? at hop; try cases hop) <;> simp [rfOpList]
    | unbox sk =>
        cases sk <;> (unfold rfRuntimeName? at hop; try cases hop) <;> simp [rfOpList]
    | _ => unfold rfRuntimeName? at hop; cases hop
  have hAll : (rfOpList.all fun a => rfOpList.all fun b =>
      !(rfRuntimeName? a == rfRuntimeName? b) || (a == b)) = true := by decide +kernel
  have hM1 := hMem o1 hNS1 (by rw [h1]; rfl)
  have hM2 := hMem o2 hNS2 (by rw [h2]; rfl)
  have hOk := List.all_eq_true.mp (List.all_eq_true.mp hAll o1 hM1) o2 hM2
  rw [h1, h2, beq_self_eq_true] at hOk
  exact beq_iff_eq.mp (by simpa using hOk)

theorem coreOp_post_cacheSets_classify (op : RuntimeOp)
    (hCore : CoreLinkableRuntimeOp op)
    (hKeep : plan1Keep 13 op = true)
    (hNotCS : ResidentCache.isCacheSet op = false) :
    (rsbRuntimeName? op).isSome = true ∨
    ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
    (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true) := by
  cases op with
  | getTag | isShared | allocCtor _ _ _ | partialApply _ _ _ _ _ | objectSet _ _ | usizeSet _
  | scalarSet _ _ _ | inc _ _ | dec _ _ _ | delete | setTag _ =>
      unfold plan1Keep at hKeep
      simp [ResidentConstructor.isConstructor, ResidentClosureAllocation.isPartialApplication,
        ResidentMutation.isSetter, ResidentReferenceCount.isIncrement,
        ResidentRelease.isRelease, ResidentMutation.isTagSetter] at hKeep
  | closureMatches _ _ _ =>
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.isClosureMatch] at hKeep
  | usizeProj _ =>
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.supportsReadProjection, ResidentRuntime.readProjectionName?,
        RuntimeOp.constructorAccess] at hKeep
  | objectProj _ _ | scalarProj _ _ _ =>
      unfold CoreLinkableRuntimeOp at hCore
      unfold plan1Keep at hKeep
      simp [ResidentRuntime.supportsReadProjection, hCore.1] at hKeep
  | closureProj f a fx idx res =>
      unfold CoreLinkableRuntimeOp at hCore
      unfold plan1Keep at hKeep
      have hSup : ResidentRuntime.supportsClosureProjection (.closureProj f a fx idx res) = true := by
        unfold ResidentRuntime.supportsClosureProjection ResidentRuntime.closureProjectionName?
        have hC := hCore.1
        unfold ResidentRuntime.closureProjectionName? at hC
        exact hC
      simp [hSup] at hKeep
  | cacheSet _ _ =>
      unfold ResidentCache.isCacheSet at hNotCS; simp at hNotCS
  | literal lit res =>
      cases lit with
      | nat val =>
          unfold CoreLinkableRuntimeOp at hCore
          unfold plan1Keep at hKeep
          simp [hCore.1] at hKeep
      | str val =>
          exact Or.inr (Or.inr hCore)
      | _ => unfold CoreLinkableRuntimeOp at hCore; cases hCore
  | box sk rk =>
      unfold CoreLinkableRuntimeOp at hCore
      cases sk <;> cases rk <;> simp at hCore
      all_goals
        first
        | exact Or.inl (by unfold rsbRuntimeName?; rfl)
        | exact Or.inr (Or.inl ⟨by unfold rfRuntimeName?; rfl, fun _ _ _ h => by cases h⟩)
  | unbox sk =>
      unfold CoreLinkableRuntimeOp at hCore
      cases sk <;> simp at hCore
      all_goals
        first
        | exact Or.inl (by unfold rsbRuntimeName?; rfl)
        | exact Or.inr (Or.inl ⟨by unfold rfRuntimeName?; rfl, fun _ _ _ h => by cases h⟩)
  | _ => unfold CoreLinkableRuntimeOp at hCore; cases hCore

theorem validateRewrites_rbnIntRew_ok (mod : Fir.Wasm.Module)
    (hNoExt : mod.imports.filter (·.operation?.isNone) = #[])
    (hFns : ∀ g ∈ rnumAllFnsLit.toList, mod.functions.find? (·.name == g.name) = some g) :
    ResidentCallSite.validateRewrites rbnIntRew mod = .ok () := by
  have hCall : ∀ nm sig,
      (nm = `fir_ext_Nat_add ∧ sig = { params := #[.tobject, .tobject], results := #[.tobject] }) ∨
      (nm = `fir_ext_Nat_sub ∧ sig = { params := #[.tobject, .tobject], results := #[.tobject] }) ∨
      (nm = `fir_ext_Nat_decEq ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) ∨
      (nm = `fir_ext_Nat_decLt ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) ∨
      (nm = `fir_ext_Nat_decLe ∧ sig = { params := #[.tobject, .tobject], results := #[.uint8] }) →
      mod.callSignature? (.declaration nm) = some sig := by
    intro nm sig hCase
    have hNoImp : mod.imports.find? (·.declaration? == some nm) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro imp himp hEq
      have hSome : imp.declaration? = some nm := beq_iff_eq.mp hEq
      have hOpNone : imp.operation?.isNone = true := by
        cases hK : imp.key with
        | runtime _ => simp [Import.declaration?, hK] at hSome
        | external _ => simp [Import.operation?, hK]
      have hInF : imp ∈ (mod.imports.filter (·.operation?.isNone)).toList := by
        rw [Array.toList_filter, List.mem_filter]; exact ⟨himp, hOpNone⟩
      rw [hNoExt] at hInF; cases hInF
    have hHas : ∀ (g : Function), g ∈ rnumAllFnsLit.toList → g.name = nm → g.signature = sig →
        mod.callSignature? (.declaration nm) = some sig := by
      intro g hg hNm hSig
      unfold Module.callSignature?; dsimp only
      rw [hNoImp, ← hNm, hFns g hg]; simp [hSig]
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hHas { ResidentNumeric.natAddFunction with name := `fir_ext_Nat_add }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natSubFunction with name := `fir_ext_Nat_sub }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecEqFunction with name := `fir_ext_Nat_decEq }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecLtFunction with name := `fir_ext_Nat_decLt }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
    · exact hHas { ResidentNumeric.natDecLeFunction with name := `fir_ext_Nat_decLe }
        (by unfold rnumAllFnsLit rnumExtFnsLit; simp) rfl (sig_eq_of_beq _ _ (by decide +kernel))
  rw [rbnIntRew_eq_lit]
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  have hZ : rbnIntRewLit.zipIdx.toList = [
      (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add, 0),
      (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub, 1),
      (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq, 2),
      (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU, 3),
      (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU, 4)] := rfl
  rw [hZ]
  have hC0 : mod.callSignature? (.declaration `fir_ext_Nat_add) = some { params := #[.tobject, .tobject], results := #[.tobject] } :=
    hCall _ _ (Or.inl ⟨rfl, rfl⟩)
  have hC1 : mod.callSignature? (.declaration `fir_ext_Nat_sub) = some { params := #[.tobject, .tobject], results := #[.tobject] } :=
    hCall _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hC2 : mod.callSignature? (.declaration `fir_ext_Nat_decEq) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hC3 : mod.callSignature? (.declaration `fir_ext_Nat_decLt) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hC4 : mod.callSignature? (.declaration `fir_ext_Nat_decLe) = some { params := #[.tobject, .tobject], results := #[.uint8] } :=
    hCall _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  let m0 : Std.HashMap CallTarget Nat := Std.HashMap.emptyWithCapacity 5
  let m1 := m0.insert (.declaration `fir_ext_Nat_add) 0
  let m2 := m1.insert (.declaration `fir_ext_Nat_sub) 1
  let m3 := m2.insert (.declaration `fir_ext_Nat_decEq) 2
  let m4 := m3.insert (.declaration `fir_ext_Nat_decLt) 3
  have hInsNe : ∀ (m : Std.HashMap CallTarget Nat) (k1 k2 : CallTarget) (v : Nat),
      (k1 == k2) = false → m.get? k2 = none → (m.insert k1 v).get? k2 = none := by
    intro m k1 k2 v hF hN
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    simpa [hF, ← Std.HashMap.get?_eq_getElem?] using hN
  have hG0 : m0.get? (.declaration `fir_ext_Nat_add) = none := by simp [m0, Std.HashMap.get?_eq_getElem?]
  have hG1 : m1.get? (.declaration `fir_ext_Nat_sub) = none :=
    hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?])
  have hG2 : m2.get? (.declaration `fir_ext_Nat_decEq) = none :=
    hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?]))
  have hG3 : m3.get? (.declaration `fir_ext_Nat_decLt) = none :=
    hInsNe m2 _ _ 2 (by decide) (hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?])))
  have hG4 : m4.get? (.declaration `fir_ext_Nat_decLe) = none :=
    hInsNe m3 _ _ 3 (by decide) (hInsNe m2 _ _ 2 (by decide) (hInsNe m1 _ _ 1 (by decide) (hInsNe m0 _ _ 0 (by decide) (by simp [m0, Std.HashMap.get?_eq_getElem?]))))
  have hNoRef2 : (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).conditionalResultRefinement? = none := rfl
  have hNoRef3 : (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).conditionalResultRefinement? = none := rfl
  have hNoRef4 : (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).conditionalResultRefinement? = none := rfl
  have hT0 : (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).target = .declaration `fir_ext_Nat_add := rfl
  have hT1 : (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).target = .declaration `fir_ext_Nat_sub := rfl
  have hT2 : (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).target = .declaration `fir_ext_Nat_decEq := rfl
  have hT3 : (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).target = .declaration `fir_ext_Nat_decLt := rfl
  have hT4 : (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).target = .declaration `fir_ext_Nat_decLe := rfl
  have hS0 : ({ params := #[.tobject, .tobject], results := #[.tobject] } == (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).signature) = true := by decide +kernel
  have hS1 : ({ params := #[.tobject, .tobject], results := #[.tobject] } == (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).signature) = true := by decide +kernel
  have hS2 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decEq `fir_big_ext_Nat_decEq .i32Eq).signature) = true := by decide +kernel
  have hS3 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decLt `fir_big_ext_Nat_decLt .i32LtU).signature) = true := by decide +kernel
  have hS4 : ({ params := #[.tobject, .tobject], results := #[.uint8] } == (rbnNatDecCSFor `fir_ext_Nat_decLe `fir_big_ext_Nat_decLe .i32LeU).signature) = true := by decide +kernel
  have hNoRef0 : (rbnNatAddCSFor `fir_ext_Nat_add `fir_big_ext_Nat_add).conditionalResultRefinement? = none := rfl
  have hSz1 : (rbnNatSubCSFor `fir_ext_Nat_sub `fir_big_ext_Nat_sub).conditionalResultRefinement? =
      some { argumentKinds := #[some .tagged, none], argumentFacts := #[], kind := .tagged, resultFact? := none } := rfl
  have hCond1 : (#[some AbiKind.tagged, none].size == #[AbiKind.tobject, AbiKind.tobject].size) = true ∧
      ((#[] : Array (Option ResidentCallSite.ValueFact)).isEmpty || (#[] : Array (Option ResidentCallSite.ValueFact)).size == #[AbiKind.tobject, AbiKind.tobject].size) = true ∧
      (#[AbiKind.tobject].size == 1 && AbiKind.tagged.refines AbiKind.tobject) = true := by decide
  have hGet0 : (#[AbiKind.tobject])[0]? = some AbiKind.tobject := rfl
  change (do let _ ← ForIn.forIn (m := Except ResidentCallSite.Error) _ m0 _; pure ()) = .ok ()
  rw [List.forIn_cons]; dsimp only; rw [hT0, hG0, hC0, hNoRef0]; dsimp only
  simp only [hS0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [List.forIn_cons]; dsimp only; rw [hT1]
  have hG1' : (m0.insert (.declaration `fir_ext_Nat_add) 0).get? (.declaration `fir_ext_Nat_sub) = none := hG1
  rw [hG1', hC1]; dsimp only
  simp only [hS1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hSz1]; dsimp only
  simp only [hCond1.1, hCond1.2.1, hCond1.2.2, hGet0, ↓reduceIte]
  have hZipEq : (#[some AbiKind.tagged, none].zip #[AbiKind.tobject, AbiKind.tobject]).toList =
      [(some AbiKind.tagged, AbiKind.tobject), (none, AbiKind.tobject)] := by decide +kernel
  have hRef1 : AbiKind.tagged.refines AbiKind.tobject = true := by decide
  rw [← Array.forIn_toList, hZipEq]
  simp only [List.forIn_cons, List.forIn_nil, hRef1, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT2]
  have hG2' : ((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).get? (.declaration `fir_ext_Nat_decEq) = none := hG2
  rw [hG2', hC2, hNoRef2]; dsimp only
  simp only [hS2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT3]
  have hG3' : (((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).insert (.declaration `fir_ext_Nat_decEq) 2).get? (.declaration `fir_ext_Nat_decLt) = none := hG3
  rw [hG3', hC3, hNoRef3]; dsimp only
  simp only [hS3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [hT4]
  have hG4' : ((((m0.insert (.declaration `fir_ext_Nat_add) 0).insert (.declaration `fir_ext_Nat_sub) 1).insert (.declaration `fir_ext_Nat_decEq) 2).insert (.declaration `fir_ext_Nat_decLt) 3).get? (.declaration `fir_ext_Nat_decLe) = none := hG4
  rw [hG4', hC4, hNoRef4]; dsimp only
  simp only [hS4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, List.forIn_nil]

def plan2Lookup (ops : Array RuntimeOp) (op : RuntimeOp) : Option Name :=
  match rsbRuntimeName? op with
  | some nm => some nm
  | none =>
    match rfRuntimeName? op with
    | some nm => some nm
    | none =>
      let strOps := ops.filter ResidentLiteral.isStringLiteral
      if op ∈ strOps.toList then
        some (ResidentLiteral.stringName (strOps.toList.idxOf op))
      else none

theorem collectRuntimeOps_of_probe_and_noRt (skeletons helpers : Array Function)
    (probeBody : List Instruction) (probeName : Name)
    (hSkelEmpty : ∀ f ∈ skeletons.toList, f.body = [])
    (hHelpNR : ∀ f ∈ helpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) :
    collectRuntimeOps (skeletons ++ #[{ name := probeName, params := #[], results := #[], locals := #[], body := probeBody }] ++ helpers) =
      collectRuntimeOps #[{ name := probeName, params := #[], results := #[], locals := #[], body := probeBody }] := by
  have hNoOp : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp) (xs : List Instruction),
      (∀ x ∈ xs, NoRuntimeOpInstr x) →
      xs.foldl collectRuntimeOpsFrom.collectInstruction st = st := by
    intro st xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing st xs with
    | _ sz ih =>
        subst hSz; intro hNR; cases xs with
        | nil => rfl
        | cons hd tl =>
            rw [List.foldl_cons]
            have hHd : collectRuntimeOpsFrom.collectInstruction st hd = st := by
              have hN := hNR hd List.mem_cons_self
              cases hd with
              | call t =>
                  cases t with
                  | runtime _ => unfold NoRuntimeOpInstr at hN; cases hN
                  | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
              | block _ b | loop _ b =>
                  unfold collectRuntimeOpsFrom.collectInstruction; unfold NoRuntimeOpInstr at hN
                  exact ih (sizeOf b) (by simp +arith) st b rfl hN
              | ifElse t e =>
                  unfold collectRuntimeOpsFrom.collectInstruction; unfold NoRuntimeOpInstr at hN
                  rw [ih (sizeOf t) (by simp +arith) st t rfl hN.1,
                      ih (sizeOf e) (by simp +arith) st e rfl hN.2]
              | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            rw [hHd]
            exact ih (sizeOf tl) (by simp +arith) st tl rfl fun x hx => hNR x (List.mem_cons_of_mem _ hx)
  have hFoldEmpty : ∀ (fns : Array Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) st = st := by
    intro fns st hNR
    rw [← Array.foldl_toList]
    have go : ∀ (ls : List Function) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
        (∀ f ∈ ls, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
        ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) s = s := by
      intro ls; induction ls with
      | nil => intro s _; rfl
      | cons hd tl ih =>
          intro s hL; rw [List.foldl_cons, hNoOp s hd.body (hL hd List.mem_cons_self)]
          exact ih s fun f hf => hL f (List.mem_cons_of_mem _ hf)
    exact go fns.toList st hNR
  have hStateIndep : ∀ (fns : Array Function) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ k, s1.contains k = s2.contains k) →
      (fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s1)).1 =
      (fns.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s2)).1 := by
    have hInstr : ∀ (xs : List Instruction) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
        (∀ k, s1.contains k = s2.contains k) →
        let r1 := xs.foldl collectRuntimeOpsFrom.collectInstruction (a, s1)
        let r2 := xs.foldl collectRuntimeOpsFrom.collectInstruction (a, s2)
        r1.1 = r2.1 ∧ ∀ k, r1.2.contains k = r2.2.contains k := by
      intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; intro a s1 s2 hS; cases xs with
          | nil => exact ⟨rfl, hS⟩
          | cons hd tl =>
              simp only [List.foldl_cons]
              have hStep :
                  (collectRuntimeOpsFrom.collectInstruction (a, s1) hd).1 =
                  (collectRuntimeOpsFrom.collectInstruction (a, s2) hd).1 ∧
                  ∀ k, (collectRuntimeOpsFrom.collectInstruction (a, s1) hd).2.contains k =
                       (collectRuntimeOpsFrom.collectInstruction (a, s2) hd).2.contains k := by
                cases hd with
                | call t =>
                    cases t with
                    | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, hS⟩
                    | runtime op =>
                        unfold collectRuntimeOpsFrom.collectInstruction
                        rw [hS op]; split
                        · exact ⟨rfl, hS⟩
                        · refine ⟨rfl, fun k => ?_⟩
                          simp only [Std.HashSet.contains_insert, hS k]
                | block _ b | loop _ b =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    exact ih (sizeOf b) (by simp +arith) b rfl a s1 s2 hS
                | ifElse t e =>
                    unfold collectRuntimeOpsFrom.collectInstruction
                    have hT := ih (sizeOf t) (by simp +arith) t rfl a s1 s2 hS
                    generalize List.foldl collectRuntimeOpsFrom.collectInstruction (a, s1) t = q1 at hT ⊢
                    generalize List.foldl collectRuntimeOpsFrom.collectInstruction (a, s2) t = q2 at hT ⊢
                    rcases q1 with ⟨a1, t1⟩; rcases q2 with ⟨a2, t2⟩
                    dsimp only at hT; cases hT.1
                    exact ih (sizeOf e) (by simp +arith) e rfl a1 t1 t2 hT.2
                | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, hS⟩
              have h1 := hStep.1
              have h2 := hStep.2
              generalize hR1 : collectRuntimeOpsFrom.collectInstruction (a, s1) hd = p1 at h1 h2 ⊢
              generalize hR2 : collectRuntimeOpsFrom.collectInstruction (a, s2) hd = p2 at h1 h2 ⊢
              rcases p1 with ⟨a1, t1⟩; rcases p2 with ⟨a2, t2⟩
              dsimp only at h1 h2; cases h1
              exact ih (sizeOf tl) (by simp +arith) tl rfl a1 t1 t2 h2
    intro fns a s1 s2 hS
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    have go : ∀ (ls : List Function) (a : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
        (∀ k, s1.contains k = s2.contains k) →
        (ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s1)).1 =
        (ls.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) (a, s2)).1 := by
      intro ls; induction ls with
      | nil => intro a _ _ _; rfl
      | cons hd tl ih =>
          intro a s1 s2 hS
          simp only [List.foldl_cons]
          have hH := hInstr hd.body a s1 s2 hS
          generalize hd.body.foldl collectRuntimeOpsFrom.collectInstruction (a, s1) = p1 at hH ⊢
          generalize hd.body.foldl collectRuntimeOpsFrom.collectInstruction (a, s2) = p2 at hH ⊢
          rcases p1 with ⟨a1, t1⟩; rcases p2 with ⟨a2, t2⟩
          dsimp only at hH; cases hH.1
          exact ih a1 t1 t2 hH.2
    exact go fns.toList a s1 s2 hS
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, Array.foldl_append]
  rw [hFoldEmpty skeletons _ (fun f hf x hx => by rw [hSkelEmpty f hf] at hx; cases hx)]
  rw [hFoldEmpty helpers _ hHelpNR]
  exact hStateIndep _ #[] _ _ (fun k => by simp [Std.HashSet.contains_emptyWithCapacity])

theorem collectRuntimeOps_probe_blocks (probeName : Name)
    (items : List (CallTarget × Nat))
    (hNd : (items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none).Nodup) :
    collectRuntimeOps #[{
      name := probeName, params := #[], results := #[], locals := #[],
      body := items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) }] =
    (items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none).toArray := by
  have hGo : ∀ (xs : List (CallTarget × Nat)) (acc : Array RuntimeOp) (seen : Std.HashSet RuntimeOp),
      (∀ op, seen.contains op = true ↔ op ∈ acc.toList) →
      (∀ op ∈ acc.toList, op ∉ xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) →
      (xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none).Nodup →
      ((xs.map fun (t, i) => Instruction.block (rlRewriteProbeLabel i) [.call t]).foldl
        collectRuntimeOpsFrom.collectInstruction (acc, seen)).1 =
        acc ++ (xs.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none).toArray := by
    intro xs; induction xs with
    | nil => intro acc _ _ _ _; simp
    | cons hd tl ih =>
        intro acc seen hSeen hDisj hN
        rcases hd with ⟨t, idx⟩
        cases t with
        | declaration d =>
            simp only [List.map_cons, List.foldl_cons, collectRuntimeOpsFrom.collectInstruction, List.foldl_nil,
              List.filterMap] at hDisj hN ⊢
            exact ih acc seen hSeen hDisj hN
        | runtime op =>
            simp only [List.map_cons, List.foldl_cons, collectRuntimeOpsFrom.collectInstruction, List.foldl_nil,
              List.filterMap] at hDisj hN ⊢
            rw [List.nodup_cons] at hN
            have hNotIn : seen.contains op = false := by
              cases hC : seen.contains op with
              | false => rfl
              | true => exact absurd List.mem_cons_self (hDisj op ((hSeen op).mp hC))
            simp only [hNotIn, Bool.false_eq_true, ↓reduceIte]
            rw [ih (acc.push op) (seen.insert op)
              (fun k => by
                rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hSeen k,
                  Array.toList_push, List.mem_append, List.mem_singleton]
                exact ⟨fun h => h.elim (fun he => Or.inr he.symm) Or.inl, fun h => h.elim Or.inr (fun he => Or.inl he.symm)⟩)
              (fun x hx => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact fun hIn => hDisj x hx (List.mem_cons_of_mem _ hIn)
                · exact hN.1) hN.2]
            apply Array.ext'
            simp [Array.toList_push, List.append_assoc]
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  simp only [List.toList_toArray, List.foldl_cons, List.foldl_nil]
  rw [hGo items #[] _ (fun k => by simp [Std.HashSet.contains_emptyWithCapacity]) (fun _ h => by cases h) hNd,
    Array.empty_append]

theorem plan2_step_noops_mid (pm3 pm4 : Fir.Wasm.Module)
    (hMem3 : pm3.memory = some ResidentRuntime.residentMemory)
    (hNoExt3 : ∀ imp ∈ pm3.imports.toList, imp.declaration? = none)
    (hMem4 : pm4.memory = some ResidentRuntime.residentMemory)
    (hNoExt4 : ∀ imp ∈ pm4.imports.toList, imp.declaration? = none)
    (hOps4 : collectRuntimeOps pm4.functions = pm4.runtimeOperations)
    (hHasAlloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec : pm4.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hHasOom : pm4.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasInc : pm4.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true)
    (hHasDec : pm4.functions.any (·.name == ResidentRelease.decrementOnceName) = true)
    (hHasVN : pm4.functions.any (·.name == ResidentNumeric.validateNaturalName) = true)
    (hHasNL : pm4.functions.any (·.name == ResidentNumeric.naturalLowName) = true)
    (hHasNH : pm4.functions.any (·.name == ResidentNumeric.naturalHighName) = true) :
    rlApplyStep false .natArithmeticAvailable pm3 = .ok pm3 ∧
    rlApplyStep false .fixedWidthAvailable pm3 = .ok pm3 ∧
    rlApplyStep false .arraysTrustedAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .byteArraysTrustedAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .natModAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .natShiftAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .platformAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .usizeAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .stringOperationsAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .hashAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .nameAvailable pm4 = .ok pm4 ∧
    rlApplyStep false .fallbacksAvailable pm4 = .ok pm4 := by
  have hAnyFalse3 : ∀ nm, pm3.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm3.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        have hN := hNoExt3 pm3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
        rw [hN] at hEq; cases hEq
  have hAnyFalse4 : ∀ nm, pm4.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm4.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        have hN := hNoExt4 pm4.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
        rw [hN] at hEq; cases hEq
  have hFiltDecl3 : ∀ (xs : Array Name), xs.filter (fun d => pm3.imports.any (·.declaration? == some d)) = #[] := fun xs => by
    rw [Array.filter_eq_empty_iff]; intro d _; simp [hAnyFalse3 d]
  have hFiltDecl4 : ∀ (xs : Array Name), xs.filter (fun d => pm4.imports.any (·.declaration? == some d)) = #[] := fun xs => by
    rw [Array.filter_eq_empty_iff]; intro d _; simp [hAnyFalse4 d]
  have hForInOk : ∀ {α ε : Type} (xs : Array α) (f : α → Except ε (ForInStep PUnit)),
      (∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro α ε xs f hf
    rw [← Array.forIn_toList]
    have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
        ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
          exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    exact go xs.toList hf
  have hForInEmpty : ∀ {α β ε : Type} (init : β) (f : α → β → Except ε (ForInStep β)),
      ForIn.forIn (m := Except ε) (#[] : Array α) init f = .ok init := fun init f => by
    rw [← Array.forIn_toList]; rfl
  have hRcsEmpty : ∀ (m : Fir.Wasm.Module), ResidentCallSite.rewriteModuleFunctions #[] m = .ok m.functions := by
    intro m; unfold ResidentCallSite.rewriteModuleFunctions ResidentCallSite.validateRewrites
    dsimp only
    rw [show (#[] : Array ResidentCallSite.Rewrite).zipIdx = #[] from rfl, hForInEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hMap : m.functions.mapM (rcsRewriteFn #[]) = .ok m.functions := by
      rw [Array.mapM_eq_mapM_toList]
      have go : ∀ (ls : List Function), ls.mapM (rcsRewriteFn #[]) = .ok ls := by
        intro ls; induction ls with
        | nil => rfl
        | cons hd tl ih =>
            have hId : rcsRewriteFn #[] hd = .ok hd := by
              unfold rcsRewriteFn
              dsimp only
              rw [lcRefineEmpty, rcsReserveLocals_id_of_no_call #[] hd (fun _ h => by cases h)]
              have hRI : ∀ (xs : List Instruction), rcsRewriteInstrs #[] xs = xs := by
                intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
                | _ sz ihX =>
                    subst hSz; cases xs with
                    | nil => unfold rcsRewriteInstrs; rfl
                    | cons a b =>
                        have hSp : rcsRewriteInstrs #[] (a :: b) = rcsRewriteInstr #[] a ++ rcsRewriteInstrs #[] b := by
                          unfold rcsRewriteInstrs; rw [List.flatMap_cons]
                        rw [hSp, ihX (sizeOf b) (by simp +arith) b rfl]
                        have hA : rcsRewriteInstr #[] a = [a] := by
                          cases a with
                          | call _ => unfold rcsRewriteInstr; simp
                          | block _ bs | loop _ bs => unfold rcsRewriteInstr; rw [ihX (sizeOf bs) (by simp +arith) bs rfl]
                          | ifElse t e => unfold rcsRewriteInstr; rw [ihX (sizeOf t) (by simp +arith) t rfl, ihX (sizeOf e) (by simp +arith) e rfl]
                          | _ => unfold rcsRewriteInstr; rfl
                        rw [hA]; rfl
              simp [hRI, Bind.bind, Except.bind, pure, Except.pure]
            simp [hId, ih, Bind.bind, Except.bind, pure, Except.pure]
      rw [go]; rfl
    exact hMap
  have hMapCallsId : ∀ (f : Name → Name) (xs : List Instruction),
      xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then f n else n) (fun _ => none)) = xs := by
    intro f xs
    have hF : ∀ (g : Name → Name), (∀ n, g n = n) → ∀ (l : List Instruction),
        l.map (Instruction.mapCalls g (fun _ => none)) = l := by
      intro g hg l; induction hSz : sizeOf l using Nat.strongRecOn generalizing l with
      | _ sz ih =>
          subst hSz; cases l with
          | nil => rfl
          | cons hd tl =>
              rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
              cases hd with
              | call t => cases t <;> simp [Instruction.mapCalls, hg]
              | block _ b | loop _ b =>
                  simp only [Instruction.mapCalls]; congr 1
                  exact ih (sizeOf b) (by simp +arith) b rfl
              | ifElse t e =>
                  simp only [Instruction.mapCalls]; congr 1
                  · exact ih (sizeOf t) (by simp +arith) t rfl
                  · exact ih (sizeOf e) (by simp +arith) e rfl
              | _ => simp [Instruction.mapCalls]
    exact hF _ (fun _ => by simp) xs
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rlApplyStep rlTransform ResidentNatArithmetic.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem3, hMemBeq, hFiltDecl3, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFixedWidth.internalizeAvailable
    simp [hFiltDecl3, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentArray.internalizeAvailableTrusted rarrInternalizeSelected
    have hMapId : (pm4.functions.map fun f => { f with body := f.body.map (rarrRewriteInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rarrRewriteInstr #[]) = pm4.functions[i].body := by
        unfold rarrRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentArray.trustedCallSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (arr : Array Function) (p : Function → Bool), (∀ f, p f = false) → arr.filter p = #[] :=
      fun arr p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [hFiltDecl4, Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasRec, hHasOom,
      Bool.and_self, hMem4, hMemBeq, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk #[ResidentNumeric.validateNaturalName, ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] _
      (fun nm hnm => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl | rfl <;> simp [hHasVN, hHasNL, hHasNH, pure, Except.pure])]
    dsimp only
    rw [hForInOk #[ResidentReferenceCount.incrementOnceName, ResidentRelease.decrementOnceName] _
      (fun nm hnm => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp [hHasInc, hHasDec, pure, Except.pure])]
    simp only [Array.contains_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.map_empty,
      hForInEmpty, pure, Except.pure]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl)]
    dsimp only [rarrTrustedCalls]
    rw [hRcsEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hMapId,
      Array.foldl_empty, hOps4, Except.mapError]
    rw [hSelEmpty _ _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps4]
    rw [← hMem4]
  · unfold rlApplyStep rlTransform ResidentByteArray.internalizeAvailableTrusted
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatMod.internalizeAvailable
    simp [hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentNatShift.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentPlatform.internalizeAvailable
    simp [hAnyFalse4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentUSize.internalizeAvailable
    have hMapId : (pm4.functions.map fun f => { f with body := f.body.map (rusizeRewriteInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rusizeRewriteInstr #[]) = pm4.functions[i].body := by
        unfold rusizeRewriteInstr; exact hMapCallsId _ _
      rw [hB]
    have hFiltEmpty : ∀ (p : ResidentCallSite.Rewrite → Bool), (∀ r, p r = false) → ResidentUSize.callSiteRewrites.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun r _ => by simp [hp r]
    have hSelEmpty : ∀ (p : Function → Bool), (∀ f, p f = false) → ResidentUSize.functions.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hFiltDecl4, Array.any_empty,
      Array.contains_empty, hForInEmpty, Array.map_empty,
      Bind.bind, Except.bind, pure, Except.pure]
    rw [hFiltEmpty _ (fun r => by cases r.target <;> rfl), hRcsEmpty]
    simp only [Bind.bind, Except.bind, pure, Except.pure, hMapId,
      Array.foldl_empty, hOps4, Except.mapError]
    rw [hSelEmpty _ (fun _ => rfl), Array.append_empty, hImpKeep _ (fun imp => by cases imp.declaration? <;> rfl), hOps4]
    rw [← hMem4]
  · unfold rlApplyStep rlTransform ResidentString.internalizeAvailable
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentHash.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hFiltDecl4, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentName.internalizeAvailable
    have hF : pm4.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hNoExt4 imp (Array.mem_toList_iff.mpr himp)]
    simp [Bool.false_eq_true, ↓reduceIte, hMem4, hMemBeq, hF, pure, Except.pure, Except.mapError]
  · unfold rlApplyStep rlTransform ResidentFallback.internalizeAvailable
    simp [hFiltDecl4, pure, Except.pure, Except.mapError]

def rsbBOp : rsbBinding → RuntimeOp | rsbBindingMk op _ _ => op
def rsbBNm : rsbBinding → Name | rsbBindingMk _ nm _ => nm
def rsbBFn : rsbBinding → Function | rsbBindingMk _ _ fn => fn

def rlitBOp : rlitBinding → RuntimeOp | rlitBindingMk op _ _ => op
def rlitBNm : rlitBinding → Name | rlitBindingMk _ nm _ => nm
def rlitBFn : rlitBinding → Function | rlitBindingMk _ _ fn => fn

theorem plan2_step_scalarBox
    (m3 : Fir.Wasm.Module)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14) :
    let skeletons3 := m3.functions.map fun f => { f with body := [] }
    let probe0 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (.runtime p.1)] }
    let pm0 : Fir.Wasm.Module := { m3 with functions := skeletons3.push probe0 }
    let probe1 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm1 : Fir.Wasm.Module) (sbFns : Array Function),
      rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 ∧
      pm1.functions = skeletons3 ++ #[probe1] ++ sbFns ∧
      pm1.runtimeOperations = m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) ∧
      pm1.imports = pm1.runtimeOperations.mapIdx runtimeImport ∧
      pm1.memory = some ResidentRuntime.residentMemory ∧
      pm1.globals = m3.globals ∧
      pm1.initializers = m3.initializers ∧
      pm1.closureDispatch = m3.closureDispatch ∧
      pm1.closureDescriptors = m3.closureDescriptors ∧
      pm1.dataSegments = m3.dataSegments ∧
      pm1.exports = sbFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) m3.exports ∧
      (∀ e ∈ m3.exports.toList, e ∈ pm1.exports.toList) ∧
      (∀ e ∈ pm1.exports.toList, coreFamilyOfName e ≤ 15) ∧
      (sbFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ sbFns.toList, ∃ op ∈ m3.runtimeOperations.toList,
        rsbRuntimeName? op = some f.name ∧ rsbRuntimeFn op = .ok f ∧ coreFamilyOfName f.name = 15) ∧
      (∀ op ∈ m3.runtimeOperations.toList, ∀ nm, rsbRuntimeName? op = some nm →
        ∃ f ∈ sbFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro skeletons3 probe0 pm0 probe1
  have hNoExt : ∀ imp ∈ m3.imports.toList, imp.declaration? = none := by
    intro imp himp
    rw [hImps] at himp
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hImpAnyFalse : ∀ nm, m3.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : m3.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        rw [hNoExt m3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
  let sbOps := m3.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome)
  have hSbOpsNd : sbOps.toList.Nodup := by
    rw [Array.toList_filter]; exact hRtNd.filter _
  -- Build bindings via `sbOps.mapM`
  let mkBind : RuntimeOp → Except ResidentScalarBox.LinkError rsbBinding := fun op => do
    let some name := rsbRuntimeName? op | throw ResidentScalarBox.LinkError.unsupportedOperation
    if m3.imports.any (·.declaration? == some name) then throw (ResidentScalarBox.LinkError.reservedDeclaration name)
    return rsbBindingMk op name (← rsbRuntimeFn op)
  have hBindOne : ∀ op ∈ sbOps.toList,
      ∃ (b : rsbBinding),
        mkBind op = .ok b ∧
        rsbBOp b = op ∧ rsbRuntimeName? op = some (rsbBNm b) ∧ rsbRuntimeFn op = .ok (rsbBFn b) ∧
        (rsbBFn b).name = rsbBNm b ∧ coreFamilyOfName (rsbBNm b) = 15 ∧ (rsbBFn b).signature = op.signature := by
    intro op hop
    have hMem : op ∈ m3.runtimeOperations.toList ∧ (rsbRuntimeName? op).isSome = true := by
      simpa [sbOps, Array.toList_filter] using hop
    cases hNm : rsbRuntimeName? op with
    | none => rw [hNm] at hMem; cases hMem.2
    | some nm =>
        obtain ⟨hFam, fn, hFnOk, hFnNm, hFnSig⟩ := rsbRuntimeName?_facts op nm hNm
        refine ⟨rsbBindingMk op nm fn, ?_, rfl, rfl, hFnOk, hFnNm, hFam, hFnSig⟩
        simp only [mkBind, hNm, pm0, hImpAnyFalse, Bool.false_eq_true, ↓reduceIte, hFnOk,
          Bind.bind, Except.bind, pure, Except.pure]
  have hMapM : ∀ (xs : List RuntimeOp), (∀ op ∈ xs, op ∈ sbOps.toList) →
      ∃ (bs : List rsbBinding),
        xs.mapM mkBind = .ok bs ∧
        bs.length = xs.length ∧
        ∀ k (hk1 : k < xs.length) (hk2 : k < bs.length),
          rsbBOp bs[k] = xs[k] ∧ rsbRuntimeName? xs[k] = some (rsbBNm bs[k]) ∧
          rsbRuntimeFn xs[k] = .ok (rsbBFn bs[k]) ∧ (rsbBFn bs[k]).name = rsbBNm bs[k] ∧
          coreFamilyOfName (rsbBNm bs[k]) = 15 ∧ (rsbBFn bs[k]).signature = xs[k].signature := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun k hk => by cases hk⟩
    | cons hd tl ih =>
        intro hSub
        obtain ⟨b, hBOk, hB1, hB2, hB3, hB4, hB5, hB6⟩ := hBindOne hd (hSub hd List.mem_cons_self)
        obtain ⟨bs, hBsOk, hLen, hAt⟩ := ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)
        refine ⟨b :: bs, ?_, by simp [hLen], fun k hk1 hk2 => ?_⟩
        · rw [List.mapM_cons, hBOk, hBsOk]; rfl
        · cases k with
          | zero => exact ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩
          | succ k' => exact hAt k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  obtain ⟨bsList, hBsListOk, hBsLen, hBsAt⟩ := hMapM sbOps.toList (fun _ h => h)
  have hLenSb : bsList.length = sbOps.size := by simpa using hBsLen
  let bindings : Array rsbBinding := bsList.toArray
  have hLenBind : bindings.size = sbOps.size := by simpa [bindings] using hLenSb
  have hBsOk : sbOps.mapM mkBind = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList, hBsListOk]; rfl
  let sbFns : Array Function := bindings.map rsbBFn
  have hBsNamesNd : (bindings.map rsbBNm).toList.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have ha' : a < sbOps.size := by simpa [bindings, hLenSb] using ha
    have hb' : b < sbOps.size := by simpa [bindings, hLenSb] using hb
    have haL : a < sbOps.toList.length := by simpa using ha'
    have hbL : b < sbOps.toList.length := by simpa using hb'
    have hA := hBsAt a haL (by omega)
    have hB := hBsAt b hbL (by omega)
    have hNmEq : rsbBNm (bsList[a]'(by omega)) = rsbBNm (bsList[b]'(by omega)) := by simpa [bindings] using hEq
    have hOpEq := rsbRuntimeName?_inj sbOps[a] sbOps[b] (rsbBNm (bsList[a]'(by omega))) hA.2.1 (hNmEq ▸ hB.2.1)
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hSbOpsNd)
    exact hPw a b haL hbL hlt hOpEq
  have hSbFnsNd : (sbFns.map (·.name)).toList.Nodup := by
    have hEq : (sbFns.map (·.name)).toList = (bindings.map rsbBNm).toList := by
      apply List.ext_getElem (by simp [sbFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [sbFns, bindings] using h1
      simpa [sbFns, bindings] using (hBsAt i (by simp; omega) hi).2.2.2.1
    rw [hEq]; exact hBsNamesNd
  -- Rewrite of `pm0.functions`
  have hFindBind : ∀ op,
      (bindings.find? (fun b => rsbBOp b == op)).map rsbBNm =
        if op ∈ m3.runtimeOperations.toList then rsbRuntimeName? op else none := by
    intro op
    by_cases hIn : op ∈ m3.runtimeOperations.toList
    · simp only [hIn, ↓reduceIte]
      cases hNm : rsbRuntimeName? op with
      | none =>
          have hNone : bindings.find? (fun b => rsbBOp b == op) = none := by
            rw [← Array.find?_toList, List.find?_eq_none]
            intro b hb hEq
            obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
            have hkL : k < bsList.length := by simpa [bindings] using hk
            have hK := hBsAt k (by simp; omega) hkL
            have hOpEq : sbOps[k]'(by omega) = op := by
              have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
              have hK1 : rsbBOp (bsList[k]'hkL) = sbOps[k]'(by omega) := by simpa [Array.getElem_toList] using hK.1
              rw [← hK1, hBAt]; exact beq_iff_eq.mp hEq
            have hNmK := hK.2.1; simp only [Array.getElem_toList] at hNmK
            rw [hOpEq, hNm] at hNmK; cases hNmK
          rw [hNone]; rfl
      | some nm =>
          have hInSb : op ∈ sbOps.toList := by
            simp only [sbOps, Array.toList_filter, List.mem_filter]; exact ⟨hIn, by rw [hNm]; rfl⟩
          obtain ⟨k, hk, hOpAt⟩ := List.mem_iff_getElem.mp hInSb
          have hk' : k < sbOps.size := by simpa using hk
          have hK := hBsAt k hk (by omega)
          have hSome : bindings.find? (fun b => rsbBOp b == op) = some (bsList[k]'(by omega)) := by
            rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
            refine ⟨by simp [hK.1, hOpAt], k, by simpa [bindings] using (by omega : k < bsList.length), rfl, fun j hj => ?_⟩
            have hJ := hBsAt j (by simp; omega) (by omega)
            have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hSbOpsNd)
            have hNe : sbOps.toList[j]'(by omega) ≠ sbOps.toList[k]'hk := hPw j k (by omega) hk hj
            simp only [bindings, Array.getElem_toList, List.getElem_toArray, hJ.1]
            have hNe' : sbOps[j]'(by omega) ≠ op := fun hEq => hNe (hEq.trans hOpAt.symm)
            simp [beq_false_of_ne hNe']
          rw [hSome]; simp only [Option.map_some]
          have hNmEq := hK.2.1; rw [hOpAt, hNm] at hNmEq; exact hNmEq.symm
    · simp only [hIn, ↓reduceIte]
      have hNone : bindings.find? (fun b => rsbBOp b == op) = none := by
        rw [← Array.find?_toList, List.find?_eq_none]
        intro b hb hEq
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hOpEq : sbOps[k]'(by omega) = op := by
          have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
          have hK1 : rsbBOp (bsList[k]'hkL) = sbOps[k]'(by omega) := by simpa [Array.getElem_toList] using hK.1
          rw [← hK1, hBAt]; exact beq_iff_eq.mp hEq
        have hMem : sbOps[k]'(by omega) ∈ sbOps.toList := Array.getElem_mem_toList (by omega)
        simp only [sbOps, Array.toList_filter, List.mem_filter] at hMem
        exact hIn (hOpEq ▸ hMem.1)
      rw [hNone]; rfl
  have hRewFns : (pm0.functions.map fun f => { f with body := f.body.map (rsbRewriteInstr bindings) }) =
      skeletons3.push probe1 := by
    apply Array.ext (by simp [pm0])
    intro i h1 h2
    simp only [pm0, Array.getElem_map]
    by_cases hLt : i < skeletons3.size
    · simp only [Array.getElem_push_lt hLt, skeletons3, Array.getElem_map, List.map_nil]
    · have hEqI : i = skeletons3.size := by simp [pm0] at h1; omega
      subst hEqI
      simp only [Array.getElem_push_eq, probe0, probe1]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      have hMemOp : p.1 ∈ m3.runtimeOperations.toList := mem_fst_of_mem_zipIdx hp
      simp only [Function.comp_def, rsbRewriteInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
      have hEqM : (bindings.find? (fun b => rsbBOp b == p.1)).map rsbBNm =
          match rsbRuntimeName? p.1 with | some nm => some nm | none => none := by
        rw [hFindBind p.1]; simp only [hMemOp, ↓reduceIte]; cases rsbRuntimeName? p.1 <;> rfl
      change Instruction.block (rlRewriteProbeLabel p.2)
        [match (bindings.find? (fun b => rsbBOp b == p.1)).map rsbBNm with
         | some nm => .call (.declaration nm)
         | none => .call (.runtime p.1)] = _
      rw [hEqM]
      cases rsbRuntimeName? p.1 <;> rfl
  -- Installing `bindings` pushes every `rsbBFn b`
  have hInstall : bindings.foldlM rsbInstallBinding (skeletons3.push probe1) =
      .ok (skeletons3 ++ #[probe1] ++ sbFns) := by
    have hPreFam : ∀ f ∈ (skeletons3.push probe1).toList, coreFamilyOfName f.name ≤ 14 := by
      intro f hf
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
      rcases hf with hSk | rfl
      · rw [Array.toList_map] at hSk
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hSk
        exact hFamFns g hg
      · show coreFamilyOfName rlRewriteProbeName ≤ 14; decide +kernel
    have hGo : ∀ (xs : List rsbBinding) (acc : Array Function),
        (∀ b ∈ xs, (rsbBFn b).name = rsbBNm b ∧ coreFamilyOfName (rsbBNm b) = 15) →
        (xs.map rsbBNm).Nodup →
        (∀ b ∈ xs, ∀ f ∈ acc.toList, f.name ≠ rsbBNm b) →
        xs.foldlM rsbInstallBinding acc = .ok (acc ++ (xs.map rsbBFn).toArray) := by
      intro xs; induction xs with
      | nil => intro acc _ _ _; simp [pure, Except.pure]
      | cons b tl ih =>
          intro acc hMeta hNd hDisj
          rw [List.map_cons, List.nodup_cons] at hNd
          have hNone : acc.find? (·.name == rsbBNm b) = none := by
            rw [← Array.find?_toList, List.find?_eq_none]
            intro f hf hEq; exact hDisj b List.mem_cons_self f hf (beq_iff_eq.mp hEq)
          have hOne : rsbInstallBinding acc b = .ok (acc.push (rsbBFn b)) := by
            rcases b with ⟨o, n, f⟩
            have hNone' : acc.find? (·.name == n) = none := hNone
            unfold rsbInstallBinding; change (match acc.find? (·.name == n) with | _ => _) = _
            rw [hNone']; rfl
          simp only [List.foldlM_cons, hOne, Bind.bind, Except.bind]
          rw [ih (acc.push (rsbBFn b)) (fun x hx => hMeta x (List.mem_cons_of_mem _ hx)) hNd.2 (fun x hx f hf => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hDisj x (List.mem_cons_of_mem _ hx) f hf
            · rw [(hMeta b List.mem_cons_self).1]
              intro hEq; exact hNd.1 (hEq ▸ List.mem_map_of_mem hx))]
          congr 1; apply Array.ext'; simp [Array.toList_push]
    rw [← Array.foldlM_toList]
    have hRes := hGo bindings.toList (skeletons3.push probe1)
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt]; exact ⟨hK.2.2.2.1, hK.2.2.2.2.1⟩)
      (by simpa [Array.toList_map] using hBsNamesNd)
      (fun b hb f hf hEq => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        have h14 := hPreFam f hf; rw [hEq, ← hBAt, hK.2.2.2.2.1] at h14; omega)
    rw [hRes]; congr 1
    apply Array.ext'; simp [sbFns, Array.toList_push, Array.toList_map]
  -- Collected runtime ops of `skeletons3 ++ #[probe1] ++ sbFns`
  have hSbNR : ∀ f ∈ sbFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
    intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    exact (rbn_rewrites_id_scalarBox m3.cacheGlobalCount (sbOps[k]'(by omega)) (rsbBFn b) (hBAt ▸ hK.2.2.1)).2.2.1
  let probe1Items : List (CallTarget × Nat) :=
    m3.runtimeOperations.toList.zipIdx.map fun p =>
      (match rsbRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)
  have hFiltItems : (probe1Items.filterMap fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
      (m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)).toList := by
    rw [Array.toList_filter]
    have go : ∀ (xs : List RuntimeOp) (off : Nat),
        ((xs.zipIdx off).map fun p => (match rsbRuntimeName? p.1 with | some nm => CallTarget.declaration nm | none => .runtime p.1, p.2)).filterMap
          (fun p => match p.1 with | .runtime op => some op | .declaration _ => none) =
        xs.filter (fun op => !(rsbRuntimeName? op).isSome) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.filter_cons]
          cases hR : rsbRuntimeName? hd with
          | some nm => simp [ih (off + 1)]
          | none => simp [ih (off + 1)]
    exact go m3.runtimeOperations.toList 0
  have hColRt : collectRuntimeOps (skeletons3 ++ #[probe1] ++ sbFns) =
      m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome) := by
    have hP1 : probe1 = {
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := probe1Items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
      simp only [probe1, probe1Items, List.map_map]; rfl
    rw [hP1, collectRuntimeOps_of_probe_and_noRt skeletons3 sbFns _ rlRewriteProbeName
      (fun f hf => by rw [Array.toList_map] at hf; obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf; rfl) hSbNR]
    rw [collectRuntimeOps_probe_blocks rlRewriteProbeName probe1Items (by rw [hFiltItems, Array.toList_filter]; exact hRtNd.filter _)]
    rw [hFiltItems, Array.toArray_toList]
  have hExtFiltEmpty : m3.imports.filter (fun imp => imp.operation?.isNone && !(false && (imp.declaration? == some `UInt32.decEq))) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    have hN := hNoExt imp (Array.mem_toList_iff.mpr himp)
    cases hK : imp.key with
    | runtime _ => simp [Import.operation?, hK]
    | external _ => simp [Import.declaration?, hK] at hN
  let rtOps1 := m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome)
  let exps1 := bindings.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports
  let pm1 : Fir.Wasm.Module := {
    pm0 with
    functions := skeletons3 ++ #[probe1] ++ sbFns
    runtimeOperations := rtOps1
    imports := rtOps1.mapIdx runtimeImport
    exports := exps1 }
  have hStepOk : rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 := by
    unfold rlApplyStep rlTransform ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    have hNoU32 : m3.imports.any (·.declaration? == some `UInt32.decEq) = false := hImpAnyFalse `UInt32.decEq
    simp only [Bool.false_eq_true, ↓reduceIte, pm0, hMem, hMemBeq, hNoU32]
    change Except.mapError _ (do let bindings ← Array.mapM mkBind sbOps; _) = .ok pm1
    rw [hBsOk]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hRewFns, hInstall]; dsimp only
    simp only [hColRt, hExtFiltEmpty, Array.append_empty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    have hEqNm : (fun es b => Fir.Wasm.addUnique es (rsbBNameProj b)) =
        (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) := by
      funext es b; cases b; rfl
    simp only [pm1, pm0, rtOps1, exps1, ← hMem, hEqNm]
  refine ⟨pm1, sbFns, hStepOk, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, ?_,
    fun e he => array_foldl_addUnique_mem_of_mem bindings rsbBNm m3.exports e he,
    ?_, hSbFnsNd, ?_, ?_⟩
  · have hEq : bindings.toList.map rsbBNm = sbFns.toList.map Function.name := by
      apply List.ext_getElem (by simp [sbFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [bindings] using h1
      simpa [sbFns, bindings] using (hBsAt i (by simp; omega) hi).2.2.2.1.symm
    have hFoldMap : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
        xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc = (xs.map g).foldl Fir.Wasm.addUnique acc := by
      intro α xs g; induction xs with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
    change bindings.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports =
      sbFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) m3.exports
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFoldMap bindings.toList rsbBNm, hFoldMap sbFns.toList Function.name, hEq]
  · intro e he
    have hSub : ∀ (xs : List rsbBinding) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 15) →
        (∀ b ∈ xs, coreFamilyOfName (rsbBNm b) ≤ 15) →
        ∀ x ∈ (xs.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) acc).toList, coreFamilyOfName x ≤ 15 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons b tl ih =>
          intro acc hA hB x hx
          apply ih _ _ (fun y hy => hB y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy
          by_cases hc : acc.contains (rsbBNm b) = true
          · simp only [Fir.Wasm.addUnique, hc, ↓reduceIte] at hy; exact hA y hy
          · have hF : acc.contains (rsbBNm b) = false := Bool.eq_false_iff.mpr hc
            simp only [Fir.Wasm.addUnique, hF, Bool.false_eq_true, ↓reduceIte,
              Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hB b List.mem_cons_self
    rw [show pm1.exports = bindings.toList.foldl (fun es b => Fir.Wasm.addUnique es (rsbBNm b)) m3.exports from by
      simp [pm1, exps1, ← Array.foldl_toList]] at he
    exact hSub bindings.toList m3.exports (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.2.2.2.1]; exact Nat.le_refl _) e he
  · intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    have hInM3 : sbOps[k]'(by omega) ∈ m3.runtimeOperations.toList := by
      have hM : sbOps[k]'(by omega) ∈ sbOps.toList := Array.getElem_mem_toList (by omega)
      simp only [sbOps, Array.toList_filter, List.mem_filter] at hM; exact hM.1
    refine ⟨sbOps[k]'(by omega), hInM3, ?_, ?_, ?_⟩
    · rw [← hBAt, hK.2.2.2.1]; exact hK.2.1
    · rw [← hBAt]; exact hK.2.2.1
    · rw [← hBAt, hK.2.2.2.1]; exact hK.2.2.2.2.1
  · intro op hop nm hNm
    have hInSb : op ∈ sbOps.toList := by
      simp only [sbOps, Array.toList_filter, List.mem_filter]; exact ⟨hop, by rw [hNm]; rfl⟩
    obtain ⟨k, hk, hOpAt⟩ := List.mem_iff_getElem.mp hInSb
    have hK := hBsAt k hk (by omega)
    have hNmEq : rsbBNm (bsList[k]'(by omega)) = nm := by
      have := hK.2.1; rw [hOpAt, hNm] at this; exact (Option.some.inj this).symm
    refine ⟨rsbBFn (bsList[k]'(by omega)), by
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨bsList[k]'(by omega), Array.mem_toList_iff.mpr (by simpa [bindings] using List.getElem_mem (by omega)), rfl⟩,
      hK.2.2.2.1.trans hNmEq, hOpAt ▸ hK.2.2.2.2.2⟩

theorem plan2_step_numeric_bigNumeric
    (pm1 : Fir.Wasm.Module) (skeletons3 sbFns : Array Function) (probe1 : Function)
    (hFns : pm1.functions = skeletons3 ++ #[probe1] ++ sbFns)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hProbeLocs : probe1.locals = #[])
    (hProbeNo16 : ∀ c ∈ functionCalls probe1 [], coreFamilyOfName c ≠ 16)
    (hSbId : ∀ f ∈ sbFns.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f)
    (hMem : pm1.memory = some ResidentRuntime.residentMemory)
    (hNoExt : pm1.imports.filter (·.operation?.isNone) = #[])
    (hFamFns : ∀ f ∈ pm1.functions.toList, coreFamilyOfName f.name ≤ 15)
    (hFamExps : ∀ e ∈ pm1.exports.toList, coreFamilyOfName e ≤ 15)
    (hHasAlloc : pm1.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasOom : pm1.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasDec : pm1.functions.any (·.name == ResidentRelease.decrementOnceName) = true) :
    ∃ pm2 pm3 : Fir.Wasm.Module,
      rlApplyStep false .numericAvailable pm1 = .ok pm2 ∧
      rlApplyStep false .bigNumeric pm2 = .ok pm3 ∧
      pm3.functions = skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers ∧
      pm3.runtimeOperations = pm1.runtimeOperations ∧
      pm3.imports = pm1.imports ∧
      pm3.memory = some ResidentRuntime.residentMemory ∧
      pm3.globals = pm1.globals ∧
      pm3.initializers = pm1.initializers ∧
      pm3.closureDispatch = pm1.closureDispatch ∧
      pm3.closureDescriptors = pm1.closureDescriptors ∧
      pm3.dataSegments = pm1.dataSegments ∧
      pm3.exports = ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique
        (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique pm1.exports) ∧
      (∀ e ∈ pm1.exports.toList, e ∈ pm3.exports.toList) ∧
      (∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17) := by
  have hImpNoDecl : ∀ imp ∈ pm1.imports.toList, imp.declaration? = none := by
    intro imp himp
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK]
    | external d =>
        have hIn : imp ∈ (pm1.imports.filter (·.operation?.isNone)).toList := by
          rw [Array.toList_filter, List.mem_filter]; exact ⟨himp, by simp [Import.operation?, hK]⟩
        rw [hNoExt] at hIn; cases hIn
  have hImpAnyFalse : ∀ nm, pm1.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm1.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        rw [hImpNoDecl pm1.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
  have hForInOk : ∀ {α ε : Type} (xs : Array α) (f : α → Except ε (ForInStep PUnit)),
      (∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro α ε xs f hf
    rw [← Array.forIn_toList]
    have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
        ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
          exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    exact go xs.toList hf
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  -- Step 2: `.numericAvailable`
  have hRnumFam : ∀ nm ∈ lcRnumHelperNamesLit, coreFamilyOfName nm = 16 := by
    have hAll : (lcRnumHelperNamesLit.all fun nm => coreFamilyOfName nm == 16) = true := by decide +kernel
    intro nm hnm; exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm hnm)
  have hRbnFam : ∀ nm ∈ lcRbnHelperNamesLit, coreFamilyOfName nm = 17 := by
    have hAll : (lcRbnHelperNamesLit.all fun nm => coreFamilyOfName nm == 17) = true := by decide +kernel
    intro nm hnm; exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm hnm)
  have hRnumNotIn1 : ∀ nm ∈ ResidentNumeric.helperNames.toList,
      pm1.imports.any (·.declaration? == some nm) = false ∧
      pm1.functions.any (·.name == nm) = false ∧
      pm1.exports.contains nm = false := by
    intro nm hnm
    have hLit : nm ∈ lcRnumHelperNamesLit := by
      rw [← lcRnumHelperNamesEqLit]; exact hnm
    have h16 := hRnumFam nm hLit
    refine ⟨hImpAnyFalse nm, ?_, ?_⟩
    · cases hA : pm1.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have h15 := hFamFns pm1.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
          rw [beq_iff_eq.mp hEq, h16] at h15; omega
    · cases hC : pm1.exports.contains nm with
      | false => rfl
      | true =>
          have h15 := hFamExps nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
          rw [h16] at h15; omega
  have hMapRnumId : pm1.functions.map (rnumRewriteFn #[]) = pm1.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]; unfold rnumRewriteFn
    have hB : pm1.functions[i].body.map (rnumRewriteInstr #[]) = pm1.functions[i].body := by
      unfold rnumRewriteInstr
      have hId : ∀ (xs : List Instruction),
          xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then ResidentNumeric.externalName n else n) (fun _ => none)) = xs := by
        intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
        | _ sz ih =>
            subst hSz; cases xs with
            | nil => rfl
            | cons hd tl =>
                rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
                cases hd with
                | call t => cases t <;> simp [Instruction.mapCalls]
                | block _ b | loop _ b => simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
                | ifElse t e =>
                    simp only [Instruction.mapCalls]; congr 1
                    · exact ih (sizeOf t) (by simp +arith) t rfl
                    · exact ih (sizeOf e) (by simp +arith) e rfl
                | _ => simp [Instruction.mapCalls]
      exact hId _
    rw [hB]
  let exps2 := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique pm1.exports
  let pm2 : Fir.Wasm.Module := {
    pm1 with
    functions := pm1.functions ++ rnumAllFns
    exports := exps2 }
  have hStep2 : rlApplyStep false .numericAvailable pm1 = .ok pm2 := by
    unfold rlApplyStep rlTransform ResidentNumeric.internalizeAvailable
    have hFiltPres : ResidentNumeric.externalDeclarations.filter (fun d => pm1.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _; simp [hImpAnyFalse d]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm1.imports.filter p = pm1.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasDec, hMem, hMemBeq,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk ResidentNumeric.helperNames _ (fun nm hnm => by
      obtain ⟨h1, h2, h3⟩ := hRnumNotIn1 nm hnm
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hFiltPres]
    rw [hForInOk (#[] : Array Name) _ (fun _ h => by cases h)]
    simp only [hMapRnumId, Bind.bind, Except.bind, pure, Except.pure]
    rw [hImpKeep _ (fun imp => by cases imp.declaration? <;> simp)]
    simp only [Except.mapError, pm2, exps2, rnumAllFns]
    rw [← hMem, Array.append_assoc]
  -- Step 3: `.bigNumeric`
  have hPm2Fns : pm2.functions = skeletons3 ++ #[probe1] ++ sbFns ++ rnumAllFns := by
    simp [pm2, hFns]
  have hHasIn2 : ∀ nm, pm1.functions.any (·.name == nm) = true → pm2.functions.any (·.name == nm) = true := by
    intro nm hA
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
    exact Array.any_eq_true.mpr ⟨i, by simp [pm2]; omega, by simp [pm2, Array.getElem_append_left hi, hEq]⟩
  have hBigFacts := plan2BigHelpers_facts
  have hHasRnumIn2 : ∀ nm ∈ ResidentNumeric.helperNames.toList, pm2.functions.any (·.name == nm) = true := by
    intro nm hnm
    have hLit : nm ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hnm
    have hA := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.1 nm hLit
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
    refine Array.any_eq_true.mpr ⟨pm1.functions.size + i, by simp [pm2, rnumAllFns_eq_lit]; omega, ?_⟩
    simp only [pm2, rnumAllFns_eq_lit, Array.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, hEq]
  have hFamExp2 : ∀ e ∈ pm2.exports.toList, coreFamilyOfName e ≤ 16 := by
    have hGo : ∀ (xs : List Name) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 16) →
        (∀ x ∈ xs, coreFamilyOfName x ≤ 16) →
        ∀ x ∈ (xs.foldl Fir.Wasm.addUnique acc).toList, coreFamilyOfName x ≤ 16 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons a tl ih =>
          intro acc hA hX x hx
          apply ih _ _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hX y List.mem_cons_self
    intro e he
    rw [show pm2.exports = ResidentNumeric.helperNames.toList.foldl Fir.Wasm.addUnique pm1.exports from by
      simp [pm2, exps2, ← Array.foldl_toList]] at he
    exact hGo ResidentNumeric.helperNames.toList pm1.exports
      (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun x hx => by
        have hLit : x ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hx
        rw [hRnumFam x hLit]; exact Nat.le_refl _) e he
  have hRbnNotIn2 : ∀ nm ∈ ResidentBigNumeric.helperNames.toList,
      pm2.imports.any (·.declaration? == some nm) = false ∧
      pm2.functions.any (·.name == nm) = false ∧
      pm2.exports.contains nm = false := by
    intro nm hnm
    have hLit : nm ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hnm
    have h17 := hRbnFam nm hLit
    refine ⟨hImpAnyFalse nm, ?_, ?_⟩
    · cases hA : pm2.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : pm2.functions[i] ∈ (pm1.functions ++ rnumAllFns).toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
          simp only [Array.toList_append, List.mem_append] at hMem
          rcases hMem with hIn1 | hInR
          · have h15 := hFamFns pm2.functions[i] hIn1
            rw [beq_iff_eq.mp hEq, h17] at h15; omega
          · rw [rnumAllFns_eq_lit] at hInR
            have hNot := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.2.2 nm hLit
            obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInR)
            have hAny : rnumAllFnsLit.any (·.name == nm) = true :=
              Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEq⟩
            rw [hAny] at hNot; cases hNot
    · cases hC : pm2.exports.contains nm with
      | false => rfl
      | true =>
          have h16 := hFamExp2 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
          rw [h17] at h16; omega
  -- `validateRewrites rbnIntRew pm2 = .ok ()`
  have hFindRnumIn2 : ∀ g ∈ rnumAllFnsLit.toList, pm2.functions.find? (·.name == g.name) = some g := by
    have hRnumNamesNd : (rnumAllFnsLit.toList.map Function.name).Nodup := of_decide_eq_true (by decide +kernel)
    have hRnumAllFam : ((rnumAllFnsLit.toList.map Function.name).all fun nm => coreFamilyOfName nm == 16) = true := by decide +kernel
    intro g hg
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    have hG16 : coreFamilyOfName g.name = 16 :=
      beq_iff_eq.mp (List.all_eq_true.mp hRnumAllFam g.name (List.mem_map_of_mem hg))
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    refine ⟨by simp, pm1.functions.size + k, by simp [pm2, rnumAllFns_eq_lit]; omega,
      by simp [pm2, rnumAllFns_eq_lit, Array.getElem_append_right (Nat.le_add_right _ _), hAt], fun j hj => ?_⟩
    simp only [pm2, rnumAllFns_eq_lit, Array.getElem_toList]
    by_cases hJ1 : j < pm1.functions.size
    · rw [Array.getElem_append_left hJ1]
      have h15 := hFamFns pm1.functions[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hJ1))
      have hNe : pm1.functions[j].name ≠ g.name := fun hEq => by rw [hEq, hG16] at h15; omega
      simp [beq_false_of_ne hNe]
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hJ1)]
      have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hRnumNamesNd)
      have hNe := hPw (j - pm1.functions.size) k (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_map, Array.getElem_toList] at hNe
      rw [hAt] at hNe; simp [beq_false_of_ne hNe]
  have hValRew2 : ResidentCallSite.validateRewrites rbnIntRew pm2 = .ok () :=
    validateRewrites_rbnIntRew_ok pm2 hNoExt hFindRnumIn2
  -- Rewriting `pm2.functions` under `rbnIntRew` and `rbnRewriteFn`
  have hPreRcsOk : pm1.functions.mapM (rcsRewriteFn rbnIntRew) = .ok pm1.functions := by
    have hPreOne : ∀ f ∈ pm1.functions.toList, rcsRewriteFn rbnIntRew f = .ok f := by
      intro f hf
      rw [hFns] at hf
      simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
      rcases hf with (hSk | rfl) | hSb
      · exact (rbn_rewrites_id_of_empty_body f (hSkelEmpty f hSk)).1
      · exact (rbn_rewrites_id_of_no_locals_no_fam16 f hProbeLocs hProbeNo16).1
      · exact (hSbId f hSb).1
    rw [Array.mapM_eq_mapM_toList]
    have go : ∀ (ls : List Function), (∀ f ∈ ls, rcsRewriteFn rbnIntRew f = .ok f) → ls.mapM (rcsRewriteFn rbnIntRew) = .ok ls := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; simp only [List.mapM_cons, hL hd List.mem_cons_self,
            ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), Bind.bind, Except.bind, pure, Except.pure]
    rw [go pm1.functions.toList hPreOne]; rfl
  have hPreRbnId : pm1.functions.map rbnRewriteFn = pm1.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]
    have hf : pm1.functions[i] ∈ (skeletons3 ++ #[probe1] ++ sbFns).toList := by
      rw [← hFns]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | hPr) | hSb
    · exact (rbn_rewrites_id_of_empty_body _ (hSkelEmpty _ hSk)).2
    · rw [hPr]; exact (rbn_rewrites_id_of_no_locals_no_fam16 probe1 hProbeLocs hProbeNo16).2
    · exact (hSbId _ hSb).2
  have hRewMod2 : ResidentCallSite.rewriteModuleFunctions rbnIntRew pm2 = .ok (pm1.functions ++ plan2NumRew) := by
    unfold ResidentCallSite.rewriteModuleFunctions
    rw [hValRew2]
    simp only [pm2, Bind.bind, Except.bind]
    rw [Array.mapM_eq_mapM_toList, Array.toList_append, List.mapM_append]
    have hL1 : pm1.functions.toList.mapM (rcsRewriteFn rbnIntRew) = .ok pm1.functions.toList := by
      have := hPreRcsOk; rw [Array.mapM_eq_mapM_toList] at this
      cases hM : pm1.functions.toList.mapM (rcsRewriteFn rbnIntRew) with
      | error _ => rw [hM] at this; cases this
      | ok res => rw [hM] at this; simp only [Functor.map, Except.map, Except.ok.injEq] at this; rw [← this]
    have hL2 : rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) = .ok plan2NumRew.toList := by
      have := plan2NumRew_ok; rw [Array.mapM_eq_mapM_toList] at this
      cases hM : rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) with
      | error _ => rw [hM] at this; cases this
      | ok res => rw [hM] at this; simp only [Functor.map, Except.map, Except.ok.injEq] at this; rw [← this]
    rw [hL1, hL2]; simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  let exps3 := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique pm2.exports
  let pm3 : Fir.Wasm.Module := {
    pm2 with
    functions := skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers
    exports := exps3 }
  have hStep3 : rlApplyStep false .bigNumeric pm2 = .ok pm3 := by
    unfold rlApplyStep rlTransform ResidentBigNumeric.internalize
    have hMem2 : pm2.memory = some ResidentRuntime.residentMemory := hMem
    simp only [Bool.false_eq_true, ↓reduceIte, hMem2, hMemBeq,
      hHasIn2 _ hHasAlloc, hHasIn2 _ hHasOom, hHasIn2 _ hHasDec, Bool.and_self,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk ResidentNumeric.helperNames _ (fun nm hnm => by
      have hH := hHasRnumIn2 nm hnm
      simp only [hH, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hForInOk ResidentBigNumeric.helperNames _ (fun nm hnm => by
      obtain ⟨h1, h2, h3⟩ := hRbnNotIn2 nm hnm
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hRewMod2]
    simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    rw [Array.map_append, hPreRbnId]
    have hBigEq : pm1.functions ++ plan2NumRew.map rbnRewriteFn ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
        skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers := by
      rw [hFns, ← plan2BigHelpers_eq_actual]; simp [Array.append_assoc]
    rw [hBigEq]
    simp only [pm3, pm2, exps3]
    rw [← hMem]
  refine ⟨pm2, pm3, hStep2, hStep3, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro e he
    exact array_foldl_addUnique_mem_of_mem ResidentBigNumeric.helperNames id pm2.exports e
      (array_foldl_addUnique_mem_of_mem ResidentNumeric.helperNames id pm1.exports e he)
  · intro e he
    have hGo : ∀ (xs : List Name) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 17) →
        (∀ x ∈ xs, coreFamilyOfName x ≤ 17) →
        ∀ x ∈ (xs.foldl Fir.Wasm.addUnique acc).toList, coreFamilyOfName x ≤ 17 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons a tl ih =>
          intro acc hA hX x hx
          apply ih _ _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hX y List.mem_cons_self
    rw [show pm3.exports = ResidentBigNumeric.helperNames.toList.foldl Fir.Wasm.addUnique pm2.exports from by
      simp [pm3, exps3, ← Array.foldl_toList]] at he
    exact hGo ResidentBigNumeric.helperNames.toList pm2.exports
      (fun x hx => Nat.le_succ_of_le (hFamExp2 x hx))
      (fun x hx => by
        have hLit : x ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hx
        rw [hRbnFam x hLit]; exact Nat.le_refl _) e he

theorem plan2_step_float
    (pm3 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm3.functions = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm3.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome))
    (hImps : pm3.imports = pm3.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm3.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm3.functions.toList, coreFamilyOfName f.name ≤ 17)
    (hFamExps : ∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17)
    (hHasAlloc : pm3.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hNoSproj : ∀ op ∈ pm3.runtimeOperations.toList, ∀ w o k, op ≠ .scalarProj w o k) :
    let probe4 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with
            | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm4 : Fir.Wasm.Module) (fltFns : Array Function),
      rlApplyStep false .floatAvailable pm3 = .ok pm4 ∧
      pm4.functions = skeletons3 ++ #[probe4] ++ preHelpers ++ fltFns ∧
      pm4.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) ∧
      pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport ∧
      pm4.memory = some ResidentRuntime.residentMemory ∧
      pm4.globals = pm3.globals ∧
      pm4.initializers = pm3.initializers ∧
      pm4.closureDispatch = pm3.closureDispatch ∧
      pm4.closureDescriptors = pm3.closureDescriptors ∧
      pm4.dataSegments = pm3.dataSegments ∧
      pm4.exports = fltFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports ∧
      (∀ e ∈ pm3.exports.toList, e ∈ pm4.exports.toList) ∧
      (∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18) ∧
      (fltFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ fltFns.toList, ∃ op ∈ pm3.runtimeOperations.toList,
        rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧ coreFamilyOfName f.name = 18 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm3.runtimeOperations.toList, ∀ nm, rfRuntimeName? op = some nm →
        ∃ f ∈ fltFns.toList, f.name = nm ∧ f.signature = op.signature) := by
  intro probe4
  let fltOps := pm3.runtimeOperations.filter (fun op => (rfRuntimeName? op).isSome)
  have hRtNd3 : pm3.runtimeOperations.toList.Nodup := by
    rw [hRtEq, Array.toList_filter]; exact hRtNdAll.filter _
  have hFltOpsNd : fltOps.toList.Nodup := by
    rw [Array.toList_filter]; exact hRtNd3.filter _
  -- Fold `rfInternalizeRuntimeOne` over `fltOps.toList`
  let tgtAt (done : List RuntimeOp) (op : RuntimeOp) : CallTarget :=
    match rsbRuntimeName? op with
    | some nm => .declaration nm
    | none =>
      if op ∈ done then
        match rfRuntimeName? op with | some nm => .declaration nm | none => .runtime op
      else .runtime op
  let probeAt (done : List RuntimeOp) : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := opsAll.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (tgtAt done p.1)] }
  have hFold : ∀ (rem done : List RuntimeOp) (cur : Fir.Wasm.Module) (accFns : Array Function),
      rem.Nodup →
      (∀ op ∈ rem, op ∉ done) →
      (∀ op ∈ rem, op ∈ pm3.runtimeOperations.toList ∧ (rfRuntimeName? op).isSome = true) →
      (∀ op ∈ done, op ∈ pm3.runtimeOperations.toList ∧ (rfRuntimeName? op).isSome = true) →
      cur.functions = skeletons3 ++ #[probeAt done] ++ preHelpers ++ accFns →
      cur.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ done)) →
      cur.imports = cur.runtimeOperations.mapIdx runtimeImport →
      cur.memory = some ResidentRuntime.residentMemory →
      cur.globals = pm3.globals →
      cur.initializers = pm3.initializers →
      cur.closureDispatch = pm3.closureDispatch →
      cur.closureDescriptors = pm3.closureDescriptors →
      cur.dataSegments = pm3.dataSegments →
      cur.exports = accFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports →
      (∀ e ∈ pm3.exports.toList, e ∈ cur.exports.toList) →
      (∀ e ∈ cur.exports.toList, coreFamilyOfName e ≤ 18) →
      (∀ f ∈ accFns.toList, ∃ op ∈ done, rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧
        coreFamilyOfName f.name = 18 ∧ (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) →
      (∀ e ∈ cur.exports.toList, coreFamilyOfName e = 18 → ∃ op ∈ done, rfRuntimeName? op = some e) →
      (accFns.map (·.name)).toList.Nodup →
      (∀ op ∈ done, ∀ nm, rfRuntimeName? op = some nm → ∃ f ∈ accFns.toList, f.name = nm ∧ f.signature = op.signature) →
      ∃ (out : Fir.Wasm.Module) (outFns : Array Function),
        rem.foldlM rfInternalizeRuntimeOne cur = .ok out ∧
        out.functions = skeletons3 ++ #[probeAt (done ++ rem)] ++ preHelpers ++ outFns ∧
        out.runtimeOperations = opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ done ++ rem)) ∧
        out.imports = out.runtimeOperations.mapIdx runtimeImport ∧
        out.memory = some ResidentRuntime.residentMemory ∧
        out.globals = pm3.globals ∧
        out.initializers = pm3.initializers ∧
        out.closureDispatch = pm3.closureDispatch ∧
        out.closureDescriptors = pm3.closureDescriptors ∧
        out.dataSegments = pm3.dataSegments ∧
        out.exports = outFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm3.exports ∧
        (∀ e ∈ pm3.exports.toList, e ∈ out.exports.toList) ∧
        (∀ e ∈ out.exports.toList, coreFamilyOfName e ≤ 18) ∧
        (outFns.map (·.name)).toList.Nodup ∧
        (∀ f ∈ outFns.toList, ∃ op ∈ done ++ rem, rfRuntimeName? op = some f.name ∧ rfRuntimeFn op = .ok f ∧
          coreFamilyOfName f.name = 18 ∧ (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧ NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body) ∧
        (∀ op ∈ done ++ rem, ∀ nm, rfRuntimeName? op = some nm → ∃ f ∈ outFns.toList, f.name = nm ∧ f.signature = op.signature) := by
    intro rem; induction rem with
    | nil =>
        intro done cur accFns _ _ _ _ hCF hCR hCI hCM hCG hCIn hCCD hCCDe hCDS hCExpEq hCE hCE18 hAcc _ hAccNd hDoneHas
        simp only [List.append_nil, List.foldlM_nil, pure, Except.pure]
        exact ⟨cur, accFns, rfl, hCF, hCR, hCI, hCM, hCG, hCIn, hCCD, hCCDe, hCDS, hCExpEq, hCE, hCE18, hAccNd, hAcc, hDoneHas⟩
    | cons op tl ih =>
        intro done cur accFns hRemNd hDisj hRemSpec hDoneSpec hCF hCR hCI hCM hCG hCIn hCCD hCCDe hCDS hCExpEq hCE hCE18 hAcc hExp18 hAccNd hDoneHas
        rw [List.nodup_cons] at hRemNd
        have hOpSpec := hRemSpec op List.mem_cons_self
        have hOpNS := hNoSproj op hOpSpec.1
        cases hNm : rfRuntimeName? op with
        | none => rw [hNm] at hOpSpec; cases hOpSpec.2
        | some nm =>
            obtain ⟨hFam18, fn, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩ :=
              rfRuntimeName?_facts pm3.cacheGlobalCount op nm hOpNS hNm
            have hNotImp : cur.imports.any (·.declaration? == some nm) = false := by
              cases hA : cur.imports.any (·.declaration? == some nm) with
              | false => rfl
              | true =>
                  obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                  rw [hCI] at hi; simp only [hCI, Array.getElem_mapIdx, runtimeImport, Import.declaration?] at hEq; cases hEq
            have hNotFn : cur.functions.any (·.name == nm) = false := by
              cases hA : cur.functions.any (·.name == nm) with
              | false => rfl
              | true =>
                  obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                  have hMem : cur.functions[i] ∈ (skeletons3 ++ #[probeAt done] ++ preHelpers ++ accFns).toList := by
                    rw [← hCF]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
                  simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hMem
                  have hNmEq := beq_iff_eq.mp hEq
                  rcases hMem with ((hSk | hPr) | hPre) | hAccIn
                  · have hIn3 : cur.functions[i] ∈ pm3.functions.toList := by
                      rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk)
                    have h17 := hFamFns _ hIn3; rw [hNmEq, hFam18] at h17; omega
                  · have hNmP : cur.functions[i].name = rlRewriteProbeName := by rw [hPr]
                    have : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
                    rw [hNmEq] at hNmP; rw [← hNmP, hFam18] at this; omega
                  · have hIn3 : cur.functions[i] ∈ pm3.functions.toList := by
                      rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre
                    have h17 := hFamFns _ hIn3; rw [hNmEq, hFam18] at h17; omega
                  · obtain ⟨op', hOp'Done, hOp'Nm, _⟩ := hAcc _ hAccIn
                    rw [hNmEq] at hOp'Nm
                    have hEqOp := rfRuntimeName?_inj op op' nm hOpNS (hNoSproj op' (hDoneSpec op' hOp'Done).1) hNm hOp'Nm
                    exact False.elim (hDisj op List.mem_cons_self (hEqOp ▸ hOp'Done))
            have hNotExp : cur.exports.contains nm = false := by
              cases hC : cur.exports.contains nm with
              | false => rfl
              | true =>
                  obtain ⟨op', hOp'Done, hOp'Nm⟩ := hExp18 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC)) hFam18
                  have hEqOp := rfRuntimeName?_inj op op' nm hOpNS (hNoSproj op' (hDoneSpec op' hOp'Done).1) hNm hOp'Nm
                  exact False.elim (hDisj op List.mem_cons_self (hEqOp ▸ hOp'Done))
            have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rfRewriteRuntimeFn op nm f = f := by
              intro f hNR; unfold rfRewriteRuntimeFn
              have hB : f.body.map (rfRewriteRuntimeInstr op nm) = f.body :=
                noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
              cases f; simp [hB]
            have hRewCurFns : (cur.functions.map (rfRewriteRuntimeFn op nm)).push fn =
                skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn := by
              rw [hCF]
              simp only [Array.map_append, Array.push_append]
              have hSkId : skeletons3.map (rfRewriteRuntimeFn op nm) = skeletons3 := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))] at hx; cases hx
              have hPreId : preHelpers.map (rfRewriteRuntimeFn op nm) = preHelpers := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                exact hMapNoRt _ (hPreNR _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
              have hAccId : accFns.map (rfRewriteRuntimeFn op nm) = accFns := by
                apply Array.ext (by simp); intro i _ _
                simp only [Array.getElem_map]
                obtain ⟨_, _, _, _, _, hNR, _⟩ := hAcc _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))
                exact hMapNoRt _ hNR
              have hPrEq : (#[probeAt done]).map (rfRewriteRuntimeFn op nm) = #[probeAt (done ++ [op])] := by
                apply Array.ext (by simp); intro i h1 h2
                have hi : i = 0 := by simp at h1; omega
                subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
                unfold rfRewriteRuntimeFn probeAt
                congr 1; rw [List.map_map]
                apply List.map_congr_left
                intro p _
                simp only [Function.comp_def, rfRewriteRuntimeInstr, Instruction.mapCalls, List.map_cons, List.map_nil]
                unfold tgtAt
                cases hRsb : rsbRuntimeName? p.1 with
                | some _ => simp [Instruction.mapCalls]
                | none =>
                    by_cases hInD : p.1 ∈ done
                    · have hInDA : p.1 ∈ done ++ [op] := List.mem_append_left _ hInD
                      simp only [hInD, hInDA, ↓reduceIte]
                      cases hRf : rfRuntimeName? p.1 with
                      | some _ => simp [Instruction.mapCalls]
                      | none =>
                          have hNe : (p.1 == op) = false := beq_false_of_ne fun hEq => hDisj op List.mem_cons_self (hEq ▸ hInD)
                          simp [Instruction.mapCalls, hNe]
                    · by_cases hEqOp : p.1 = op
                      · subst hEqOp
                        simp [Instruction.mapCalls, hInD, List.mem_append, hNm]
                      · have hNotDA : p.1 ∉ done ++ [op] := by simp [List.mem_append, hInD, hEqOp]
                        have hBeqF : (p.1 == op) = false := beq_false_of_ne hEqOp
                        simp [Instruction.mapCalls, hInD, hNotDA, hBeqF]
              rw [hSkId, hPreId, hAccId, hPrEq]
            let newItems : List (CallTarget × Nat) :=
              opsAll.toList.zipIdx.map fun p => (tgtAt (done ++ [op]) p.1, p.2)
            have hFiltNew : (newItems.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
                (opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))).toList := by
              rw [Array.toList_filter]
              have go : ∀ (xs : List RuntimeOp) (off : Nat),
                  ((xs.zipIdx off).map fun p => (tgtAt (done ++ [op]) p.1, p.2)).filterMap
                    (fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
                  xs.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op])) := by
                intro xs; induction xs with
                | nil => intro _; rfl
                | cons a as ihA =>
                    intro off
                    simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filterMap_cons]
                    have hTgt : tgtAt (done ++ [op]) a = match rsbRuntimeName? a with
                      | some nm => .declaration nm
                      | none => if a ∈ done ++ [op] then match rfRuntimeName? a with | some nm => .declaration nm | none => .runtime a else .runtime a := rfl
                    rw [hTgt]
                    cases hR : rsbRuntimeName? a with
                    | some _ =>
                        simp only [Option.isSome_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihA (off + 1)]
                    | none =>
                        by_cases hIn : a ∈ done ++ [op]
                        · have hRfS : (rfRuntimeName? a).isSome = true := by
                            rw [List.mem_append, List.mem_singleton] at hIn
                            rcases hIn with hD | rfl
                            · exact (hDoneSpec a hD).2
                            · rw [hNm]; rfl
                          cases hRf : rfRuntimeName? a with
                          | none => rw [hRf] at hRfS; cases hRfS
                          | some _ =>
                              simp only [hIn, ↓reduceIte, Option.isSome_none, Bool.not_false, Bool.true_and, decide_true, Bool.not_true, Bool.false_eq_true, ihA (off + 1)]
                        · simp only [hIn, ↓reduceIte, Option.isSome_none, Bool.not_false, Bool.true_and, decide_false, Bool.not_false, ihA (off + 1)]
              exact go opsAll.toList 0
            have hColNew : collectRuntimeOps (skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn) =
                opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op])) := by
              have hPr : probeAt (done ++ [op]) = {
                  name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
                  body := newItems.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
                simp only [probeAt, newItems, List.map_map]; rfl
              rw [Array.append_assoc (xs := skeletons3 ++ #[probeAt (done ++ [op])]) (ys := preHelpers) (zs := accFns.push fn)]
              rw [hPr, collectRuntimeOps_of_probe_and_noRt skeletons3 (preHelpers ++ accFns.push fn) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
                simp only [Array.toList_append, Array.toList_push, List.mem_append, List.mem_singleton] at hf
                rcases hf with hP | (hA | rfl)
                · exact hPreNR f hP
                · obtain ⟨_, _, _, _, _, hNR, _⟩ := hAcc f hA; exact hNR
                · exact hFnNR)]
              rw [collectRuntimeOps_probe_blocks rlRewriteProbeName newItems (by rw [hFiltNew, Array.toList_filter]; exact hRtNdAll.filter _)]
              rw [hFiltNew, Array.toArray_toList]
            have hExtEmpty : cur.imports.filter (·.operation?.isNone) = #[] := by
              rw [Array.filter_eq_empty_iff]; intro imp himp
              rw [hCI] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
              rw [← hAt]; simp [runtimeImport, Import.operation?]
            let next : Fir.Wasm.Module := {
              cur with
              functions := skeletons3 ++ #[probeAt (done ++ [op])] ++ preHelpers ++ accFns.push fn
              runtimeOperations := opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))
              imports := (opsAll.filter (fun o => !(rsbRuntimeName? o).isSome && !(o ∈ done ++ [op]))).mapIdx runtimeImport
              exports := Fir.Wasm.addUnique cur.exports nm }
            have hOneOk : rfInternalizeRuntimeOne cur op = .ok next := by
              unfold rfInternalizeRuntimeOne
              simp only [hNm, hNotImp, hNotFn, hNotExp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
                hFnOk, hRewCurFns, hColNew, hExtEmpty, Array.append_empty,
                Bind.bind, Except.bind, pure, Except.pure, next]
            rw [List.foldlM_cons, hOneOk]
            simp only [Bind.bind, Except.bind]
            have hNextRes := ih (done ++ [op]) next (accFns.push fn) hRemNd.2
              (fun x hx hIn => by
                rw [List.mem_append, List.mem_singleton] at hIn
                rcases hIn with hD | rfl
                · exact hDisj x (List.mem_cons_of_mem _ hx) hD
                · exact hRemNd.1 hx)
              (fun x hx => hRemSpec x (List.mem_cons_of_mem _ hx))
              (fun x hx => by
                rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hD | rfl
                · exact hDoneSpec x hD
                · exact hOpSpec)
              rfl rfl rfl hCM hCG hCIn hCCD hCCDe hCDS
              (by dsimp only [next]; rw [Array.foldl_push, hFnNm, ← hCExpEq])
              (fun e he => by
                have hInC := hCE e he
                dsimp only [next]; unfold Fir.Wasm.addUnique; split
                · exact hInC
                · rw [Array.toList_push, List.mem_append]; exact Or.inl hInC)
              (fun e he => by
                dsimp only [next] at he; unfold Fir.Wasm.addUnique at he
                split at he
                · exact hCE18 e he
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
                  rcases he with he | rfl
                  · exact hCE18 e he
                  · omega)
              (fun f hf => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
                rcases hf with hf | rfl
                · obtain ⟨o', ho', hRest⟩ := hAcc f hf
                  exact ⟨o', List.mem_append_left _ ho', hRest⟩
                · exact ⟨op, List.mem_append_right _ List.mem_cons_self, hFnNm.symm ▸ hNm, hFnOk, hFnNm.symm ▸ hFam18, hFnNR, hFnNC⟩)
              (fun e he h18 => by
                dsimp only [next] at he; unfold Fir.Wasm.addUnique at he
                split at he
                · obtain ⟨o', ho', hO'⟩ := hExp18 e he h18
                  exact ⟨o', List.mem_append_left _ ho', hO'⟩
                · rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
                  rcases he with he | rfl
                  · obtain ⟨o', ho', hO'⟩ := hExp18 e he h18
                    exact ⟨o', List.mem_append_left _ ho', hO'⟩
                  · exact ⟨op, List.mem_append_right _ List.mem_cons_self, hNm⟩)
              (by
                rw [Array.map_push, Array.toList_push, List.nodup_append]
                refine ⟨hAccNd, by simp, fun x hx y hy hEq => ?_⟩
                simp only [List.mem_singleton] at hy; subst hy
                rw [Array.toList_map] at hx
                obtain ⟨f, hf, hFNm⟩ := List.mem_map.mp hx
                obtain ⟨o', ho', hO'Nm, _⟩ := hAcc f hf
                rw [hFNm, hEq, hFnNm] at hO'Nm
                have hOpEq := rfRuntimeName?_inj op o' nm hOpNS (hNoSproj o' (hDoneSpec o' ho').1) hNm hO'Nm
                exact hDisj op List.mem_cons_self (hOpEq ▸ ho'))
              (fun x hx nm' hNm' => by
                rw [List.mem_append, List.mem_singleton] at hx
                rcases hx with hD | rfl
                · obtain ⟨f, hf, hF1, hF2⟩ := hDoneHas x hD nm' hNm'
                  exact ⟨f, by rw [Array.toList_push, List.mem_append]; exact Or.inl hf, hF1, hF2⟩
                · have hEqNm : nm = nm' := Option.some.inj (hNm.symm.trans hNm')
                  exact ⟨fn, by rw [Array.toList_push, List.mem_append, List.mem_singleton]; exact Or.inr rfl,
                    hFnNm.trans hEqNm, hFnSig⟩)
            have hDoneEq : done ++ [op] ++ tl = done ++ op :: tl := by simp [List.append_assoc]
            rw [hDoneEq] at hNextRes; exact hNextRes
  obtain ⟨pm4, fltFns, hFoldOk, hFns4, hRt4, hImp4, hMem4, hG4, hIn4, hCD4, hCDe4, hDS4, hExpEq4, hExpSub4, hExp18_4, hFltNd, hFltSpec, hFltHas⟩ :=
    hFold fltOps.toList [] pm3 #[] hFltOpsNd (fun _ _ h => by cases h)
      (fun op hop => by simpa [fltOps, Array.toList_filter] using hop)
      (fun _ h => by cases h)
      (by simp [hFns, probeAt, tgtAt])
      (by simpa [hRtEq]) hImps hMem rfl rfl rfl rfl rfl rfl
      (fun _ h => h) (fun e he => Nat.le_succ_of_le (hFamExps e he))
      (fun _ h => by cases h) (fun e he h18 => by have := hFamExps e he; omega)
      (by simp) (fun _ h => by cases h)
  have hProbe4Eq : probeAt ([] ++ fltOps.toList) = probe4 := by
    simp only [probeAt, probe4, List.nil_append]
    congr 1; apply List.map_congr_left
    intro p hp
    have hInAll : p.1 ∈ opsAll.toList := mem_fst_of_mem_zipIdx hp
    simp only [tgtAt]
    cases hRsb : rsbRuntimeName? p.1 with
    | some _ => rfl
    | none =>
        cases hRf : rfRuntimeName? p.1 with
        | none => split <;> simp
        | some nm =>
            have hInFlt : p.1 ∈ fltOps.toList := by
              simp only [fltOps, hRtEq, Array.toList_filter, List.mem_filter]
              exact ⟨⟨hInAll, by simp [hRsb]⟩, by simp [hRf]⟩
            simp [hInFlt, hRf]
  have hRt4Eq : opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(op ∈ [] ++ fltOps.toList)) =
      opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
    apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    have hPredEq : (fun op => !(rsbRuntimeName? op).isSome && !decide (op ∈ [] ++ List.filter (fun op => (rfRuntimeName? op).isSome) pm3.runtimeOperations.toList)) =
        (fun op => !(rsbRuntimeName? op).isSome && !decide (op ∈ fltOps.toList)) := by
      funext op; simp [fltOps, Array.toList_filter]
    rw [hPredEq]
    have go : ∀ (xs : List RuntimeOp), (∀ x ∈ xs, x ∈ opsAll.toList) →
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(decide (op ∈ fltOps.toList))) =
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro hSub
          simp only [List.filter_cons]
          have hPred : (!(rsbRuntimeName? a).isSome && !(decide (a ∈ fltOps.toList))) =
              (!(rsbRuntimeName? a).isSome && !(rfRuntimeName? a).isSome) := by
            cases hRsb : rsbRuntimeName? a with
            | some _ => simp
            | none =>
                have hMemF : (a ∈ fltOps.toList) ↔ (rfRuntimeName? a).isSome = true := by
                  simp only [fltOps, hRtEq, Array.toList_filter, List.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨⟨hSub a List.mem_cons_self, by simp [hRsb]⟩, h⟩⟩
                cases hRf : (rfRuntimeName? a).isSome with
                | true => simp [hMemF.mpr hRf]
                | false =>
                    have hNot : a ∉ fltOps.toList := fun h => by rw [hMemF.mp h] at hRf; cases hRf
                    simp [hNot]
          rw [hPred, ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)]
    have hGo := go opsAll.toList (fun _ h => h)
    simpa [fltOps, Array.toList_filter] using hGo
  -- Now prove `rlApplyStep false .floatAvailable pm3 = .ok pm4`
  have hStep4 : rlApplyStep false .floatAvailable pm3 = .ok pm4 := by
    unfold rlApplyStep rlTransform ResidentFloat.internalizeAvailable
    have hImpNoDecl3 : ∀ imp ∈ pm3.imports.toList, imp.declaration? = none := by
      intro imp himp; rw [hImps] at himp
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
      rw [← hAt]; simp [runtimeImport, Import.declaration?]
    have hPresEmpty : ResidentFloat.externalDeclarations.filter (fun d => pm3.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _
      cases hA : pm3.imports.any (·.declaration? == some d) with
      | false => simp
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          rw [hImpNoDecl3 pm3.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    have hIntRt : rfInternalizeRuntime pm3 = .ok pm4 := by
      unfold rfInternalizeRuntime; rw [← Array.foldlM_toList]; exact hFoldOk
    have hMapExtId : (pm4.functions.map fun f => { f with body := f.body.map (rfRewriteExtInstr #[]) }) = pm4.functions := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      have hB : pm4.functions[i].body.map (rfRewriteExtInstr #[]) = pm4.functions[i].body := by
        unfold rfRewriteExtInstr
        have hF : ∀ (xs : List Instruction),
            xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then ResidentFloat.externalName n else n) (fun _ => none)) = xs := by
          intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
          | _ sz ih =>
              subst hSz; cases xs with
              | nil => rfl
              | cons hd tl =>
                  rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
                  cases hd with
                  | call t => cases t <;> simp [Instruction.mapCalls]
                  | block _ b | loop _ b => simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
                  | ifElse t e =>
                      simp only [Instruction.mapCalls]; congr 1
                      · exact ih (sizeOf t) (by simp +arith) t rfl
                      · exact ih (sizeOf e) (by simp +arith) e rfl
                  | _ => simp [Instruction.mapCalls]
        exact hF _
      rw [hB]
    have hSelEmpty : ∀ (p : Function → Bool), (∀ f, p f = false) → ResidentFloat.externalFunctions.filter p = #[] :=
      fun p hp => Array.filter_eq_empty_iff.mpr fun f _ => by simp [hp f]
    have hImpKeep4 : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm4.imports.filter p = pm4.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    have hCol4 : collectRuntimeOps pm4.functions = pm4.runtimeOperations := by
      rw [hFns4, hRt4, hProbe4Eq, hRt4Eq]
      let p4Items : List (CallTarget × Nat) :=
        opsAll.toList.zipIdx.map fun p => (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)
      have hFilt4 : (p4Items.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
          (opsAll.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome)).toList := by
        rw [Array.toList_filter]
        have go : ∀ (xs : List RuntimeOp) (off : Nat),
            ((xs.zipIdx off).map fun p => (match rsbRuntimeName? p.1 with
              | some nm => CallTarget.declaration nm
              | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)).filterMap
              (fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
            xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro off; simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filterMap]
              cases rsbRuntimeName? a with
              | some _ => simp [ih (off + 1)]
              | none =>
                  cases rfRuntimeName? a with
                  | some _ => simp [ih (off + 1)]
                  | none => simp [ih (off + 1)]
        exact go opsAll.toList 0
      rw [Array.append_assoc (xs := skeletons3 ++ #[probe4]) (ys := preHelpers) (zs := fltFns)]
      have hP4 : probe4 = {
          name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
          body := p4Items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
        simp only [probe4, p4Items, List.map_map]; rfl
      rw [hP4, collectRuntimeOps_of_probe_and_noRt skeletons3 (preHelpers ++ fltFns) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with hP | hF
        · exact hPreNR f hP
        · obtain ⟨_, _, _, _, _, hNR, _⟩ := hFltSpec f hF; exact hNR)]
      rw [collectRuntimeOps_probe_blocks rlRewriteProbeName p4Items (by rw [hFilt4, Array.toList_filter]; exact hRtNdAll.filter _)]
      rw [hFilt4, Array.toArray_toList]
    have hForInEmpty : ∀ {α : Type} (f : α → PUnit → Except ResidentFloat.LinkError (ForInStep PUnit)),
        ForIn.forIn (m := Except ResidentFloat.LinkError) (#[] : Array α) PUnit.unit f = .ok PUnit.unit := fun f => by
      rw [← Array.forIn_toList]; rfl
    by_cases hHasRt : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true
    · simp only [Bool.false_eq_true, ↓reduceIte, hPresEmpty, Array.isEmpty, Array.size_empty,
        beq_self_eq_true, hHasRt, Bool.not_true, Bool.and_false, hHasAlloc, hMem, hMemBeq,
        Array.contains_empty, hForInEmpty, hIntRt, Array.map_empty, hMapExtId,
        Array.foldl_empty, hCol4,
        Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
      cases pm3.runtimeOperations.contains (.box .float .object) <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, Bool.not_true,
          Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
        rw [hForInEmpty]
        simp only [Bind.bind, Except.bind, pure, Except.pure, hIntRt, Array.map_empty,
          hForInEmpty, hMapExtId, Array.foldl_empty, hCol4, Except.mapError]
        rw [hSelEmpty _ (fun _ => rfl), Array.append_empty, hImpKeep4 _ (fun imp => by cases imp.declaration? <;> rfl), hCol4]
        simp [Array.foldl_empty])
    · have hHasRtF : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := Bool.eq_false_iff.mpr hHasRt
      have hFltEmpty : fltOps = #[] := by
        rw [Array.filter_eq_empty_iff]; intro op hop
        cases hR : (rfRuntimeName? op).isSome with
        | false => simp
        | true =>
            obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hop
            have hA : pm3.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = true :=
              Array.any_eq_true.mpr ⟨i, hi, hAt ▸ hR⟩
            rw [hA] at hHasRtF; cases hHasRtF
      have hPm4Eq3 : pm4 = pm3 := by
        rw [hFltEmpty] at hFoldOk; simp [List.foldlM_nil, pure, Except.pure] at hFoldOk; exact hFoldOk.symm
      simp only [Bool.false_eq_true, ↓reduceIte, hPresEmpty, Array.isEmpty, Array.size_empty,
        beq_self_eq_true, hHasRtF, Bool.not_false, Bool.and_true, decide_true,
        Bind.bind, Except.bind, pure, Except.pure, Except.mapError, hPm4Eq3]
  refine ⟨pm4, fltFns, hStep4, hProbe4Eq ▸ hFns4, hRt4Eq ▸ hRt4, hImp4, hMem4, hG4, hIn4, hCD4, hCDe4, hDS4, hExpEq4,
    hExpSub4, hExp18_4, hFltNd, ?_, ?_⟩
  · intro f hf
    obtain ⟨op, hop, hRest⟩ := hFltSpec f hf
    rw [List.nil_append] at hop
    have hIn3 : op ∈ pm3.runtimeOperations.toList := by
      simp only [fltOps, Array.toList_filter, List.mem_filter] at hop; exact hop.1
    exact ⟨op, hIn3, hRest⟩
  · intro op hop nm hNm
    have hInF : op ∈ [] ++ fltOps.toList := by
      simp only [List.nil_append, fltOps, Array.toList_filter, List.mem_filter]
      exact ⟨hop, by rw [hNm]; rfl⟩
    exact hFltHas op hInF nm hNm

theorem plan2_step_stringLiterals
    (pm4 : Fir.Wasm.Module) (skeletons3 preHelpers : Array Function)
    (opsAll : Array RuntimeOp)
    (hRtNdAll : opsAll.toList.Nodup)
    (hFns : pm4.functions = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
          | some nm => .declaration nm
          | none => match rfRuntimeName? p.1 with
            | some nm => .declaration nm | none => .runtime p.1)] }] ++ preHelpers)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hPreNR : ∀ f ∈ preHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x)
    (hRtEq : pm4.runtimeOperations = opsAll.filter ResidentLiteral.isStringLiteral)
    (hAllStr : ∀ op ∈ opsAll.toList,
      (rsbRuntimeName? op).isSome = true ∨ (rfRuntimeName? op).isSome = true ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true))
    (hImps : pm4.imports = pm4.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm4.memory = some ResidentRuntime.residentMemory)
    (hFamFns : ∀ f ∈ pm4.functions.toList, coreFamilyOfName f.name ≤ 18)
    (hFamExps : ∀ e ∈ pm4.exports.toList, coreFamilyOfName e ≤ 18)
    (hHasAlloc : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true) :
    let probe5 : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := opsAll.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup opsAll p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }
    ∃ (pm5 : Fir.Wasm.Module) (strFns : Array Function),
      rlApplyStep false .stringLiterals pm4 = .ok pm5 ∧
      pm5.functions = skeletons3 ++ #[probe5] ++ preHelpers ++ strFns ∧
      pm5.runtimeOperations = #[] ∧
      pm5.imports = #[] ∧
      pm5.memory = some ResidentRuntime.residentMemory ∧
      pm5.globals = pm4.globals ∧
      pm5.initializers = pm4.initializers ∧
      pm5.closureDispatch = pm4.closureDispatch ∧
      pm5.closureDescriptors = pm4.closureDescriptors ∧
      pm5.dataSegments = pm4.dataSegments ∧
      pm5.exports = strFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm4.exports ∧
      (∀ e ∈ pm4.exports.toList, e ∈ pm5.exports.toList) ∧
      (∀ e ∈ pm5.exports.toList, coreFamilyOfName e ≤ 19) ∧
      (strFns.map (·.name)).toList.Nodup ∧
      (∀ f ∈ strFns.toList, ∃ (ord : Nat) (op : RuntimeOp),
        op ∈ pm4.runtimeOperations.toList ∧
        ResidentLiteral.isStringLiteral op = true ∧
        ResidentLiteral.literalFunction ord op = .ok f ∧
        f.name = ResidentLiteral.stringName ord ∧
        coreFamilyOfName f.name = 19 ∧
        (∀ x ∈ f.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount f.body) ∧
      (∀ op ∈ pm4.runtimeOperations.toList,
        ∃ f ∈ strFns.toList,
          f.name = ResidentLiteral.stringName (pm4.runtimeOperations.toList.idxOf op) ∧
          f.signature = op.signature) := by
  intro probe5
  let strOps := pm4.runtimeOperations
  have hStrOpsNd : strOps.toList.Nodup := by
    rw [show strOps = opsAll.filter ResidentLiteral.isStringLiteral from hRtEq, Array.toList_filter]
    exact hRtNdAll.filter _
  have hFiltStr : pm4.runtimeOperations.filter ResidentLiteral.isStringLiteral = strOps := by
    rw [Array.filter_eq_self]; intro op hop
    have hM : op ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ (Array.mem_toList_iff.mpr hop)
    rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
  have hImpNoDecl : ∀ imp ∈ pm4.imports.toList, imp.declaration? = none := by
    intro imp himp; rw [hImps] at himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hStrFam19 : ∀ (ord : Nat), coreFamilyOfName (ResidentLiteral.stringName ord) = 19 := by
    intro ord
    unfold ResidentLiteral.stringName coreFamilyOfName
    have hP : hasPrefix ("fir_string_literal_" ++ toString ord) "fir_string_literal_" = true :=
      hasPrefix_append_self "fir_string_literal_" (toString ord)
    have hNotOther : ∀ (p : String), p ∈ ["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
        "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
        "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"] →
        hasPrefix ("fir_string_literal_" ++ toString ord) p = false := by
      intro p hp
      have hDisj : (["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
          "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
          "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"].all fun q =>
          !(q.toList.take 19 == "fir_string_literal_".toList.take q.toList.length)) = true := by decide +kernel
      have hD := List.all_eq_true.mp hDisj p hp
      cases hH : hasPrefix ("fir_string_literal_" ++ toString ord) p with
      | false => rfl
      | true =>
          unfold hasPrefix at hH
          have hPref := List.isPrefixOf_iff_prefix.mp hH
          obtain ⟨t, ht⟩ := hPref
          rw [String.toList_append] at ht
          have hLenLe : p.toList.length ≤ "fir_string_literal_".toList.length := by
            have hL : (["fir_oproj_", "fir_uproj_", "fir_sproj_", "fir_cproj_", "fir_cmatch_",
              "fir_alloc_ctor_", "fir_nat_literal_", "fir_alloc_closure_", "fir_setter_",
              "fir_inc_", "fir_release_", "fir_set_tag_", "fir_cache_set_"].all fun q =>
              decide (q.toList.length ≤ "fir_string_literal_".toList.length)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hL p hp)
          have hTk := congrArg (List.take p.toList.length) ht
          rw [List.take_left, List.take_append_of_le_length hLenLe] at hTk
          have hLen19 : "fir_string_literal_".toList.length = 19 := rfl
          have hTk19 : p.toList.take 19 = p.toList := List.take_of_length_le (by omega)
          rw [hTk19, hTk] at hD; simp at hD
    have hNeEq : ∀ s : String, s ∈ ["fir_getTag", "fir_isShared", "fir_take_closure_application",
        "fir_inc_once", "fir_release_header", "fir_dec_once", "fir_mark_persistent"] →
        ("fir_string_literal_" ++ toString ord == s) = false := by
      intro s hs
      have hSL : (["fir_getTag", "fir_isShared", "fir_take_closure_application",
          "fir_inc_once", "fir_release_header", "fir_dec_once", "fir_mark_persistent"].all fun q =>
          !hasPrefix q "fir_string_literal_") = true := by decide +kernel
      cases hEq : ("fir_string_literal_" ++ toString ord == s) with
      | false => rfl
      | true =>
          have hEqS := beq_iff_eq.mp hEq
          have hF := List.all_eq_true.mp hSL s hs
          rw [← hEqS, hasPrefix_append_self] at hF; cases hF
    have hNotInList : ∀ (ns : List Name), (ns.all fun n => match n with | .str .anonymous q => !hasPrefix q "fir_string_literal_" | _ => true) = true →
        ns.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) = false := by
      intro ns hA
      cases hC : ns.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) with
      | false => rfl
      | true =>
          have hF := List.all_eq_true.mp hA _ (List.contains_iff_mem.mp hC)
          simp only [Name.mkSimple, hasPrefix_append_self] at hF; cases hF
    have hNotAlloc : ResidentAllocator.installedFunctionNames.contains (Name.mkSimple ("fir_string_literal_" ++ toString ord)) = false := by
      rw [← Array.contains_toList]
      exact hNotInList ResidentAllocator.installedFunctionNames.toList (by decide +kernel)
    have hS : s!"fir_string_literal_{ord}" = "fir_string_literal_" ++ toString ord := rfl
    rw [hS]
    simp only [Name.mkSimple, hP, hNotAlloc,
      hNeEq "fir_getTag" (by simp), hNeEq "fir_isShared" (by simp),
      hNeEq "fir_take_closure_application" (by simp), hNeEq "fir_inc_once" (by simp),
      hNeEq "fir_release_header" (by simp), hNeEq "fir_dec_once" (by simp),
      hNeEq "fir_mark_persistent" (by simp),
      hNotOther "fir_oproj_" (by simp), hNotOther "fir_uproj_" (by simp), hNotOther "fir_sproj_" (by simp),
      hNotOther "fir_cproj_" (by simp), hNotOther "fir_cmatch_" (by simp), hNotOther "fir_alloc_ctor_" (by simp),
      hNotOther "fir_nat_literal_" (by simp), hNotOther "fir_alloc_closure_" (by simp), hNotOther "fir_setter_" (by simp),
      hNotOther "fir_inc_" (by simp), hNotOther "fir_release_" (by simp), hNotOther "fir_set_tag_" (by simp),
      hNotOther "fir_cache_set_" (by simp),
      hNotInList [ResidentScalarBox.boxUInt8Name, ResidentScalarBox.boxUInt16Name,
        ResidentScalarBox.boxUInt16TaggedName, ResidentScalarBox.boxUInt32Name,
        ResidentScalarBox.boxUInt64Name, ResidentScalarBox.boxUInt64ObjectName,
        ResidentScalarBox.boxUSizeName, ResidentScalarBox.unboxUInt8Name,
        ResidentScalarBox.unboxUInt16Name, ResidentScalarBox.unboxUInt32Name,
        ResidentScalarBox.unboxUInt64Name, ResidentScalarBox.unboxUSizeName] (by decide +kernel),
      hNotInList lcRnumHelperNamesLit (by decide +kernel),
      hNotInList lcRbnHelperNamesLit (by decide +kernel),
      hNotInList [ResidentFloat.float32BoxName, ResidentFloat.float32UnboxName,
        ResidentFloat.boxName, ResidentFloat.unboxName] (by decide +kernel),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hStrLitOk : ∀ (ord : Nat) (op : RuntimeOp),
      op ∈ strOps.toList →
      ∃ fn, ResidentLiteral.literalFunction ord op = .ok fn ∧
        fn.name = ResidentLiteral.stringName ord ∧
        fn.signature = op.signature ∧
        (∀ x ∈ fn.body, NoRuntimeOpInstr x) ∧
        NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount fn.body := by
    intro ord op hop
    have hInAll : op ∈ opsAll.toList ∧ ResidentLiteral.isStringLiteral op = true := by
      simpa [strOps, hRtEq, Array.toList_filter] using hop
    have hLit0 : (ResidentLiteral.literalFunction 0 op).isOk = true := by
      rcases hAllStr op hInAll.1 with hRsb | hRf | hS
      · cases op <;> simp [ResidentLiteral.isStringLiteral, rsbRuntimeName?] at hInAll hRsb
      · cases op <;> simp [ResidentLiteral.isStringLiteral, rfRuntimeName?] at hInAll hRf
      · exact hS.2
    cases op with
    | literal lit res =>
        cases lit with
        | str s =>
            unfold ResidentLiteral.literalFunction rlitStringFn at hLit0 ⊢
            cases hWF : (RuntimeOp.literal (.str s) res).abiWellFormed with
            | false =>
                simp only [hWF, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
                  MonadExceptOf.throw, Except.isOk] at hLit0
                cases hLit0
            | true =>
                simp only [hWF, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hLit0 ⊢
                cases hRes : (res == .object || res == .tobject) with
                | false =>
                    simp only [hRes, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe,
                      MonadExceptOf.throw, Except.isOk] at hLit0
                    cases hLit0
                | true =>
                    simp only [hRes, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hLit0 ⊢
                    cases hW1 : rlitCheckedByteCount s.toUTF8.data.toList.length with
                    | error _ => simp only [hW1, Except.isOk] at hLit0; cases hLit0
                    | ok byteCount =>
                        simp only [hW1] at hLit0 ⊢
                        cases hW2 : rlitCheckedWord "string allocation bytes"
                            (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length)) with
                        | error _ => simp only [hW2, Except.isOk] at hLit0; cases hLit0
                        | ok allocB =>
                            simp only [hW2] at hLit0 ⊢
                            have hNmEq : rlitOpName ord (.literal (.str s) res) = ResidentLiteral.stringName ord := rfl
                            refine ⟨_, rfl, hNmEq, ?_, ?_, ?_⟩
                            · unfold Function.signature RuntimeOp.signature; simp
                            · have hAllNR : ∀ (xs : List Instruction), xs.all noRuntimeOpBool = true → ∀ x ∈ xs, NoRuntimeOpInstr x :=
                                fun xs h x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp h x hx)
                              apply hAllNR
                              have hZero : (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length))).all noRuntimeOpBool = true := by
                                unfold rlitZeroAlloc; rw [List.all_eq_true]; intro y hy
                                obtain ⟨k, _, hK⟩ := List.mem_flatMap.mp hy
                                simp only [rlitStore32, List.append_assoc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hK
                                rcases hK with rfl | rfl | rfl <;> simp [noRuntimeOpBool]
                              have hBytes : (rlitStringByteStores s.toUTF8.data.toList).all noRuntimeOpBool = true := by
                                unfold rlitStringByteStores; rw [List.all_eq_true]; intro y hy
                                obtain ⟨p, _, hP⟩ := List.mem_flatMap.mp hy
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
                                rcases hP with rfl | rfl | rfl <;> simp [noRuntimeOpBool]
                              have hRetag : (rlitRetagAddr res).all noRuntimeOpBool = true := by
                                unfold rlitRetagAddr; simp [noRuntimeOpBool]
                              simp only [List.all_append, hZero, hBytes, hRetag, rlitStringHeaderStores, rlitStore32,
                                List.all_cons, List.all_nil, noRuntimeOpBool, Bool.and_self]
                            · apply noCacheGlobal_of_noGlobalAccess
                              have hZero : (rlitZeroAlloc (Concrete.align8 (Concrete.headerBytes + s.toUTF8.data.toList.length))).all noGlobalAccessBool = true := by
                                unfold rlitZeroAlloc; rw [List.all_eq_true]; intro y hy
                                obtain ⟨k, _, hK⟩ := List.mem_flatMap.mp hy
                                simp only [rlitStore32, List.append_assoc, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hK
                                rcases hK with rfl | rfl | rfl <;> simp [noGlobalAccessBool]
                              have hBytes : (rlitStringByteStores s.toUTF8.data.toList).all noGlobalAccessBool = true := by
                                unfold rlitStringByteStores; rw [List.all_eq_true]; intro y hy
                                obtain ⟨p, _, hP⟩ := List.mem_flatMap.mp hy
                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
                                rcases hP with rfl | rfl | rfl <;> simp [noGlobalAccessBool]
                              have hRetag : (rlitRetagAddr res).all noGlobalAccessBool = true := by
                                unfold rlitRetagAddr; simp [noGlobalAccessBool]
                              simp only [List.all_append, hZero, hBytes, hRetag, rlitStringHeaderStores, rlitStore32,
                                List.all_cons, List.all_nil, noGlobalAccessBool, Bool.and_self]
        | _ => simp [ResidentLiteral.isStringLiteral] at hInAll
    | _ => simp [ResidentLiteral.isStringLiteral] at hInAll
  -- Build bindings via `strOps.toList.zipIdx.toArray.mapM`
  let mkStrBind : RuntimeOp × Nat → Except ResidentLiteral.LinkError rlitBinding := fun (op, ord) => do
    let name := rlitOpName ord op
    if pm4.imports.any (·.declaration? == some name) ||
        pm4.functions.any (·.name == name) || pm4.exports.contains name then
      throw (ResidentLiteral.LinkError.reservedDeclaration name)
    let fn ← ResidentLiteral.literalFunction ord op
    return rlitBindingMk op name fn
  have hMapM : ∀ (xs : List (RuntimeOp × Nat)),
      (∀ p ∈ xs, p.1 ∈ strOps.toList) →
      ∃ (bs : List rlitBinding),
        xs.mapM mkStrBind = .ok bs ∧
        bs.length = xs.length ∧
        ∀ k (hk1 : k < xs.length) (hk2 : k < bs.length),
          rlitBOp bs[k] = xs[k].1 ∧ rlitBNm bs[k] = ResidentLiteral.stringName xs[k].2 ∧
          ResidentLiteral.literalFunction xs[k].2 xs[k].1 = .ok (rlitBFn bs[k]) ∧
          (rlitBFn bs[k]).name = ResidentLiteral.stringName xs[k].2 ∧
          (rlitBFn bs[k]).signature = xs[k].1.signature ∧
          (∀ x ∈ (rlitBFn bs[k]).body, NoRuntimeOpInstr x) ∧
          NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount (rlitBFn bs[k]).body := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun k hk => by cases hk⟩
    | cons hd tl ih =>
        intro hSub
        rcases hd with ⟨op, ord⟩
        have hOpIn := hSub (op, ord) List.mem_cons_self
        have hIsStr : ResidentLiteral.isStringLiteral op = true := by
          have hM : op ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ hOpIn
          rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
        have hOpNm : rlitOpName ord op = ResidentLiteral.stringName ord := by
          cases op with
          | literal lit res => cases lit <;> simp [ResidentLiteral.isStringLiteral] at hIsStr <;> rfl
          | _ => simp [ResidentLiteral.isStringLiteral] at hIsStr
        have h19 := hStrFam19 ord
        have hNotImp : pm4.imports.any (·.declaration? == some (ResidentLiteral.stringName ord)) = false := by
          cases hA : pm4.imports.any (·.declaration? == some (ResidentLiteral.stringName ord)) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
              rw [hImpNoDecl pm4.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
        have hNotFn : pm4.functions.any (·.name == ResidentLiteral.stringName ord) = false := by
          cases hA : pm4.functions.any (·.name == ResidentLiteral.stringName ord) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
              have h18 := hFamFns pm4.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
              rw [beq_iff_eq.mp hEq, h19] at h18; omega
        have hNotExp : pm4.exports.contains (ResidentLiteral.stringName ord) = false := by
          cases hC : pm4.exports.contains (ResidentLiteral.stringName ord) with
          | false => rfl
          | true =>
              have h18 := hFamExps _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
              rw [h19] at h18; omega
        obtain ⟨fn, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩ := hStrLitOk ord op hOpIn
        obtain ⟨bs, hBsOk, hLen, hAt⟩ := ih fun p hp => hSub p (List.mem_cons_of_mem _ hp)
        have hOneOk : mkStrBind (op, ord) = .ok (rlitBindingMk op (ResidentLiteral.stringName ord) fn) := by
          simp only [mkStrBind, hOpNm, hNotImp, hNotFn, hNotExp, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hFnOk, Bind.bind, Except.bind, pure, Except.pure]
        refine ⟨rlitBindingMk op (ResidentLiteral.stringName ord) fn :: bs, ?_, by simp [hLen], fun k hk1 hk2 => ?_⟩
        · rw [List.mapM_cons, hOneOk, hBsOk]; rfl
        · cases k with
          | zero => exact ⟨rfl, rfl, hFnOk, hFnNm, hFnSig, hFnNR, hFnNC⟩
          | succ k' => exact hAt k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
  obtain ⟨bsList, hBsListOk, hBsLen, hBsAt⟩ := hMapM strOps.toList.zipIdx (fun p hp => mem_fst_of_mem_zipIdx hp)
  have hLenStr : bsList.length = strOps.size := by simpa using hBsLen
  let bindings : Array rlitBinding := bsList.toArray
  let strFns : Array Function := bindings.map rlitBFn
  have hBsOk : strOps.toList.zipIdx.toArray.mapM mkStrBind = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hBsListOk]; rfl
  have hStrNmInj : ∀ a b : Nat, ResidentLiteral.stringName a = ResidentLiteral.stringName b → a = b := by
    intro a b hEq
    unfold ResidentLiteral.stringName Name.mkSimple at hEq
    injection hEq with _ hS
    have hApp : "fir_string_literal_" ++ toString a = "fir_string_literal_" ++ toString b := hS
    have hToStr : toString a = toString b := by
      have := congrArg String.toList hApp
      rw [String.toList_append, String.toList_append] at this
      exact String.ext (List.append_cancel_left this)
    exact nat_toString_inj hToStr
  have hStrFnsNd : (strFns.map (·.name)).toList.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro a b ha hb hlt hEq
    have ha' : a < strOps.size := by simpa [strFns, bindings, hLenStr] using ha
    have hb' : b < strOps.size := by simpa [strFns, bindings, hLenStr] using hb
    have hA := hBsAt a (by simpa using ha') (by omega)
    have hB := hBsAt b (by simpa using hb') (by omega)
    simp only [strFns, bindings, Array.getElem_toList, Array.getElem_map, List.getElem_toArray] at hEq
    rw [hA.2.2.2.1, hB.2.2.2.1] at hEq
    simp only [List.getElem_zipIdx, Nat.zero_add] at hEq
    exact Nat.ne_of_lt hlt (hStrNmInj a b hEq)
  -- HashMap lookup for `names`
  let namesMap : Std.HashMap RuntimeOp Name :=
    bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size) fun m b => m.insert (rlitBOp b) (rlitBNm b)
  have hNamesGet : ∀ op, namesMap.get? op =
      if op ∈ strOps.toList then some (ResidentLiteral.stringName (strOps.toList.idxOf op)) else none := by
    have hFold : ∀ (xs : List rlitBinding) (acc : Std.HashMap RuntimeOp Name),
        (xs.map rlitBOp).Nodup →
        ∀ op, (xs.foldl (fun m b => m.insert (rlitBOp b) (rlitBNm b)) acc).get? op =
          match xs.find? (fun b => rlitBOp b == op) with
          | some b => some (rlitBNm b)
          | none => acc.get? op := by
      intro xs; induction xs with
      | nil => intro acc _ op; rfl
      | cons b tl ih =>
          intro acc hNd op
          rw [List.map_cons, List.nodup_cons] at hNd
          simp only [List.foldl_cons, List.find?_cons]
          rw [ih _ hNd.2 op]
          by_cases hEq : (rlitBOp b == op) = true
          · have hBEq := beq_iff_eq.mp hEq
            have hNone : tl.find? (fun c => rlitBOp c == op) = none := by
              rw [List.find?_eq_none]; intro c hc hC
              exact hNd.1 (hBEq.symm ▸ (beq_iff_eq.mp hC) ▸ List.mem_map_of_mem hc)
            simp [hEq, hNone, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hBEq]
          · have hF := Bool.eq_false_iff.mpr hEq
            simp only [hF]
            cases tl.find? (fun c => rlitBOp c == op) with
            | some _ => rfl
            | none => simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hF]
    have hOpsEq : bindings.toList.map rlitBOp = strOps.toList := by
      apply List.ext_getElem (by simpa [bindings] using hBsLen)
      intro i h1 h2
      have hi : i < strOps.toList.zipIdx.length := by simpa using h2
      have hK := hBsAt i hi (by simpa [bindings] using h1)
      simpa [bindings, List.getElem_zipIdx] using hK.1
    intro op
    unfold namesMap
    rw [← Array.foldl_toList, hFold bindings.toList _ (hOpsEq ▸ hStrOpsNd) op]
    by_cases hIn : op ∈ strOps.toList
    · simp only [hIn, ↓reduceIte]
      have hIdxLt : strOps.toList.idxOf op < strOps.toList.length := List.idxOf_lt_length_of_mem hIn
      have hIdxB : strOps.toList.idxOf op < bsList.length := by rw [hBsLen]; simpa using hIdxLt
      have hFind : bindings.toList.find? (fun b => rlitBOp b == op) = some (bsList[strOps.toList.idxOf op]'hIdxB) := by
        rw [List.find?_eq_some_iff_getElem]
        have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
        refine ⟨by simp [hK.1, List.getElem_zipIdx, List.getElem_idxOf hIdxLt], strOps.toList.idxOf op, by simpa [bindings] using hIdxB, rfl, fun j hj => ?_⟩
        have hJ := hBsAt j (by simp; omega) (by omega)
        simp only [bindings, Array.getElem_toList, List.getElem_toArray, hJ.1, List.getElem_zipIdx]
        have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hStrOpsNd)
        have hNe := hPw j (strOps.toList.idxOf op) (by omega) hIdxLt hj
        have hNe' : strOps[j] ≠ op := fun hEq => hNe (hEq.trans (List.getElem_idxOf hIdxLt).symm)
        simp [beq_false_of_ne hNe']
      rw [hFind]
      have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
      simpa [List.getElem_zipIdx] using congrArg some hK.2.1
    · simp only [hIn, ↓reduceIte]
      have hNone : bindings.toList.find? (fun b => rlitBOp b == op) = none := by
        rw [List.find?_eq_none]; intro b hb hEq
        have hMem : op ∈ bindings.toList.map rlitBOp := List.mem_map.mpr ⟨b, hb, beq_iff_eq.mp hEq⟩
        exact hIn (hOpsEq ▸ hMem)
      rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
  -- Rewriting `pm4.functions`
  have hMapNoRt : ∀ (f : Function), (∀ x ∈ f.body, NoRuntimeOpInstr x) → rlitRewriteFn namesMap f = f := by
    intro f hNR; unfold rlitRewriteFn
    have hB : f.body.map (rlitRewriteInstr namesMap) = f.body :=
      noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
    cases f; simp [hB]
  have hRew4 : pm4.functions.map (rlitRewriteFn namesMap) = skeletons3 ++ #[probe5] ++ preHelpers := by
    rw [hFns]; simp only [Array.map_append]
    have hSkId : skeletons3.map (rlitRewriteFn namesMap) = skeletons3 := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      exact hMapNoRt _ fun x hx => by rw [hSkelEmpty _ (Array.mem_toList_iff.mpr (Array.getElem_mem _))] at hx; cases hx
    have hPreId : preHelpers.map (rlitRewriteFn namesMap) = preHelpers := by
      apply Array.ext (by simp); intro i _ _
      simp only [Array.getElem_map]
      exact hMapNoRt _ (hPreNR _ (Array.mem_toList_iff.mpr (Array.getElem_mem _)))
    have hPr5 : (#[{
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := opsAll.toList.zipIdx.map fun p =>
          .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
            | some nm => .declaration nm
            | none => match rfRuntimeName? p.1 with
              | some nm => .declaration nm | none => .runtime p.1)] }]).map (rlitRewriteFn namesMap) = #[probe5] := by
      apply Array.ext (by simp); intro i h1 h2
      have hi : i = 0 := by simp at h1; omega
      subst hi; simp only [Array.getElem_map, List.getElem_toArray, List.getElem_cons_zero]
      unfold rlitRewriteFn probe5; congr 1; rw [List.map_map]
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_def, rlitRewriteInstr, Instruction.mapCalls, List.map_cons, List.map_nil, plan2Lookup]
      cases hRsb : rsbRuntimeName? p.1 with
      | some _ => simp [Instruction.mapCalls]
      | none =>
          cases hRf : rfRuntimeName? p.1 with
          | some _ => simp [Instruction.mapCalls]
          | none =>
              have hStrEq : strOps = opsAll.filter ResidentLiteral.isStringLiteral := hRtEq
              simp only [Instruction.mapCalls, hNamesGet p.1, hStrEq]
              by_cases hInS : p.1 ∈ opsAll ∧ ResidentLiteral.isStringLiteral p.1 = true
              · simp [hInS, Array.toList_filter]
              · simp [hInS, Array.toList_filter]
    rw [hSkId, hPreId, hPr5]
  -- Installing `bindings` pushes all `strFns`
  have hInstall : bindings.foldlM rlitInstallBinding (skeletons3 ++ #[probe5] ++ preHelpers) =
      .ok (skeletons3 ++ #[probe5] ++ preHelpers ++ strFns) := by
    have hPreFam : ∀ f ∈ (skeletons3 ++ #[probe5] ++ preHelpers).toList, coreFamilyOfName f.name ≤ 18 := by
      intro f hf
      simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
      rcases hf with (hSk | rfl) | hPre
      · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inl (Or.inl hSk))
      · show coreFamilyOfName rlRewriteProbeName ≤ 18; decide +kernel
      · exact hFamFns f (by rw [hFns]; simp only [Array.toList_append, List.mem_append]; exact Or.inr hPre)
    have hGo : ∀ (xs : List rlitBinding) (acc : Array Function),
        (∀ b ∈ xs, (rlitBFn b).name = rlitBNm b) →
        (xs.map rlitBNm).Nodup →
        (∀ b ∈ xs, ∀ f ∈ acc.toList, f.name ≠ rlitBNm b) →
        xs.foldlM rlitInstallBinding acc = .ok (acc ++ (xs.map rlitBFn).toArray) := by
      intro xs; induction xs with
      | nil => intro acc _ _ _; simp [pure, Except.pure]
      | cons b tl ih =>
          intro acc hMeta hNd hDisj
          rw [List.map_cons, List.nodup_cons] at hNd
          have hNotAny : acc.any (·.name == rlitBNm b) = false := by
            cases hA : acc.any (·.name == rlitBNm b) with
            | false => rfl
            | true =>
                obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
                exact absurd (beq_iff_eq.mp hEq) (hDisj b List.mem_cons_self acc[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))
          have hOne : rlitInstallBinding acc b = .ok (acc.push (rlitBFn b)) := by
            rcases b with ⟨o, n, f⟩
            have hNotAny' : acc.any (·.name == n) = false := hNotAny
            unfold rlitInstallBinding
            change (if acc.any (·.name == n) = true then _ else Except.ok (acc.push f)) = _
            simp only [hNotAny', Bool.false_eq_true, ↓reduceIte]; rfl
          simp only [List.foldlM_cons, hOne, Bind.bind, Except.bind]
          rw [ih (acc.push (rlitBFn b)) (fun x hx => hMeta x (List.mem_cons_of_mem _ hx)) hNd.2 (fun x hx f hf => by
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hDisj x (List.mem_cons_of_mem _ hx) f hf
            · rw [hMeta b List.mem_cons_self]
              intro hEq; exact hNd.1 (hEq ▸ List.mem_map_of_mem hx))]
          congr 1; apply Array.ext'; simp [Array.toList_push]
    rw [← Array.foldlM_toList]
    have hBsNd : (bindings.toList.map rlitBNm).Nodup := by
      have hEq : bindings.toList.map rlitBNm = (strFns.map (·.name)).toList := by
        apply List.ext_getElem (by simp [strFns, bindings])
        intro i h1 h2
        have hi : i < bsList.length := by simpa [bindings] using h1
        have hK := hBsAt i (by simp; omega) hi
        simp only [strFns, bindings, List.getElem_map, Array.getElem_toList, List.getElem_toArray, Array.getElem_map]
        rw [hK.2.1, hK.2.2.2.1]
      rw [hEq]; exact hStrFnsNd
    have hRes := hGo bindings.toList (skeletons3 ++ #[probe5] ++ preHelpers)
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.1, hK.2.2.2.1])
      hBsNd
      (fun b hb f hf hEq => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        have h18 := hPreFam f hf
        rw [hEq, ← hBAt, hK.2.1, hStrFam19] at h18; omega)
    rw [hRes]; congr 1; apply Array.ext'; simp [strFns, Array.toList_map]
  -- `updateRuntimeOps strOps strOps strFns = #[]`
  have hUpdEmpty : Fir.Wasm.updateRuntimeOps strOps strOps strFns = #[] := by
    unfold Fir.Wasm.updateRuntimeOps
    have hRemAll : strOps.filter (fun op => !(strOps.foldl (init := Std.HashSet.emptyWithCapacity strOps.size) fun s o => s.insert o).contains op) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hIn : (strOps.foldl (init := Std.HashSet.emptyWithCapacity strOps.size) fun s o => s.insert o).contains op = true := by
        rw [← Array.foldl_toList]
        have go : ∀ (xs : List RuntimeOp) (acc : Std.HashSet RuntimeOp),
            op ∈ xs ∨ acc.contains op = true → (xs.foldl (fun s o => s.insert o) acc).contains op = true := by
          intro xs; induction xs with
          | nil => intro acc h; rw [List.foldl_nil]; exact h.elim (fun h => nomatch h) id
          | cons a tl ih =>
              intro acc h; rw [List.foldl_cons]; apply ih
              rcases h with h | h
              · rcases List.mem_cons.mp h with rfl | hT
                · exact Or.inr (by simp [Std.HashSet.contains_insert])
                · exact Or.inl hT
              · exact Or.inr (by simp [Std.HashSet.contains_insert, h])
        exact go strOps.toList _ (Or.inl (Array.mem_toList_iff.mpr hop))
      simp [hIn]
    dsimp only; rw [hRemAll]
    exact collectRuntimeOps_empty_of_noRuntimeOp strFns fun f hf => by
      rw [Array.toList_map] at hf
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
      obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
      have hkL : k < bsList.length := by simpa [bindings] using hk
      have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
      rw [← hBAt]; exact (hBsAt k (by simp; omega) hkL).2.2.2.2.2.1
  have hExtEmpty : pm4.imports.filter (·.operation?.isNone) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    rw [hImps] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt]; simp [runtimeImport, Import.operation?]
  let exps5 := bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports
  let pm5 : Fir.Wasm.Module := {
    pm4 with
    imports := #[]
    functions := skeletons3 ++ #[probe5] ++ preHelpers ++ strFns
    exports := exps5
    runtimeOperations := #[] }
  have hStep5 : rlApplyStep false .stringLiterals pm4 = .ok pm5 := by
    unfold rlApplyStep rlTransform ResidentLiteral.internalizeStrings rlitInternalizeMatching
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, hMemBeq, hFiltStr]
    have hBsOk' : Array.mapM mkStrBind strOps.toList.zipIdx.toArray = .ok bindings := hBsOk
    change Except.mapError _ (do let bindings ← Array.mapM mkStrBind strOps.toList.zipIdx.toArray; _) = .ok pm5
    rw [hBsOk']
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hEqOp : (fun m b => m.insert (rlitBOpProj b) (rlitBNmProj b)) =
        (fun (m : Std.HashMap RuntimeOp Name) (b : rlitBinding) => m.insert (rlitBOp b) (rlitBNm b)) := by
      funext m b; cases b; rfl
    have hEqFn : rlitBFnProj = rlitBFn := by funext b; cases b; rfl
    have hEqNm : (fun es b => Fir.Wasm.addUnique es (rlitBNmProj b)) =
        (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) := by
      funext es b; cases b; rfl
    simp only [hEqOp, hEqFn, hEqNm]
    have hRew4' : pm4.functions.map (rlitRewriteFn namesMap) = skeletons3 ++ #[probe5] ++ preHelpers := hRew4
    rw [hRew4', hInstall]; dsimp only
    have hExpEq : bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports = exps5 := rfl
    have hMapFnsEq : bindings.map rlitBFn = strFns := rfl
    have hUpdEmpty' : Fir.Wasm.updateRuntimeOps pm4.runtimeOperations strOps strFns = #[] := hUpdEmpty
    simp only [hMapFnsEq, hUpdEmpty', hExtEmpty, Array.mapIdx_empty, Array.append_empty,
      hExpEq, Except.mapError, pm5, ← hMem]
  refine ⟨pm5, strFns, hStep5, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, ?_,
    fun e he => array_foldl_addUnique_mem_of_mem bindings rlitBNm pm4.exports e he,
    ?_, hStrFnsNd, ?_, ?_⟩
  · have hEq : bindings.toList.map rlitBNm = strFns.toList.map Function.name := by
      apply List.ext_getElem (by simp [strFns, bindings])
      intro i h1 h2
      have hi : i < bsList.length := by simpa [bindings] using h1
      have hK := hBsAt i (by simp; omega) hi
      simp only [strFns, bindings, List.getElem_map, Array.getElem_toList, List.getElem_toArray, Array.getElem_map]
      rw [hK.2.1, hK.2.2.2.1]
    have hFoldMap : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
        xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc = (xs.map g).foldl Fir.Wasm.addUnique acc := by
      intro α xs g; induction xs with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
    change bindings.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports =
      strFns.foldl (fun es f => Fir.Wasm.addUnique es f.name) pm4.exports
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFoldMap bindings.toList rlitBNm, hFoldMap strFns.toList Function.name, hEq]
  · intro e he
    have hGo : ∀ (xs : List rlitBinding) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 19) →
        (∀ b ∈ xs, coreFamilyOfName (rlitBNm b) ≤ 19) →
        ∀ x ∈ (xs.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) acc).toList, coreFamilyOfName x ≤ 19 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons b tl ih =>
          intro acc hA hB x hx
          apply ih _ _ (fun y hy => hB y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; dsimp only at hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | hy
            · exact hA y hy
            · subst hy; exact hB b List.mem_cons_self
    rw [show pm5.exports = bindings.toList.foldl (fun es b => Fir.Wasm.addUnique es (rlitBNm b)) pm4.exports from by
      simp [pm5, exps5, ← Array.foldl_toList]] at he
    exact hGo bindings.toList pm4.exports (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun b hb => by
        obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
        have hkL : k < bsList.length := by simpa [bindings] using hk
        have hK := hBsAt k (by simp; omega) hkL
        have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
        rw [← hBAt, hK.2.1, hStrFam19]; exact Nat.le_refl _) e he
  · intro f hf
    rw [Array.toList_map] at hf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hb
    have hkL : k < bsList.length := by simpa [bindings] using hk
    have hK := hBsAt k (by simp; omega) hkL
    have hBAt : bsList[k]'hkL = b := by simpa [bindings] using hAt
    have hkLt : k < strOps.size := by omega
    have hInS : strOps[k] ∈ strOps.toList := Array.getElem_mem_toList hkLt
    have hIsS : ResidentLiteral.isStringLiteral strOps[k] = true := by
      have hM : strOps[k] ∈ (opsAll.filter ResidentLiteral.isStringLiteral).toList := hRtEq ▸ hInS
      rw [Array.toList_filter, List.mem_filter] at hM; exact hM.2
    refine ⟨k, strOps[k], hInS, hIsS, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.1
    · simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.2.1
    · rw [show (rlitBFn b).name = ResidentLiteral.stringName k from by simpa [List.getElem_zipIdx, ← hBAt] using hK.2.2.2.1]
      exact hStrFam19 k
    · rw [← hBAt]; exact hK.2.2.2.2.2.1
    · rw [← hBAt]; exact hK.2.2.2.2.2.2
  · intro op hop
    have hIdxLt : strOps.toList.idxOf op < strOps.toList.length := List.idxOf_lt_length_of_mem hop
    have hIdxB : strOps.toList.idxOf op < bsList.length := by rw [hBsLen]; simpa using hIdxLt
    have hK := hBsAt (strOps.toList.idxOf op) (by simpa using hIdxLt) hIdxB
    refine ⟨rlitBFn (bsList[strOps.toList.idxOf op]'hIdxB), by
      rw [Array.toList_map]; exact List.mem_map.mpr ⟨bsList[strOps.toList.idxOf op]'hIdxB,
        Array.mem_toList_iff.mpr (by simpa [bindings] using List.getElem_mem hIdxB), rfl⟩,
      by simpa [List.getElem_zipIdx] using hK.2.2.2.1,
      by simpa [List.getElem_zipIdx, List.getElem_idxOf hIdxLt] using hK.2.2.2.2.1⟩

theorem plan2Batch_callSiteRewrites_all_decl :
    (plan2Batch.flatMap rlCallSiteRewritesForStep).all
      (fun rw_ => match rw_.target with | .declaration _ => true | .runtime _ => false) = true := by
  decide +kernel

theorem noRuntimeOp_mapCalls_of_covered
    (lookup : RuntimeOp → Option Name)
    (xs : List Instruction) :
    (∀ op, (∃ x ∈ xs, HasRuntimeOpInstr op x) → (lookup op).isSome = true) →
    ∀ y ∈ xs.map (Instruction.mapCalls id lookup), NoRuntimeOpInstr y := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hCov y hy; cases xs with
      | nil => cases hy
      | cons hd tl =>
          rw [List.map_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · cases hd with
            | call t =>
                cases t with
                | declaration _ => simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                | runtime op =>
                    have hS := hCov op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    cases hL : lookup op with
                    | none => rw [hL] at hS; cases hS
                    | some _ => simp only [Instruction.mapCalls, hL, NoRuntimeOpInstr]
            | block lbl b =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hCov op ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
            | loop lbl b =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hCov op ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
            | ifElse t e =>
                simp only [Instruction.mapCalls, NoRuntimeOpInstr]
                exact ⟨ih (sizeOf t) (by simp +arith) t rfl
                    (fun op ⟨x, hx, hX⟩ => hCov op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨x, hx, hX⟩⟩),
                  ih (sizeOf e) (by simp +arith) e rfl
                    (fun op ⟨x, hx, hX⟩ => hCov op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨x, hx, hX⟩⟩)⟩
            | _ => simp only [Instruction.mapCalls, NoRuntimeOpInstr]
          · exact ih (sizeOf tl) (by simp +arith) tl rfl
              (fun op ⟨x, hx, hX⟩ => hCov op ⟨x, List.mem_cons_of_mem _ hx, hX⟩) y hy

def rcsStateFnGen : rcsRefinementState → Function
  | rcsRefinementStateMk fn _ => fn

theorem refineFunctionLocals_empty_gen (fn : Function) :
    ResidentCallSite.refineFunctionLocals #[] fn = fn := by
  have hOnce : ∀ s, rcsStateFnGen (rcsRefineFunctionLocalsOnce #[] s) = rcsStateFnGen s := by
    intro s; unfold rcsRefineFunctionLocalsOnce; dsimp only
    cases s with
    | mk f facts =>
        cases f with
        | mk nm ps rs ls bd =>
            simp only [rcsStateFnGen]; congr 1
            apply Array.ext'
            simp only [Array.toList_map]
            exact List.map_id _
  have hLoop : ∀ n s, rcsStateFnGen (ResidentCallSite.refineFunctionLocals.loop #[] n s) = rcsStateFnGen s := by
    intro n; induction n with
    | zero => intro s; rfl
    | succ k ih =>
        intro s; unfold ResidentCallSite.refineFunctionLocals.loop; dsimp only
        split
        · exact hOnce s
        · rw [ih, hOnce s]
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

theorem noRuntimeOp_of_forall_not_hasRuntimeOp (x : Instruction) :
    (∀ op, ¬ HasRuntimeOpInstr op x) → NoRuntimeOpInstr x := by
  induction hSz : sizeOf x using Nat.strongRecOn generalizing x with
  | _ sz ih =>
      subst hSz; intro hNone; cases x with
      | call t =>
          cases t with
          | declaration _ => simp [NoRuntimeOpInstr]
          | runtime op => exact absurd (by simp [HasRuntimeOpInstr]) (hNone op)
      | block lbl b =>
          simp only [NoRuntimeOpInstr]
          intro y hy
          have hLt : sizeOf y < sizeOf (Instruction.block lbl b) := by
            have := List.sizeOf_lt_of_mem hy; simp +arith; omega
          exact ih (sizeOf y) hLt y rfl (fun op hHas => hNone op (by simp only [HasRuntimeOpInstr]; exact ⟨y, hy, hHas⟩))
      | loop lbl b =>
          simp only [NoRuntimeOpInstr]
          intro y hy
          have hLt : sizeOf y < sizeOf (Instruction.loop lbl b) := by
            have := List.sizeOf_lt_of_mem hy; simp +arith; omega
          exact ih (sizeOf y) hLt y rfl (fun op hHas => hNone op (by simp only [HasRuntimeOpInstr]; exact ⟨y, hy, hHas⟩))
      | ifElse t e =>
          simp only [NoRuntimeOpInstr]
          refine ⟨fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y rfl
              (fun op hHas => hNone op (by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨y, hy, hHas⟩)),
            fun y hy => ih (sizeOf y) (by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) y rfl
              (fun op hHas => hNone op (by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨y, hy, hHas⟩))⟩
      | _ => simp [NoRuntimeOpInstr]

theorem declSig_of_mem_nodup (m : Fir.Wasm.Module)
    (hIdxDecl : ∀ c, m.checkIndex.callSignature? (.declaration c) = (m.functions.find? (·.name == c)).map Function.signature)
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (fn : Function) (hfn : fn ∈ m.functions.toList) :
    m.checkIndex.callSignature? (.declaration fn.name) = some fn.signature := by
  rw [hIdxDecl]
  have hFind : m.functions.find? (·.name == fn.name) = some fn := by
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hfn
    refine ⟨by simp, k, hk, hAt, fun j hj => ?_⟩
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hFnNd)
    have hjM : j < m.functions.size := by simpa using (Nat.lt_trans hj hk)
    have hNe := hPw j k (by simpa using hjM) (by simpa using hk) hj
    simp only [Array.toList_map, List.getElem_map] at hNe
    rw [hAt] at hNe
    have hNe' : (m.functions.toList[j]'(Nat.lt_trans hj hk)).name ≠ fn.name := hNe
    simpa [Array.getElem_toList, beq_iff_eq] using hNe'
  rw [hFind]; rfl

/-- Phase C: `rlApplyPersistentPlan plan2Batch m3` succeeds on any post-Phase-B core module `m3`,
eliminating every remaining scalar-box, float box/unbox, and string-literal runtime operation,
installing the numeric/big-numeric/scalar-box/float/string helpers, and producing a validated,
zero-import, zero-runtime-op module `m4` preserving `CacheGlobalsBacked`, globals, memory,
initializers, and all `NoRuntimeOpInstr` functions of `m3` verbatim. -/
theorem plan2_ok_of_post_cacheSets
    (m3 : Fir.Wasm.Module)
    (hVal : validateModule m3 = .ok ())
    (hCache : CacheGlobalsBacked m3)
    (hMem : m3.memory = some ResidentRuntime.residentMemory)
    (hImps : m3.imports = m3.runtimeOperations.mapIdx runtimeImport)
    (hRtNd : m3.runtimeOperations.toList.Nodup)
    (hFamFns : ∀ fn ∈ m3.functions.toList, coreFamilyOfName fn.name ≤ 14)
    (hNoProbe : ∀ fn ∈ m3.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hFamExps : ∀ e ∈ m3.exports.toList, coreFamilyOfName e ≤ 14)
    (hAllOps : ∀ op ∈ m3.runtimeOperations.toList,
      (rsbRuntimeName? op).isSome = true ∨
      ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true))
    (hAllocIn : ∃ af ∈ m3.functions.toList, af.name = ResidentAllocator.allocateName ∧
      af.signature = (ResidentAllocator.allocateFunction 0).signature)
    (hRecIn : ∃ rf ∈ m3.functions.toList, rf.name = ResidentAllocator.recycleName ∧
      rf.signature = (ResidentAllocator.recycleFunction 0).signature)
    (hOomIn : ∃ of_ ∈ m3.functions.toList, of_.name = ResidentAllocator.oomTrapName ∧
      of_.signature = (ResidentAllocator.oomTrapFunction 0).signature)
    (hIncIn : ∃ if_ ∈ m3.functions.toList, if_.name = ResidentReferenceCount.incrementOnceName ∧
      if_.signature = rrcIncOnceFn.signature)
    (hDecIn : ∃ df ∈ m3.functions.toList, df.name = ResidentRelease.decrementOnceName ∧
      df.signature = { params := #[.tobject, .uint32], results := #[] }) :
    ∃ m4 : Fir.Wasm.Module,
      rlApplyPersistentPlan plan2Batch m3 = .ok m4 ∧
      validateModule m4 = .ok () ∧
      CacheGlobalsBacked m4 ∧
      m4.memory = some ResidentRuntime.residentMemory ∧
      m4.imports = #[] ∧
      m4.runtimeOperations = #[] ∧
      m4.globals = m3.globals ∧
      m4.initializers = m3.initializers ∧
      m4.closureDispatch = m3.closureDispatch ∧
      m4.closureDescriptors = m3.closureDescriptors ∧
      m4.dataSegments = m3.dataSegments ∧
      m4.functions.size ≥ m3.functions.size ∧
      (∀ i (h1 : i < m3.functions.size) (h2 : i < m4.functions.size),
        m4.functions[i].name = m3.functions[i].name ∧
        m4.functions[i].signature = m3.functions[i].signature ∧
        ((∀ x ∈ m3.functions[i].body, NoRuntimeOpInstr x) → m4.functions[i] = m3.functions[i])) ∧
      (∀ i (h1 : m3.functions.size ≤ i) (h2 : i < m4.functions.size),
        1 ≤ coreFamilyOfName m4.functions[i].name) ∧
      (∀ e ∈ m3.exports.toList, e ∈ m4.exports.toList) ∧
      (∀ fn ∈ m4.functions.toList, coreFamilyOfName fn.name ≤ 19) ∧
      (∀ e ∈ m4.exports.toList, coreFamilyOfName e ≤ 19) := by
  have hParts3 := ecValidateModuleParts hVal
  have hFacts3 : ModuleShapeFacts m3 := (moduleShapeFacts_iff m3).mp hParts3.1
  have hM3FnNd : (m3.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts3.fnNamesNodup
  have hM3Cover := (runtimeOperationsCover_iff m3.runtimeOperations (collectRuntimeOps m3.functions)).mp hFacts3.rtOpsCover
  have hM3RtMem := (collectRuntimeOps_nodup_and_mem m3.functions).2
  have ⟨hM3IdxRt, hM3IdxDecl, hM3CallEq⟩ := checkIndex_eq_of_runtimeImports m3 hImps hM3FnNd
  have hCKSz3 : m3.cacheGlobalKinds.size = m3.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hVal
  -- Common `pm0` setup
  let skeletons3 := m3.functions.map fun f => { f with body := [] }
  let probe0 : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := m3.runtimeOperations.toList.zipIdx.map fun p => .block (rlRewriteProbeLabel p.2) [.call (.runtime p.1)] }
  let pm0 : Fir.Wasm.Module := { m3 with functions := skeletons3.push probe0 }
  have hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [] := by
    intro f hf; rw [Array.toList_map] at hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hSkelFam : ∀ f ∈ skeletons3.toList, coreFamilyOfName f.name ≤ 14 := by
    intro f hf; rw [Array.toList_map] at hf; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf; exact hFamFns g hg
  have hSkelHas : ∀ nm, (∃ f ∈ m3.functions.toList, f.name = nm) → skeletons3.any (·.name == nm) = true := by
    intro nm ⟨f, hf, hEq⟩
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    exact Array.any_eq_true.mpr ⟨i, by simp [skeletons3]; omega, by simp [skeletons3, hAt, hEq]⟩
  have hProbeFam0 : coreFamilyOfName rlRewriteProbeName = 0 := by decide +kernel
  -- Step 1: `.scalarBoxesAvailable`
  obtain ⟨pm1, sbFns, hS1, hFns1, hRt1, hImp1, hMem1, hG1, hIn1, hCD1, hCDe1, hDS1,
      hExpEq1, hExpSub1, hExp15_1, hSbNd, hSbSpec, hSbHas⟩ :=
    plan2_step_scalarBox m3 hMem hImps hRtNd hFamFns hFamExps
  have hSbFam : ∀ f ∈ sbFns.toList, coreFamilyOfName f.name = 15 := fun f hf =>
    let ⟨_, _, _, _, h⟩ := hSbSpec f hf; h
  let probe1 : Function := {
    name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
    body := m3.runtimeOperations.toList.zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
        | some nm => .declaration nm | none => .runtime p.1)] }
  have hProbe1No16 : ∀ c ∈ functionCalls probe1 [], coreFamilyOfName c ≠ 16 := by
    have hGo : ∀ (xs : List (RuntimeOp × Nat)) (acc : List Name),
        (∀ c ∈ acc, coreFamilyOfName c ≠ 16) →
        ∀ c ∈ (xs.map fun p => Instruction.block (rlRewriteProbeLabel p.2)
          [.call (match rsbRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1)]).foldl
          (fun a i => instructionCalls a i) acc, coreFamilyOfName c ≠ 16 := by
      intro xs; induction xs with
      | nil => intro acc hA c hc; exact hA c hc
      | cons p tl ih =>
          intro acc hA c hc
          rw [List.map_cons, List.foldl_cons] at hc
          apply ih _ _ c hc
          intro x hx; simp only [instructionCalls, List.foldl_cons, List.foldl_nil] at hx
          cases hR : rsbRuntimeName? p.1 with
          | none =>
              rw [hR] at hx; simp only [instructionCalls] at hx; exact hA x hx
          | some nm =>
              rw [hR] at hx; simp only [instructionCalls, List.mem_cons] at hx
              rcases hx with hEq | hx
              · rw [hEq]; have h15 := (rsbRuntimeName?_facts p.1 nm hR).1; omega
              · exact hA x hx
    exact hGo m3.runtimeOperations.toList.zipIdx [] (fun _ h => by cases h)
  have hSbId : ∀ f ∈ sbFns.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f := by
    intro f hf
    obtain ⟨op, _, _, hFnOk, _⟩ := hSbSpec f hf
    have hR := rbn_rewrites_id_scalarBox m3.cacheGlobalCount op f hFnOk
    exact ⟨hR.1, hR.2.1⟩
  have hSbNR : ∀ f ∈ sbFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
    intro f hf
    obtain ⟨op, _, _, hFnOk, _⟩ := hSbSpec f hf
    exact (rbn_rewrites_id_scalarBox m3.cacheGlobalCount op f hFnOk).2.2.1
  have hSbNC : ∀ f ∈ sbFns.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body := by
    intro f hf
    obtain ⟨op, _, _, hFnOk, _⟩ := hSbSpec f hf
    exact (rbn_rewrites_id_scalarBox m3.cacheGlobalCount op f hFnOk).2.2.2.1
  have hNoExt1 : pm1.imports.filter (·.operation?.isNone) = #[] := by
    rw [Array.filter_eq_empty_iff]; intro imp himp
    rw [hImp1] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt]; simp [runtimeImport, Import.operation?]
  have hFamFns1 : ∀ f ∈ pm1.functions.toList, coreFamilyOfName f.name ≤ 15 := by
    intro f hf; rw [hFns1] at hf
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | rfl) | hSb
    · exact Nat.le_succ_of_le (hSkelFam f hSk)
    · dsimp only [probe1]; omega
    · have h15 := hSbFam f hSb; omega
  have hAnyFromSkel : ∀ (arr : Array Function) (nm : Name),
      (∃ f ∈ m3.functions.toList, f.name = nm) →
      (skeletons3 ++ arr).any (·.name == nm) = true := by
    intro arr nm hEx
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp (hSkelHas nm hEx)
    exact Array.any_eq_true.mpr ⟨i, by simp; omega, by simp [Array.getElem_append_left hi, hEq]⟩
  have hHasAlloc1 : pm1.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hAllocIn; ⟨f, h1, h2⟩)
  have hHasOom1 : pm1.functions.any (·.name == ResidentAllocator.oomTrapName) = true := by
    rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hOomIn; ⟨f, h1, h2⟩)
  have hHasDec1 : pm1.functions.any (·.name == ResidentRelease.decrementOnceName) = true := by
    rw [hFns1, Array.append_assoc]; exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hDecIn; ⟨f, h1, h2⟩)
  -- Steps 2 & 3: `.numericAvailable`, `.bigNumeric`
  obtain ⟨pm2, pm3, hS2, hS3, hFns3, hRt3, hImp3, hMem3, hG3, hIn3, hCD3, hCDe3, hDS3,
      hExpEq3, hExpSub3, hExp17_3⟩ :=
    plan2_step_numeric_bigNumeric pm1 skeletons3 sbFns probe1 hFns1 hSkelEmpty rfl hProbe1No16
      hSbId hMem1 hNoExt1 hFamFns1 hExp15_1 hHasAlloc1 hHasOom1 hHasDec1
  have hBigFacts := plan2BigHelpers_facts
  have hBigNR : ∀ f ∈ plan2BigHelpers.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf x hx =>
    noRuntimeOp_of_bool x (List.all_eq_true.mp (List.all_eq_true.mp hBigFacts.2.2.2.1 f hf) x hx)
  have hBigNC : ∀ f ∈ plan2BigHelpers.toList, NoCacheGlobalAccessInInstrs m3.cacheGlobalCount f.body := fun f hf =>
    noCacheGlobal_of_noGlobalAccess m3.cacheGlobalCount f.body
      (List.all_eq_true.mp hBigFacts.2.2.2.2.1 f hf)
  have hBigFam : ∀ f ∈ plan2BigHelpers.toList, coreFamilyOfName f.name = 16 ∨ coreFamilyOfName f.name = 17 := fun f hf => by
    have hB := of_decide_eq_true (List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.1 f hf)
    omega
  have hFamFns3 : ∀ f ∈ pm3.functions.toList, coreFamilyOfName f.name ≤ 17 := by
    intro f hf; rw [hFns3] at hf
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
    rcases hf with ((hSk | rfl) | hSb) | hBig
    · have := hSkelFam f hSk; omega
    · dsimp only [probe1]; omega
    · have := hSbFam f hSb; omega
    · rcases hBigFam f hBig with h | h <;> omega
  have hHasAlloc3 : pm3.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [hFns3, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hAllocIn; ⟨f, h1, h2⟩)
  -- Step 6: `.floatAvailable`
  have hNoSproj3 : ∀ op ∈ m3.runtimeOperations.toList, ∀ w o k, op ≠ .scalarProj w o k := by
    intro op hop w o k hEq
    rcases hAllOps op hop with h1 | h2 | h3
    · rw [hEq] at h1; simp [rsbRuntimeName?] at h1
    · exact h2.2 w o k hEq
    · rw [hEq] at h3; simp [ResidentLiteral.isStringLiteral] at h3
  obtain ⟨pm4, fltFns, hS6, hFns4, hRt4, hImp4, hMem4, hG4, hIn4, hCD4, hCDe4, hDS4,
      hExpEq4, hExpSub4, hExp18_4, hFltNd, hFltSpec, hFltHas⟩ :=
    plan2_step_float pm3 skeletons3 (sbFns ++ plan2BigHelpers) m3.runtimeOperations hRtNd
      (by rw [hFns3]; simp only [probe1, Array.append_assoc]) hSkelEmpty
      (fun f hf => by
        rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hSb | hBig
        · exact hSbNR f hSb
        · exact hBigNR f hBig)
      (hRt3.trans hRt1) (hImp3.trans (hRt3 ▸ hImp1)) hMem3 hFamFns3 hExp17_3 hHasAlloc3
      (fun op hop => hNoSproj3 op (by rw [hRt3, hRt1, Array.toList_filter, List.mem_filter] at hop; exact hop.1))
  have hFltFam : ∀ f ∈ fltFns.toList, coreFamilyOfName f.name = 18 := fun f hf =>
    let ⟨_, _, _, _, h, _, _⟩ := hFltSpec f hf; h
  have hFltNR : ∀ f ∈ fltFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf =>
    let ⟨_, _, _, _, _, h, _⟩ := hFltSpec f hf; h
  have hFltNC : ∀ f ∈ fltFns.toList, NoCacheGlobalAccessInInstrs pm3.cacheGlobalCount f.body := fun f hf =>
    let ⟨_, _, _, _, _, _, h⟩ := hFltSpec f hf; h
  have hFamFns4 : ∀ f ∈ pm4.functions.toList, coreFamilyOfName f.name ≤ 18 := by
    intro f hf; rw [hFns4] at hf
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
    rcases hf with ((hSk | rfl) | (hSb | hBig)) | hFlt
    · have := hSkelFam f hSk; omega
    · have := hProbeFam0; dsimp only; omega
    · have := hSbFam f hSb; omega
    · rcases hBigFam f hBig with h | h <;> omega
    · have := hFltFam f hFlt; omega
  have hHasAlloc4 : pm4.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [hFns4, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hAllocIn; ⟨f, h1, h2⟩)
  have hHasRec4 : pm4.functions.any (·.name == ResidentAllocator.recycleName) = true := by
    rw [hFns4, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hRecIn; ⟨f, h1, h2⟩)
  have hHasOom4 : pm4.functions.any (·.name == ResidentAllocator.oomTrapName) = true := by
    rw [hFns4, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hOomIn; ⟨f, h1, h2⟩)
  have hHasInc4 : pm4.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true := by
    rw [hFns4, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hIncIn; ⟨f, h1, h2⟩)
  have hHasDec4 : pm4.functions.any (·.name == ResidentRelease.decrementOnceName) = true := by
    rw [hFns4, Array.append_assoc, Array.append_assoc]
    exact hAnyFromSkel _ _ (let ⟨f, h1, h2, _⟩ := hDecIn; ⟨f, h1, h2⟩)
  have hHasBigIn4 : ∀ nm ∈ lcRnumHelperNamesLit, pm4.functions.any (·.name == nm) = true := by
    intro nm hnm
    have hA := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.1 nm hnm
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
    have hMem : plan2BigHelpers[i] ∈ pm4.functions.toList := by
      rw [hFns4]; simp only [Array.toList_append, List.mem_append]
      exact Or.inl (Or.inr (Or.inr (Array.mem_toList_iff.mpr (Array.getElem_mem hi))))
    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
    exact Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEq⟩
  have hHasVN4 : pm4.functions.any (·.name == ResidentNumeric.validateNaturalName) = true :=
    hHasBigIn4 ResidentNumeric.validateNaturalName (by decide +kernel)
  have hHasNL4 : pm4.functions.any (·.name == ResidentNumeric.naturalLowName) = true :=
    hHasBigIn4 ResidentNumeric.naturalLowName (by decide +kernel)
  have hHasNH4 : pm4.functions.any (·.name == ResidentNumeric.naturalHighName) = true :=
    hHasBigIn4 ResidentNumeric.naturalHighName (by decide +kernel)
  -- `pm4.runtimeOperations = m3.runtimeOperations.filter ResidentLiteral.isStringLiteral`
  have hRt4Str : pm4.runtimeOperations = m3.runtimeOperations.filter ResidentLiteral.isStringLiteral := by
    rw [hRt4]; apply Array.ext'; rw [Array.toList_filter, Array.toList_filter]
    have go : ∀ (xs : List RuntimeOp), (∀ op ∈ xs, op ∈ m3.runtimeOperations.toList) →
        xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) =
        xs.filter ResidentLiteral.isStringLiteral := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons a tl ih =>
          intro hSub
          simp only [List.filter_cons]
          have hP : (!(rsbRuntimeName? a).isSome && !(rfRuntimeName? a).isSome) = ResidentLiteral.isStringLiteral a := by
            rcases hAllOps a (hSub a List.mem_cons_self) with h1 | h2 | h3
            · cases a with
              | box sk rk => cases sk <;> cases rk <;> simp [rsbRuntimeName?, ResidentLiteral.isStringLiteral] at h1 ⊢
              | unbox sk => cases sk <;> simp [rsbRuntimeName?, ResidentLiteral.isStringLiteral] at h1 ⊢
              | _ => simp [rsbRuntimeName?] at h1
            · cases a with
              | box sk rk => cases sk <;> cases rk <;> simp [rsbRuntimeName?, rfRuntimeName?, ResidentLiteral.isStringLiteral] at h2 ⊢
              | unbox sk => cases sk <;> simp [rsbRuntimeName?, rfRuntimeName?, ResidentLiteral.isStringLiteral] at h2 ⊢
              | scalarProj w o k => exact absurd rfl (h2.2 w o k)
              | _ => simp [rfRuntimeName?] at h2
            · cases a with
              | literal l r =>
                  simp only [h3.1]
                  cases l <;> simp [rsbRuntimeName?, rfRuntimeName?]
              | _ => simp [ResidentLiteral.isStringLiteral] at h3
          rw [hP, ih fun x hx => hSub x (List.mem_cons_of_mem _ hx)]
    exact go m3.runtimeOperations.toList (fun _ h => h)
  -- Step 16: `.stringLiterals`
  obtain ⟨pm5, strFns, hS16, hFns5, hRt5, hImp5, hMem5, hG5, hIn5, hCD5, hCDe5, hDS5,
      hExpEq5, hExpSub5, hExp19_5, hStrNd, hStrSpec, hStrHas⟩ :=
    plan2_step_stringLiterals pm4 skeletons3 (sbFns ++ plan2BigHelpers ++ fltFns) m3.runtimeOperations hRtNd
      (by rw [hFns4]; simp only [Array.append_assoc]) hSkelEmpty
      (fun f hf => by
        simp only [Array.toList_append, List.mem_append] at hf
        rcases hf with (hSb | hBig) | hFlt
        · exact hSbNR f hSb
        · exact hBigNR f hBig
        · exact hFltNR f hFlt)
      hRt4Str
      (fun op hop => by
        rcases hAllOps op hop with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2.1)
        · exact Or.inr (Or.inr h3))
      hImp4 hMem4 hFamFns4 hExp18_4 hHasAlloc4
  have hStrFam : ∀ f ∈ strFns.toList, coreFamilyOfName f.name = 19 := fun f hf =>
    let ⟨_, _, _, _, _, _, h, _, _⟩ := hStrSpec f hf; h
  have hStrNR : ∀ f ∈ strFns.toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := fun f hf =>
    let ⟨_, _, _, _, _, _, _, h, _⟩ := hStrSpec f hf; h
  have hStrNC : ∀ f ∈ strFns.toList, NoCacheGlobalAccessInInstrs pm4.cacheGlobalCount f.body := fun f hf =>
    let ⟨_, _, _, _, _, _, _, _, h⟩ := hStrSpec f hf; h
  -- Middle no-ops (Steps 4–5 on `pm3`, Steps 7–15 on `pm4`, Step 17 on `pm5`)
  have hCol4 : collectRuntimeOps pm4.functions = pm4.runtimeOperations := by
    rw [hFns4, hRt4]
    let p4Items : List (CallTarget × Nat) :=
      m3.runtimeOperations.toList.zipIdx.map fun p => (match rsbRuntimeName? p.1 with
        | some nm => .declaration nm
        | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)
    have hFilt4 : (p4Items.filterMap fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
        (m3.runtimeOperations.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome)).toList := by
      rw [Array.toList_filter]
      have go : ∀ (xs : List RuntimeOp) (off : Nat),
          ((xs.zipIdx off).map fun p => (match rsbRuntimeName? p.1 with
            | some nm => CallTarget.declaration nm
            | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1, p.2)).filterMap
            (fun p => match p.1 with | .runtime o => some o | .declaration _ => none) =
          xs.filter (fun op => !(rsbRuntimeName? op).isSome && !(rfRuntimeName? op).isSome) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a tl ih =>
            intro off; simp only [List.zipIdx_cons, List.map_cons, List.filter_cons, List.filterMap_cons]
            cases rsbRuntimeName? a with
            | some _ => simp [ih (off + 1)]
            | none =>
                cases rfRuntimeName? a with
                | some _ => simp [ih (off + 1)]
                | none => simp [ih (off + 1)]
      exact go m3.runtimeOperations.toList 0
    rw [Array.append_assoc (xs := skeletons3 ++ _)]
    have hP4 : ({
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := m3.runtimeOperations.toList.zipIdx.map fun p =>
          .block (rlRewriteProbeLabel p.2) [.call (match rsbRuntimeName? p.1 with
            | some nm => .declaration nm
            | none => match rfRuntimeName? p.1 with | some nm => .declaration nm | none => .runtime p.1)] } : Function) =
        { name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
          body := p4Items.map (fun p => .block (rlRewriteProbeLabel p.2) [.call p.1]) } := by
      simp only [p4Items, List.map_map]; rfl
    rw [hP4, collectRuntimeOps_of_probe_and_noRt skeletons3 (sbFns ++ plan2BigHelpers ++ fltFns) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with (hSb | hBig) | hFlt
      · exact hSbNR f hSb
      · exact hBigNR f hBig
      · exact hFltNR f hFlt)]
    rw [collectRuntimeOps_probe_blocks rlRewriteProbeName p4Items (by rw [hFilt4, Array.toList_filter]; exact hRtNd.filter _)]
    rw [hFilt4, Array.toArray_toList]
  have hNoExt3 : ∀ imp ∈ pm3.imports.toList, imp.declaration? = none := by
    intro imp himp; rw [hImp3, hImp1] at himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hNoExt4 : ∀ imp ∈ pm4.imports.toList, imp.declaration? = none := by
    intro imp himp; rw [hImp4] at himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hNoops := plan2_step_noops_mid pm3 pm4 hMem3 hNoExt3 hMem4 hNoExt4 hCol4
    hHasAlloc4 hHasRec4 hHasOom4 hHasInc4 hHasDec4 hHasVN4 hHasNL4 hHasNH4
  have hS17 : rlApplyStep false .fallbacksAvailable pm5 = .ok pm5 := by
    unfold rlApplyStep rlTransform ResidentFallback.internalizeAvailable
    have hF : ResidentFallback.externalDeclarations.filter (fun d => pm5.imports.any (·.declaration? == some d)) = #[] := by
      rw [hImp5]; simp
    simp [hF, pure, Except.pure, Except.mapError]
  have hStepsOk : rlApplySteps false plan2Batch.toList pm0 = .ok pm5 := by
    have hS1' : rlApplyStep false .scalarBoxesAvailable pm0 = .ok pm1 := hS1
    unfold plan2Batch
    simp only [List.toList_toArray, rlApplySteps, List.foldlM_cons, List.foldlM_nil,
      hS1', hS2, hS3, hNoops.1, hNoops.2.1, hS6,
      hNoops.2.2.1, hNoops.2.2.2.1, hNoops.2.2.2.2.1, hNoops.2.2.2.2.2.1,
      hNoops.2.2.2.2.2.2.1, hNoops.2.2.2.2.2.2.2.1, hNoops.2.2.2.2.2.2.2.2.1,
      hNoops.2.2.2.2.2.2.2.2.2.1, hNoops.2.2.2.2.2.2.2.2.2.2.1,
      hS16, hS17, Bind.bind, Except.bind, pure, Except.pure]
  -- Now evaluate `rlApplyPersistentPlan plan2Batch m3` directly
  let newFns : Array Function := sbFns ++ plan2BigHelpers ++ fltFns ++ strFns
  have hPm5Fns : pm5.functions = skeletons3 ++ #[{
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := m3.runtimeOperations.toList.zipIdx.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
          | some nm => .declaration nm | none => .runtime p.1)] }] ++ newFns := by
    rw [hFns5]; simp [newFns, Array.append_assoc]
  have hPlan2Total : ∀ op ∈ m3.runtimeOperations.toList,
      ∃ nm, plan2Lookup m3.runtimeOperations op = some nm ∧
        ∃ fn ∈ newFns.toList, fn.name = nm ∧ fn.signature = op.signature := by
    intro op hop
    unfold plan2Lookup
    cases hRsb : rsbRuntimeName? op with
    | some nm =>
        obtain ⟨fn, hFn, hNm, hSig⟩ := hSbHas op hop nm hRsb
        exact ⟨nm, rfl, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inl (Or.inl hFn)), hNm, hSig⟩
    | none =>
        cases hRf : rfRuntimeName? op with
        | some nm =>
            have hIn3 : op ∈ pm3.runtimeOperations.toList := by
              rw [hRt3, hRt1, Array.toList_filter, List.mem_filter]; exact ⟨hop, by simp [hRsb]⟩
            obtain ⟨fn, hFn, hNm, hSig⟩ := hFltHas op hIn3 nm hRf
            exact ⟨nm, rfl, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inl (Or.inr hFn), hNm, hSig⟩
        | none =>
            have hInS : op ∈ (m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList := by
              rw [← hRt4Str, hRt4, Array.toList_filter, List.mem_filter]
              exact ⟨hop, by simp [hRsb, hRf]⟩
            obtain ⟨fn, hFn, hNm, hSig⟩ := hStrHas op (hRt4Str.symm ▸ hInS)
            have hIdxEq : pm4.runtimeOperations.toList.idxOf op =
                (m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList.idxOf op := by rw [hRt4Str]
            refine ⟨ResidentLiteral.stringName ((m3.runtimeOperations.filter ResidentLiteral.isStringLiteral).toList.idxOf op),
              ?_, fn, by simp only [newFns, Array.toList_append, List.mem_append]; exact Or.inr hFn,
              hIdxEq ▸ hNm, hSig⟩
            have hInS' : op ∈ m3.runtimeOperations ∧ ResidentLiteral.isStringLiteral op = true := by
              simpa [Array.toList_filter] using hInS
            simp [hInS', Array.toList_filter]
  let targets3 : Array CallTarget := m3.runtimeOperations.map CallTarget.runtime
  let probe5Body : List Instruction := m3.runtimeOperations.toList.zipIdx.map fun p =>
    Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
      | some nm => .declaration nm | none => .runtime p.1)]
  let crStep : Std.HashMap CallTarget (List Instruction) → ((CallTarget × Instruction) × Nat) →
      Std.HashMap CallTarget (List Instruction) :=
    fun acc entry => match entry.1.2 with
      | .block _ body =>
          let unchanged := match body with | [.call callee] => callee == entry.1.1 | _ => false
          if unchanged then acc else acc.insert entry.1.1 body
      | _ => acc
  have hZipped3 : ((targets3.zip probe5Body.toArray).zipIdx).toList =
      m3.runtimeOperations.toList.zipIdx.map fun p =>
        ((CallTarget.runtime p.1,
          Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
            | some nm => .declaration nm | none => .runtime p.1)]), p.2) := by
    apply List.ext_getElem (by simp [targets3, probe5Body])
    intro i h1 h2
    have hi : i < m3.runtimeOperations.size := by simp [targets3, probe5Body] at h1; omega
    simp [targets3, probe5Body, hi]
  let callRewrites : Std.HashMap CallTarget (List Instruction) :=
    ((targets3.zip probe5Body.toArray).zipIdx).toList.foldl crStep (∅ : Std.HashMap CallTarget (List Instruction))
  have hCRProps :
      (∀ op ∈ m3.runtimeOperations.toList, ∀ nm, plan2Lookup m3.runtimeOperations op = some nm →
        callRewrites.get? (.runtime op) = some [.call (.declaration nm)]) ∧
      (∀ c, callRewrites.get? (.declaration c) = none) ∧
      (m3.runtimeOperations.isEmpty = false → callRewrites.isEmpty = false) := by
    have hLoop : ∀ (xs : List (RuntimeOp × Nat)) (acc : Std.HashMap CallTarget (List Instruction)),
        (xs.map Prod.fst).Nodup →
        (∀ p ∈ xs, p.1 ∈ m3.runtimeOperations.toList) →
        (∀ c, acc.get? (.declaration c) = none) →
        let m := (xs.map fun p => ((CallTarget.runtime p.1,
          Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
            | some nm => .declaration nm | none => .runtime p.1)]), p.2)).foldl crStep acc
        (∀ p ∈ xs, ∀ nm, plan2Lookup m3.runtimeOperations p.1 = some nm →
          m.get? (.runtime p.1) = some [.call (.declaration nm)]) ∧
        (∀ op, op ∉ xs.map Prod.fst → m.get? (.runtime op) = acc.get? (.runtime op)) ∧
        (∀ c, m.get? (.declaration c) = none) ∧
        (xs ≠ [] → m.isEmpty = false) := by
      intro xs; induction xs with
      | nil =>
          intro acc _ _ hD
          refine ⟨fun _ h => (by cases h), fun _ _ => rfl, hD, fun h => absurd rfl h⟩
      | cons hd tl ih =>
          intro acc hNd hSub hD
          rw [List.map_cons, List.nodup_cons] at hNd
          obtain ⟨nm, hLook, _⟩ := hPlan2Total hd.1 (hSub hd List.mem_cons_self)
          let acc' := acc.insert (.runtime hd.1) [.call (.declaration nm)]
          have hStepEq : crStep acc ((CallTarget.runtime hd.1,
              Instruction.block (rlRewriteProbeLabel hd.2) [.call (match plan2Lookup m3.runtimeOperations hd.1 with
                | some nm => .declaration nm | none => .runtime hd.1)]), hd.2) = acc' := by
            simp only [crStep, hLook, acc']; rfl
          have hD' : ∀ c, acc'.get? (.declaration c) = none := fun c => by
            simp only [acc', Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
            have hNe : (CallTarget.runtime hd.1 == CallTarget.declaration c) = false := rfl
            simp [hNe, ← Std.HashMap.get?_eq_getElem?, hD c]
          obtain ⟨hIn, hOut, hDm, _⟩ := ih acc' hNd.2 (fun p hp => hSub p (List.mem_cons_of_mem _ hp)) hD'
          simp only [List.map_cons, List.foldl_cons, hStepEq]
          refine ⟨?_, ?_, hDm, ?_⟩
          · intro p hp nm' hLook'
            rcases List.mem_cons.mp hp with hEqP | hTl
            · rw [hEqP] at hLook' ⊢
              have hEq : nm' = nm := Option.some.inj (hLook'.symm.trans hLook)
              rw [hOut hd.1 hNd.1, hEq]
              simp [acc', Std.HashMap.get?_eq_getElem?]
            · exact hIn p hTl nm' hLook'
          · intro op hop
            have hNe : op ≠ hd.1 := fun h => hop (h ▸ List.mem_cons_self)
            have hNotTl : op ∉ tl.map Prod.fst := fun h => hop (List.mem_cons_of_mem _ h)
            rw [hOut op hNotTl]
            have hBNe : (CallTarget.runtime hd.1 == CallTarget.runtime op) = false :=
              beq_false_of_ne (fun h => hNe (CallTarget.runtime.inj h).symm)
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
            simp only [acc', Std.HashMap.getElem?_insert, hBNe, Bool.false_eq_true, ↓reduceIte]
          · intro _
            have hHas : ((tl.map fun p => ((CallTarget.runtime p.1,
                Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
                  | some nm => .declaration nm | none => .runtime p.1)]), p.2)).foldl crStep acc').get? (.runtime hd.1) =
                some [.call (.declaration nm)] := by
              rw [hOut hd.1 hNd.1]; simp [acc', Std.HashMap.get?_eq_getElem?]
            cases hE : ((tl.map fun p => ((CallTarget.runtime p.1,
                Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
                  | some nm => .declaration nm | none => .runtime p.1)]), p.2)).foldl crStep acc').isEmpty with
            | false => rfl
            | true =>
                have hNone : ((tl.map fun p => ((CallTarget.runtime p.1,
                    Instruction.block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
                      | some nm => .declaration nm | none => .runtime p.1)]), p.2)).foldl crStep acc')[CallTarget.runtime hd.1]? = none :=
                  Std.HashMap.getElem?_eq_none (Std.HashMap.isEmpty_iff_forall_not_mem.mp hE _)
                rw [← Std.HashMap.get?_eq_getElem?, hHas] at hNone; cases hNone
    have hFstEq : m3.runtimeOperations.toList.zipIdx.map Prod.fst = m3.runtimeOperations.toList := by
      apply List.ext_getElem (by simp); intro i h1 h2; simp
    obtain ⟨hIn, _, hDm, hNE⟩ := hLoop m3.runtimeOperations.toList.zipIdx ∅
      (by rw [hFstEq]; exact hRtNd) (fun p hp => mem_fst_of_mem_zipIdx hp) (fun _ => by simp [Std.HashMap.get?_eq_getElem?])
    refine ⟨?_, ?_, ?_⟩
    · intro op hop nm hLook
      obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hop
      have hMemZ : (op, k) ∈ m3.runtimeOperations.toList.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, by simp [hAt]⟩
      simpa only [callRewrites, hZipped3] using hIn (op, k) hMemZ nm hLook
    · intro c; simpa only [callRewrites, hZipped3] using hDm c
    · intro hNonEmpty
      simp only [callRewrites, hZipped3]
      apply hNE; intro hNil
      have hSz : m3.runtimeOperations.size = 0 := by
        have hL := congrArg List.length hNil
        rw [List.length_zipIdx, Array.length_toList, List.length_nil] at hL; exact hL
      simp [Array.isEmpty, hSz] at hNonEmpty
  obtain ⟨hCRRt, hCRDecl, hCRNonEmpty⟩ := hCRProps
  -- `rlAvailableCallSiteRewrites plan2Batch m3 = #[]`
  have hNoExtDecl3 : m3.imports.filterMap (·.declaration?) = #[] := by
    rw [Array.filterMap_eq_empty_iff]; intro imp himp
    rw [hImps] at himp; obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt]; simp [runtimeImport, Import.declaration?]
  have hAvailCS : rlAvailableCallSiteRewrites plan2Batch m3 = #[] := by
    unfold rlAvailableCallSiteRewrites
    rw [hNoExtDecl3, Array.filter_eq_empty_iff]
    intro rw_ hrw
    have hD := List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp plan2Batch_callSiteRewrites_all_decl |> fun h =>
      List.all_eq_true.mpr fun x hx => h x (Array.mem_toList_iff.mp hx)) rw_ (Array.mem_toList_iff.mpr hrw)
    cases hT : rw_.target with
    | declaration d => simp
    | runtime op => rw [hT] at hD; cases hD
  have hValCS : ResidentCallSite.validateRewrites #[] m3 = .ok () := by
    unfold ResidentCallSite.validateRewrites
    simp [← Array.forIn_toList, Bind.bind, Except.bind, pure, Except.pure]
  -- `rewriteFunctionBatch` maps every `f ∈ m3.functions` via `Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)`
  let plan : rlRewritePlan := rlRewritePlanMk callRewrites #[]
  have hRewBatchInstrs : ∀ (xs : List Instruction),
      (∀ op, (∃ x ∈ xs, HasRuntimeOpInstr op x) → op ∈ m3.runtimeOperations.toList) →
      rlRewriteInstructionsBatch plan xs = xs.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) := by
    intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro hOps; cases xs with
        | nil => rw [rlRewriteInstructionsBatch]; rfl
        | cons hd tl =>
            rw [rlRewriteInstructionsBatch, List.flatMap_cons, List.map_cons]
            have hTl := ih (sizeOf tl) (by simp +arith) tl rfl (fun op ⟨x, hx, hX⟩ => hOps op ⟨x, List.mem_cons_of_mem _ hx, hX⟩)
            rw [← rlRewriteInstructionsBatch, hTl]
            cases hd with
            | call tgt =>
                cases tgt with
                | declaration c =>
                    have hN : callRewrites.getD (.declaration c) [.call (.declaration c)] = [.call (.declaration c)] := by
                      rw [Std.HashMap.getD_eq_getD_getElem?]
                      have hG : callRewrites[CallTarget.declaration c]? = none := by
                        rw [← Std.HashMap.get?_eq_getElem?]; exact hCRDecl c
                      simp [hG]
                    simp [rlRewriteInstructionBatch, plan, hN, Instruction.mapCalls]
                | runtime op =>
                    have hIn := hOps op ⟨.call (.runtime op), List.mem_cons_self, by simp [HasRuntimeOpInstr]⟩
                    obtain ⟨nm, hLook, _⟩ := hPlan2Total op hIn
                    have hS : callRewrites.getD (.runtime op) [.call (.runtime op)] = [.call (.declaration nm)] := by
                      rw [Std.HashMap.getD_eq_getD_getElem?]
                      have hG : callRewrites[CallTarget.runtime op]? = some [.call (.declaration nm)] := by
                        rw [← Std.HashMap.get?_eq_getElem?]; exact hCRRt op hIn nm hLook
                      simp [hG]
                    simp [rlRewriteInstructionBatch, plan, hS, Instruction.mapCalls, hLook]
            | block lbl b =>
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hOps op ⟨.block lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
                simp [rlRewriteInstructionBatch, Instruction.mapCalls, hB]
            | loop lbl b =>
                have hB := ih (sizeOf b) (by simp +arith) b rfl
                  (fun op ⟨x, hx, hX⟩ => hOps op ⟨.loop lbl b, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact ⟨x, hx, hX⟩⟩)
                simp [rlRewriteInstructionBatch, Instruction.mapCalls, hB]
            | ifElse t e =>
                have hT := ih (sizeOf t) (by simp +arith) t rfl
                  (fun op ⟨x, hx, hX⟩ => hOps op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inl ⟨x, hx, hX⟩⟩)
                have hE := ih (sizeOf e) (by simp +arith) e rfl
                  (fun op ⟨x, hx, hX⟩ => hOps op ⟨.ifElse t e, List.mem_cons_self, by simp only [HasRuntimeOpInstr]; exact Or.inr ⟨x, hx, hX⟩⟩)
                simp [rlRewriteInstructionBatch, Instruction.mapCalls, hT, hE]
            | _ => simp [rlRewriteInstructionBatch, Instruction.mapCalls]
  have hRewFn : ∀ f ∈ m3.functions.toList,
      rlRewriteFunctionBatch plan f = .ok { f with body := f.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) } := by
    intro f hf
    unfold rlRewriteFunctionBatch
    have hRefId : ResidentCallSite.refineFunctionLocals #[] f = f := refineFunctionLocals_empty_gen f
    have hResId : ResidentCallSite.reserveLocals #[] f = .ok f :=
      rcsReserveLocals_id_of_no_call #[] f (fun r hr => by cases hr)
    simp only [plan, hRefId, hResId, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    have hOpsF : ∀ op, (∃ x ∈ f.body, HasRuntimeOpInstr op x) → op ∈ m3.runtimeOperations.toList := by
      intro op ⟨x, hx, hX⟩
      exact Array.mem_toList_iff.mpr ((hM3Cover op).mp (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨f, hf, x, hx, hX⟩)))
    by_cases hE : callRewrites.isEmpty = true
    · simp only [hE, ↓reduceIte]
      have hRtEmpty : m3.runtimeOperations.isEmpty = true := by
        cases hR : m3.runtimeOperations.isEmpty with
        | true => rfl
        | false => rw [hCRNonEmpty hR] at hE; cases hE
      have hNR : ∀ x ∈ f.body, NoRuntimeOpInstr x := by
        intro x hx; apply noRuntimeOp_of_forall_not_hasRuntimeOp x
        intro op hOp
        have hIn := hOpsF op ⟨x, hx, hOp⟩
        have hSz : m3.runtimeOperations.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hRtEmpty
        have hNil : m3.runtimeOperations.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hSz)
        rw [hNil] at hIn; cases hIn
      have hB : f.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) = f.body :=
        noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) f.body hNR
      cases f; simp [hB]
    · have hEF : callRewrites.isEmpty = false := Bool.eq_false_iff.mpr hE
      simp only [hEF, Bool.false_eq_true, ↓reduceIte]
      rw [hRewBatchInstrs f.body hOpsF]
  let rewFns3 : Array Function :=
    m3.functions.map fun f => { f with body := f.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) }
  have hMapMRew : m3.functions.mapM (rlRewriteFunctionBatch plan) = .ok rewFns3 := by
    rw [Array.mapM_eq_mapM_toList]
    have go : ∀ (ls : List Function), (∀ f ∈ ls, f ∈ m3.functions.toList) →
        ls.mapM (rlRewriteFunctionBatch plan) =
          .ok (ls.map fun f => { f with body := f.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) }) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hSub
          rw [List.mapM_cons, hRewFn hd (hSub hd List.mem_cons_self),
            ih (fun x hx => hSub x (List.mem_cons_of_mem _ hx))]
          rfl
    rw [go m3.functions.toList (fun _ h => h)]
    simp [rewFns3, ← Array.toList_map, Functor.map, Except.map]
  -- Every function in `rewFns3 ++ newFns` has `NoRuntimeOpInstr`!
  have hAllNR4 : ∀ f ∈ (rewFns3 ++ newFns).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
    intro f hf
    rw [Array.toList_append, List.mem_append] at hf
    rcases hf with hRew | hNew
    · rw [Array.toList_map] at hRew
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      exact noRuntimeOp_mapCalls_of_covered (plan2Lookup m3.runtimeOperations) g.body fun op ⟨x, hx, hX⟩ => by
        have hIn := Array.mem_toList_iff.mpr ((hM3Cover op).mp (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
        obtain ⟨nm, hLook, _⟩ := hPlan2Total op hIn
        rw [hLook]; rfl
    · simp only [newFns, Array.toList_append, List.mem_append] at hNew
      rcases hNew with ((hSb | hBig) | hFlt) | hStr
      · exact hSbNR f hSb
      · exact hBigNR f hBig
      · exact hFltNR f hFlt
      · exact hStrNR f hStr
  have hCol4Empty : collectRuntimeOps (rewFns3 ++ newFns) = #[] :=
    collectRuntimeOps_empty_of_noRuntimeOp (rewFns3 ++ newFns) hAllNR4
  let m4 : Fir.Wasm.Module := {
    pm5 with
    functions := rewFns3 ++ newFns
    imports := #[]
    runtimeOperations := #[] }
  -- Prove `rlApplyPersistentPlan plan2Batch m3 = .ok m4`
  have hPlan2Ok : rlApplyPersistentPlan plan2Batch m3 = .ok m4 := by
    unfold rlApplyPersistentPlan
    have hNonEmpty : plan2Batch.isEmpty = false := rfl
    have hNoProbeAny : m3.functions.any (·.name == rlRewriteProbeName) = false := by
      cases hA : m3.functions.any (·.name == rlRewriteProbeName) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq) (hNoProbe m3.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))
    have hExtEmpty : ((m3.imports.filterMap (·.declaration?)).filter fun name => !m3.functions.any (·.name == name)) = #[] := by
      rw [hNoExtDecl3]; rfl
    have hPrefixLe : (m3.functions.map fun f => { f with body := [] }).size + 1 ≤ pm5.functions.size := by
      rw [hPm5Fns]; simp [skeletons3]
    let probe5Fn : Function := {
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := m3.runtimeOperations.toList.zipIdx.map fun p =>
          .block (rlRewriteProbeLabel p.2) [.call (match plan2Lookup m3.runtimeOperations p.1 with
            | some nm => .declaration nm | none => .runtime p.1)] }
    have hForInRange : ∀ {ε : Type} (n : Nat) (step : Nat → PUnit → Except ε (ForInStep PUnit)),
        (∀ i, i < n → step i PUnit.unit = .ok (.yield PUnit.unit)) →
        forIn [:n] PUnit.unit step = .ok PUnit.unit := by
      intro ε n step hStep
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      have go : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) → forIn xs PUnit.unit step = .ok PUnit.unit := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons a tl ih =>
            intro hxs
            simp only [List.forIn_cons, hStep a (hxs a List.mem_cons_self), Bind.bind, Except.bind]
            exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      exact go (List.range' 0 ((n - 0 + 1 - 1) / 1) 1) fun i hi => by rw [List.mem_range'] at hi; omega
    have hForInArr : ∀ {α β ε : Type} (xs : Array α) (init : β)
        (step : α → β → Except ε (ForInStep β)) (f : β → α → β),
        (∀ a ∈ xs.toList, ∀ b, step a b = .ok (.yield (f b a))) →
        forIn xs init step = .ok (xs.toList.foldl f init) := by
      intro α β ε xs init step f hStep
      rw [← Array.forIn_toList]
      have go : ∀ (ls : List α) (acc : β), (∀ a ∈ ls, ∀ b, step a b = .ok (.yield (f b a))) →
          forIn ls acc step = .ok (ls.foldl f acc) := by
        intro ls; induction ls with
        | nil => intro acc _; rfl
        | cons a tl ih =>
            intro acc hS
            simp only [List.forIn_cons, hS a List.mem_cons_self acc, Bind.bind, Except.bind, List.foldl_cons]
            exact ih _ fun x hx => hS x (List.mem_cons_of_mem _ hx)
      exact go xs.toList init hStep
    have hProbeAt : pm5.functions[(m3.functions.map fun f => { f with body := [] }).size]! = probe5Fn := by
      have h2 : skeletons3.size < pm5.functions.size := by rw [hPm5Fns]; simp; omega
      change pm5.functions[skeletons3.size]! = probe5Fn
      rw [getElem!_pos pm5.functions skeletons3.size h2]
      have hEqEl : pm5.functions[skeletons3.size]'h2 =
          (skeletons3 ++ #[probe5Fn] ++ newFns)[skeletons3.size]'(by simp; omega) :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem h2, hPm5Fns, Array.getElem?_eq_getElem (by simp; omega)])
      rw [hEqEl, Array.getElem_append_left (by simp), Array.getElem_append_right (Nat.le_refl _)]
      simp
    have hExtract : pm5.functions.extract (m3.functions.size + 1) pm5.functions.size = newFns := by
      have hSz3 : skeletons3.size = m3.functions.size := by simp [skeletons3]
      rw [← hSz3]
      apply Array.ext (by simp [hPm5Fns, skeletons3])
      intro i h1 h2
      have hi : i < newFns.size := by simpa [hPm5Fns, skeletons3] using h1
      have hPm5Fns' : pm5.functions = skeletons3 ++ #[probe5Fn] ++ newFns := hPm5Fns
      simp only [Array.getElem_extract, hPm5Fns',
        Array.getElem_append_right (by simp : (skeletons3 ++ #[probe5Fn]).size ≤ skeletons3.size + 1 + i)]
      simp
    have hProbe0Eq : ({
        name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
        body := (m3.runtimeOperations.map CallTarget.runtime).toList.zipIdx.map fun p =>
          .block (rlRewriteProbeLabel p.2) [.call p.1] } : Function) = probe0 := by
      simp only [probe0]; congr 1
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hNoProbeAny, hExtEmpty,
      Array.map_empty, Array.append_empty, Bind.bind, Except.bind, pure, Except.pure, hProbe0Eq]
    have hStepsOk' : rlApplySteps false plan2Batch.toList { m3 with functions := skeletons3.push probe0 } = .ok pm5 := hStepsOk
    rw [hStepsOk']; dsimp only
    simp only [hPrefixLe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    rw [hForInRange _ _ (fun k hK => by
      have hK' : k < skeletons3.size := hK
      have hK2 : k < pm5.functions.size := by rw [hPm5Fns]; simp; omega
      have hAt : pm5.functions[k]! = (m3.functions.map fun (f : Function) => { f with body := [] })[k]! := by
        change pm5.functions[k]! = skeletons3[k]!
        rw [getElem!_pos pm5.functions k hK2, getElem!_pos skeletons3 k hK']
        have hEqEl : pm5.functions[k]'hK2 = (skeletons3 ++ #[probe5Fn] ++ newFns)[k]'(by simp; omega) :=
          Option.some.inj (by rw [← Array.getElem?_eq_getElem hK2, hPm5Fns, Array.getElem?_eq_getElem (by simp; omega)])
        rw [hEqEl, Array.getElem_append_left (by simp; omega), Array.getElem_append_left hK']
      have hBodyE : ((m3.functions.map fun (f : Function) => { f with body := [] })[k]!).body.isEmpty = true := by
        change (skeletons3[k]!).body.isEmpty = true
        rw [getElem!_pos skeletons3 k hK']; simp [skeletons3]
      simp only [hAt, hBodyE, beq_self_eq_true, Bool.and_self, ↓reduceIte])]
    rw [hProbeAt]; dsimp only
    simp only [probe5Fn, Array.size_map, List.length_map, List.length_zipIdx, Array.length_toList,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [hForInArr _ _ _ crStep (fun a ha b => by
      have ha' : a ∈ ((targets3.zip probe5Body.toArray).zipIdx).toList := ha
      rw [hZipped3] at ha'
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha'
      simp only [crStep, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
      by_cases hU : ((match plan2Lookup m3.runtimeOperations p.1 with
          | some nm => CallTarget.declaration nm | none => CallTarget.runtime p.1) == CallTarget.runtime p.1) = true
      · simp [hU]
      · simp [hU])]
    dsimp only
    rw [hAvailCS, hValCS]
    simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure, hExtract]
    have hMapMRew' : m3.functions.mapM (rlRewriteFunctionBatch plan) = .ok rewFns3 := hMapMRew
    rw [hMapMRew']
    simp only [hCol4Empty, hImp5, Array.filter_empty, Array.mapIdx_empty, Array.append_empty,
      Bind.bind, Except.bind, pure, Except.pure, m4]
  -- Now prove `validateModule m4 = .ok ()`, `CacheGlobalsBacked m4`, and remaining metadata!
  have hM4G : m4.globals = m3.globals := by simp [m4, hG5, hG4, hG3, hG1, pm0]
  have hM4In : m4.initializers = m3.initializers := by simp [m4, hIn5, hIn4, hIn3, hIn1, pm0]
  have hM4CD : m4.closureDispatch = m3.closureDispatch := by simp [m4, hCD5, hCD4, hCD3, hCD1, pm0]
  have hM4CDe : m4.closureDescriptors = m3.closureDescriptors := by simp [m4, hCDe5, hCDe4, hCDe3, hCDe1, pm0]
  have hM4DS : m4.dataSegments = m3.dataSegments := by simp [m4, hDS5, hDS4, hDS3, hDS1, pm0]
  have hM4Mem : m4.memory = some ResidentRuntime.residentMemory := hMem5
  have hNewFnsNd : (newFns.map (·.name)).toList.Nodup := by
    have hBigNd : (plan2BigHelpers.map (·.name)).toList.Nodup := hBigFacts.2.2.2.2.2.1
    have hDisj : ∀ (a b : Array Function),
        (∀ x ∈ a.toList, ∀ y ∈ b.toList, x.name ≠ y.name) →
        ∀ x ∈ (a.map (·.name)).toList, ∀ y ∈ (b.map (·.name)).toList, x ≠ y := by
      intro a b h x hx y hy
      rw [Array.toList_map] at hx hy
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
      exact h f hf g hg
    have h12 : ((sbFns ++ plan2BigHelpers).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      exact ⟨hSbNd, hBigNd, hDisj sbFns plan2BigHelpers fun f hf g hg hEq => by
        have h15 := hSbFam f hf; rcases hBigFam g hg with h | h <;> rw [← hEq, h15] at h <;> omega⟩
    have h123 : ((sbFns ++ plan2BigHelpers ++ fltFns).map (·.name)).toList.Nodup := by
      rw [Array.map_append, Array.toList_append, List.nodup_append]
      exact ⟨h12, hFltNd, hDisj (sbFns ++ plan2BigHelpers) fltFns fun f hf g hg hEq => by
        have h18 := hFltFam g hg
        rw [Array.toList_append, List.mem_append] at hf
        rcases hf with hSb | hBig
        · have h15 := hSbFam f hSb; rw [hEq, h18] at h15; omega
        · rcases hBigFam f hBig with h | h <;> rw [hEq, h18] at h <;> omega⟩
    show ((sbFns ++ plan2BigHelpers ++ fltFns ++ strFns).map (·.name)).toList.Nodup
    rw [Array.map_append, Array.toList_append, List.nodup_append]
    exact ⟨h123, hStrNd, hDisj (sbFns ++ plan2BigHelpers ++ fltFns) strFns fun f hf g hg hEq => by
      have h19 := hStrFam g hg
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with (hSb | hBig) | hFlt
      · have h15 := hSbFam f hSb; rw [hEq, h19] at h15; omega
      · rcases hBigFam f hBig with h | h <;> rw [hEq, h19] at h <;> omega
      · have h18 := hFltFam f hFlt; rw [hEq, h19] at h18; omega⟩
  have hM4FnNd : (m4.functions.map (·.name)).toList.Nodup := by
    have hRewNames : (rewFns3.map (·.name)).toList = (m3.functions.map (·.name)).toList := by
      simp [rewFns3, Array.toList_map, List.map_map, Function.comp_def]
    simp only [m4, Array.map_append, Array.toList_append, List.nodup_append, hRewNames]
    refine ⟨hM3FnNd, hNewFnsNd, fun x hx y hy hEq => ?_⟩
    rw [Array.toList_map] at hx hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    have h14 := hFamFns f hf
    simp only [newFns, Array.toList_append, List.mem_append] at hg
    rcases hg with ((hSb | hBig) | hFlt) | hStr
    · have h15 := hSbFam g hSb; rw [hEq, h15] at h14; omega
    · rcases hBigFam g hBig with h | h <;> rw [hEq, h] at h14 <;> omega
    · have h18 := hFltFam g hFlt; rw [hEq, h18] at h14; omega
    · have h19 := hStrFam g hStr; rw [hEq, h19] at h14; omega
  have ⟨_, hM4IdxDecl, hM4CallEq⟩ := checkIndex_eq_of_runtimeImports m4 (by simp [m4]) hM4FnNd
  have hM3DeclSig : ∀ fn ∈ m3.functions.toList,
      m3.checkIndex.callSignature? (.declaration fn.name) = some fn.signature :=
    declSig_of_mem_nodup m3 hM3IdxDecl hM3FnNd
  have hM4DeclOfMem : ∀ fn ∈ m4.functions.toList,
      m4.checkIndex.callSignature? (.declaration fn.name) = some fn.signature :=
    declSig_of_mem_nodup m4 hM4IdxDecl hM4FnNd
  have hM4DeclOfM3 : ∀ c s, m3.checkIndex.callSignature? (.declaration c) = some s →
      m4.checkIndex.callSignature? (.declaration c) = some s := by
    intro c s hc
    rw [hM3IdxDecl] at hc
    cases hF : m3.functions.find? (·.name == c) with
    | none => rw [hF] at hc; cases hc
    | some fn =>
        rw [hF] at hc; simp only [Option.map_some, Option.some.injEq] at hc
        rw [← Array.find?_toList] at hF
        have hMem := List.mem_of_find?_eq_some hF
        have hNmEq : fn.name = c := beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == c) hF)
        have hMem4 : { fn with body := fn.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) } ∈ m4.functions.toList := by
          simp only [m4, Array.toList_append, List.mem_append]
          exact Or.inl (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hMem, rfl⟩)
        have hD := hM4DeclOfMem _ hMem4
        rw [← hc]; simpa [hNmEq, Function.signature] using hD
  have hM4AllocSig : m4.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some (ResidentAllocator.allocateFunction 0).signature := by
    obtain ⟨af, hAf, hNm, hSig⟩ := hAllocIn
    have hD3 := hM3DeclSig af hAf; rw [hNm, hSig] at hD3
    exact hM4DeclOfM3 _ _ hD3
  have hM4OomSig : m4.checkIndex.callSignature? (.declaration ResidentAllocator.oomTrapName) =
      some (ResidentAllocator.oomTrapFunction 0).signature := by
    obtain ⟨of_, hOf, hNm, hSig⟩ := hOomIn
    have hD3 := hM3DeclSig of_ hOf; rw [hNm, hSig] at hD3
    exact hM4DeclOfM3 _ _ hD3
  have hM4DecSig : m4.checkIndex.callSignature? (.declaration ResidentRelease.decrementOnceName) =
      some decOnceStub.signature := by
    obtain ⟨df, hDf, hNm, hSig⟩ := hDecIn
    have hD3 := hM3DeclSig df hDf; rw [hNm, hSig] at hD3
    have hSigDec : ({ params := #[.tobject, .uint32], results := #[] } : Signature) = decOnceStub.signature := by
      simp [decOnceStub, Function.signature]
    rw [hSigDec] at hD3
    exact hM4DeclOfM3 _ _ hD3
  have hAddNd : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name),
      acc.toList.Nodup → (xs.foldl (fun es x => Fir.Wasm.addUnique es (g x)) acc).toList.Nodup := by
    intro α xs g; induction xs with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        unfold Fir.Wasm.addUnique; split
        · exact h
        · rename_i hNC
          rw [Array.toList_push, List.nodup_append]
          refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy hEq => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; subst hEq
          exact hNC (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hx))
  have hAddMem : ∀ {α : Type} (xs : List α) (g : α → Name) (acc : Array Name) (x : Name),
      x ∈ (xs.foldl (fun es a => Fir.Wasm.addUnique es (g a)) acc).toList →
      x ∈ acc.toList ∨ x ∈ xs.map g := by
    intro α xs g; induction xs with
    | nil => intro acc x hx; exact Or.inl hx
    | cons hd tl ih =>
        intro acc x hx; rw [List.foldl_cons] at hx
        rcases ih _ x hx with hA | hT
        · unfold Fir.Wasm.addUnique at hA; split at hA
          · exact Or.inl hA
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hA
            rcases hA with hA | rfl
            · exact Or.inl hA
            · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hT)
  have hM4ExpsNd : m4.exports.toList.Nodup := by
    have hM3ExpsNd : m3.exports.toList.Nodup := firstDuplicateIndexed?_none_nodup _ hFacts3.exportsNodup
    have hE1 : pm1.exports.toList.Nodup := by
      rw [hExpEq1, ← Array.foldl_toList]; exact hAddNd sbFns.toList Function.name m3.exports hM3ExpsNd
    have hE3 : pm3.exports.toList.Nodup := by
      rw [hExpEq3, ← Array.foldl_toList, ← Array.foldl_toList]
      exact hAddNd ResidentBigNumeric.helperNames.toList id _
        (hAddNd ResidentNumeric.helperNames.toList id pm1.exports hE1)
    have hE4 : pm4.exports.toList.Nodup := by
      rw [hExpEq4, ← Array.foldl_toList]; exact hAddNd fltFns.toList Function.name pm3.exports hE3
    show pm5.exports.toList.Nodup
    rw [hExpEq5, ← Array.foldl_toList]; exact hAddNd strFns.toList Function.name pm4.exports hE4
  have hM4ExpsInFns : ∀ e ∈ m4.exports.toList, e ∈ (m4.functions.map (·.name)).toList := by
    intro e he
    have hIn5 : e ∈ pm5.exports.toList := he
    rw [hExpEq5, ← Array.foldl_toList] at hIn5
    have hOfFn : ∀ fn ∈ m4.functions.toList, fn.name = e → e ∈ (m4.functions.map (·.name)).toList :=
      fun fn hFn hNm => by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hFn, hNm⟩
    rcases hAddMem strFns.toList Function.name pm4.exports e hIn5 with hIn4 | hInStr
    · rw [hExpEq4, ← Array.foldl_toList] at hIn4
      rcases hAddMem fltFns.toList Function.name pm3.exports e hIn4 with hIn3 | hInFlt
      · rw [hExpEq3, ← Array.foldl_toList, ← Array.foldl_toList] at hIn3
        rcases hAddMem ResidentBigNumeric.helperNames.toList id _ e hIn3 with hIn2 | hInRbn
        · rcases hAddMem ResidentNumeric.helperNames.toList id pm1.exports e hIn2 with hIn1 | hInRnum
          · rw [hExpEq1, ← Array.foldl_toList] at hIn1
            rcases hAddMem sbFns.toList Function.name m3.exports e hIn1 with hIn0 | hInSb
            · have hInM3 := hFacts3.exportsInFns e hIn0
              rw [Array.toList_map] at hInM3
              obtain ⟨fn, hFn, hNm⟩ := List.mem_map.mp hInM3
              exact hOfFn { fn with body := fn.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) }
                (by simp only [m4, Array.toList_append, List.mem_append]
                    exact Or.inl (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hFn, rfl⟩)) hNm
            · obtain ⟨fn, hFn, hNm⟩ := List.mem_map.mp hInSb
              exact hOfFn fn (by simp only [m4, newFns, Array.toList_append, List.mem_append]; exact Or.inr (Or.inl (Or.inl (Or.inl hFn)))) hNm
          · rw [List.map_id] at hInRnum
            have hLit : e ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hInRnum
            have hA := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.1 e hLit
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            exact hOfFn plan2BigHelpers[i] (by
              simp only [m4, newFns, Array.toList_append, List.mem_append]
              exact Or.inr (Or.inl (Or.inl (Or.inr (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))))) (beq_iff_eq.mp hEq)
        · rw [List.map_id] at hInRbn
          have hLit : e ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hInRbn
          have hA := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.2.1 e hLit
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact hOfFn plan2BigHelpers[i] (by
            simp only [m4, newFns, Array.toList_append, List.mem_append]
            exact Or.inr (Or.inl (Or.inl (Or.inr (Array.mem_toList_iff.mpr (Array.getElem_mem hi)))))) (beq_iff_eq.mp hEq)
      · obtain ⟨fn, hFn, hNm⟩ := List.mem_map.mp hInFlt
        exact hOfFn fn (by simp only [m4, newFns, Array.toList_append, List.mem_append]; exact Or.inr (Or.inl (Or.inr hFn))) hNm
    · obtain ⟨fn, hFn, hNm⟩ := List.mem_map.mp hInStr
      exact hOfFn fn (by simp only [m4, newFns, Array.toList_append, List.mem_append]; exact Or.inr (Or.inr hFn)) hNm
  have hM4Shape : validateModuleShapeWithIndex m4.checkIndex m4 = .ok () := by
    apply (moduleShapeFacts_iff m4).mpr
    refine ⟨firstDuplicateIndexed?_none_of_nodup_poly _ hM4FnNd,
      hM4CD.symm ▸ hFacts3.closureDispatchNodup,
      hM4CDe.symm ▸ hFacts3.closureDescriptorsNodup,
      (by simp [m4]),
      (by simp [m4, hCol4Empty, runtimeOperationsCover]),
      (by simp only [m4]; rfl),
      (by simp only [m4]; rfl),
      (by simp [m4, firstDuplicateIndexed?]),
      (by simp [m4, firstDuplicateIndexed?]),
      firstDuplicateIndexed?_none_of_nodup_poly _ (by
        have hEq : (m4.imports.filterMap (·.declaration?) ++ m4.functions.map (·.name)).toList =
            (m4.functions.map (·.name)).toList := by simp [m4]
        rw [hEq]; exact hM4FnNd),
      firstDuplicateIndexed?_none_of_nodup_poly _ hM4ExpsNd,
      hM4ExpsInFns,
      (by intro hN; rw [hM4Mem] at hN; cases hN),
      ?_,
      hM4In.symm ▸ hFacts3.initializersNodup,
      ?_,
      hM4G.symm ▸ hFacts3.globalsValid⟩
    · intro mem hMemM
      rw [hM4Mem] at hMemM; injection hMemM with hEq; subst hEq
      obtain ⟨hMin, hMax, hM3ExpNoMem, hDS⟩ := hFacts3.memValid ResidentRuntime.residentMemory hMem
      refine ⟨hMin, hMax, ?_, fun seg hseg => hDS seg (hM4DS ▸ hseg)⟩
      intro memExp hME
      have hME' : memExp = "memory" := by
        unfold ResidentRuntime.residentMemory at hME; injection hME with h; exact h.symm
      subst hME'
      cases hA : m4.exports.any (·.toString == "memory") with
      | false => rfl
      | true =>
          obtain ⟨idx, hIdx, hEqS⟩ := Array.any_eq_true.mp hA
          let e0 := m4.exports[idx]
          have hStr : e0.toString = "memory" := beq_iff_eq.mp hEqS
          have hIn5 : e0 ∈ pm5.exports.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hIdx)
          rw [hExpEq5, ← Array.foldl_toList] at hIn5
          rcases hAddMem strFns.toList Function.name pm4.exports e0 hIn5 with hIn4 | hInStr
          · rw [hExpEq4, ← Array.foldl_toList] at hIn4
            rcases hAddMem fltFns.toList Function.name pm3.exports e0 hIn4 with hIn3 | hInFlt
            · rw [hExpEq3, ← Array.foldl_toList, ← Array.foldl_toList] at hIn3
              rcases hAddMem ResidentBigNumeric.helperNames.toList id _ e0 hIn3 with hIn2 | hInRbn
              · rcases hAddMem ResidentNumeric.helperNames.toList id pm1.exports e0 hIn2 with hIn1 | hInRnum
                · rw [hExpEq1, ← Array.foldl_toList] at hIn1
                  rcases hAddMem sbFns.toList Function.name m3.exports e0 hIn1 with hIn0 | hInSb
                  · have hF3 := hM3ExpNoMem "memory" rfl
                    obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hIn0)
                    have hT : m3.exports.any (·.toString == "memory") = true :=
                      Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEqS⟩
                    rw [hT] at hF3; cases hF3
                  · obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hInSb
                    obtain ⟨_, _, _, _, hFam⟩ := hSbSpec f hf
                    exact False.elim (coreFamilyOfName_ne_memory (by rw [← hNm]; omega) hStr)
                · rw [List.map_id] at hInRnum
                  have hLit : e0 ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hInRnum
                  have hFam16 : coreFamilyOfName e0 = 16 :=
                    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
                      (lcRnumHelperNamesLit.all fun n => decide (coreFamilyOfName n = 16)) = true) _ hLit)
                  exact False.elim (coreFamilyOfName_ne_memory (by omega) hStr)
              · rw [List.map_id] at hInRbn
                have hLit : e0 ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hInRbn
                have hFam17 : coreFamilyOfName e0 = 17 :=
                  of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
                    (lcRbnHelperNamesLit.all fun n => decide (coreFamilyOfName n = 17)) = true) _ hLit)
                exact False.elim (coreFamilyOfName_ne_memory (by omega) hStr)
            · obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hInFlt
              obtain ⟨_, _, _, _, hFam, _, _⟩ := hFltSpec f hf
              exact False.elim (coreFamilyOfName_ne_memory (by rw [← hNm]; omega) hStr)
          · obtain ⟨f, hf, hNm⟩ := List.mem_map.mp hInStr
            obtain ⟨_, _, _, _, _, _, hFam, _, _⟩ := hStrSpec f hf
            exact False.elim (coreFamilyOfName_ne_memory (by rw [← hNm]; omega) hStr)
    · intro init hInit
      obtain ⟨sig, hS, hP, hR⟩ := hFacts3.initializersValid init (hM4In ▸ hInit)
      exact ⟨sig, hM4DeclOfM3 init sig hS, hP, hR⟩
  have hM4FnsValid : ∀ fn ∈ m4.functions.toList, validateFunctionWithIndex m4.checkIndex m4 fn = .ok () := by
    intro fn hfn
    change fn ∈ (rewFns3 ++ newFns).toList at hfn
    rw [Array.toList_append, List.mem_append] at hfn
    rcases hfn with hRew | hNew
    · rw [Array.toList_map] at hRew
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      have hGVal : validateFunctionWithIndex m3.checkIndex m3 g = .ok () :=
        validateFunction_ok_of_validateModule m3 g hVal hg
      apply validateFunction_runtimeCallMap (plan2Lookup m3.runtimeOperations)
        (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations))
        (instruction_mapCalls_isRuntimeCallMap _) m3 m4 g
        (fun _ => by simp [hM4Mem])
        (fun idx k hk => by
          have hGKEq : m4.globalKinds = m3.globalKinds := by
            unfold Module.globalKinds Module.cacheGlobalKinds
            rw [hM4In, hM4G]; congr 1
            have hGo : ∀ (xs : List Name) (acc : Array AbiKind),
                (∀ init ∈ xs, init ∈ m3.initializers.toList) →
                xs.foldl (fun kinds name => match m4.callSignature? (.declaration name) with
                  | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
                  | none => kinds) acc =
                xs.foldl (fun kinds name => match m3.callSignature? (.declaration name) with
                  | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
                  | none => kinds) acc := by
              intro xs; induction xs with
              | nil => intro acc _; rfl
              | cons init tl ih =>
                  intro acc hSub
                  obtain ⟨sig, hS, _, _⟩ := hFacts3.initializersValid init (hSub init List.mem_cons_self)
                  have hC3 : m3.callSignature? (.declaration init) = some sig := by rw [hM3CallEq, hS]
                  have hC4 : m4.callSignature? (.declaration init) = some sig := by rw [hM4CallEq, hM4DeclOfM3 init sig hS]
                  simp only [List.foldl_cons, hC3, hC4]
                  exact ih _ fun x hx => hSub x (List.mem_cons_of_mem _ hx)
            rw [← Array.foldl_toList, ← Array.foldl_toList]
            exact hGo m3.initializers.toList #[] (fun _ h => h)
          rw [hGKEq]; exact hk)
        hM4DeclOfM3
        (fun op s ⟨x, hx, hX⟩ hNone _ => by
          have hIn := Array.mem_toList_iff.mpr ((hM3Cover op).mp (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
          obtain ⟨nm, hLook, _⟩ := hPlan2Total op hIn
          rw [hLook] at hNone; cases hNone)
        (fun op nm s ⟨x, hx, hX⟩ hLook hRtSig => by
          have hIn := Array.mem_toList_iff.mpr ((hM3Cover op).mp (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
          obtain ⟨nm', hLook', f', hF', hNm', hSig'⟩ := hPlan2Total op hIn
          have hNmEq : nm' = nm := Option.some.inj (hLook'.symm.trans hLook)
          rw [hM3IdxRt] at hRtSig; simp only [hIn, ↓reduceIte, Option.some.injEq] at hRtSig
          have hD := hM4DeclOfMem f' (by simp only [m4, Array.toList_append, List.mem_append]; exact Or.inr hF')
          rw [hNm', hNmEq, hSig', hRtSig] at hD; exact hD)
        hGVal
    · simp only [newFns, Array.toList_append, List.mem_append] at hNew
      rcases hNew with ((hSb | hBig) | hFlt) | hStr
      · obtain ⟨op, _, _, hFnOk, _⟩ := hSbSpec fn hSb
        exact validateFunction_scalarBox m4 op fn (by simp [hM4Mem]) hM4AllocSig hFnOk
      · exact validateFunction_plan2BigHelper m4 fn hBig (by simp [hM4Mem]) hM4AllocSig hM4OomSig hM4DecSig
          (fun f hf => hM4DeclOfMem f (by simp only [m4, newFns, Array.toList_append, List.mem_append]; exact Or.inr (Or.inl (Or.inl (Or.inr hf)))))
      · obtain ⟨op, hop, _, hFnOk, _, _, _⟩ := hFltSpec fn hFlt
        have hInAll : op ∈ m3.runtimeOperations.toList := by
          rw [hRt3, hRt1, Array.toList_filter, List.mem_filter] at hop; exact hop.1
        exact validateFunction_floatBoxUnbox m4 op fn (by simp [hM4Mem]) hM4AllocSig (hNoSproj3 op hInAll) hFnOk
      · obtain ⟨ord, op, _, _, hFnOk, _, _, _, _⟩ := hStrSpec fn hStr
        exact validateFunction_literal m4 ord op fn (by simp [hM4Mem]) hM4AllocSig hFnOk
  have hM4InitValid : m4.lazyCacheInitializersValid = true := by
    have hM3InitValid : m3.lazyCacheInitializersValid = true := by
      have h := hParts3.2.1; unfold validateLazyCacheInitializers at h
      cases hV : m3.lazyCacheInitializersValid with
      | true => rfl
      | false => simp [hV] at h
    unfold Module.lazyCacheInitializersValid at hM3InitValid ⊢
    rw [hM4In]
    simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hM3InitValid ⊢
    refine ⟨hM3InitValid.1, fun init hInit => ?_⟩
    obtain ⟨sig, hS, hP, hR⟩ := hFacts3.initializersValid init (Array.mem_toList_iff.mpr hInit)
    have hCall4 : m4.callSignature? (.declaration init) = some sig := by
      rw [hM4CallEq, hM4DeclOfM3 init sig hS]
    simp [hCall4, hP, hR]
  have hM4Val : validateModule m4 = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hM4Shape]
    have hInitOk : validateLazyCacheInitializers m4 = .ok () := by
      unfold validateLazyCacheInitializers; simp [hM4InitValid, pure, Except.pure]
    rw [hInitOk]; dsimp only
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex m4.checkIndex m4 fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex m4.checkIndex m4 fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX; induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
    simpa [Array.forM, Array.foldlM_toList] using hGo m4.functions.toList hM4FnsValid
  have hM4Cache : CacheGlobalsBacked m4 := by
    intro fn hfn
    have hCG4 : m4.cacheGlobalCount = m3.cacheGlobalCount := by simp [Module.cacheGlobalCount, hM4In]
    have hfnL : fn ∈ (rewFns3 ++ newFns).toList := Array.mem_toList_iff.mpr hfn
    rw [Array.toList_append, List.mem_append] at hfnL
    rcases hfnL with hRew | hNew
    · rw [Array.toList_map] at hRew
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      exact cacheGlobalBacked_map_runtimeCallMap (plan2Lookup m3.runtimeOperations)
        (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations))
        (instruction_mapCalls_isRuntimeCallMap _) m3 m4 g.name
        (functionCalls g [])
        (functionCalls { g with body := g.body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) } [])
        g.body hM4In
        (fun c hc => mem_foldl_instructionCalls_of_runtimeCallMap _ _ (instruction_mapCalls_isRuntimeCallMap _) g.body c hc)
        (hCache g (Array.mem_toList_iff.mp hg))
    · apply cacheGlobalBacked_of_noCacheGlobal m4 fn.name (functionCalls fn []) fn.body
      rw [hCG4]
      simp only [newFns, Array.toList_append, List.mem_append] at hNew
      rcases hNew with ((hSb | hBig) | hFlt) | hStr
      · exact hSbNC fn hSb
      · exact hBigNC fn hBig
      · have hCG3 : pm3.cacheGlobalCount = m3.cacheGlobalCount := by simp [Module.cacheGlobalCount, hIn3, hIn1]
        rw [← hCG3]; exact hFltNC fn hFlt
      · have hCG4' : pm4.cacheGlobalCount = m3.cacheGlobalCount := by simp [Module.cacheGlobalCount, hIn4, hIn3, hIn1]
        rw [← hCG4']; exact hStrNC fn hStr
  refine ⟨m4, hPlan2Ok, hM4Val, hM4Cache, hM4Mem, rfl, rfl, hM4G, hM4In, hM4CD, hM4CDe, hM4DS,
    by simp [m4, rewFns3], ?_, ?_, ?_, ?_, hExp19_5⟩
  · intro i h1 h2
    have hIRew : i < rewFns3.size := by simpa [rewFns3] using h1
    have hAt : m4.functions[i] = { m3.functions[i] with
        body := m3.functions[i].body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) } := by
      simp only [m4, Array.getElem_append_left hIRew, rewFns3, Array.getElem_map]
    refine ⟨by rw [hAt], by rw [hAt]; rfl, fun hNR => ?_⟩
    rw [hAt]
    have hB : m3.functions[i].body.map (Instruction.mapCalls id (plan2Lookup m3.runtimeOperations)) = m3.functions[i].body :=
      noRuntimeOp_map_runtimeCallMap_id _ _ (instruction_mapCalls_isRuntimeCallMap _) _ hNR
    generalize m3.functions[i] = fi at hB ⊢
    cases fi; simp only [hB]
  · intro i h1 h2
    have hGe : rewFns3.size ≤ i := by simpa [rewFns3] using h1
    have hAt : m4.functions[i] = newFns[i - rewFns3.size]'(by simp [m4] at h2; omega) := by
      simp only [m4, Array.getElem_append_right hGe]
    have hMem : m4.functions[i] ∈ newFns.toList := by
      rw [hAt]; exact Array.getElem_mem_toList (by simp [m4] at h2; omega)
    simp only [newFns, Array.toList_append, List.mem_append] at hMem
    rcases hMem with ((hSb | hBig) | hFlt) | hStr
    · have := hSbFam _ hSb; omega
    · rcases hBigFam _ hBig with h | h <;> omega
    · have := hFltFam _ hFlt; omega
    · have := hStrFam _ hStr; omega
  · intro e he
    exact hExpSub5 e (hExpSub4 e (hExpSub3 e (hExpSub1 e he)))
  · intro fn hfn
    have hfnL : fn ∈ (rewFns3 ++ newFns).toList := hfn
    rw [Array.toList_append, List.mem_append] at hfnL
    rcases hfnL with hRew | hNew
    · rw [Array.toList_map] at hRew; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hRew
      have := hFamFns g hg; dsimp only; omega
    · simp only [newFns, Array.toList_append, List.mem_append] at hNew
      rcases hNew with ((hSb | hBig) | hFlt) | hStr
      · have := hSbFam fn hSb; omega
      · rcases hBigFam fn hBig with h | h <;> omega
      · have := hFltFam fn hFlt; omega
      · have := hStrFam fn hStr; omega

/-! ### Phase D: Helper Tail Calls, Dead-Code Pruning, Full `linkModule`, and `ResidentPanicReport.link` -/

section PhaseDAliases

namespace Internal

open Lean Elab Command in
local elab "open_priv_d " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.containsDirectSelfTailCall as tcContainsDirectSelf
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.instructionContainsDirectSelfTailCall as tcInstrContainsDirectSelf
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstructions as tcRewriteInstrs
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstruction as tcRewriteInstr
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.restartInstructions as tcRestartInstrs
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.parameterAssignments as tcParamAssigns
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.localInitializations as tcLocalInits
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.zeroValue as tcZeroValue
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.freshLoopLabel as tcFreshLoopLabel
open_priv_d Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.functionBodyFallsThrough as tcBodyFallsThrough
open_priv_d Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.validatePolicy as rlValidatePolicy
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.routeOne as ceRouteOne
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.freshEvaluator as ceFreshEvaluator
open_priv_d Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.singletonResult? as ceSingletonResult?
open_priv_d Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rfb_and_rarr_ext_eval as lcRfbAndRarrExtEval

end Internal

end PhaseDAliases

theorem noGlobalAccess_tcZeroValue (k : AbiKind) :
    (tcZeroValue k).all noGlobalAccessBool = true := by
  cases k <;> (unfold tcZeroValue; decide +kernel)

theorem noRuntimeOp_tcZeroValue (k : AbiKind) :
    (tcZeroValue k).all noRuntimeOpBool = true := by
  cases k <;> (unfold tcZeroValue; decide +kernel)

theorem tcRestartInstrs_noGlobal_noRt (fn : Function) (lbl : FVarId) :
    (∀ x ∈ tcRestartInstrs fn lbl, noGlobalAccessBool x = true) ∧
    (∀ x ∈ tcRestartInstrs fn lbl, NoRuntimeOpInstr x) := by
  have hPA : ∀ x ∈ tcParamAssigns fn, noGlobalAccessBool x = true ∧ NoRuntimeOpInstr x := by
    intro x hx; unfold tcParamAssigns at hx
    obtain ⟨⟨v, _⟩, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨by simp [noGlobalAccessBool], by simp [NoRuntimeOpInstr]⟩
  have hLI : ∀ x ∈ tcLocalInits fn, noGlobalAccessBool x = true ∧ NoRuntimeOpInstr x := by
    intro x hx; unfold tcLocalInits at hx; dsimp only at hx
    obtain ⟨⟨v, k⟩, _, hIn⟩ := List.mem_flatMap.mp hx
    split at hIn
    · rw [List.mem_append, List.mem_singleton] at hIn
      rcases hIn with hZ | rfl
      · exact ⟨List.all_eq_true.mp (noGlobalAccess_tcZeroValue k) x hZ,
          noRuntimeOp_of_bool x (List.all_eq_true.mp (noRuntimeOp_tcZeroValue k) x hZ)⟩
      · exact ⟨by simp [noGlobalAccessBool], by simp [NoRuntimeOpInstr]⟩
    · cases hIn
  constructor <;> (
    intro x hx
    unfold tcRestartInstrs at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | h2) | rfl)
  · exact (hPA x h1).1
  · exact (hLI x h2).1
  · simp [noGlobalAccessBool]
  · exact (hPA x h1).2
  · exact (hLI x h2).2
  · simp [NoRuntimeOpInstr]

theorem instructionCalls_mono (acc : List Name) (i : Instruction) (c : Name)
    (h : c ∈ acc) : c ∈ instructionCalls acc i := by
  induction hSz : sizeOf i using Nat.strongRecOn generalizing i acc with
  | _ sz ih =>
      subst hSz
      have hList : ∀ (xs : List Instruction) (s : List Name),
          (∀ y ∈ xs, sizeOf y < sizeOf i) → c ∈ s → c ∈ xs.foldl instructionCalls s := by
        intro xs; induction xs with
        | nil => intro _ _ hs; exact hs
        | cons u vs ihL =>
            intro s hLt hs; rw [List.foldl_cons]
            exact ihL _ (fun y hy => hLt y (List.mem_cons_of_mem _ hy))
              (ih (sizeOf u) (hLt u List.mem_cons_self) s u hs rfl)
      cases i with
      | call t =>
          cases t with
          | declaration _ => unfold instructionCalls; exact List.mem_cons_of_mem _ h
          | runtime _ => unfold instructionCalls; exact h
      | block _ b =>
          unfold instructionCalls
          exact hList b acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h
      | loop _ b =>
          unfold instructionCalls
          exact hList b acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h
      | ifElse t e =>
          unfold instructionCalls
          exact hList e (t.foldl instructionCalls acc)
            (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega)
            (hList t acc (fun y hy => by have := List.sizeOf_lt_of_mem hy; simp +arith; omega) h)
      | _ => unfold instructionCalls; exact h

theorem tcContainsDirectSelf_false_of_no_self_call
    (fn : Function) (xs : List Instruction) :
    (∀ acc, fn.name ∉ xs.foldl instructionCalls acc → fn.name ∉ acc →
      tcContainsDirectSelf fn xs = false) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc hNot hNotAcc
      have hSub : ∀ (ys : List Instruction) (a : List Name),
          fn.name ∉ ys.foldl instructionCalls a → fn.name ∉ a := by
        intro ys; induction ys with
        | nil => intro a h; exact h
        | cons b tl ihY =>
            intro a h; rw [List.foldl_cons] at h
            have hA := ihY _ h
            intro hIn; exact hA (instructionCalls_mono a b fn.name hIn)
      have hInstrFalse : ∀ (i : Instruction) (a : List Name),
          sizeOf i < sizeOf xs → fn.name ∉ instructionCalls a i → fn.name ∉ a →
          tcInstrContainsDirectSelf fn i = false := by
        intro i a hLt hNi hNa
        cases i with
        | block lbl b =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            exact ih (sizeOf b) (by simp +arith at hLt ⊢; omega) b rfl a hNi hNa
        | loop lbl b =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            exact ih (sizeOf b) (by simp +arith at hLt ⊢; omega) b rfl a hNi hNa
        | ifElse t e =>
            unfold tcInstrContainsDirectSelf; unfold instructionCalls at hNi
            have hNt : fn.name ∉ t.foldl instructionCalls a := fun h => hNi (by
              have hMono : ∀ (ls : List Instruction) (s : List Name), fn.name ∈ s → fn.name ∈ ls.foldl instructionCalls s := by
                intro ls; induction ls with | nil => intro _ h; exact h | cons u vs ihM => intro s hs; exact ihM _ (instructionCalls_mono s u _ hs)
              exact hMono e _ h)
            have hHt := ih (sizeOf t) (by simp +arith at hLt ⊢; omega) t rfl a hNt hNa
            have hHe := ih (sizeOf e) (by simp +arith at hLt ⊢; omega) e rfl (t.foldl instructionCalls a) hNi hNt
            simp [hHt, hHe]
        | _ => rfl
      cases xs with
      | nil => rfl
      | cons hd tl =>
          have hNotHead : fn.name ∉ instructionCalls acc hd := by
            rw [List.foldl_cons] at hNot; exact hSub tl _ hNot
          have hRest : tcContainsDirectSelf fn tl = false :=
            ih (sizeOf tl) (by simp +arith) tl rfl (instructionCalls acc hd) (by rwa [← List.foldl_cons]) hNotHead
          have hHdF : tcInstrContainsDirectSelf fn hd = false :=
            hInstrFalse hd acc (by simp +arith) hNotHead hNotAcc
          cases hd with
          | call t =>
              cases t with
              | runtime _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
              | declaration callee =>
                  have hNe : callee ≠ fn.name := by
                    intro hEq; subst hEq; apply hNotHead
                    unfold instructionCalls; exact List.mem_cons_self
                  have hBNe : (callee == fn.name) = false := beq_false_of_ne hNe
                  cases tl with
                  | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil => rw [tcContainsDirectSelf]; exact hBNe
                          | cons _ _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                      | localSet r1 =>
                          cases tl1 with
                          | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil => rw [tcContainsDirectSelf]; simp [hBNe]
                                          | cons _ _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                                      | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                              | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
                      | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]
          | _ => rw [tcContainsDirectSelf] <;> simp [hHdF, hRest]

theorem tailCall_rewriteFunction_eq_self_of_no_self_call
    (fn : Function) (hNoSelf : fn.name ∉ functionCalls fn []) :
    (TailCall.rewriteFunction fn).1 = fn := by
  unfold TailCall.rewriteFunction
  have hF : tcContainsDirectSelf fn fn.body = false :=
    tcContainsDirectSelf_false_of_no_self_call fn fn.body [] hNoSelf (by simp)
  simp [hF]

theorem foldl_instructionCalls_normRemap (g : Nat → Nat) (xs : List Instruction) :
    ∀ acc, (normRemapInstrs g xs).foldl instructionCalls acc = xs.foldl instructionCalls acc := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro acc
      cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [normRemapInstrs, List.foldl_cons]
          have hHd : instructionCalls acc (normRemapInstr g hd) = instructionCalls acc hd := by
            cases hd with
            | call _ => rfl
            | block _ b =>
                simp only [normRemapInstr, instructionCalls]
                exact ih (sizeOf b) (by simp +arith) b rfl acc
            | loop _ b =>
                simp only [normRemapInstr, instructionCalls]
                exact ih (sizeOf b) (by simp +arith) b rfl acc
            | ifElse t e =>
                simp only [normRemapInstr, instructionCalls]
                rw [ih (sizeOf t) (by simp +arith) t rfl acc,
                    ih (sizeOf e) (by simp +arith) e rfl _]
            | _ => simp [normRemapInstr, instructionCalls]
          rw [hHd]
          exact ih (sizeOf tl) (by simp +arith) tl rfl _

theorem functionCalls_of_normRemap_eq
    (f : Nat → Nat) (xs ys : List Instruction)
    (hNorm : normRemapInstrs id ys = normRemapInstrs f xs) :
    ∀ acc, ys.foldl instructionCalls acc = xs.foldl instructionCalls acc := by
  intro acc
  rw [← foldl_instructionCalls_normRemap id ys acc, hNorm, foldl_instructionCalls_normRemap f xs acc]

theorem allocator_tailCall_eq_self (frontIdx floorIdx : Nat) :
    (TailCall.rewriteFunction (ResidentAllocator.frontierFunction frontIdx)).1 =
      ResidentAllocator.frontierFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.setFrontierFunction frontIdx)).1 =
      ResidentAllocator.setFrontierFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.allocateFunction frontIdx)).1 =
      ResidentAllocator.allocateFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.recycleFunction frontIdx)).1 =
      ResidentAllocator.recycleFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.oomTrapFunction frontIdx)).1 =
      ResidentAllocator.oomTrapFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.rewindFunction frontIdx)).1 =
      ResidentAllocator.rewindFunction frontIdx ∧
    (TailCall.rewriteFunction (ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx)).1 =
      ResidentAllocator.cacheAwareRewindFunction frontIdx floorIdx := by
  have hOf0 : ∀ (f0 f : Function) (g : Nat → Nat),
      f.name = f0.name →
      normRemapInstrs id f.body = normRemapInstrs g f0.body →
      decide (f0.name ∉ functionCalls f0 []) = true →
      (TailCall.rewriteFunction f).1 = f := by
    intro f0 f g hNm hNorm hDec
    apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls; rw [hNm, functionCalls_of_normRemap_eq g f0.body f.body hNorm []]
    exact of_decide_eq_true hDec
  refine ⟨
    hOf0 (ResidentAllocator.frontierFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.setFrontierFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.allocateFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.recycleFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.oomTrapFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.rewindFunction 0) _ (fun _ => frontIdx) rfl rfl (by decide +kernel),
    hOf0 (ResidentAllocator.cacheAwareRewindFunction 0 1) _ (fun k => if k == 0 then frontIdx else floorIdx) rfl rfl (by decide +kernel)⟩

theorem panicReport_tailCall_eq_self (desc : ResidentPanicReport.Descriptor) :
    (TailCall.rewriteFunction (ResidentPanicReport.appendFunction desc)).1 =
      ResidentPanicReport.appendFunction desc ∧
    (TailCall.rewriteFunction (ResidentPanicReport.resetFunction desc)).1 =
      ResidentPanicReport.resetFunction desc := by
  constructor
  · apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls
    have hNorm : normRemapInstrs id (ResidentPanicReport.appendFunction desc).body =
        normRemapInstrs id (ResidentPanicReport.appendFunction floorReportDescriptor).body := rfl
    rw [functionCalls_of_normRemap_eq id _ _ hNorm []]
    exact of_decide_eq_true (by decide +kernel :
      decide (ResidentPanicReport.appendName ∉ functionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) []) = true)
  · apply tailCall_rewriteFunction_eq_self_of_no_self_call
    unfold functionCalls
    have hNorm : normRemapInstrs id (ResidentPanicReport.resetFunction desc).body =
        normRemapInstrs id (ResidentPanicReport.resetFunction floorReportDescriptor).body := rfl
    rw [functionCalls_of_normRemap_eq id _ _ hNorm []]
    exact of_decide_eq_true (by decide +kernel :
      decide (ResidentPanicReport.resetName ∉ functionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) []) = true)

theorem tcRewriteInstr_eq_match (fn : Function) (lbl : FVarId) (rst : List Instruction) :
    ∀ i : Instruction,
      tcRewriteInstr fn lbl rst i =
        match i with
        | .block l b =>
            let (b', c) := tcRewriteInstrs fn lbl rst b
            (.block l b', c)
        | .loop l b =>
            let (b', c) := tcRewriteInstrs fn lbl rst b
            (.loop l b', c)
        | .ifElse t e =>
            let (t', tc) := tcRewriteInstrs fn lbl rst t
            let (e', ec) := tcRewriteInstrs fn lbl rst e
            (.ifElse t' e', tc + ec)
        | other => (other, 0) := by
  intro i; cases i with
  | block _ _ => rw [tcRewriteInstr]
  | loop _ _ => rw [tcRewriteInstr]
  | ifElse _ _ => rw [tcRewriteInstr]
  | _ => rw [tcRewriteInstr] <;> simp

theorem tcRewriteInstrs_eq_match (fn : Function) (lbl : FVarId) (rst : List Instruction) :
    ∀ xs : List Instruction,
      tcRewriteInstrs fn lbl rst xs =
        match xs with
        | [.call (.declaration callee), .ret] =>
            if callee == fn.name then (rst, 1) else ([.call (.declaration callee), .ret], 0)
        | [.call (.declaration callee), .localSet result, .localGet returned, .ret] =>
            if callee == fn.name && (result.name == returned.name) && fn.results.size == 1 then
              (rst, 1)
            else
              ([.call (.declaration callee), .localSet result, .localGet returned, .ret], 0)
        | i :: rest =>
            let (i', ic) := tcRewriteInstr fn lbl rst i
            let (r', rc) := tcRewriteInstrs fn lbl rst rest
            (i' :: r', ic + rc)
        | [] => ([], 0) := by
  intro xs; cases xs with
  | nil => rw [tcRewriteInstrs]
  | cons a rest =>
      cases a with
      | call t =>
          cases t with
          | runtime _ => rw [tcRewriteInstrs] <;> simp
          | declaration c =>
              cases rest with
              | nil => rw [tcRewriteInstrs] <;> simp
              | cons b rest' =>
                  cases b with
                  | ret =>
                      cases rest' with
                      | nil => rw [tcRewriteInstrs]
                      | cons _ _ => rw [tcRewriteInstrs] <;> simp
                  | localSet r =>
                      cases rest' with
                      | nil => rw [tcRewriteInstrs] <;> simp
                      | cons x xs' =>
                          cases x with
                          | localGet r' =>
                              cases xs' with
                              | nil => rw [tcRewriteInstrs] <;> simp
                              | cons y ys' =>
                                  cases y with
                                  | ret =>
                                      cases ys' with
                                      | nil => rw [tcRewriteInstrs]; rfl
                                      | cons _ _ => rw [tcRewriteInstrs] <;> simp
                                  | _ => rw [tcRewriteInstrs] <;> simp
                          | _ => rw [tcRewriteInstrs] <;> simp
                  | _ => rw [tcRewriteInstrs] <;> simp
      | _ => rw [tcRewriteInstrs] <;> simp

theorem tcRewriteInstrs_preserves_noRt
    (fn : Function) (lbl : FVarId) (xs : List Instruction) :
    (∀ x ∈ xs, NoRuntimeOpInstr x) →
    ∀ y ∈ (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1, NoRuntimeOpInstr y := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hNR
      have hRestNR := (tcRestartInstrs_noGlobal_noRt fn lbl).2
      cases xs with
      | nil => intro y hy; rw [tcRewriteInstrs_eq_match] at hy; cases hy
      | cons hd tl =>
          have hSplit : ∀ (i : Instruction) (rest : List Instruction),
              sizeOf (i :: rest) = sizeOf (hd :: tl) →
              (∀ x ∈ i :: rest, NoRuntimeOpInstr x) →
              ∀ y ∈ (tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
                (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1, NoRuntimeOpInstr y := by
            intro i rest hEq hAll y hy
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · have hHi := hAll i List.mem_cons_self
              cases i with
              | block l b =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  intro z hz; exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hHi z hz
              | loop l b =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  intro z hz; exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hHi z hz
              | ifElse t e =>
                  rw [tcRewriteInstr_eq_match]; simp only [NoRuntimeOpInstr] at hHi ⊢
                  exact ⟨fun z hz => ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl hHi.1 z hz,
                    fun z hz => ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl hHi.2 z hz⟩
              | _ => rw [tcRewriteInstr_eq_match]; exact hHi
            · exact ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl
                (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) y hy
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact absurd (hNR _ List.mem_cons_self) (by simp [NoRuntimeOpInstr])
              | declaration callee =>
                  cases tl with
                  | nil => exact hSplit _ _ rfl hNR
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hC : (callee == fn.name) = true
                              · simp only [hC, ↓reduceIte]; exact hRestNR
                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]; exact hNR
                          | cons _ _ => exact hSplit _ _ rfl hNR
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hSplit _ _ rfl hNR
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hSplit _ _ rfl hNR
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hC : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hC, ↓reduceIte]; exact hRestNR
                                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]; exact hNR
                                          | cons _ _ => exact hSplit _ _ rfl hNR
                                      | _ => exact hSplit _ _ rfl hNR
                              | _ => exact hSplit _ _ rfl hNR
                      | _ => exact hSplit _ _ rfl hNR
          | _ => exact hSplit _ _ rfl hNR

theorem tailCall_preserves_noRuntimeOp (fn : Function)
    (hNR : ∀ x ∈ fn.body, NoRuntimeOpInstr x) :
    ∀ x ∈ (TailCall.rewriteFunction fn).1.body, NoRuntimeOpInstr x := by
  unfold TailCall.rewriteFunction
  split
  · exact hNR
  · intro x hx
    simp only [List.mem_singleton] at hx; subst hx
    simp only [NoRuntimeOpInstr]
    intro y hy
    split at hy
    · rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact tcRewriteInstrs_preserves_noRt fn _ fn.body hNR y hy
      · simp [NoRuntimeOpInstr]
    · exact tcRewriteInstrs_preserves_noRt fn _ fn.body hNR y hy

theorem tcRewriteInstrs_preserves_nonSelfCalls
    (fn : Function) (lbl : FVarId) (xs : List Instruction) :
    ∀ (c : Name), c ≠ fn.name →
    ∀ acc1 acc2, (∀ x, x ∈ acc1 → x ≠ fn.name → x ∈ acc2) →
    c ∈ xs.foldl instructionCalls acc1 →
    c ∈ (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1.foldl instructionCalls acc2 := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro c hNe acc1 acc2 hSub hIn
      have hMonoAcc : ∀ (ls : List Instruction) (s : List Name),
          c ∈ s → c ∈ ls.foldl instructionCalls s := by
        intro ls; induction ls with | nil => intro _ h; exact h | cons u vs ihM => intro s hs; exact ihM _ (instructionCalls_mono s u _ hs)
      have hStepRec : ∀ (i : Instruction) (rest : List Instruction),
          sizeOf (i :: rest) = sizeOf xs →
          c ∈ (i :: rest).foldl instructionCalls acc1 →
          c ∈ ((tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
            (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1).foldl instructionCalls acc2 := by
        intro i rest hEq hInL
        rw [List.foldl_cons] at hInL ⊢
        apply ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl c hNe
          (instructionCalls acc1 i) (instructionCalls acc2 (tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1)
          (fun x hx hXNe => by
            cases i with
            | call t =>
                rw [tcRewriteInstr_eq_match]; cases t with
                | runtime _ => unfold instructionCalls at hx ⊢; exact hSub x hx hXNe
                | declaration d =>
                    unfold instructionCalls at hx ⊢; rw [List.mem_cons] at hx ⊢
                    rcases hx with rfl | hx
                    · exact Or.inl rfl
                    · exact Or.inr (hSub x hx hXNe)
            | block l b =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl x hXNe acc1 acc2 hSub hx
            | loop l b =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl x hXNe acc1 acc2 hSub hx
            | ifElse t e =>
                rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢
                exact ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl x hXNe
                  (t.foldl instructionCalls acc1) _
                  (fun y hy hYNe => ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl y hYNe acc1 acc2 hSub hy) hx
            | _ => rw [tcRewriteInstr_eq_match]; unfold instructionCalls at hx ⊢; exact hSub x hx hXNe)
          hInL
      cases xs with
      | nil => rw [tcRewriteInstrs_eq_match]; exact hSub c hIn hNe
      | cons hd tl =>
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact hStepRec _ _ rfl hIn
              | declaration callee =>
                  cases tl with
                  | nil => exact hStepRec _ _ rfl hIn
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hEq : (callee == fn.name) = true
                              · simp only [hEq, ↓reduceIte]
                                have hCalEq := beq_iff_eq.mp hEq
                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn
                                rcases hIn with rfl | hIn
                                · exact absurd hCalEq hNe
                                · exact hMonoAcc _ _ (hSub c hIn hNe)
                              · simp only [Bool.eq_false_iff.mpr hEq, Bool.false_eq_true, ↓reduceIte]
                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn ⊢
                                rcases hIn with rfl | hIn
                                · exact Or.inl rfl
                                · exact Or.inr (hSub c hIn hNe)
                          | cons _ _ => exact hStepRec _ _ rfl hIn
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hStepRec _ _ rfl hIn
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hStepRec _ _ rfl hIn
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hCond : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hCond, ↓reduceIte]
                                                have hCalEq : callee = fn.name := by
                                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond; exact hCond.1.1
                                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn
                                                rcases hIn with rfl | hIn
                                                · exact absurd hCalEq hNe
                                                · exact hMonoAcc _ _ (hSub c hIn hNe)
                                              · simp only [Bool.eq_false_iff.mpr hCond, Bool.false_eq_true, ↓reduceIte]
                                                simp only [List.foldl_cons, List.foldl_nil, instructionCalls, List.mem_cons] at hIn ⊢
                                                rcases hIn with rfl | hIn
                                                · exact Or.inl rfl
                                                · exact Or.inr (hSub c hIn hNe)
                                          | cons _ _ => exact hStepRec _ _ rfl hIn
                                      | _ => exact hStepRec _ _ rfl hIn
                              | _ => exact hStepRec _ _ rfl hIn
                      | _ => exact hStepRec _ _ rfl hIn
          | _ => exact hStepRec _ _ rfl hIn

theorem tcRewriteInstrs_preserves_cacheGlobalBacked
    (m : Fir.Wasm.Module) (fn : Function) (lbl : FVarId) (calls1 calls2 : List Name)
    (hCalls : ∀ c ∈ calls1, c ≠ fn.name → c ∈ calls2)
    (xs : List Instruction) :
    CacheGlobalIndicesBackedInInstrs m fn.name calls1 xs →
    CacheGlobalIndicesBackedInInstrs m fn.name calls2
      (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) xs).1 := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; intro hB
      have hRestBacked : CacheGlobalIndicesBackedInInstrs m fn.name calls2 (tcRestartInstrs fn lbl) :=
        cacheGlobalBacked_of_noCacheGlobal m fn.name calls2 _
          (noCacheGlobal_of_noGlobalAccess m.cacheGlobalCount _ (List.all_eq_true.mpr (tcRestartInstrs_noGlobal_noRt fn lbl).1))
      have hMonoItem : ∀ (g : Nat),
          (g < m.cacheGlobalCount → ∃ nm, m.initializers[g / 2]? = some nm ∧ (fn.name = nm ∨ nm ∈ calls1)) →
          (g < m.cacheGlobalCount → ∃ nm, m.initializers[g / 2]? = some nm ∧ (fn.name = nm ∨ nm ∈ calls2)) := by
        intro g h hg; obtain ⟨nm, hI, hOr⟩ := h hg
        refine ⟨nm, hI, ?_⟩
        rcases hOr with rfl | hC
        · exact Or.inl rfl
        · by_cases hEq : fn.name = nm
          · exact Or.inl hEq
          · exact Or.inr (hCalls nm hC (Ne.symm hEq))
      have hStepRec : ∀ (i : Instruction) (rest : List Instruction),
          sizeOf (i :: rest) = sizeOf xs →
          CacheGlobalIndicesBackedInInstrs m fn.name calls1 (i :: rest) →
          CacheGlobalIndicesBackedInInstrs m fn.name calls2
            ((tcRewriteInstr fn lbl (tcRestartInstrs fn lbl) i).1 ::
              (tcRewriteInstrs fn lbl (tcRestartInstrs fn lbl) rest).1) := by
        intro i rest hEq hAll
        unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
        refine ⟨?_, ih (sizeOf rest) (by simp +arith at hEq ⊢; omega) rest rfl hAll.2⟩
        cases i with
        | globalGet g k => rw [tcRewriteInstr_eq_match]; exact hMonoItem g hAll.1
        | globalSet g k => rw [tcRewriteInstr_eq_match]; exact hMonoItem g hAll.1
        | block l b =>
            rw [tcRewriteInstr_eq_match]
            exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hAll.1
        | loop l b =>
            rw [tcRewriteInstr_eq_match]
            exact ih (sizeOf b) (by simp +arith at hEq ⊢; omega) b rfl hAll.1
        | ifElse t e =>
            rw [tcRewriteInstr_eq_match]
            exact ⟨ih (sizeOf t) (by simp +arith at hEq ⊢; omega) t rfl hAll.1.1,
              ih (sizeOf e) (by simp +arith at hEq ⊢; omega) e rfl hAll.1.2⟩
        | _ => rw [tcRewriteInstr_eq_match]; trivial
      cases xs with
      | nil => rw [tcRewriteInstrs_eq_match]; simp [CacheGlobalIndicesBackedInInstrs]
      | cons hd tl =>
          rw [tcRewriteInstrs_eq_match]
          cases hd with
          | call t =>
              cases t with
              | runtime _ => exact hStepRec _ _ rfl hB
              | declaration callee =>
                  cases tl with
                  | nil => exact hStepRec _ _ rfl hB
                  | cons i1 tl1 =>
                      cases i1 with
                      | ret =>
                          cases tl1 with
                          | nil =>
                              by_cases hC : (callee == fn.name) = true
                              · simp only [hC, ↓reduceIte]; exact hRestBacked
                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                                simp only [CacheGlobalIndicesBackedInInstrs]; exact ⟨trivial, trivial, trivial⟩
                          | cons _ _ => exact hStepRec _ _ rfl hB
                      | localSet r1 =>
                          cases tl1 with
                          | nil => exact hStepRec _ _ rfl hB
                          | cons i2 tl2 =>
                              cases i2 with
                              | localGet r2 =>
                                  cases tl2 with
                                  | nil => exact hStepRec _ _ rfl hB
                                  | cons i3 tl3 =>
                                      cases i3 with
                                      | ret =>
                                          cases tl3 with
                                          | nil =>
                                              by_cases hC : (callee == fn.name && (r1.name == r2.name) && fn.results.size == 1) = true
                                              · simp only [hC, ↓reduceIte]; exact hRestBacked
                                              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                                                simp only [CacheGlobalIndicesBackedInInstrs]
                                                exact ⟨trivial, trivial, trivial, trivial, trivial⟩
                                          | cons _ _ => exact hStepRec _ _ rfl hB
                                      | _ => exact hStepRec _ _ rfl hB
                              | _ => exact hStepRec _ _ rfl hB
                      | _ => exact hStepRec _ _ rfl hB
          | _ => exact hStepRec _ _ rfl hB

theorem tailCall_rewriteFunction_preserves_cacheGlobalBacked
    (m : Fir.Wasm.Module) (fn : Function)
    (hB : CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) fn.body) :
    CacheGlobalIndicesBackedInInstrs m (TailCall.rewriteFunction fn).1.name
      (functionCalls (TailCall.rewriteFunction fn).1 []) (TailCall.rewriteFunction fn).1.body := by
  unfold TailCall.rewriteFunction
  split
  · exact hB
  · dsimp only
    cases hFT : tcBodyFallsThrough fn with
    | true =>
        simp only [hFT, ↓reduceIte]
        have hCalls : ∀ c ∈ functionCalls fn [], c ≠ fn.name →
            c ∈ functionCalls { fn with body := [.loop (tcFreshLoopLabel fn)
              ((tcRewriteInstrs fn (tcFreshLoopLabel fn) (tcRestartInstrs fn (tcFreshLoopLabel fn)) fn.body).1 ++ [.ret])] } [] := by
          intro c hc hNe
          unfold functionCalls; simp only [List.foldl_cons, List.foldl_nil, instructionCalls]
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; unfold instructionCalls
          exact tcRewriteInstrs_preserves_nonSelfCalls fn (tcFreshLoopLabel fn) fn.body c hNe [] [] (fun _ h _ => h) hc
        simp only [CacheGlobalIndicesBackedInInstrs]
        refine ⟨?_, trivial⟩
        have hMain := tcRewriteInstrs_preserves_cacheGlobalBacked m fn (tcFreshLoopLabel fn)
          (functionCalls fn []) _ hCalls fn.body hB
        exact cacheGlobalBacked_append hMain (by simp [CacheGlobalIndicesBackedInInstrs])
    | false =>
        simp only [hFT, Bool.false_eq_true, ↓reduceIte]
        have hCalls : ∀ c ∈ functionCalls fn [], c ≠ fn.name →
            c ∈ functionCalls { fn with body := [.loop (tcFreshLoopLabel fn)
              (tcRewriteInstrs fn (tcFreshLoopLabel fn) (tcRestartInstrs fn (tcFreshLoopLabel fn)) fn.body).1] } [] := by
          intro c hc hNe
          unfold functionCalls; simp only [List.foldl_cons, List.foldl_nil, instructionCalls]
          exact tcRewriteInstrs_preserves_nonSelfCalls fn (tcFreshLoopLabel fn) fn.body c hNe [] [] (fun _ h _ => h) hc
        simp only [CacheGlobalIndicesBackedInInstrs]
        refine ⟨?_, trivial⟩
        exact tcRewriteInstrs_preserves_cacheGlobalBacked m fn (tcFreshLoopLabel fn)
          (functionCalls fn []) _ hCalls fn.body hB

/-- Phase D.1: `rlHelperTailCalls sources m4` succeeds and preserves `validateModule`,
`CacheGlobalsBacked`, zero imports, zero runtime ops, all functions `< sources` verbatim,
and all 6 allocator functions verbatim (including `cacheAwareRewindFunction`). -/
theorem helperTailCalls_ok_of_post_plan2
    (m4 : Fir.Wasm.Module) (sources : Nat)
    (hVal : validateModule m4 = .ok ())
    (hCache : CacheGlobalsBacked m4)
    (hMem : m4.memory = some ResidentRuntime.residentMemory)
    (hNoImp : m4.imports = #[])
    (hNoRt : m4.runtimeOperations = #[])
    (hFamFns : ∀ fn ∈ m4.functions.toList, coreFamilyOfName fn.name ≤ 19) :
    let m5 := rlHelperTailCalls sources m4
    validateModule m5 = .ok () ∧
    CacheGlobalsBacked m5 ∧
    m5.memory = some ResidentRuntime.residentMemory ∧
    m5.imports = #[] ∧
    m5.runtimeOperations = #[] ∧
    m5.exports = m4.exports ∧
    m5.globals = m4.globals ∧
    m5.initializers = m4.initializers ∧
    m5.closureDispatch = m4.closureDispatch ∧
    m5.closureDescriptors = m4.closureDescriptors ∧
    m5.dataSegments = m4.dataSegments ∧
    m5.functions.size = m4.functions.size ∧
    (∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i].name = m4.functions[i].name ∧
      m5.functions[i].params = m4.functions[i].params ∧
      m5.functions[i].results = m4.functions[i].results ∧
      (i < sources → m5.functions[i] = m4.functions[i]) ∧
      ((TailCall.rewriteFunction m4.functions[i]).1 = m4.functions[i] → m5.functions[i] = m4.functions[i])) ∧
    (∀ fn ∈ m5.functions.toList, coreFamilyOfName fn.name ≤ 19) := by
  intro m5
  have hParts4 := ecValidateModuleParts hVal
  have hFacts4 : ModuleShapeFacts m4 := (moduleShapeFacts_iff m4).mp hParts4.1
  have hAt : ∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i] = if i < sources then m4.functions[i] else (TailCall.rewriteFunction m4.functions[i]).1 := by
    intro i h1 h2; simp only [m5, rlHelperTailCalls, Array.getElem_mapIdx]
  have hShapeAt : ∀ i (h1 : i < m4.functions.size) (h2 : i < m5.functions.size),
      m5.functions[i].name = m4.functions[i].name ∧
      m5.functions[i].params = m4.functions[i].params ∧
      m5.functions[i].results = m4.functions[i].results ∧
      (i < sources → m5.functions[i] = m4.functions[i]) ∧
      ((TailCall.rewriteFunction m4.functions[i]).1 = m4.functions[i] → m5.functions[i] = m4.functions[i]) := by
    intro i h1 h2; rw [hAt i h1 h2]
    have hTC := Coverage.tailCall_rewrite_preserves_shape m4.functions[i]
    by_cases hLt : i < sources
    · simp [hLt]
    · simp only [hLt, ↓reduceIte]
      exact ⟨hTC.1, hTC.2.1, hTC.2.2.1, False.elim, fun h => h⟩
  have hM5Sz : m5.functions.size = m4.functions.size := by simp [m5, rlHelperTailCalls]
  have hM5Names : m5.functions.map (·.name) = m4.functions.map (·.name) := by
    apply Array.ext (by simp [hM5Sz]); intro i h1 h2
    have h1' : i < m4.functions.size := by simpa [hM5Sz] using h1
    simp only [Array.getElem_map]; exact (hShapeAt i h1' (hM5Sz ▸ h1')).1
  have hM5NoRt : collectRuntimeOps m5.functions = #[] := by
    apply collectRuntimeOps_empty_of_noRuntimeOp
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hNR4 : ∀ x ∈ m4.functions[i].body, NoRuntimeOpInstr x := by
      intro x hx; apply noRuntimeOp_of_forall_not_hasRuntimeOp x
      intro op hOp
      have hCov := (runtimeOperationsCover_iff m4.runtimeOperations (collectRuntimeOps m4.functions)).mp hFacts4.rtOpsCover
      have hIn := (hCov op).mp (Array.mem_toList_iff.mp (((collectRuntimeOps_nodup_and_mem m4.functions).2 op).mpr
        ⟨m4.functions[i], Array.mem_toList_iff.mpr (Array.getElem_mem h1), x, hx, hOp⟩))
      rw [hNoRt] at hIn; simp at hIn
    rw [hAt i h1 hi]; split
    · exact hNR4
    · exact tailCall_preserves_noRuntimeOp m4.functions[i] hNR4
  have hM5Find : ∀ nm, (m5.functions.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) =
      (m4.functions.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) := by
    intro nm
    have go : ∀ (k : Nat), k ≤ m4.functions.size →
        (m5.functions.toList.drop k |>.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) =
        (m4.functions.toList.drop k |>.find? (·.name == nm)).map (fun f => (f.name, f.params, f.results)) := by
      intro k hk
      induction hRem : m4.functions.size - k generalizing k with
      | zero =>
          have hEq : k = m4.functions.size := by omega
          subst hEq; simp [List.drop_eq_nil_of_le, hM5Sz]
      | succ r ih =>
          have hK : k < m4.functions.size := by omega
          have hK5 : k < m5.functions.size := hM5Sz ▸ hK
          rw [List.drop_eq_getElem_cons (l := m5.functions.toList) (by simpa using hK5),
            List.drop_eq_getElem_cons (l := m4.functions.toList) (by simpa using hK)]
          simp only [List.find?_cons, Array.getElem_toList]
          have hSh := hShapeAt k hK hK5
          rw [hSh.1]
          cases (m4.functions[k].name == nm) with
          | true => simp [hSh.1, hSh.2.1, hSh.2.2.1]
          | false => exact ih (k + 1) (by omega) (by omega)
    simpa [← Array.find?_toList] using go 0 (Nat.zero_le _)
  have hM5CallSigEq : ∀ t, m5.callSignature? t = m4.callSignature? t := by
    intro t
    cases t with
    | runtime op => rfl
    | declaration nm =>
        have hF := hM5Find nm
        have hM5Imp : m5.imports = #[] := hNoImp
        unfold Module.callSignature?; simp only [hM5Imp, hNoImp, Array.find?_empty]
        cases h1 : m5.functions.find? (·.name == nm) with
        | none =>
            cases h2 : m4.functions.find? (·.name == nm) with
            | none => rfl
            | some _ => rw [h1, h2] at hF; cases hF
        | some f1 =>
            cases h2 : m4.functions.find? (·.name == nm) with
            | none => rw [h1, h2] at hF; cases hF
            | some f2 =>
                rw [h1, h2] at hF; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hF
                simp [Function.signature, hF.2.1, hF.2.2]
  have hM5CheckIdx : m5.checkIndex = m4.checkIndex := by
    have hFnFoldEq : ∀ (acc : Std.HashMap Name Signature),
        m5.functions.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc =
        m4.functions.foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc := by
      intro acc
      have go : ∀ (k : Nat) (acc : Std.HashMap Name Signature), k ≤ m4.functions.size →
          (m5.functions.toList.drop k).foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc =
          (m4.functions.toList.drop k).foldl (fun calls f => insertDeclarationCall calls f.name f.signature) acc := by
        intro k acc hk
        induction hRem : m4.functions.size - k generalizing k acc with
        | zero =>
            have hEq : k = m4.functions.size := by omega
            subst hEq; simp [List.drop_eq_nil_of_le, hM5Sz]
        | succ r ih =>
            have hK : k < m4.functions.size := by omega
            have hK5 : k < m5.functions.size := hM5Sz ▸ hK
            rw [List.drop_eq_getElem_cons (l := m5.functions.toList) (by simpa using hK5),
              List.drop_eq_getElem_cons (l := m4.functions.toList) (by simpa using hK)]
            simp only [List.foldl_cons, Array.getElem_toList]
            have hSh := hShapeAt k hK hK5
            have hSig : m5.functions[k].signature = m4.functions[k].signature := by simp [Function.signature, hSh.2.1, hSh.2.2.1]
            rw [hSh.1, hSig]
            exact ih (k + 1) _ (by omega) (by omega)
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      simpa using go 0 acc (Nat.zero_le _)
    have hG : m5.globalKinds = m4.globalKinds := by
      unfold Module.globalKinds Module.cacheGlobalKinds
      congr 1; congr 1; funext kinds nm; rw [hM5CallSigEq]
    unfold Module.checkIndex
    have hImpEq : m5.imports = m4.imports := rfl
    have hRtEq : m5.runtimeOperations = m4.runtimeOperations := rfl
    have hSzSum : m4.imports.size + m5.functions.size = m4.imports.size + m4.functions.size := by rw [hM5Sz]
    simp only [hG, hImpEq, hRtEq, hSzSum]
    congr 1
    exact hFnFoldEq _
  have hM5Lazy : m5.lazyCacheInitializersValid = m4.lazyCacheInitializersValid := by
    unfold Module.lazyCacheInitializersValid
    congr 1; congr 1; funext init; rw [hM5CallSigEq]
  have hM5Shape : validateModuleShapeWithIndex m5.checkIndex m5 = .ok () := by
    apply (moduleShapeFacts_iff m5).mpr
    refine ⟨by rw [hM5Names]; exact hFacts4.fnNamesNodup,
      hFacts4.closureDispatchNodup, hFacts4.closureDescriptorsNodup,
      hFacts4.rtOpsClosures, by have hM5Rt : m5.runtimeOperations = #[] := hNoRt; rw [runtimeOperationsCover_iff]; intro op; simp [hM5Rt, hM5NoRt],
      hFacts4.rtOpsValid, hFacts4.importPrefixValid, hFacts4.importKeysNodup, hFacts4.importNamesNodup,
      by have hI5 : m5.imports = #[] := hNoImp
         rw [hI5, Array.filterMap_empty, Array.empty_append, hM5Names]
         simpa [hNoImp, Array.filterMap_empty] using hFacts4.declNamesNodup,
      hFacts4.exportsNodup, by rw [hM5Names]; exact hFacts4.exportsInFns,
      hFacts4.noDataWithoutMem, hFacts4.memValid, hFacts4.initializersNodup,
      by intro init hInit; rw [hM5CheckIdx]; exact hFacts4.initializersValid init hInit,
      hFacts4.globalsValid⟩
  have hM5FnsVal : ∀ fn ∈ m5.functions.toList, validateFunctionWithIndex m5.checkIndex m5 fn = .ok () := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hTransfer : ∀ g : Function, validateFunctionWithIndex m4.checkIndex m4 g = .ok () →
        validateFunctionWithIndex m5.checkIndex m5 g = .ok () := by
      intro g hV
      rw [hM5CheckIdx]
      unfold validateFunctionWithIndex at hV ⊢
      simp only [Bind.bind, Except.bind] at hV ⊢
      cases hLD : firstDuplicateIndexed? ((g.params ++ g.locals).map (·.fst)) with
      | some _ => rw [hLD] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
      | none =>
          rw [hLD] at hV; dsimp only at hV ⊢
          cases hLab : firstDuplicateIndexed? (collectLabels g.body).toArray with
          | some _ => rw [hLab] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
          | none =>
              rw [hLab] at hV; dsimp only at hV ⊢
              cases hC : checkInstructions (validationContext m4.checkIndex m4 g) (some []) g.body with
              | error _ => rw [hC] at hV; cases hV
              | ok flow =>
                  have hC2 := checkInstructions_mono
                    (ctx1 := validationContext m4.checkIndex m4 g)
                    (ctx2 := validationContext m4.checkIndex m5 g)
                    rfl ⟨rfl, rfl⟩ rfl (fun h => h)
                    (fun _ _ h => h) (fun _ _ h => h) hC
                  rw [hC] at hV; rw [hC2]; exact hV
    apply hTransfer
    rw [hAt i h1 hi]
    split
    · exact validateFunction_ok_of_validateModule m4 m4.functions[i] hVal (Array.getElem_mem_toList h1)
    · exact TailCall.validateFunction_rewriteFunction m4 m4.functions[i] (Array.getElem_mem_toList h1) hVal
  have hM5Val : validateModule m5 = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hM5Shape]
    have hInitOk : validateLazyCacheInitializers m5 = .ok () := by
      unfold validateLazyCacheInitializers; rw [hM5Lazy, hParts4.2.1]; rfl
    rw [hInitOk]; dsimp only
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex m5.checkIndex m5 fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex m5.checkIndex m5 fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX; induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
    simpa [Array.forM, Array.foldlM_toList] using hGo m5.functions.toList hM5FnsVal
  have hM5Cache : CacheGlobalsBacked m5 := by
    have hCacheBridge : ∀ fnName calls xs,
        CacheGlobalIndicesBackedInInstrs m4 fnName calls xs →
        CacheGlobalIndicesBackedInInstrs m5 fnName calls xs := by
      intro fnName calls xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
          | cons hd tl =>
              intro hAll
              unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
              refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
              cases hd with
              | globalGet _ _ | globalSet _ _ => exact hAll.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1, ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
              | _ => trivial
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
    have h1 : i < m4.functions.size := hM5Sz ▸ hi
    have hB4 := hCache m4.functions[i] (Array.getElem_mem h1)
    rw [hAt i h1 hi]; split
    · exact hCacheBridge _ _ _ hB4
    · exact hCacheBridge _ _ _ (tailCall_rewriteFunction_preserves_cacheGlobalBacked m4 m4.functions[i] hB4)
  refine ⟨hM5Val, hM5Cache, hMem, hNoImp, hNoRt, rfl, rfl, rfl, rfl, rfl, rfl, hM5Sz, hShapeAt, ?_⟩
  intro fn hfn
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
  have h1 : i < m4.functions.size := hM5Sz ▸ hi
  rw [(hShapeAt i h1 hi).1]
  exact hFamFns m4.functions[i] (Array.getElem_mem_toList h1)

mutual
  def mapInstrGlobals (h : Nat → Nat) : Instruction → Instruction
    | .globalGet idx k => .globalGet (h idx) k
    | .globalSet idx k => .globalSet (h idx) k
    | .block l b => .block l (mapInstrsGlobals h b)
    | .loop l b => .loop l (mapInstrsGlobals h b)
    | .ifElse t e => .ifElse (mapInstrsGlobals h t) (mapInstrsGlobals h e)
    | other => other
  def mapInstrsGlobals (h : Nat → Nat) : List Instruction → List Instruction
    | [] => []
    | i :: rest => mapInstrGlobals h i :: mapInstrsGlobals h rest
end

/-- `remapInstruction` shifts every global index `≥ oldC` from `f k` to `newC + (f k - oldC)`. -/
theorem remapInstrs_of_mapGlobals_ge
    (oldInits : Array Name) (newMap : Std.HashMap Name Nat) (oldC newC : Nat)
    (f g : Nat → Nat) (hShift : ∀ k, oldC ≤ f k ∧ g k = newC + (f k - oldC))
    (body0 : List Instruction) :
    (mapInstrsGlobals f body0).mapM (remapInstruction oldInits newMap oldC newC) =
      .ok (mapInstrsGlobals g body0) := by
  induction hSz : sizeOf body0 using Nat.strongRecOn generalizing body0 with
  | _ sz ih =>
      subst hSz
      cases body0 with
      | nil => rfl
      | cons i0 tl0 =>
          simp only [mapInstrsGlobals, List.mapM_cons]
          have hOne : remapInstruction oldInits newMap oldC newC (mapInstrGlobals f i0) = .ok (mapInstrGlobals g i0) := by
            cases i0 with
            | globalGet idx k =>
                obtain ⟨hGe, hSh⟩ := hShift idx
                simp only [mapInstrGlobals]
                unfold remapInstruction remapGlobalIndex
                simp only [Nat.not_lt.mpr hGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, hSh]
            | globalSet idx k =>
                obtain ⟨hGe, hSh⟩ := hShift idx
                simp only [mapInstrGlobals]
                unfold remapInstruction remapGlobalIndex
                simp only [Nat.not_lt.mpr hGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, hSh]
            | block l b =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
            | loop l b =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
            | ifElse t e =>
                simp only [mapInstrGlobals]; unfold remapInstruction
                rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]; rfl
            | _ => simp only [mapInstrGlobals]; unfold remapInstruction; rfl
          rw [hOne, ih (sizeOf tl0) (by simp +arith) tl0 rfl]; rfl

theorem remapInstrs_id_of_noGlobalAccess
    (oldInits : Array Name) (newMap : Std.HashMap Name Nat) (oldC newC : Nat)
    (xs : List Instruction) (hNoG : xs.all noGlobalAccessBool = true) :
    xs.mapM (remapInstruction oldInits newMap oldC newC) = .ok xs := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons hd tl =>
          simp only [List.all_cons, Bool.and_eq_true] at hNoG
          have hOne : remapInstruction oldInits newMap oldC newC hd = .ok hd := by
            cases hd with
            | globalGet _ _ => simp [noGlobalAccessBool] at hNoG
            | globalSet _ _ => simp [noGlobalAccessBool] at hNoG
            | block l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b (by simpa [noGlobalAccessBool] using hNoG.1) rfl]; rfl
            | loop l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b (by simpa [noGlobalAccessBool] using hNoG.1) rfl]; rfl
            | ifElse t e =>
                simp only [noGlobalAccessBool, Bool.and_eq_true] at hNoG
                unfold remapInstruction
                rw [ih (sizeOf t) (by simp +arith) t hNoG.1.1 rfl,
                    ih (sizeOf e) (by simp +arith) e hNoG.1.2 rfl]; rfl
            | _ => unfold remapInstruction; rfl
          rw [List.mapM_cons, hOne, ih (sizeOf tl) (by simp +arith) tl hNoG.2 rfl]; rfl

theorem noGlobalAccess_of_normRemap (xs ys : List Instruction)
    (hNorm : normRemapInstrs id xs = normRemapInstrs id ys) :
    xs.all noGlobalAccessBool = ys.all noGlobalAccessBool := by
  have hInv : ∀ (zs : List Instruction), (normRemapInstrs id zs).all noGlobalAccessBool = zs.all noGlobalAccessBool := by
    intro zs
    induction hSz : sizeOf zs using Nat.strongRecOn generalizing zs with
    | _ sz ih =>
        subst hSz; cases zs with
        | nil => rfl
        | cons hd tl =>
            simp only [normRemapInstrs, List.all_cons, ih (sizeOf tl) (by simp +arith) tl rfl]
            congr 1
            cases hd with
            | block _ b | loop _ b =>
                simp only [normRemapInstr, noGlobalAccessBool]
                exact ih (sizeOf b) (by simp +arith) b rfl
            | ifElse t e =>
                simp only [normRemapInstr, noGlobalAccessBool]
                rw [ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
            | _ => simp [normRemapInstr, noGlobalAccessBool]
  rw [← hInv xs, hNorm, hInv ys]

theorem panicReport_noGlobalAccess :
    (ResidentPanicReport.appendFunction floorReportDescriptor).body.all noGlobalAccessBool = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).body.all noGlobalAccessBool = true := by
  decide +kernel

theorem rlApplyStepsPlanned_nil (sources : Nat) (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    rlApplyStepsPlanned sources [] acc m = rlApplyPersistentPlan acc m := rfl

theorem rlApplyStepsPlanned_cons (sources : Nat) (s : ResidentLinker.Step) (tl : List ResidentLinker.Step)
    (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module) :
    rlApplyStepsPlanned sources (s :: tl) acc m =
      if rlIsTailCallStep s then do
        let m ← rlApplyPersistentPlan acc m
        rlApplyStepsPlanned sources tl #[] (rlHelperTailCalls sources m)
      else if rlRequiresMaterializedBodies s then do
        let m ← rlApplyPersistentPlan acc m
        let m ← rlApplyStep false s m
        rlApplyStepsPlanned sources tl #[] m
      else
        rlApplyStepsPlanned sources tl (acc.push s) m := rfl

theorem rlApplyStepsPlanned_prefix_nonMat (sources : Nat)
    (xs rest : List ResidentLinker.Step) (acc : Array ResidentLinker.Step) (m : Fir.Wasm.Module)
    (hNonMat : ∀ s ∈ xs, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false) :
    rlApplyStepsPlanned sources (xs ++ rest) acc m =
      rlApplyStepsPlanned sources rest (acc ++ xs.toArray) m := by
  induction xs generalizing acc with
  | nil => simp
  | cons s tl ih =>
      have ⟨hT, hM⟩ := hNonMat s List.mem_cons_self
      rw [List.cons_append, rlApplyStepsPlanned_cons]
      simp only [hT, hM, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc.push s) (fun u hu => hNonMat u (List.mem_cons_of_mem _ hu))]
      congr 1; apply Array.ext'; simp

theorem applyStepsPlanned_closedApp_split
    (sources : Nat) (prep mT : Fir.Wasm.Module) (entries : Array Name) :
    let batch1 : Array ResidentLinker.Step :=
      (if prep.runtimeOperations.contains .getTag then #[.getTag] else #[]) ++
      (if prep.runtimeOperations.contains .isShared then #[.isShared] else #[]) ++
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    rlApplyStepsPlanned sources (closedReportPolicy prep entries).steps.toList #[] mT =
      (do
        let m2 ← rlApplyPersistentPlan batch1 mT
        let m3 ← rlApplyStep false .cacheSets m2
        let m4 ← rlApplyPersistentPlan plan2Batch m3
        return rlHelperTailCalls sources m4) := by
  intro batch1
  have hStepsSplit : (closedReportPolicy prep entries).steps.toList =
      batch1.toList ++ (.cacheSets :: (plan2Batch.toList ++ [.directSelfTailCallsAvailable])) := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
      ResidentLinker.closedApplicationFamilySteps
    dsimp only [batch1, plan2Batch]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> rfl
  have hB1NonMat : ∀ s ∈ batch1.toList, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false := by
    dsimp only [batch1]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> (intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hP2NonMat : ∀ s ∈ plan2Batch.toList, rlIsTailCallStep s = false ∧ rlRequiresMaterializedBodies s = false := by
    intro s hs; simp [plan2Batch] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  rw [hStepsSplit, rlApplyStepsPlanned_prefix_nonMat sources batch1.toList _ #[] mT hB1NonMat]
  simp only [Array.empty_append, Array.toArray_toList]
  rw [rlApplyStepsPlanned_cons]
  have hCS_tc : rlIsTailCallStep .cacheSets = false := rfl
  have hCS_mat : rlRequiresMaterializedBodies .cacheSets = true := rfl
  simp only [hCS_tc, hCS_mat, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  cases h1 : rlApplyPersistentPlan batch1 mT with
  | error e => rfl
  | ok m2 =>
      dsimp only
      cases h2 : rlApplyStep false .cacheSets m2 with
      | error e => rfl
      | ok m3 =>
          dsimp only
          rw [rlApplyStepsPlanned_prefix_nonMat sources plan2Batch.toList [.directSelfTailCallsAvailable] #[] m3 hP2NonMat]
          simp only [Array.empty_append, Array.toArray_toList]
          rw [rlApplyStepsPlanned_cons]
          have hTC_tc : rlIsTailCallStep .directSelfTailCallsAvailable = true := rfl
          simp only [hTC_tc, ↓reduceIte, Bind.bind, Except.bind]
          cases h3 : rlApplyPersistentPlan plan2Batch m3 with
          | error e => rfl
          | ok m4 =>
              dsimp only
              rw [rlApplyStepsPlanned_nil]
              rfl

theorem callSiteRewritesForStep_allDecl_of_ne_getTag (s : ResidentLinker.Step)
    (hNe : s ≠ .getTag) :
    ∀ r ∈ (rlCallSiteRewritesForStep s).toList, ∃ d, r.target = .declaration d := by
  have hOfAll : ∀ (xs : Array ResidentCallSite.Rewrite),
      (xs.toList.all fun r => match r.target with | .declaration _ => true | .runtime _ => false) = true →
      ∀ r ∈ xs.toList, ∃ d, r.target = .declaration d := by
    intro xs hA r hr
    have h := List.all_eq_true.mp hA r hr
    cases hT : r.target with
    | declaration d => exact ⟨d, rfl⟩
    | runtime _ => rw [hT] at h; cases h
  cases s with
  | getTag => exact absurd rfl hNe
  | bigNumeric => exact hOfAll _ (by decide +kernel)
  | natArithmeticAvailable => exact hOfAll _ (by decide +kernel)
  | arraysTrustedStrict | arraysTrustedAvailable => exact hOfAll _ (by decide +kernel)
  | natShiftAvailable => exact hOfAll _ (by decide +kernel)
  | usizeAvailable => exact hOfAll _ (by decide +kernel)
  | _ => intro r hr; cases hr

theorem coreFamilyOfName_zero_specials :
    coreFamilyOfName rlRewriteProbeName = 0 ∧
    coreFamilyOfName ResidentPanicReport.appendName = 0 ∧
    coreFamilyOfName ResidentPanicReport.appendBoundsName = 0 ∧
    coreFamilyOfName ResidentPanicReport.resetName = 0 ∧
    (ResidentFallback.helperNames.toList.all fun nm => coreFamilyOfName nm == 0) = true ∧
    ((ResidentArray.boundsFunctions none).toList.all fun f => coreFamilyOfName f.name == 0) = true ∧
    ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.all fun f =>
      coreFamilyOfName f.name == 0) = true := by
  have hBNames : ∀ opt : Option Name,
      ((ResidentArray.boundsFunctions opt).toList.map (·.name)) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
    intro opt
    have hRaw : (ResidentArray.boundsFunctions opt).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    rw [hRaw, lcRfbAndRarrExtEval.2.1, lcRfbAndRarrExtEval.2.2.1, lcRfbAndRarrExtEval.2.2.2]
  have hAllOfMap : ∀ opt : Option Name,
      ((ResidentArray.boundsFunctions opt).toList.all fun f => coreFamilyOfName f.name == 0) =
      (((ResidentArray.boundsFunctions opt).toList.map (·.name)).all fun nm => coreFamilyOfName nm == 0) := by
    intro opt; rw [List.all_map]; rfl
  refine ⟨coreFamilyOfName_rewriteProbe,
    coreFamilyOfName_panicReport.1,
    coreFamilyOfName_panicReport.2.2,
    coreFamilyOfName_panicReport.2.1,
    ?_, ?_, ?_⟩
  · rw [lcRfbAndRarrExtEval.1]; decide +kernel
  · rw [hAllOfMap none, hBNames none]; decide +kernel
  · rw [hAllOfMap (some ResidentPanicReport.appendBoundsName), hBNames _]; decide +kernel

theorem closedReportPolicy_pubExports_nodup (entries : Array Name)
    (hEntNd : entries.toList.Nodup) :
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList.Nodup := by
  have hBinNd : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map]
    have hInj : ∀ a b, binaryName a = binaryName b → a = b := fun a b h =>
      binaryName_inj (congrArg Name.toString h)
    have go : ∀ (ls : List Name), ls.Nodup → (ls.map binaryName).Nodup := by
      intro ls; induction ls with
      | nil => intro _; exact List.nodup_nil
      | cons x tl ih =>
          intro hNd
          obtain ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hNd
          refine List.nodup_cons.mpr ⟨fun hMem => ?_, ih hTlNd⟩
          obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hMem
          exact hNotIn (hInj y x hEq ▸ hy)
    exact go entries.toList hEntNd
  have hTailNd : (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList.Nodup := by decide +kernel
  have hPubEq : ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList = (entries.map binaryName).toList ++
      (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList := by
    simp [Array.toList_push, Array.toList_append]
  rw [hPubEq, List.nodup_append]
  refine ⟨hBinNd, hTailNd, fun x hx y hy hEq => ?_⟩
  rw [Array.toList_map] at hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  have hy' : y ∈ [ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
      ResidentAllocator.rewindName, ResidentAllocator.allocateName,
      ResidentPanicReport.resetName] := by
    simpa [ResidentLinker.allocatorExports] using hy
  rcases List.mem_cons.mp hy' with rfl | hy'
  · exact lcSimpleFirNeBinary e "heap_frontier" (by simpa [ResidentAllocator.frontierName, Name.mkSimple] using hEq)
  · rcases List.mem_cons.mp hy' with rfl | hy'
    · exact lcSimpleFirNeBinary e "heap_set_frontier" (by simpa [ResidentAllocator.setFrontierName, Name.mkSimple] using hEq)
    · rcases List.mem_cons.mp hy' with rfl | hy'
      · exact lcSimpleFirNeBinary e "heap_rewind" (by simpa [ResidentAllocator.rewindName, Name.mkSimple] using hEq)
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · exact lcSimpleFirNeBinary e "heap_alloc" (by simpa [ResidentAllocator.allocateName, Name.mkSimple] using hEq)
        · rw [List.mem_singleton] at hy'; subst hy'
          exact lcSimpleFirNeBinary e "panic_report_reset" (by simpa [ResidentPanicReport.resetName, Name.mkSimple] using hEq)

theorem availableCallSiteRewrites_of_split
    (b1 : Bool) (rest : Array ResidentLinker.Step) (routed : Fir.Wasm.Module)
    (hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[])
    (hRestNoGT : ∀ s ∈ rest.toList, s ≠ .getTag)
    (hSame : routed.runtimeOperations.contains .getTag = b1) :
    rlAvailableCallSiteRewrites
      ((if b1 then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++ rest) routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] := by
  have hFiltRestL : ((rest.toList.flatMap fun s => (rlCallSiteRewritesForStep s).toList).filter
      (fun r => match r.target with | .declaration d => (#[] : Array Name).contains d | .runtime op => routed.runtimeOperations.contains op)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    obtain ⟨s, hs, hrS⟩ := List.mem_flatMap.mp hr
    obtain ⟨d, hT⟩ := callSiteRewritesForStep_allDecl_of_ne_getTag s (hRestNoGT s hs) r hrS
    simp [hT]
  unfold rlAvailableCallSiteRewrites
  rw [hNoExtDeclR]
  apply Array.ext'
  change ((((if b1 then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++ rest).flatMap rlCallSiteRewritesForStep).filter
    (fun r => match r.target with | .declaration d => (#[] : Array Name).contains d | .runtime op => routed.runtimeOperations.contains op)).toList = _
  simp only [Array.toList_filter, Array.toList_flatMap, Array.toList_append, List.flatMap_append, List.filter_append, hFiltRestL, List.append_nil]
  cases hGT : routed.runtimeOperations.contains .getTag with
  | true =>
      have hB1 : b1 = true := hSame.symm.trans hGT
      subst hB1
      have hEq1 : (rlCallSiteRewritesForStep .getTag).toList = [rrGetTagCallSiteRewrite] := rfl
      have hEq2 : ResidentRuntime.callSiteRewrites.toList = [rrGetTagCallSiteRewrite] := rfl
      have hTgt : rrGetTagCallSiteRewrite.target = .runtime .getTag := rfl
      simp [hEq1, hEq2, hTgt, Array.contains_iff_mem.mp hGT]
  | false =>
      have hB1 : b1 = false := hSame.symm.trans hGT
      subst hB1
      simp

theorem closedReportPolicy_availableCallSiteRewrites
    (prep routed : Fir.Wasm.Module) (entries : Array Name)
    (hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[])
    (hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag) :
    rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] := by
  let midSteps : Array ResidentLinker.Step :=
    #[ResidentLinker.Step.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters, .cacheSets,
      .scalarBoxesAvailable]
  let restSteps : Array ResidentLinker.Step :=
    (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
    midSteps ++ ResidentLinker.closedApplicationFamilySteps
  have hAvailCommonEq : ResidentLinker.availableCommonSteps prep =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      (if prep.runtimeOperations.contains .isShared then (#[ResidentLinker.Step.isShared] : Array ResidentLinker.Step) else #[]) ++
      midSteps := by
    unfold ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
    dsimp only [midSteps]
    generalize prep.runtimeOperations.contains .getTag = b1
    generalize prep.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> rfl
  have hStepsEq : (closedReportPolicy prep entries).steps =
      (if prep.runtimeOperations.contains .getTag then (#[ResidentLinker.Step.getTag] : Array ResidentLinker.Step) else #[]) ++
      restSteps := by
    change ResidentLinker.availableCommonSteps prep ++ ResidentLinker.closedApplicationFamilySteps = _
    rw [hAvailCommonEq]
    simp only [restSteps, Array.append_assoc]
  have hRestNoGT : ∀ s ∈ restSteps.toList, s ≠ .getTag := by
    have hFamNoGT : (ResidentLinker.closedApplicationFamilySteps.toList.all fun s => s != ResidentLinker.Step.getTag) = true := by
      decide +kernel
    have hMidNoGT : (midSteps.toList.all fun s => s != ResidentLinker.Step.getTag) = true := by
      decide +kernel
    intro s hs
    simp only [restSteps, Array.toList_append, List.mem_append] at hs
    rcases hs with (hSh | hMid) | hFam
    · split at hSh
      · simp at hSh; rw [hSh]; intro h; cases h
      · simp at hSh
    · exact bne_iff_ne.mp (List.all_eq_true.mp hMidNoGT s hMid)
    · exact bne_iff_ne.mp (List.all_eq_true.mp hFamNoGT s hFam)
  rw [hStepsEq]
  exact availableCallSiteRewrites_of_split (prep.runtimeOperations.contains .getTag) restSteps routed
    hNoExtDeclR hRestNoGT hRtTagSame

theorem closedReportPolicy_validateCallSiteRewrites
    (prep routed : Fir.Wasm.Module) (entries : Array Name)
    (hAvailCS : rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[])
    (hCallGT : routed.runtimeOperations.contains .getTag = true →
      routed.callSignature? (.runtime .getTag) = some RuntimeOp.getTag.signature) :
    ResidentCallSite.validateRewrites
      (rlAvailableCallSiteRewrites (closedReportPolicy prep entries).steps routed) routed = .ok () := by
  rw [hAvailCS]
  cases hGT : routed.runtimeOperations.contains .getTag with
  | false =>
      unfold ResidentCallSite.validateRewrites
      simp [← Array.forIn_toList, Bind.bind, Except.bind, pure, Except.pure]
  | true =>
      simp only [↓reduceIte]
      have hCall := hCallGT hGT
      unfold ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites
      have hOne : ∀ (seen : Std.HashMap CallTarget Nat), seen.get? (.runtime .getTag) = none →
          (do
            let _ ← forIn (#[rrGetTagCallSiteRewrite].zipIdx) seen fun (rewrite, index) seen => do
              if let some previousIndex := seen.get? rewrite.target then
                throw (.duplicateTarget index previousIndex)
              let seen := seen.insert rewrite.target index
              let some signature := routed.callSignature? rewrite.target |
                throw (.missingTarget index)
              unless signature == rewrite.signature do
                throw (.incompatibleSignature index)
              if let some refinement := rewrite.conditionalResultRefinement? then
                unless refinement.argumentKinds.size == signature.params.size do
                  throw (.invalidConditionalRefinement index)
                unless refinement.argumentFacts.isEmpty ||
                    refinement.argumentFacts.size == signature.params.size do
                  throw (.invalidConditionalRefinement index)
                let some ordinary := signature.results[0]? |
                  throw (.invalidConditionalRefinement index)
                unless signature.results.size == 1 && refinement.kind.refines ordinary do
                  throw (.invalidConditionalRefinement index)
                for (actual?, expected) in refinement.argumentKinds.zip signature.params do
                  if let some actual := actual? then
                    unless actual.refines expected do
                      throw (.invalidConditionalRefinement index)
              pure (.yield seen)
            pure ()) = (.ok () : Except ResidentCallSite.Error Unit) := by
        intro seen hEmptyGet
        rw [← Array.forIn_toList]
        simp only [Array.toList_zipIdx, List.toList_toArray, List.zipIdx_cons, List.zipIdx_nil,
          List.forIn_cons, List.forIn_nil]
        have hTgt : rrGetTagCallSiteRewrite.target = .runtime .getTag := rfl
        have hSig : (RuntimeOp.getTag.signature == rrGetTagCallSiteRewrite.signature) = true := by decide +kernel
        have hNoRef : rrGetTagCallSiteRewrite.conditionalResultRefinement? = none := rfl
        rw [hTgt, hEmptyGet, hCall, hNoRef]
        simp [hSig, Bind.bind, Except.bind, pure, Except.pure]
      exact hOne (Std.HashMap.emptyWithCapacity 1) (by simp [Std.HashMap.get?_eq_getElem?])

theorem closedReportPolicy_hasReleases (prep : Fir.Wasm.Module) (entries : Array Name) :
    (closedReportPolicy prep entries).steps.contains .releases = true := by
  unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
    ResidentLinker.availableCommonSteps ResidentLinker.commonSteps
  dsimp only
  generalize prep.runtimeOperations.contains .getTag = b1
  generalize prep.runtimeOperations.contains .isShared = b2
  cases b1 <;> cases b2 <;> decide +kernel

theorem linkModule_of_parts
    (policy : ResidentLinker.Policy) (inst routed mT m5 pruned : Fir.Wasm.Module)
    (pubExports : Array Name)
    (hPolVal : rlValidatePolicy policy = .ok ())
    (hValInst : validateModule inst = .ok ())
    (hPolPub : policy.publicExports = some pubExports)
    (hPolValEach : policy.validateEachStep = false)
    (hRouteOk : CachedExport.route inst pubExports = .ok routed)
    (hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps routed) routed = .ok ())
    (hRefIdR : routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed)) = routed.functions)
    (hHasRel : policy.steps.contains .releases = true)
    (hSTCOk : rlSourceTailCalls policy.steps (ResidentRelease.specializeCheckedDecrements routed) = .ok mT)
    (hMTVal : validateModule mT = .ok ())
    (hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT = .ok m5)
    (hPruneOk : ResidentDeadCode.pruneToExports m5 pubExports false = .ok pruned)
    (hCheckPost : rlCheckPostconditions policy pruned = .ok ()) :
    ResidentLinker.linkModule policy inst = .ok pruned := by
  unfold ResidentLinker.linkModule
  simp only [hPolVal, hValInst, hPolPub, Bind.bind, Except.bind, pure, Except.pure]
  rw [hRouteOk]; simp only [Except.mapError]
  rw [hValCS]; simp only [Except.mapError]
  have hRefEq : ({ routed with functions := routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed)) } : Fir.Wasm.Module) = routed := by
    rw [hRefIdR]
  rw [hRefEq]
  simp only [hHasRel, ↓reduceIte]
  rw [hSTCOk]; dsimp only
  rw [hMTVal]; simp only [hPolValEach, Bool.false_eq_true, ↓reduceIte]
  rw [hApplyPlannedOk]; dsimp only
  unfold rlTransform
  dsimp only
  rw [hPruneOk]; simp only [Except.mapError]
  rw [hCheckPost]

private theorem panicReport_floor_helpers_facts :
    floorReportDescriptor.finish < UInt32.size ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (TailCall.rewriteFunction (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)).1 =
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noGlobalAccessBool = true ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold TailCall.rewriteFunction
  have hF : tcContainsDirectSelf (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)
      (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body = false := by
    decide +kernel
  simp [hF]

private theorem body_eq_of_remap_noGlobal {inits newMap cgc newCgc body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) body = .ok body')
    (hNo : body.all noGlobalAccessBool = true) : body = body' :=
  Except.ok.inj ((remapInstrs_id_of_noGlobalAccess inits newMap cgc newCgc body hNo).symm.trans h)

private theorem body_eq_of_remap_mapGlobals {inits newMap cgc newCgc fg gg body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) (mapInstrsGlobals fg body) = .ok body')
    (hSh : ∀ k, cgc ≤ fg k ∧ gg k = newCgc + (fg k - cgc)) :
    mapInstrsGlobals gg body = body' :=
  Except.ok.inj ((remapInstrs_of_mapGlobals_ge inits newMap cgc newCgc fg gg hSh body).symm.trans h)

private theorem remapAllocFind_of_pruned
    (m5 pruned : Fir.Wasm.Module) (kept : Std.HashSet Name)
    (newMap : Std.HashMap Name Nat)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (f0 f5 fPr : Function) (fg gg : Nat → Nat)
    (hF5 : f5 ∈ m5.functions.toList)
    (hN5 : f5.name = f0.name) (hNP : fPr.name = f0.name)
    (hP5 : f5.params = f0.params) (hPP : fPr.params = f0.params)
    (hR5 : f5.results = f0.results) (hRP : fPr.results = f0.results)
    (hL5 : f5.locals = f0.locals) (hLP : fPr.locals = f0.locals)
    (hB5 : f5.body = mapInstrsGlobals fg f0.body)
    (hBP : fPr.body = mapInstrsGlobals gg f0.body)
    (hSh : ∀ k, m5.cacheGlobalCount ≤ fg k ∧ gg k = pruned.cacheGlobalKinds.size + (fg k - m5.cacheGlobalCount)) :
    (∀ g, pruned.functions.find? (·.name == f0.name) = some g → g = fPr) ∧
    (f0.name ∈ kept → pruned.functions.find? (·.name == f0.name) = some fPr) := by
  have hUniqM5 : ∀ x ∈ m5.functions.toList, x.name = f0.name → x = f5 := by
    intro x hx hXNm
    obtain ⟨ix, hix, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    obtain ⟨i5, hi5, hAt5⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hF5)
    by_cases hEq : ix = i5
    · subst hEq; exact hAt5
    · have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hM5FnNd)
      rcases Nat.lt_or_gt_of_ne hEq with hLt | hGt
      · have hNe := hPw ix i5 (by simpa using hix) (by simpa using hi5) hLt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd (hXNm.trans (hAt5 ▸ hN5).symm) hNe
      · have hNe := hPw i5 ix (by simpa using hi5) (by simpa using hix) hGt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd ((hAt5 ▸ hN5).trans hXNm.symm) hNe
  have hEqOfMem : ∀ g ∈ pruned.functions.toList, g.name = f0.name → g = fPr := by
    intro g hg hGNm
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    have hOrig5 : (m5.functions.filter (fun f => kept.contains f.name))[i] ∈ m5.functions.toList := by
      have hM := Array.getElem_mem_toList h1
      rw [Array.toList_filter, List.mem_filter] at hM; exact hM.1
    have hOrigEq : (m5.functions.filter (fun f => kept.contains f.name))[i] = f5 :=
      hUniqM5 _ hOrig5 (hAt.1.symm.trans hGNm)
    have hRemap := hAt.2.2.2.2
    have hOP := hAt.2.1; have hOR := hAt.2.2.1; have hOL := hAt.2.2.2.1
    rw [hOrigEq] at hRemap hOP hOR hOL
    have hBodyEq : fPr.body = pruned.functions[i].body :=
      hBP.trans (body_eq_of_remap_mapGlobals (hB5 ▸ hRemap) (by rw [← hPrCKEq]; exact hSh))
    generalize hG : pruned.functions[i] = g0 at hGNm hOP hOR hOL hBodyEq ⊢
    cases g0; cases fPr; dsimp only at hGNm hNP hOP hP5 hPP hOR hR5 hRP hOL hL5 hLP hBodyEq
    congr 1
    · exact hGNm.trans hNP.symm
    · exact hOP.trans (hP5.trans hPP.symm)
    · exact hOR.trans (hR5.trans hRP.symm)
    · exact hOL.trans (hL5.trans hLP.symm)
    · exact hBodyEq.symm
  refine ⟨fun g hg => ?_, fun hK => ?_⟩
  · rw [← Array.find?_toList] at hg
    exact hEqOfMem g (List.mem_of_find?_eq_some hg) (beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == f0.name) hg))
  · have hInFilt : f5 ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList := by
      rw [Array.toList_filter, List.mem_filter]; exact ⟨hF5, by rw [hN5]; exact Std.HashSet.contains_iff_mem.mpr hK⟩
    obtain ⟨idx, hIdx, hAtF⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInFilt)
    have hIdxP : idx < pruned.functions.size := hPrFnsSz.symm ▸ hIdx
    have hAtP := hPrFnsAt idx hIdx hIdxP
    have hGEq : pruned.functions[idx] = fPr := hEqOfMem pruned.functions[idx] (Array.getElem_mem_toList hIdxP) (by rw [hAtP.1, hAtF, hN5])
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hNP], idx, by simpa using hIdxP, by simp [hGEq], fun j hj => ?_⟩
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hPrFnNd)
    have hNe := hPw j idx (by simpa using (Nat.lt_trans hj (by simpa using hIdxP))) (by simpa using hIdxP) hj
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
    rw [hGEq, hNP] at hNe; simp [beq_false_of_ne hNe]

private def RewindInM5 (m5 pruned : Fir.Wasm.Module) (frontPos : Nat) : Option Nat → Prop
  | none => ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList
  | some floorPos =>
      floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
      pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
      ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos)
        (m5.cacheGlobalCount + floorPos) ∈ m5.functions.toList

private theorem reserveRange_of_pruned_core
    (routed m5 pruned : Fir.Wasm.Module) (kept : Std.HashSet Name)
    (newMap : Std.HashMap Name Nat)
    (frontPos : Nat) (floorPos? : Option Nat)
    (hPrVal : validateModule pruned = .ok ())
    (hPrNoRt : pruned.runtimeOperations = #[])
    (hPrMem : pruned.memory = some ResidentRuntime.residentMemory)
    (hPrDS : pruned.dataSegments = #[])
    (hResetExp : ResidentPanicReport.resetName ∈ pruned.exports.toList)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name)
    (hRepFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f)
    (hNoFallback : ∀ fn ∈ routed.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoBounds : ∀ fn ∈ routed.functions.toList,
      (∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
      (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ b.name))
    (hFrontLt : frontPos < pruned.globals.size)
    (hFrontGlob : pruned.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocKept : ResidentAllocator.allocateName ∈ kept)
    (hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hRew5 : RewindInM5 m5 pruned frontPos floorPos?) :
    ∃ final : Fir.Wasm.Module,
      ResidentPanicReport.reserveRange floorReportDescriptor pruned = .ok final := by
  have hPrFnMem : ∀ fn ∈ pruned.functions.toList,
      ∃ orig ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList,
        fn.name = orig.name ∧
        orig.body.mapM (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok fn.body ∧
        fn.params = orig.params ∧ fn.results = orig.results ∧ fn.locals = orig.locals := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    exact ⟨(m5.functions.filter (fun f => kept.contains f.name))[i],
      Array.getElem_mem_toList h1, hAt.1, hAt.2.2.2.2, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1⟩
  have hFindAlloc := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.allocateFunction 0)
    (ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.allocateFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hAlloc5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).2 hAllocKept
  have hFindFront := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.frontierFunction 0)
    (ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.frontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hFindSetFront := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.setFrontierFunction 0)
    (ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.setFrontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hSetFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hRewindSpec :
      (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos)) ∨
        (∃ floorPos, floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
          pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
          (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
            f = ResidentAllocator.cacheAwareRewindFunction
              (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))) := by
    cases floorPos? with
    | none =>
        left
        exact (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
          (ResidentAllocator.rewindFunction 0)
          (ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos))
          (ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos))
          (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
          hRew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
    | some floorPos =>
        right
        obtain ⟨hFlLt, hFlNe, hFlGlob, hCARew5⟩ := hRew5
        refine ⟨floorPos, hFlLt, hFlNe, hFlGlob, ?_⟩
        exact (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
          (ResidentAllocator.cacheAwareRewindFunction 0 1)
          (ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos) (m5.cacheGlobalCount + floorPos))
          (ResidentAllocator.cacheAwareRewindFunction (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))
          (fun k => if k == 0 then m5.cacheGlobalCount + frontPos else m5.cacheGlobalCount + floorPos)
          (fun k => if k == 0 then pruned.cacheGlobalKinds.size + frontPos else pruned.cacheGlobalKinds.size + floorPos)
          hCARew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun k => by split <;> exact ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hRepFacts := panicReport_floor_helpers_facts
  obtain ⟨final, hResOk, _⟩ := reserveRange_ok_of_general_linked floorReportDescriptor pruned
    hPrVal hPrNoRt hPrMem hPrDS hRepFacts.1 hResetExp
    (fun f hf c hc hEqNm => by
      obtain ⟨orig, hOrigF, hONm, hRemap, hOP, hOR, hOL⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, hExact⟩ | hGe1
      · have hMatch := hRepFns f hf routed.functions[i] (Array.getElem_mem_toList hR) (by rw [← hOrigNm, ← hONm, hEqNm])
        have hFNR : ∀ x ∈ f.body, NoRuntimeOpInstr x := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.1 x hx)
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.2.1 x hx)
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.2.2.1 x hx)
        have hFTC : (TailCall.rewriteFunction f).1 = f := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).1
          · exact hRepFacts.2.2.2.2.1
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).2
        have hFNotRew : f.name ≠ ResidentAllocator.rewindName := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact hRepFacts.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.2
        have hOrigEqF : orig = f := (hExact (hMatch ▸ hFNR) (hMatch ▸ hFTC) (hMatch ▸ hFNotRew)).trans hMatch
        have hFNoG : f.body.all noGlobalAccessBool = true := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact panicReport_noGlobalAccess.1
          · exact hRepFacts.2.2.2.2.2.1
          · exact panicReport_noGlobalAccess.2
        rw [hOrigEqF] at hRemap hOP hOR hOL
        have hBEq : f.body = c.body := body_eq_of_remap_noGlobal hRemap hFNoG
        cases c; cases f; dsimp only at hEqNm hOP hOR hOL hBEq
        congr 1; exact hBEq.symm
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.1; dsimp [ResidentPanicReport.appendFunction] at hGe1; omega
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.2.1; dsimp [ResidentPanicReport.appendBoundsFunction] at hGe1; omega
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.2.2.1; dsimp [ResidentPanicReport.resetFunction] at hGe1; omega)
    (fun nm hnm c hc hEqNm => by
      obtain ⟨orig, hOrigF, hONm, _, _, _, _⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
      · exact hNoFallback routed.functions[i] (Array.getElem_mem_toList hR) (by rw [← hOrigNm, ← hONm, hEqNm]; exact hnm)
      · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.1 nm hnm)
        rw [← hONm, hEqNm, h0] at hGe1; omega)
    (fun c hc r hr hEqNm => by
      obtain ⟨orig, hOrigF, hONm, _, _, _, _⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
      · exact False.elim ((hNoBounds routed.functions[i] (Array.getElem_mem_toList hR)).2 r hr (by rw [← hOrigNm, ← hONm, hEqNm]))
      · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.2 r hr)
        rw [← hONm, hEqNm, h0] at hGe1; omega)
    ⟨frontPos, hFrontLt, hFrontGlob, hFindAlloc, hFindFront, hFindSetFront, hRewindSpec⟩
  exact ⟨final, hResOk⟩

set_option maxHeartbeats 1600000 in
/-- Phase D.2: Full `ResidentLinker.linkModule` + `ResidentPanicReport.installBounds` +
`ResidentPanicReport.reserveRange` succeeds on any post-`CachedExport.route` core-linkable
installed module, producing the final linked module `final` of `ResidentPanicReport.link`. -/
theorem linkModule_and_finalize_ok_of_core
    (prep inst routed : Fir.Wasm.Module) (entries : Array Name)
    (hEntNd : entries.toList.Nodup)
    (hValInst : validateModule inst = .ok ())
    (hRouteOk : CachedExport.route inst
        ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
          ResidentPanicReport.resetName) = .ok routed)
    (hValR : validateModule routed = .ok ())
    (hCacheR : CacheGlobalsBacked routed)
    (hMemR : routed.memory = some ResidentRuntime.residentMemory)
    (hDataR : routed.dataSegments = #[])
    (hNoExtR : routed.imports.filter (·.operation?.isNone) = #[])
    (hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag)
    (hRtShSame : routed.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared)
    (hCoreR : CoreLinkableModule routed)
    (hSrcZero : ∀ fn ∈ routed.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ routed.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hNoFallback : ∀ fn ∈ routed.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoBounds : ∀ fn ∈ routed.functions.toList,
      (∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
      (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ b.name))
    (hRepFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f)
    (hExpNoMem : routed.exports.any (·.toString == "memory") = false)
    (hEntInExp : ∀ e ∈ entries.toList, binaryName e ∈ routed.exports.toList)
    (hResetInExp : ResidentPanicReport.resetName ∈ routed.exports.toList)
    (hNoGTLoc : ∀ fn ∈ routed.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)) :
    ∃ (linked final : Fir.Wasm.Module),
      ResidentLinker.linkModule (closedReportPolicy prep entries) inst = .ok linked ∧
      ResidentPanicReport.installBounds floorReportDescriptor linked = linked ∧
      ResidentPanicReport.reserveRange floorReportDescriptor linked = .ok final := by
  let policy := closedReportPolicy prep entries
  let pubExports := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
    ResidentPanicReport.resetName
  have hPolVal : rlValidatePolicy policy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prep hEntNd
  have hPubNd : pubExports.toList.Nodup := closedReportPolicy_pubExports_nodup entries hEntNd
  -- Step 4 of `linkModule`: `availableCallSiteRewrites` is `#[rrGetTagCS]` or `#[]`, so `validateRewrites = .ok ()` and `refineFunctionLocals = id`!
  have hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[] := by
    rw [Array.filterMap_eq_empty_iff]; intro imp himp
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK]
    | external d =>
        have hIn : imp ∈ (routed.imports.filter (·.operation?.isNone)).toList := by
          rw [Array.toList_filter, List.mem_filter]; exact ⟨Array.mem_toList_iff.mpr himp, by simp [Import.operation?, hK]⟩
        rw [hNoExtR] at hIn; cases hIn
  have hAvailCS : rlAvailableCallSiteRewrites policy.steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] :=
    closedReportPolicy_availableCallSiteRewrites prep routed entries hNoExtDeclR hRtTagSame
  have hFactsR : ModuleShapeFacts routed := (moduleShapeFacts_iff routed).mp (ecValidateModuleParts hValR).1
  have hRImps : routed.imports = routed.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt routed hFactsR.importPrefixValid hNoExtR
  have hRFnNd : (routed.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFactsR.fnNamesNodup
  have ⟨hRIdxRt, _, hRCallEq⟩ := checkIndex_eq_of_runtimeImports routed hRImps hRFnNd
  have hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps routed) routed = .ok () :=
    closedReportPolicy_validateCallSiteRewrites prep routed entries hAvailCS fun hGT => by
      have hInGT : RuntimeOp.getTag ∈ routed.runtimeOperations.toList :=
        Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hGT)
      rw [hRCallEq, hRIdxRt]; simp [hInGT]
  have hRefIdR : (routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed))) =
      routed.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map, hAvailCS]
    split
    · exact refineFunctionLocals_eq_self_of_no_refinement ResidentRuntime.callSiteRewrites _ (by
        intro rw hrw; unfold ResidentRuntime.callSiteRewrites at hrw
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hrw
        rw [hrw]; rfl)
    · exact refineFunctionLocals_eq_self_of_no_refinement #[] _ (fun _ h => by simp at h)
  -- Step 5: `specializeCheckedDecrements routed`
  have hHasRel : policy.steps.contains .releases = true :=
    closedReportPolicy_hasReleases prep entries
  let mS := ResidentRelease.specializeCheckedDecrements routed
  have hMSAll := specializeCheckedDecrements_ok_of_validated_closed routed hValR hNoExtR hCacheR
  have hMSVal : validateModule mS = .ok () := hMSAll.1
  have hMSFns : mS.functions = routed.functions := by
    unfold mS ResidentRelease.specializeCheckedDecrements
    dsimp only; apply Array.ext (by simp); intro i _ _
    simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  have hMSRtMem : ∀ op, op ∈ mS.runtimeOperations.toList ↔ op ∈ routed.runtimeOperations.toList := by
    intro op
    have hCov := (runtimeOperationsCover_iff routed.runtimeOperations (collectRuntimeOps routed.functions)).mp hFactsR.rtOpsCover
    have hMapId : routed.functions.map ResidentRelease.specializeCheckedDecrementFunction = routed.functions := hMSFns
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hMapId, Array.mem_toList_iff]
    exact hCov op
  have hMSNoExt : mS.imports.filter (·.operation?.isNone) = #[] := hMSAll.2.2.2.1
  -- Step 6: `sourceTailCalls policy.steps mS = .ok mT`
  let mT : Fir.Wasm.Module := { mS with functions := mS.functions.map fun f => (TailCall.rewriteFunction f).1 }
  have hSTCOk : rlSourceTailCalls policy.steps mS = .ok mT :=
    sourceTailCalls_closedApplicationAvailable_ok prep mS entries
  have hMTVal : validateModule mT = .ok () := by
    obtain ⟨r, _, hElimF, hValR'⟩ := TailCall.eliminateDirectSelfCalls_total mS hMSVal
    have hEqR : r.module = mT := by
      unfold TailCall.eliminateDirectSelfCalls at hElimF
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, TailCall.rewriteFold] at hElimF
      rw [← hElimF]
    rw [← hEqR]; exact hValR'
  have hMTInits : mT.initializers = routed.initializers := rfl
  have hMTCache : CacheGlobalsBacked mT := by
    have hCacheBridge : ∀ fnName calls xs,
        CacheGlobalIndicesBackedInInstrs routed fnName calls xs →
        CacheGlobalIndicesBackedInInstrs mT fnName calls xs := by
      intro fnName calls xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
          | cons hd tl =>
              intro hAll
              unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
              refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
              cases hd with
              | globalGet _ _ | globalSet _ _ => exact hAll.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1, ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
              | _ => trivial
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
    have h1 : i < routed.functions.size := by simpa [mT, hMSFns] using hi
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by
      simp [mT, hMSFns]
    rw [hAt]
    exact hCacheBridge _ _ _ (tailCall_rewriteFunction_preserves_cacheGlobalBacked routed routed.functions[i]
      (hCacheR routed.functions[i] (Array.getElem_mem h1)))
  have hMTShapeAt : ∀ i (h1 : i < routed.functions.size) (h2 : i < mT.functions.size),
      mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 ∧
      mT.functions[i].name = routed.functions[i].name ∧
      mT.functions[i].params = routed.functions[i].params ∧
      mT.functions[i].results = routed.functions[i].results ∧
      mT.functions[i].locals = routed.functions[i].locals := by
    intro i h1 h2
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by simp [mT, hMSFns]
    have hTC := Coverage.tailCall_rewrite_preserves_shape routed.functions[i]
    exact ⟨hAt, hAt ▸ hTC.1, hAt ▸ hTC.2.1, hAt ▸ hTC.2.2.1, hAt ▸ hTC.2.2.2⟩
  have hMTFnsSz : mT.functions.size = routed.functions.size := by simp [mT, hMSFns]
  have hMTCore : CoreLinkableModule mT :=
    ⟨fun op hop => hCoreR.1 op (Array.mem_toList_iff.mp ((hMSRtMem op).mp (Array.mem_toList_iff.mpr hop))),
     hCoreR.2.1, hCoreR.2.2.1, hCoreR.2.2.2⟩
  have hMTTagSame : mT.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag := by
    rw [← hRtTagSame]; cases h : routed.runtimeOperations.contains .getTag with
    | true => exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ((hMSRtMem _).mpr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))))
    | false =>
        cases h2 : mT.runtimeOperations.contains .getTag with
        | false => rfl
        | true =>
            have hIn := (hMSRtMem _).mp (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h2))
            rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at h; cases h
  have hMTShSame : mT.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared := by
    rw [← hRtShSame]; cases h : routed.runtimeOperations.contains .isShared with
    | true => exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ((hMSRtMem _).mpr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))))
    | false =>
        cases h2 : mT.runtimeOperations.contains .isShared with
        | false => rfl
        | true =>
            have hIn := (hMSRtMem _).mp (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h2))
            rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at h; cases h
  -- Phase A: `plan1_ok_of_core_linkable` on `mT`!
  have hMTNoExt : mT.imports.filter (·.operation?.isNone) = #[] := hMSNoExt
  have hMTExpNoMem : mT.exports.any (·.toString == "memory") = false := hExpNoMem
  have hMTMem : mT.memory = some ResidentRuntime.residentMemory := hMemR
  obtain ⟨m2, hPlan1Ok, hM2Val, hM2Cache, hM2Mem, hM2Imps, hM2Inits, hM2CD, hM2CDesc, hM2DS,
      hM2Sz, hM2Pref, hM2NewFam, hM2ExpSub, hM2AllocExp, hM2FamFns, hM2FamExps, hM2RtSpec, hM2RtNd,
      frontPos, hFrontLt2, hFrontGlob2, hAllocIn2, hOnceIn2, hDecIn2⟩ :=
    plan1_ok_of_core_linkable mT hMTVal hMTCache hMTNoExt
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        rw [(hMTShapeAt i hR hi).2.1]
        exact hSrcZero routed.functions[i] (Array.getElem_mem_toList hR))
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        rw [(hMTShapeAt i hR hi).2.1]
        exact hNoProbe routed.functions[i] (Array.getElem_mem_toList hR))
      hMTExpNoMem (Or.inr hMTMem)
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        have hS := hMTShapeAt i hR hi
        rw [hS.2.2.1, hS.2.2.2.2]
        exact hNoGTLoc routed.functions[i] (Array.getElem_mem_toList hR))
      hMTCore
  -- Phase B: `internalizeCacheSets_ok_of_post_plan1` on `m2`!
  obtain ⟨m3, floorPos?, hCacheOk, hM3Val, hM3Cache, hM3Mem, hM3Imps, hM3Inits, hM3CD, hM3CDesc, hM3DS,
      hM3Sz, hM3Pref, hM3NewFam, hM3ExpSub, hM3FamFns, hM3FamExps, hM3RtSpec, hM3RtNd,
      hFrontLt3, hFrontGlob3, hFrontFn3, hSetFrontFn3, hAllocFn3, hRecFn3, hOomFn3, hOnceFn3, hDecIn3, hRewind3⟩ :=
    internalizeCacheSets_ok_of_post_plan1 m2 frontPos hM2Val hM2Cache hM2Mem hM2Imps
      hM2FamFns hM2FamExps (hM2CDesc ▸ hMTCore.2.2.1) (hM2CDesc ▸ hMTCore.2.2.2)
      hFrontLt2 hFrontGlob2 hAllocIn2 hOnceIn2 hDecIn2
  -- Phase C: `plan2_ok_of_post_cacheSets` on `m3`!
  have hM3NoProbe : ∀ fn ∈ m3.functions.toList, fn.name ≠ rlRewriteProbeName := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    by_cases hLt2 : i < m2.functions.size
    · rw [(hM3Pref i hLt2 hi).1]
      by_cases hLtT : i < mT.functions.size
      · rw [(hM2Pref i hLtT hLt2).1, (hMTShapeAt i (hMTFnsSz ▸ hLtT) hLtT).2.1]
        exact hNoProbe routed.functions[i] (Array.getElem_mem_toList (hMTFnsSz ▸ hLtT))
      · have hGe1 := hM2NewFam i (Nat.le_of_not_lt hLtT) hLt2
        intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hGe1; omega
    · have hGe1 := hM3NewFam i (Nat.le_of_not_lt hLt2) hi
      intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hGe1; omega
  have hM3AllOps : ∀ op ∈ m3.runtimeOperations.toList,
      (rsbRuntimeName? op).isSome = true ∨
      ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true) := by
    intro op hop
    obtain ⟨hIn2, hNoCS⟩ := hM3RtSpec op hop
    obtain ⟨hInT, hKeep13⟩ := hM2RtSpec op hIn2
    exact coreOp_post_cacheSets_classify op (hMTCore.1 op (Array.mem_toList_iff.mp hInT)) hKeep13 hNoCS
  obtain ⟨m4, hPlan2Ok, hM4Val, hM4Cache, hM4Mem, hM4NoImp, hM4NoRt, hM4Globs, hM4Inits, hM4CD, hM4CDesc, hM4DS,
      hM4Sz, hM4Pref, hM4NewFam, hM4ExpSub, hM4FamFns, hM4FamExps⟩ :=
    plan2_ok_of_post_cacheSets m3 hM3Val hM3Cache hM3Mem hM3Imps hM3RtNd hM3FamFns hM3NoProbe hM3FamExps
      hM3AllOps
      ⟨_, hAllocFn3, rfl, rfl⟩ ⟨_, hRecFn3, rfl, rfl⟩ ⟨_, hOomFn3, rfl, rfl⟩ ⟨_, hOnceFn3, rfl, rfl⟩ hDecIn3
  -- Phase D.1: `helperTailCalls` on `m4`!
  let m5 := rlHelperTailCalls mT.functions.size m4
  obtain ⟨hM5Val, hM5Cache, hM5Mem, hM5NoImp, hM5NoRt, hM5Exps, hM5Globs, hM5Inits, hM5CD, hM5CDesc, hM5DS,
      hM5Sz, hM5ShapeAt, hM5FamFns⟩ :=
    helperTailCalls_ok_of_post_plan2 m4 mT.functions.size hM4Val hM4Cache hM4Mem hM4NoImp hM4NoRt hM4FamFns
  -- Combine `applyStepsPlanned`
  have hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT = .ok m5 := by
    rw [applyStepsPlanned_closedApp_split mT.functions.size prep mT entries]
    simp only [← hMTTagSame, ← hMTShSame]
    simp only [hPlan1Ok, hCacheOk, hPlan2Ok, Bind.bind, Except.bind, pure, Except.pure, m5]
  -- Track `pubExports ⊆ m5.exports`
  have hPubSub5 : ∀ e ∈ pubExports.toList, e ∈ m5.exports.toList := by
    intro e he
    rw [hM5Exps]
    simp only [pubExports, Array.toList_push, Array.toList_append, List.mem_append, List.mem_singleton] at he
    rcases he with (hEnt | hAllocE) | rfl
    · rw [Array.toList_map] at hEnt; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hEnt
      exact hM4ExpSub _ (hM3ExpSub _ (hM2ExpSub _ (hEntInExp x hx)))
    · exact hM4ExpSub _ (hM3ExpSub _ (hM2AllocExp e hAllocE))
    · exact hM4ExpSub _ (hM3ExpSub _ (hM2ExpSub _ hResetInExp))
  -- Phase D.2: Dead-code pruning via Part 2 `pruneToExports_ok_of_validated_closed`
  obtain ⟨pruned, kept, hPruneOk, hPrVal, hPrNoImp, hPrNoRt, hPrExp, hPrGlobs, hPrMem, hPrDS,
      hPrCD, hPrCDesc, hPrInits, hPrFnsSz, hPrFnsAt, hKeptExp, _⟩ :=
    pruneToExports_ok_of_validated_closed m5 pubExports hM5Val hM5NoImp hM5Cache hPubNd hPubSub5
  -- Prove `ResidentLinker.linkModule policy inst = .ok pruned`
  have hCheckPost : rlCheckPostconditions policy pruned = .ok () := by
    unfold rlCheckPostconditions
    rw [hPrMem, hM5Mem]
    have hMemNe : (some ResidentRuntime.residentMemory != some ResidentRuntime.residentMemory) = false := by decide
    simp only [policy, closedReportPolicy, ResidentLinker.closedApplicationAvailablePolicy,
      Option.map, hPrVal, hMemNe, hPrNoImp, hPrNoRt, hPrExp, pubExports,
      beq_self_eq_true, decide_true, Array.isEmpty, Array.size_empty,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
  have hLinkModOk : ResidentLinker.linkModule policy inst = .ok pruned :=
    linkModule_of_parts policy inst routed mT m5 pruned pubExports
      hPolVal hValInst rfl rfl hRouteOk hValCS hRefIdR hHasRel hSTCOk hMTVal
      hApplyPlannedOk (hPruneOk false) hCheckPost
  -- Track every function in `m5` back to `mT` (routed) or an added helper (`coreFamilyOfName ≥ 1`)
  have hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h4 : i < m4.functions.size := hM5Sz ▸ hi
    have h5Sh := hM5ShapeAt i h4 hi
    by_cases hLt3 : i < m3.functions.size
    · by_cases hLt2 : i < m2.functions.size
      · by_cases hLtT : i < mT.functions.size
        · have hR : i < routed.functions.size := hMTFnsSz ▸ hLtT
          left
          refine ⟨i, hR, ?_, fun hNR hTC hNotRew => ?_⟩
          · rw [h5Sh.1, (hM4Pref i hLt3 h4).1, (hM3Pref i hLt2 hLt3).1, (hM2Pref i hLtT hLt2).1, (hMTShapeAt i hR hLtT).2.1]
          · have hEqT : mT.functions[i] = routed.functions[i] := by rw [(hMTShapeAt i hR hLtT).1, hTC]
            have hEq2 : m2.functions[i] = routed.functions[i] := by
              rw [(hM2Pref i hLtT hLt2).2.2 (hEqT ▸ hNR), hEqT]
            have hEq3 : m3.functions[i] = routed.functions[i] := by
              rw [(hM3Pref i hLt2 hLt3).2.2 (hEq2 ▸ hNotRew) (hEq2 ▸ hNR), hEq2]
            have hEq4 : m4.functions[i] = routed.functions[i] := by
              rw [(hM4Pref i hLt3 h4).2.2 (hEq3 ▸ hNR), hEq3]
            rw [h5Sh.2.2.2.1 hLtT, hEq4]
        · right
          rw [h5Sh.1, (hM4Pref i hLt3 h4).1, (hM3Pref i hLt2 hLt3).1]
          exact hM2NewFam i (Nat.le_of_not_lt hLtT) hLt2
      · right
        rw [h5Sh.1, (hM4Pref i hLt3 h4).1]
        exact hM3NewFam i (Nat.le_of_not_lt hLt2) hLt3
    · right
      rw [h5Sh.1]
      exact hM4NewFam i (Nat.le_of_not_lt hLt3) h4
  -- Every function in `pruned` corresponds to a kept function in `m5` with identical name
  have hPrFnMem : ∀ fn ∈ pruned.functions.toList,
      ∃ orig ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList,
        fn.name = orig.name ∧
        orig.body.mapM (remapInstruction m5.initializers
          ((m5.initializers.filter kept.contains).zipIdx.foldl
            (init := Std.HashMap.emptyWithCapacity (m5.initializers.filter kept.contains).size)
            fun indices (name, index) => indices.insert name index)
          m5.cacheGlobalCount (2 * (m5.initializers.filter kept.contains).size)) = .ok fn.body ∧
        fn.params = orig.params ∧ fn.results = orig.results ∧ fn.locals = orig.locals := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    exact ⟨(m5.functions.filter (fun f => kept.contains f.name))[i],
      Array.getElem_mem_toList h1, hAt.1, hAt.2.2.2.2, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1⟩
  -- `installBounds floorReportDescriptor pruned = pruned`
  have hNoSilentBounds : ∀ fn ∈ pruned.functions.toList,
      ∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn ≠ b := by
    intro fn hfn b hb hEq
    obtain ⟨orig, hOrigF, hNm, _, _, _, _⟩ := hPrFnMem fn hfn
    have hOrigM5 : orig ∈ m5.functions.toList := by
      rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
    rcases hM5FnOrigin orig hOrigM5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
    · exact (hNoBounds routed.functions[i] (Array.getElem_mem_toList hR)).1 b hb (by rw [← hOrigNm, ← hNm, hEq])
    · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.1 b hb)
      rw [← hNm, hEq, h0] at hGe1; omega
  have hInstBoundsEq : ResidentPanicReport.installBounds floorReportDescriptor pruned = pruned :=
    installBounds_eq_self_of_no_array_bounds floorReportDescriptor pruned hNoSilentBounds
  -- Now discharge all hypotheses of Part 3 `reserveRange_ok_of_general_linked`!
  have hM5CK : m5.cacheGlobalKinds.size = m5.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hM5Val
  have hPrCK : pruned.cacheGlobalKinds.size = pruned.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hPrVal
  have hM3CK : m3.cacheGlobalKinds.size = m3.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hM3Val
  have hCK35 : m3.cacheGlobalKinds.size = m5.cacheGlobalCount := by
    rw [hM3CK]; unfold Module.cacheGlobalCount
    rw [show m5.initializers = m4.initializers from hM5Inits, hM4Inits]
  have hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size := by
    rw [hPrCK]; simp [Module.cacheGlobalCount, hPrInits]
  have hM5PresNoRt : ∀ f ∈ m3.functions.toList,
      (∀ x ∈ f.body, NoRuntimeOpInstr x) → (TailCall.rewriteFunction f).1 = f → f ∈ m5.functions.toList := by
    intro f hf hNR hTC
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have h4 : i < m4.functions.size := Nat.lt_of_lt_of_le hi hM4Sz
    have h5 : i < m5.functions.size := hM5Sz.symm ▸ h4
    have hEq4 : m4.functions[i] = m3.functions[i] := (hM4Pref i hi h4).2.2 hNR
    have hEq5 : m5.functions[i] = m3.functions[i] := by
      rw [(hM5ShapeAt i h4 h5).2.2.2.2 (hEq4 ▸ hTC), hEq4]
    rw [← hEq5]; exact Array.getElem_mem_toList h5
  have hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff pruned).mp (ecValidateModuleParts hPrVal).1).fnNamesNodup
  have hM5FnNd : (m5.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m5).mp (ecValidateModuleParts hM5Val).1).fnNamesNodup
  have hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hAllocFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).2.2.1
  have hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hFrontFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).1
  have hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hSetFrontFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).2.1
  have hAllocKept : ResidentAllocator.allocateName ∈ kept :=
    hKeptExp _ (by simp [pubExports, ResidentLinker.allocatorExports])
  have hRew5 : RewindInM5 m5 pruned frontPos floorPos? := by
    cases floorPos? with
    | none =>
        exact hM5PresNoRt _ (hCK35 ▸ hRewind3)
          (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
            (ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos))
            (by unfold ResidentAllocator.functions; simp))
          (allocator_tailCall_eq_self _ 0).2.2.2.2.2.1
    | some floorPos =>
        obtain ⟨hFlLt, hFlNe, hFlGlob, hCARew3⟩ := hRewind3
        exact ⟨by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFlLt, hFlNe,
          by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFlGlob,
          hM5PresNoRt _ (hCK35 ▸ hCARew3)
            (cacheAwareRewind_noRt_noCacheGlob _ _ 0 (Nat.zero_le _) (Nat.zero_le _)).1
            (allocator_tailCall_eq_self _ _).2.2.2.2.2.2⟩
  obtain ⟨final, hResOk⟩ := reserveRange_of_pruned_core routed m5 pruned kept _ frontPos floorPos?
    hPrVal hPrNoRt (hPrMem.trans hM5Mem) (by rw [hPrDS, hM5DS, hM4DS, hM3DS, hM2DS]; exact hDataR)
    (by rw [hPrExp]; simp [pubExports]) hPrFnNd hM5FnNd hPrCKEq hPrFnsSz hPrFnsAt
    hM5FnOrigin hRepFns hNoFallback hNoBounds
    (by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFrontLt3)
    (by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFrontGlob3)
    hAllocKept hAlloc5 hFront5 hSetFront5 hRew5
  exact ⟨pruned, final, hLinkModOk, hInstBoundsEq, hResOk⟩


end Fir.Compiler.LinkCoverageGeneral
