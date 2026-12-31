import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch1

/-! Cache globals survive replacing runtime operations by calls. -/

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

end Fir.Compiler.LinkCoverageGeneral
