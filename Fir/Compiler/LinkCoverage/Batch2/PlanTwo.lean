import Fir.Compiler.LinkCoverage.Batch2.CacheGlobals
import Fir.Compiler.LinkCoverage.Batch2.ScalarBoxes
import Fir.Compiler.LinkCoverage.Batch2.Numeric
import Fir.Compiler.LinkCoverage.Batch2.Floats
import Fir.Compiler.LinkCoverage.Batch2.StringLiterals

/-! The second linking plan succeeds. -/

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
  have hM3Cover := (runtimeOperationsValid_iff m3 m3.checkIndex.callSignature? m3.runtimeOperations (collectRuntimeOps m3.functions)).mp hFacts3.rtOpsCover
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
      (by rw [hFns3]; simp only [probe1, Array.append_assoc]; rfl) hSkelEmpty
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
      (by rw [hFns4]; simp only [Array.append_assoc]; rfl) hSkelEmpty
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
    refine (congrArg (fun probe => collectRuntimeOps
      (skeletons3 ++ #[probe] ++ (sbFns ++ plan2BigHelpers ++ fltFns))) hP4).trans ?_
    show collectRuntimeOps (skeletons3 ++ #[_] ++ _) = _
    rw [collectRuntimeOps_of_probe_and_noRt skeletons3 (sbFns ++ plan2BigHelpers ++ fltFns) _ rlRewriteProbeName hSkelEmpty (fun f hf => by
      simp only [Array.toList_append, List.mem_append] at hf
      rcases hf with (hSb | hBig) | hFlt
      · exact hSbNR f hSb
      · exact hBigNR f hBig
      · exact hFltNR f hFlt)]
    rw [collectRuntimeOps_probe_blocks rlRewriteProbeName p4Items (by
      refine (congrArg List.Nodup hFilt4).mpr ?_
      rw [Array.toList_filter]; exact hRtNd.filter _)]
    refine (congrArg List.toArray hFilt4).trans ?_
    rw [Array.toArray_toList]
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
    rw [hFns5]; simp [newFns, Array.append_assoc]; rfl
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
      exact Array.mem_toList_iff.mpr (hM3Cover.1 op (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨f, hf, x, hx, hX⟩)))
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
        have hIn := Array.mem_toList_iff.mpr (hM3Cover.1 op (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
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
      (runtimeOperationsValid_of_cover _ _ _ _ (by simp [m4, hCol4Empty, runtimeOperationsCover])),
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
          have hIn := Array.mem_toList_iff.mpr (hM3Cover.1 op (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
          obtain ⟨nm, hLook, _⟩ := hPlan2Total op hIn
          rw [hLook] at hNone; cases hNone)
        (fun op nm s ⟨x, hx, hX⟩ hLook hRtSig => by
          have hIn := Array.mem_toList_iff.mpr (hM3Cover.1 op (Array.mem_toList_iff.mp ((hM3RtMem op).mpr ⟨g, hg, x, hx, hX⟩)))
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

end Fir.Compiler.LinkCoverageGeneral
