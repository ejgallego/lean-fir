import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.AfterMap

/-! The linking step for reference count increments. -/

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

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

/-- Helper: `noCacheGlobal` and `noRt` for `ResidentReferenceCount.incrementFunction`. -/
theorem noCacheGlobal_and_noRt_rrc_inc (c ord amount : Nat) (check : Bool) (fn : Function)
    (hFn : ResidentReferenceCount.incrementFunction ord amount check = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  have hIncEq : ∀ a0, (a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold) →
      normRemapInstrs id (rrcIncrementBody amount) = normRemapInstrs id (rrcIncrementBody a0) := by
    intro a0 hIff
    have hNil : normRemapInstrs id [] = [] := rfl
    by_cases hA : amount ≤ Concrete.stickyRefCountThreshold
    · have h0 := hIff.mpr hA
      simp only [rrcIncrementBody, hA, h0, ↓reduceIte,
        normRemapInstrs_append, normRemapInstrs_cons, hNil, normRemapInstr]
    · have h0 : ¬ a0 ≤ Concrete.stickyRefCountThreshold := fun h => hA (hIff.mp h)
      simp only [rrcIncrementBody, hA, h0, ↓reduceIte,
        normRemapInstrs_append, normRemapInstrs_cons, hNil, normRemapInstr]
  have hStep : ∀ (a0 : Nat) (hIff : a0 ≤ Concrete.stickyRefCountThreshold ↔ amount ≤ Concrete.stickyRefCountThreshold),
      (match ResidentReferenceCount.incrementFunction 0 a0 check with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
      NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
    intro a0 hIff hDec
    cases h0 : ResidentReferenceCount.incrementFunction 0 a0 check with
    | error _ => rw [h0] at hDec; cases hDec
    | ok ref =>
        rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
        have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
          unfold ResidentReferenceCount.incrementFunction at hFn h0
          simp only [pure, Except.pure, Except.ok.injEq] at hFn h0
          subst hFn; subst h0
          cases check <;>
            simp only [rrcHeapBody, rrcAlignedHeapBody, rrcLiveHeapBody, normRemapInstrs_append,
              normRemapInstrs_cons, normRemapInstr, hIncEq a0 hIff]
        exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
          fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
  cases check <;> by_cases hLe : amount ≤ Concrete.stickyRefCountThreshold
  · exact hStep 0 (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep 0 (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)
  · exact hStep (Concrete.stickyRefCountThreshold + 1) (by unfold Concrete.stickyRefCountThreshold at hLe ⊢; constructor <;> intro <;> omega) (by decide +kernel)

/-- Stage 10 → 11: `.increments`. -/
theorem plan1_step_increments
    (m pm10 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt10 : Plan1State m pm10 10) :
    ∃ pm11,
      rlApplyStep false .increments pm10 = .ok pm11 ∧
      Plan1State m pm11 11 := by
  unfold rlApplyStep rlTransform ResidentReferenceCount.internalizeIncrements
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem10 : pm10.memory = some ResidentRuntime.residentMemory := hSt10.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm10.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem10]; decide
  have hFrOnce := plan1State_name_fresh hSt10 hVal hSrcZero ResidentReferenceCount.incrementOnceName
    (by rw [coreFamilyOfName_incOnce]; omega)
  let mod10' : Fir.Wasm.Module := { pm10 with functions := pm10.functions.push rrcIncOnceFn }
  let ops := pm10.runtimeOperations.filter ResidentReferenceCount.isIncrement
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm10.runtimeOperations _ (plan1State_rtOpsNodup hSt10)
  let buildFn : RuntimeOp × Nat → Except ResidentReferenceCount.LinkError rrcBinding := fun (operation, ordinal) => do
    let name := ResidentReferenceCount.incrementName ordinal
    if mod10'.imports.any (·.declaration? == some name) ||
        mod10'.functions.any (·.name == name) || mod10'.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← match operation with
      | .inc amount check => ResidentReferenceCount.incrementFunction ordinal amount check
      | _ => throw .unsupportedOperation
    return rrcBindingMk operation name function
  have hNeOnce : ∀ (ord : Nat), rrcIncOnceFn.name ≠ ResidentReferenceCount.incrementName ord := by
    intro ord hEq
    change ResidentReferenceCount.incrementOnceName = Name.mkSimple s!"fir_inc_{ord}" at hEq
    unfold ResidentReferenceCount.incrementOnceName Name.mkSimple at hEq
    injection hEq with _ hS
    have hC := congrArg (fun s => (s.toList)[8]?) hS
    have hDig := nat_toDigitsCore_digits (ord + 1) ord [] (fun _ h => by cases h)
    have hHead : (Nat.repr ord).toList[0]? ≠ some 'o' := by
      cases hL : (Nat.repr ord).toList with
      | nil => simp
      | cons ch tl =>
          have hIn : ch ∈ Nat.toDigits 10 ord := by
            have : (Nat.repr ord).toList = Nat.toDigits 10 ord := by unfold Nat.repr; exact String.toList_ofList
            rw [← this, hL]; exact List.mem_cons_self
          have hR := hDig ch hIn
          intro hO; simp only [List.getElem?_cons_zero, Option.some.injEq] at hO; subst hO
          exact absurd hR (by decide)
    simp only [toString, id_eq, String.toList_append] at hC
    change some 'o' = (Nat.repr ord).toList[0]? at hC
    exact hHead hC.symm
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rrcBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentReferenceCount.incrementName p.2 ∧
          (∃ amt chk, p.1 = .inc amt chk ∧ ResidentReferenceCount.incrementFunction p.2 amt chk = .ok fn) ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      cases op with
      | inc amt chk =>
          have hFr := plan1State_name_fresh hSt10 hVal hSrcZero (ResidentReferenceCount.incrementName ord)
            (by rw [coreFamilyOfName_inc ord]; omega)
          have hModFns : mod10'.functions.any (·.name == ResidentReferenceCount.incrementName ord) = false := by
            simp only [mod10', ← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
            rw [Array.any_toList, hFr.2.1, Bool.false_or]
            cases hE : (rrcIncOnceFn.name == ResidentReferenceCount.incrementName ord)
            · rfl
            · exact absurd (beq_iff_eq.mp hE) (hNeOnce ord)
          refine ⟨rrcBindingMk (.inc amt chk) (ResidentReferenceCount.incrementName ord)
            (ResidentReferenceCount.incrementFunction ord amt chk |>.toOption.get!), ?_, rfl, rfl,
            ⟨amt, chk, rfl, rfl⟩, rfl, by simp [ResidentReferenceCount.incrementFunction, Function.signature, RuntimeOp.signature, Except.toOption, Option.get!, pure, Except.pure]⟩
          dsimp only [buildFn]
          change (if pm10.imports.any _ || mod10'.functions.any _ || pm10.exports.contains _ then _ else _) = _
          rw [hFr.1, hModFns, hFr.2.2]; rfl
      | _ => simp [ResidentReferenceCount.isIncrement] at hOpIn)
  let bindings : Array rrcBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rrcBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentReferenceCount.incrementName i ∧
          (∃ amt chk, ops[i] = .inc amt chk ∧ ResidentReferenceCount.incrementFunction i amt chk = .ok fn) ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_inc_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rrcBindingMk op _ _ => op) (match b with | rrcBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rrcBindingMk op _ _ => op)
    (fun b => match b with | rrcBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rrcRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  have hOnceNoRt : NoCacheGlobalAccessInInstrs m.cacheGlobalCount rrcIncOnceFn.body ∧ ∀ i ∈ rrcIncOnceFn.body, NoRuntimeOpInstr i :=
    ⟨noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)⟩
  have hOnceRewId : rrcIncOnceFn.body.map (rrcRewriteInstr names) = rrcIncOnceFn.body :=
    noRuntimeOp_map_runtimeCallMap_id names.get? (rrcRewriteInstr names) hMapRW rrcIncOnceFn.body hOnceNoRt.2
  let baseFns := pm10.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) }
  let addedWrappers := bindings.map fun b => match b with | rrcBindingMk _ _ fn => fn
  let added := #[rrcIncOnceFn] ++ addedWrappers
  have hBaseMod10' : mod10'.functions.map (fun f => { f with body := f.body.map (rrcRewriteInstr names) }) = baseFns.push rrcIncOnceFn := by
    apply Array.toList_inj.mp; simp [mod10', baseFns, Array.toList_push, hOnceRewId]
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
    rcases haf with rfl | hInW
    · exact hOnceNoRt
    · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
      obtain ⟨amt, chk, _, hFn⟩ := hP.2.2.1
      exact noCacheGlobal_and_noRt_rrc_inc m.cacheGlobalCount i amt chk f hFn
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm10.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt10 names.get? (rrcRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm10.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt10.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm)
    pm10.exports hSt10.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rrcBindingMk _ nm _ => nm)) pm10.exports =
      (bindings.toList.map fun b => match b with | rrcBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm10.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt11 := pm10.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm11 : Fir.Wasm.Module := {
    pm10 with
    imports := rt11.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rrcBindingMk _ nm _ => nm)) pm10.exports
    runtimeOperations := rt11 }
  have hForInOk : ∀ (stepFn : rrcBinding → Array Function → Except ResidentReferenceCount.LinkError (ForInStep (Array Function))),
      (∀ o n f fns, stepFn (rrcBindingMk o n f) fns =
        if fns.any (·.name == n) then throw (ResidentReferenceCount.LinkError.reservedDeclaration n)
        else pure (ForInStep.yield (fns.push f))) →
      ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
        (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) })
        stepFn = .ok (baseFns ++ added) := by
    intro stepFn hStepFn
    have hInner : ∃ out,
        (ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
          (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) })
          stepFn >>= fun res => pure res) = .ok out ∧ out = baseFns ++ added := by
      rw [hBaseMod10']
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns.push rrcIncOnceFn ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray)
      · simp
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotA : ((baseFns.push rrcIncOnceFn) ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, Array.toList_push, List.any_append, List.any_append,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm10.functions.toList.map (fun g => { g with body := g.body.map (rrcRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt10 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_inc i]; omega)
                have hT : pm10.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hE : (rrcIncOnceFn.name == n)
            · rfl
            · exact absurd (beq_iff_eq.mp hE) (by rw [hPi.2.1]; exact hNeOnce i)
          · cases hA : (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rrcBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨((baseFns.push rrcIncOnceFn) ++ (pre.map fun b => match b with | rrcBindingMk _ _ fn => fn).toArray).push f,
          by rw [hStepFn]; simp only [hNotA, Bool.false_eq_true, ↓reduceIte, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by
          rw [hRes]; apply Array.toList_inj.mp; simp [added, addedWrappers, Array.toList_push]
        exact ⟨baseFns ++ added, by rw [hResEq]; rfl, rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hInner
    cases hF : ForIn.forIn (m := Except ResidentReferenceCount.LinkError) bindings
        (mod10'.functions.map fun f => { f with body := f.body.map (rrcRewriteInstr names) }) stepFn with
    | error e => rw [hF] at hOut; cases hOut
    | ok v => rw [hF] at hOut; simpa [Bind.bind, Except.bind, pure, Except.pure] using hOut
  refine ⟨pm11, ?_, ?_⟩
  · rw [hMemEq, hFrOnce.1, hFrOnce.2.1, hFrOnce.2.2]; simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, ⟨amt, chk, hOpEq, hFn⟩, _⟩ := hP
      have hFr := plan1State_name_fresh hSt10 hVal hSrcZero (ResidentReferenceCount.incrementName i)
        (by rw [coreFamilyOfName_inc i]; omega)
      have hModFns : mod10'.functions.any (·.name == ResidentReferenceCount.incrementName i) = false := by
        simp only [mod10', ← Array.any_toList, Array.toList_push, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        rw [Array.any_toList, hFr.2.1, Bool.false_or]
        cases hE : (rrcIncOnceFn.name == ResidentReferenceCount.incrementName i)
        · rfl
        · exact absurd (beq_iff_eq.mp hE) (hNeOnce i)
      rw [hOpEq]; dsimp only
      change (if pm10.imports.any _ || mod10'.functions.any _ || pm10.exports.contains _ then _ else _) = _
      rw [hFr.1, hModFns, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    have hNamesEq11 : ∀ (g : Std.HashMap RuntimeOp Name → rrcBinding → Std.HashMap RuntimeOp Name),
        (∀ acc o n f, g acc (rrcBindingMk o n f) = acc.insert o n) →
        bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
      intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
    rw [hNamesEq11 _ (fun _ _ _ _ => rfl)]
    rw [hForInOk _ (fun o n f fns => by dsimp only; cases fns.any (·.name == n) <;> rfl)]
    simp only [pm11, rt11, hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hWEq : (addedWrappers.map (·.name)).toList = bindings.toList.map (fun b => match b with | rrcBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      dsimp only [added]
      rw [Array.map_append, Array.toList_append, List.nodup_append, hWEq]
      simp only [Array.toList_map, List.toList_toArray, List.map_cons, List.map_nil, List.nodup_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and]
      refine ⟨hNmNd, fun a ha b0 hb0 hEq => ?_⟩
      simp only [List.mem_singleton] at ha; subst ha; subst hEq
      obtain ⟨b, hb, hNmB⟩ := List.mem_map.mp hb0
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNmB ⊢
      exact hNeOnce i (by rw [← hP.2.1, ← hNmB])
    exact plan1State_step_runtimeMap hVal hNoExt hSt10 (by omega) (by omega) (fun h => by omega) names.get?
      (rrcRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
        rcases haf with rfl | hInW
        · exact ⟨by rw [show rrcIncOnceFn.name = ResidentReferenceCount.incrementOnceName from rfl, coreFamilyOfName_incOnce],
            hNoC, fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩
        · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
          exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_inc i], hNoC,
            fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          simp only [added, Array.toList_append, List.mem_append]; right
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun _ _ hIn10 => by
        have hInO : RuntimeOp.inc 1 true ∈ ops.toList := by simp [ops, Array.toList_filter, ResidentReferenceCount.isIncrement, hIn10]
        obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
        have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = .inc 1 true from hEqO] at hG
        rw [hG]; rfl)
      (fun _ hLt => by omega)
      rfl
      (fun op hOpM => by
        by_cases hK10 : plan1Keep 10 op = true
        · have hIn10 : op ∈ pm10.runtimeOperations.toList := by
            rw [hSt10.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK10⟩
          cases hInc : ResidentReferenceCount.isIncrement op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn10, hInc⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK10, hG]; simp [plan1Keep, hInc]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hInc]
              rw [hK10, hNamesSpec.2 op hNot]; simp only [plan1Keep, hInc] at hK10 ⊢; simpa [plan1Keep] using hK10
        · have hK10F : plan1Keep 10 op = false := Bool.eq_false_iff.mpr hK10
          rw [hK10F, Bool.false_and]
          have hStep11 : plan1Keep 11 op = (plan1Keep 10 op && !ResidentReferenceCount.isIncrement op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep11, hK10F, Bool.false_and])
      rfl (by simp only [pm11, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm11, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; simp only [added, Array.map_append, Array.toList_append, List.mem_append]; right
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm11], fun _ h => by simp at h⟩
      ⟨Or.inr hMem10, fun _ => hMem10⟩
      (fun res _ _ _ hMemR _ af haf => by
        simp only [added, Array.toList_append, List.mem_append, List.mem_singleton] at haf
        rcases haf with rfl | hInW
        · exact validateFunction_incrementOnce res (hMemR (by simp [pm11, hMem10]))
        · rw [Array.toList_map] at hInW; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hInW
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
          obtain ⟨amt, chk, _, hFn⟩ := hP.2.2.1
          exact validateFunction_increment res i amt chk f (hMemR (by simp [pm11, hMem10])) hFn)
      (fun h => by omega) (fun h => by omega)

end Fir.Compiler.LinkCoverageGeneral
