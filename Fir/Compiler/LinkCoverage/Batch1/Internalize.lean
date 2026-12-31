import Fir.Compiler.LinkCoverage.Batch1.RuntimeCalls

/-! Internalizing runtime operations preserves the plan invariant. -/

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

theorem rrInternalizeOpsUnchecked_ok
    (bindings : Array rrRuntimeBinding) (pm : Fir.Wasm.Module)
    (hOpsIn : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk op _ _ => op ∈ pm.runtimeOperations.toList)
    (hImps : ∃ ops0 : Array RuntimeOp, pm.imports = ops0.mapIdx runtimeImport)
    (hImpsEmp : bindings.isEmpty = true → pm.imports = pm.runtimeOperations.mapIdx runtimeImport)
    (hMem : pm.memory = none ∨ pm.memory = some ResidentRuntime.residentMemory)
    (hFresh : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk _ nm _ => ∀ fn ∈ pm.functions.toList, fn.name ≠ nm)
    (hConsistentFn : ∀ b1 ∈ bindings.toList, ∀ b2 ∈ bindings.toList,
      match b1, b2 with
      | rrRuntimeBindingMk _ n1 f1, rrRuntimeBindingMk _ n2 f2 => n1 = n2 → f1 = f2)
    (hConsistentNm : ∀ b1 ∈ bindings.toList, ∀ b2 ∈ bindings.toList,
      match b1, b2 with
      | rrRuntimeBindingMk o1 n1 _, rrRuntimeBindingMk o2 n2 _ => o1 = o2 → n1 = n2)
    (hFnMeta : ∀ b ∈ bindings.toList,
      match b with | rrRuntimeBindingMk _ nm fn => fn.name = nm ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i)
    (hExpNd : firstDuplicateIndexed? pm.exports = none) :
    ∃ (pm' : Fir.Wasm.Module) (added : Array Function) (names : Std.HashMap RuntimeOp Name),
      rrInternalizeOpsUnchecked bindings pm = .ok pm' ∧
      (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op nm _ => names.get? op = some nm) ∧
      (∀ op, (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op) → names.get? op = none) ∧
      pm'.functions =
        (pm.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) ++ added ∧
      (added.map (·.name)).toList.Nodup ∧
      (∀ af ∈ added.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
      (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ added.toList) ∧
      pm'.runtimeOperations =
        pm.runtimeOperations.filter (fun op => !(bindings.map (fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0)).contains op) ∧
      pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport ∧
      firstDuplicateIndexed? pm'.exports = none ∧
      (∀ e, e ∈ pm'.exports.toList ↔ e ∈ pm.exports.toList ∨
        e ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm)).toList) ∧
      (bindings.isEmpty = true → pm' = pm) ∧
      (bindings.isEmpty = false → pm'.memory = some ResidentRuntime.residentMemory) ∧
      pm'.globals = pm.globals ∧
      pm'.initializers = pm.initializers ∧
      pm'.closureDispatch = pm.closureDispatch ∧
      pm'.closureDescriptors = pm.closureDescriptors ∧
      pm'.dataSegments = pm.dataSegments := by
  by_cases hEmp : bindings.isEmpty = true
  · have hEqE : bindings = #[] := Array.isEmpty_iff.mp hEmp
    subst hEqE
    refine ⟨pm, #[], ∅, ?_, fun _ h => by simp at h, fun _ _ => by simp, ?_, by simp,
      fun _ h => by simp at h, fun _ h => by simp at h, ?_, hImpsEmp hEmp, hExpNd, fun e => by simp,
      fun _ => rfl, (fun h => by cases h), rfl, rfl, rfl, rfl, rfl⟩
    · unfold rrInternalizeOpsUnchecked; simp [pure, Except.pure]
    · simp only [Array.append_empty]
      have hId : ∀ (xs : List Instruction), xs.map (rrRewriteRuntimeInstrBatch ∅) = xs := by
        intro xs
        induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
        | _ sz ih =>
            subst hSz; cases xs with
            | nil => rfl
            | cons i rest =>
                rw [List.map_cons, ih (sizeOf rest) (by simp +arith) rest rfl]
                congr 1
                have hi := rrRewriteRuntimeInstrBatch_isRuntimeCallMap ∅ i
                cases i with
                | call t =>
                    cases t with
                    | declaration _ => exact hi
                    | runtime op =>
                        have hN : (∅ : Std.HashMap RuntimeOp Name).get? op = none := by simp
                        simp only [hN] at hi; exact hi
                | block l b => rw [hi, ih (sizeOf b) (by simp +arith) b rfl]
                | loop l b => rw [hi, ih (sizeOf b) (by simp +arith) b rfl]
                | ifElse t e => rw [hi, ih (sizeOf t) (by simp +arith) t rfl, ih (sizeOf e) (by simp +arith) e rfl]
                | _ => exact hi
      apply Array.ext (by simp)
      intro i h1 h2; simp only [Array.getElem_map]
      cases hFi : pm.functions[i]
      simp [hId]
    · apply Array.toList_inj.mp
      rw [Array.toList_filter]
      simpa using (list_filter_true pm.runtimeOperations.toList).symm
  · have hEmpF : bindings.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    -- Step 1: check `for binding in bindings` (availableOperations & importedDeclarations)
    let availOps := pm.runtimeOperations.foldl
      (init := Std.HashSet.emptyWithCapacity pm.runtimeOperations.size)
      fun operations operation => operations.insert operation
    let impDecls := pm.imports.foldl
      (init := Std.HashSet.emptyWithCapacity pm.imports.size)
      fun declarations import_ =>
        match import_.declaration? with
        | some name => declarations.insert name
        | none => declarations
    have hImpEmpty : ∀ nm, impDecls.contains nm = false := by
      intro nm
      have hGo : ∀ (xs : List Fir.Wasm.Import) (s : Std.HashSet Name),
          (∀ imp ∈ xs, imp.declaration? = none) → s.contains nm = false →
          (xs.foldl (fun acc imp => match imp.declaration? with | some n => acc.insert n | none => acc) s).contains nm = false := by
        intro xs; induction xs with
        | nil => intro s _ hs; exact hs
        | cons hd tl ih =>
            intro s hAll hs
            rw [List.foldl_cons, hAll hd List.mem_cons_self]
            exact ih s (fun y hy => hAll y (List.mem_cons_of_mem _ hy)) hs
      dsimp only [impDecls]; rw [← Array.foldl_toList]
      apply hGo
      · intro imp hImp; obtain ⟨ops0, hImpsEq⟩ := hImps; rw [hImpsEq] at hImp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp
        simp [runtimeImport, Import.declaration?]
      · exact Std.HashSet.contains_emptyWithCapacity
    have hAvailIn : ∀ b ∈ bindings.toList,
        availOps.contains (match b with | rrRuntimeBindingMk op _ _ => op) = true := by
      intro b hb; rcases b with ⟨op, nm, fn⟩
      dsimp only [availOps]; rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, List.any_eq_true]
      exact ⟨op, hOpsIn _ hb, beq_self_eq_true _⟩
    -- Step 3: build `names` map
    let names := bindings.foldl
      (init := Std.HashMap.emptyWithCapacity bindings.size)
      fun names binding => names.insert (match binding with | rrRuntimeBindingMk op _ _ => op)
        (match binding with | rrRuntimeBindingMk _ nm _ => nm)
    have hNamesSpec : (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op nm _ => names.get? op = some nm) ∧
        (∀ op, (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk op0 _ _ => op0 ≠ op) → names.get? op = none) := by
      let pairs := bindings.toList.map fun b => match b with | rrRuntimeBindingMk op nm _ => (op, nm)
      have hFoldEq : names = pairs.foldl (fun acc p => acc.insert p.1 p.2) (Std.HashMap.emptyWithCapacity bindings.size) := by
        dsimp only [names, pairs]; rw [← Array.foldl_toList, List.foldl_map]
      rw [hFoldEq]
      have hC := hashMap_get?_foldl_insert_consistent pairs (Std.HashMap.emptyWithCapacity bindings.size) (by
        intro p hp q hq hEq
        obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp hp
        obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hq
        rcases b1 with ⟨o1, n1, f1⟩; rcases b2 with ⟨o2, n2, f2⟩
        exact hConsistentNm _ hb1 _ hb2 hEq)
      constructor
      · intro b hb; rcases b with ⟨op, nm, fn⟩
        exact hC.1 (op, nm) (List.mem_map.mpr ⟨rrRuntimeBindingMk op nm fn, hb, rfl⟩)
      · intro op hNot
        rw [hC.2 op (by
          intro p hp; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
          rcases b with ⟨op0, nm0, fn0⟩; exact hNot _ hb)]
        simp
    -- Step 4: rewrite functions and deduplicate/append `addedFunctions`
    let baseFns := pm.functions.map fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }
    let initByName := baseFns.foldl
      (init := Std.HashMap.emptyWithCapacity (baseFns.size + bindings.size))
      fun byName fn => byName.insert fn.name fn
    have hInitByNameFresh : ∀ b ∈ bindings.toList,
        match b with | rrRuntimeBindingMk _ nm _ => initByName.get? nm = none := by
      intro b hb; rcases b with ⟨op, nm, fn⟩; dsimp only
      let pairs := baseFns.toList.map fun f => (f.name, f)
      have hEqF : initByName = pairs.foldl (fun acc p => acc.insert p.1 p.2)
          (Std.HashMap.emptyWithCapacity (baseFns.size + bindings.size)) := by
        dsimp only [initByName, pairs]; rw [← Array.foldl_toList, List.foldl_map]
      rw [hEqF, hashMap_get?_foldl_insert]
      have hNone : pairs.reverse.find? (fun p => p.1 == nm) = none := by
        rw [List.find?_eq_none]
        intro p hp hEq
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
        rw [show baseFns.toList = pm.functions.toList.map (fun f => { f with body := f.body.map (rrRewriteRuntimeInstrBatch names) }) from Array.toList_map] at hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact hFresh _ hb g hg (beq_iff_eq.mp hEq)
      rw [hNone]; simp
    have hExtEmp : pm.imports.filter (·.operation?.isNone) = #[] := by
      obtain ⟨ops0, hImpsEq⟩ := hImps; rw [hImpsEq]; exact runtimeImports_filter_none _
    -- Evaluate all 3 `forIn` loops directly on `rrInternalizeOpsUnchecked` via `exists_except_forIn_bind`!
    let P2 : List rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function → Prop :=
      fun pre st =>
        let (fns, byNm, accAdd) := st
        fns = baseFns ++ accAdd ∧
        (accAdd.map (·.name)).toList.Nodup ∧
        (∀ af ∈ accAdd.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
        (∀ b ∈ pre, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ accAdd.toList) ∧
        (∀ nm f, byNm.get? nm = some f →
          (nm ∉ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ n _ => n)).toList) ∨
          (f ∈ accAdd.toList ∧ f.name = nm ∧ ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ n fn => n = nm ∧ fn = f)) ∧
        (∀ af ∈ accAdd.toList, byNm.get? af.name = some af)
    have hP2Init : P2 [] (baseFns, initByName, #[]) :=
      ⟨by simp, by simp, (fun _ h => by simp at h), (fun _ h => by cases h),
        (fun nm f hG => Or.inl (fun hIn => by
          rw [Array.toList_map] at hIn
          obtain ⟨b, hb, hNm⟩ := List.mem_map.mp hIn
          rcases b with ⟨o, n, fn⟩; dsimp only at hNm; subst hNm
          have := hInitByNameFresh _ hb; rw [this] at hG; cases hG)),
        (fun _ h => by simp at h)⟩
    have hP2Step : ∀ (body : rrRuntimeBinding → Array Function × Std.HashMap Name Function × Array Function →
          Except ResidentRuntime.LinkError (ForInStep (Array Function × Std.HashMap Name Function × Array Function))),
        (∀ b (fns : Array Function) (byNm : Std.HashMap Name Function) (accAdd : Array Function),
          match b with
          | rrRuntimeBindingMk _ nm fn =>
              (byNm.get? nm = none → body b (fns, byNm, accAdd) = Except.ok (ForInStep.yield (fns.push fn, byNm.insert nm fn, accAdd.push fn))) ∧
              (byNm.get? nm = some fn → body b (fns, byNm, accAdd) = Except.ok (ForInStep.yield (fns, byNm, accAdd)))) →
        ∀ pre b suf st, bindings.toList = pre ++ b :: suf → P2 pre st →
          ∃ s', body b st = .ok (.yield s') ∧ P2 (pre ++ [b]) s' := by
      intro body hBody pre b suf st hEq ⟨hFns, hNd, hSub, hPreIn, hByNm, hAccIn⟩
      rcases st with ⟨fns, byNm, accAdd⟩
      have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
      rcases b with ⟨op, nm, fn⟩
      have hFnNm : fn.name = nm := (hFnMeta _ hbIn).1
      cases hG : byNm.get? nm with
      | none =>
          have hNotInAcc : nm ∉ (accAdd.map (·.name)).toList := by
            intro hM; rw [Array.toList_map] at hM
            obtain ⟨af, haf, hAfEq⟩ := List.mem_map.mp hM
            have := hAccIn af haf; rw [hAfEq, hG] at this; cases this
          refine ⟨(fns.push fn, byNm.insert nm fn, accAdd.push fn), (hBody _ fns byNm accAdd).1 hG, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only at hFns ⊢; rw [hFns, Array.push_append]
          · rw [Array.map_push, Array.toList_push, List.nodup_append]
            refine ⟨hNd, by simp, fun a ha b0 hb0 hEq0 => ?_⟩
            simp only [List.mem_singleton] at hb0; subst hb0; subst hEq0
            rw [hFnNm] at ha; exact hNotInAcc ha
          · intro af haf; rw [Array.toList_push, List.mem_append, List.mem_singleton] at haf
            rcases haf with hO | hEqAf
            · exact hSub af hO
            · exact ⟨rrRuntimeBindingMk op nm fn, hbIn, hEqAf⟩
          · intro b0 hb0; rw [List.mem_append, List.mem_singleton] at hb0
            rcases hb0 with hP0 | rfl
            · rcases b0 with ⟨o0, n0, f0⟩
              rw [Array.toList_push]; exact List.mem_append_left _ (hPreIn _ hP0)
            · rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self
          · intro nm0 f0 hG0
            rw [Std.HashMap.get?_insert] at hG0
            by_cases hEq0 : (nm == nm0) = true
            · simp only [hEq0, ↓reduceIte, Option.some.injEq] at hG0
              have hNmEq := beq_iff_eq.mp hEq0; subst hNmEq; subst hG0
              exact Or.inr ⟨by rw [Array.toList_push]; exact List.mem_append_right _ List.mem_cons_self,
                hFnNm, rrRuntimeBindingMk op nm fn, hbIn, rfl, rfl⟩
            · simp only [hEq0, Bool.false_eq_true, ↓reduceIte] at hG0
              rcases hByNm nm0 f0 hG0 with hL | ⟨hA, hN, hEx⟩
              · exact Or.inl hL
              · exact Or.inr ⟨by rw [Array.toList_push]; exact List.mem_append_left _ hA, hN, hEx⟩
          · intro af haf; rw [Array.toList_push, List.mem_append, List.mem_singleton] at haf
            rw [Std.HashMap.get?_insert]
            rcases haf with hO | hEqAf
            · have hNe : (nm == af.name) = false := by
                cases hb : (nm == af.name)
                · rfl
                · have hE := beq_iff_eq.mp hb
                  exact absurd (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨af, hO, hE.symm⟩) hNotInAcc
              simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact hAccIn af hO
            · subst hEqAf; simp [hFnNm]
      | some existing =>
          have hInNames : nm ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ n _ => n)).toList := by
            rw [Array.toList_map]; exact List.mem_map.mpr ⟨rrRuntimeBindingMk op nm fn, hbIn, rfl⟩
          rcases hByNm nm existing hG with hNot | ⟨hExIn, _, b0, hb0, hNm0, hFn0⟩
          · exact absurd hInNames hNot
          · have hEqEx : existing = fn := by
              rcases b0 with ⟨o0, n0, f0⟩
              have := hConsistentFn _ hb0 _ hbIn hNm0
              rw [← hFn0, this]
            subst hEqEx
            refine ⟨(fns, byNm, accAdd), (hBody _ fns byNm accAdd).2 hG, hFns, hNd, hSub, ?_, hByNm, hAccIn⟩
            intro b1 hb1; rw [List.mem_append, List.mem_singleton] at hb1
            rcases hb1 with hP1 | rfl
            · exact hPreIn _ hP1
            · exact hExIn
    let P3 : List rrRuntimeBinding → Array Name × Std.HashSet Name → Prop :=
      fun pre st =>
        let (exps, es) := st
        exps.toList.Nodup ∧
        (∀ x, es.contains x = true ↔ x ∈ exps.toList) ∧
        (∀ e, e ∈ exps.toList ↔ e ∈ pm.exports.toList ∨
          e ∈ pre.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm))
    have hP3Init : P3 [] (pm.exports, pm.exports.foldl
        (init := Std.HashSet.emptyWithCapacity (pm.exports.size + bindings.size))
        fun names name => names.insert name) :=
      ⟨firstDuplicateIndexed?_none_nodup _ hExpNd, fun x => by
        rw [← Array.foldl_toList, hashSet_contains_foldl_insert]
        simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, List.any_eq_true, beq_iff_eq]
        exact ⟨fun ⟨y, hy, hEq⟩ => hEq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩, fun e => by simp⟩
    have hP3Step : ∀ (body : rrRuntimeBinding → Array Name × Std.HashSet Name →
          Except ResidentRuntime.LinkError (ForInStep (Array Name × Std.HashSet Name))),
        (∀ b (exps : Array Name) (es : Std.HashSet Name),
          match b with
          | rrRuntimeBindingMk _ nm _ =>
              (es.contains nm = true → body b (exps, es) = Except.ok (ForInStep.yield (exps, es))) ∧
              (es.contains nm = false → body b (exps, es) = Except.ok (ForInStep.yield (exps.push nm, es.insert nm)))) →
        ∀ pre b suf st, bindings.toList = pre ++ b :: suf → P3 pre st →
          ∃ s', body b st = .ok (.yield s') ∧ P3 (pre ++ [b]) s' := by
      intro body hBody pre b suf st _ ⟨hNd, hEs, hMem⟩
      rcases st with ⟨exps, es⟩; rcases b with ⟨op, nm, fn⟩
      by_cases hC : es.contains nm = true
      · refine ⟨(exps, es), (hBody _ exps es).1 hC, hNd, hEs, fun e => ?_⟩
        rw [hMem e, List.map_append, List.mem_append]
        have hIn : nm ∈ exps.toList := (hEs nm).mp hC
        have hIn0 := (hMem nm).mp hIn
        constructor
        · intro h; rcases h with hO | hP; exact Or.inl hO; exact Or.inr (Or.inl hP)
        · intro h; rcases h with hO | (hP | hEq)
          · exact Or.inl hO
          · exact Or.inr hP
          · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hEq; subst hEq; exact hIn0
      · have hCF : es.contains nm = false := Bool.eq_false_iff.mpr hC
        refine ⟨(exps.push nm, es.insert nm), (hBody _ exps es).2 hCF, ?_, ?_, fun e => ?_⟩
        · rw [Array.toList_push, List.nodup_append]
          refine ⟨hNd, by simp, fun a ha b0 hb0 hEq => ?_⟩
          simp only [List.mem_singleton] at hb0; subst hb0; subst hEq
          exact hC ((hEs a).mpr ha)
        · intro x; rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hEs x,
            Array.toList_push, List.mem_append, List.mem_singleton]
          exact ⟨fun h => h.elim (fun hEq => Or.inr hEq.symm) Or.inl,
            fun h => h.elim Or.inr (fun hEq => Or.inl hEq.symm)⟩
        · rw [Array.toList_push, List.mem_append, List.mem_singleton, hMem e,
            List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton]
          constructor
          · rintro ((hO | hP) | rfl)
            · exact Or.inl hO
            · exact Or.inr (Or.inl hP)
            · exact Or.inr (Or.inr rfl)
          · rintro (hO | (hP | rfl))
            · exact Or.inl (Or.inl hO)
            · exact Or.inl (Or.inr hP)
            · exact Or.inr rfl
    let Q : Fir.Wasm.Module → Prop := fun pm' =>
      ∃ added : Array Function,
        pm'.functions = baseFns ++ added ∧
        (added.map (·.name)).toList.Nodup ∧
        (∀ af ∈ added.toList, ∃ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => af = fn) ∧
        (∀ b ∈ bindings.toList, match b with | rrRuntimeBindingMk _ _ fn => fn ∈ added.toList) ∧
        pm'.runtimeOperations =
          pm.runtimeOperations.filter (fun op => !(bindings.map (fun b => match b with | rrRuntimeBindingMk op0 _ _ => op0)).contains op) ∧
        pm'.imports = pm'.runtimeOperations.mapIdx runtimeImport ∧
        firstDuplicateIndexed? pm'.exports = none ∧
        (∀ e, e ∈ pm'.exports.toList ↔ e ∈ pm.exports.toList ∨
          e ∈ (bindings.map (fun b => match b with | rrRuntimeBindingMk _ nm _ => nm)).toList) ∧
        pm'.memory = some ResidentRuntime.residentMemory ∧
        pm'.globals = pm.globals ∧ pm'.initializers = pm.initializers ∧
        pm'.closureDispatch = pm.closureDispatch ∧ pm'.closureDescriptors = pm.closureDescriptors ∧
        pm'.dataSegments = pm.dataSegments
    have hRun : ∃ pm', rrInternalizeOpsUnchecked bindings pm = .ok pm' ∧ Q pm' := by
      unfold rrInternalizeOpsUnchecked
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte, Bind.bind]
      apply exists_except_forIn_bind (P := fun _ _ => True)
      · trivial
      · intro pre b suf _ hEq _
        have hb : b ∈ bindings.toList := by rw [hEq]; simp
        have hAv := hAvailIn b hb
        rcases b with ⟨op, nm, fn⟩
        have hFoldNone : ∀ (f : Std.HashSet Name → Fir.Wasm.Import → Std.HashSet Name) (s : Std.HashSet Name),
            (∀ acc imp, imp.declaration? = none → f acc imp = acc) →
            pm.imports.foldl f s = s := by
          intro f s hf
          obtain ⟨ops0, hImpsEq⟩ := hImps
          rw [← Array.foldl_toList, hImpsEq]
          have hGo : ∀ (l : List Fir.Wasm.Import) (acc : Std.HashSet Name),
              (∀ imp ∈ l, imp.declaration? = none) → l.foldl f acc = acc := by
            intro l; induction l with
            | nil => intro acc _; rfl
            | cons a tl ih =>
                intro acc hA; rw [List.foldl_cons, hf acc a (hA a List.mem_cons_self)]
                exact ih acc (fun x hx => hA x (List.mem_cons_of_mem _ hx))
          exact hGo _ s (fun imp himp => by
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp himp
            simp [runtimeImport, Fir.Wasm.Import.declaration?])
        dsimp only [availOps] at hAv
        exact ⟨PUnit.unit, by
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          rw [hAv, hFoldNone _ _ (fun acc imp hN => by rw [hN])]
          simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_eq_true, ↓reduceIte], trivial⟩
      · intro _ _
        rcases hMem with hMemN | hMemR
        · simp only [hMemN, pure, Except.pure]
          dsimp only [Except.bind]
          change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
          apply exists_except_forIn_bind (P := P2)
          · exact hP2Init
          · exact hP2Step _ (fun b fns byNm accAdd => by
              rcases b with ⟨op, nm, fn⟩
              refine ⟨fun hN => by simp [← Std.HashMap.get?_eq_getElem?, hN, Bind.bind, Except.bind, pure, Except.pure], fun hS => ?_⟩
              have hRefl : (fn == fn) = true := beq_self_eq_true _
              simp [← Std.HashMap.get?_eq_getElem?, hS, hRefl, Bind.bind, Except.bind, pure, Except.pure])
          · intro res2 ⟨hFns2, hAddNd, hAddSub, hAllInAdd, _, _⟩
            change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
            apply exists_except_forIn_bind (P := P3)
            · exact hP3Init
            · exact hP3Step _ (fun b exps es => by
                rcases b with ⟨op, nm, fn⟩
                exact ⟨fun hT => by simp [hT, Bind.bind, Except.bind, pure, Except.pure], fun hF => by simp [hF, Bind.bind, Except.bind, pure, Except.pure]⟩)
            · intro res3 ⟨hNd3, _, hMem3⟩
              have hAddNoRt : ∀ af ∈ res2.2.2.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i := by
                intro af haf; obtain ⟨b, hb, hEq⟩ := hAddSub af haf
                rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq; exact (hFnMeta _ hb).2
              have hRtEq := updateRuntimeOps_of_noRuntimeOp pm.runtimeOperations
                (bindings.map fun b => match b with | rrRuntimeBindingMk op _ _ => op) res2.2.2 hAddNoRt
              refine ⟨_, rfl, res2.2.2, hFns2, hAddNd, hAddSub, hAllInAdd, hRtEq, by simp [hExtEmp],
                firstDuplicateIndexed?_none_of_nodup_poly _ hNd3,
                fun e => by simpa [Array.toList_map] using hMem3 e,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hReflM : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
          simp only [hMemR, hReflM, ↓reduceIte, pure, Except.pure]
          dsimp only [Except.bind]
          change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
          apply exists_except_forIn_bind (P := P2)
          · exact hP2Init
          · exact hP2Step _ (fun b fns byNm accAdd => by
              rcases b with ⟨op, nm, fn⟩
              refine ⟨fun hN => by simp [← Std.HashMap.get?_eq_getElem?, hN, Bind.bind, Except.bind, pure, Except.pure], fun hS => ?_⟩
              have hRefl : (fn == fn) = true := beq_self_eq_true _
              simp [← Std.HashMap.get?_eq_getElem?, hS, hRefl, Bind.bind, Except.bind, pure, Except.pure])
          · intro res2 ⟨hFns2, hAddNd, hAddSub, hAllInAdd, _, _⟩
            change ∃ pm', Except.bind (ForIn.forIn (m := Except ResidentRuntime.LinkError) bindings _ _) _ = .ok pm' ∧ Q pm'
            apply exists_except_forIn_bind (P := P3)
            · exact hP3Init
            · exact hP3Step _ (fun b exps es => by
                rcases b with ⟨op, nm, fn⟩
                exact ⟨fun hT => by simp [hT, Bind.bind, Except.bind, pure, Except.pure], fun hF => by simp [hF, Bind.bind, Except.bind, pure, Except.pure]⟩)
            · intro res3 ⟨hNd3, _, hMem3⟩
              have hAddNoRt : ∀ af ∈ res2.2.2.toList, ∀ i ∈ af.body, NoRuntimeOpInstr i := by
                intro af haf; obtain ⟨b, hb, hEq⟩ := hAddSub af haf
                rcases b with ⟨o, n, f⟩; dsimp only at hEq; subst hEq; exact (hFnMeta _ hb).2
              have hRtEq := updateRuntimeOps_of_noRuntimeOp pm.runtimeOperations
                (bindings.map fun b => match b with | rrRuntimeBindingMk op _ _ => op) res2.2.2 hAddNoRt
              refine ⟨_, rfl, res2.2.2, hFns2, hAddNd, hAddSub, hAllInAdd, hRtEq, by simp [hExtEmp],
                firstDuplicateIndexed?_none_of_nodup_poly _ hNd3,
                fun e => by simpa [Array.toList_map] using hMem3 e,
                rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨pm', hOk, added, hFns, hAddNd, hAddSub, hAllInAdd, hRtEq, hImpsEq, hExpNd', hExpMem,
      hMem', hGlobs, hInits, hCD, hCDesc, hDS⟩ := hRun
    exact ⟨pm', added, names, hOk, hNamesSpec.1, hNamesSpec.2, hFns, hAddNd, hAddSub, hAllInAdd,
      hRtEq, hImpsEq, hExpNd', hExpMem, (fun h => by rw [hEmpF] at h; cases h),
      fun _ => hMem', hGlobs, hInits, hCD, hCDesc, hDS⟩

end Fir.Compiler.LinkCoverageGeneral
