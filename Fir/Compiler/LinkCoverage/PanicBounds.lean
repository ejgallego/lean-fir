import Fir.Compiler.LinkCoverage.DeadCode
import Fir.Compiler.LinkCoverage.AllocatorBodies

/-! Installing the bounds of the panic report. -/

namespace Fir.Compiler.LinkCoverage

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

open Internal

attribute [local instance] instReflBEqFVarId_fir instLawfulBEqFVarId_fir instReflBEqSignature instLawfulBEqSignature
  instDecidableEqFVarId_fir instLawfulHashableFVarId_fir instLawfulHashableAbiKind
  instLawfulHashableArrayAbiKind instLawfulHashableCallTarget instLawfulBEqImportKey
  instLawfulHashableImportKey instLawfulBEqValueType instDecidableEqAbiKind
  instLawfulBEqMemoryDecl

/-! ### Part 3C: General `ResidentPanicReport.installBounds` + `reserveRange` Coverage -/

private theorem collectInstruction_preserves_inv :
    ∀ (i : Instruction) (ops : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
      ops.size ≤ (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size ∧
      ((∀ op, s.contains op = true → 0 < ops.size) →
        ∀ op, (collectRuntimeOpsFrom.collectInstruction (ops, s) i).2.contains op = true →
          0 < (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size) ∧
      ((∀ op, s.contains op = true → 0 < ops.size) →
        ¬ LinkerNoRuntimeOpInstr i →
        0 < (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size) := by
  intro i ops s
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction
          exact ⟨Nat.le_refl _, fun h => h, fun _ hN => absurd (by simp [LinkerNoRuntimeOpInstr]) hN⟩
      | runtime op =>
          unfold collectRuntimeOpsFrom.collectInstruction
          dsimp only
          by_cases hC : s.contains op = true
          · rw [ite_eq_left hC]
            exact ⟨Nat.le_refl _, fun h => h, fun h _ => h op hC⟩
          · rw [ite_eq_right hC]
            refine ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
  | block label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ LinkerNoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hG := go body ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨hG.1, hG.2.1, fun hInv hNot => hG.2.2 hInv ?_⟩
      apply Classical.byContradiction
      intro hNoEx
      apply hNot
      unfold LinkerNoRuntimeOpInstr
      intro x hx
      apply Classical.byContradiction
      intro hNx
      exact hNoEx ⟨x, hx, hNx⟩
  | loop label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ LinkerNoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hG := go body ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨hG.1, hG.2.1, fun hInv hNot => hG.2.2 hInv ?_⟩
      apply Classical.byContradiction
      intro hNoEx
      apply hNot
      unfold LinkerNoRuntimeOpInstr
      intro x hx
      apply Classical.byContradiction
      intro hNx
      exact hNoEx ⟨x, hx, hNx⟩
  | ifElse t e =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ LinkerNoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hT := go t ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      have hE := go e (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s)).1
        (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s)).2
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨Nat.le_trans hT.1 hE.1, fun hInv => hE.2.1 (hT.2.1 hInv), ?_⟩
      intro hInv hNot
      have hEx : (∃ x ∈ t, ¬ LinkerNoRuntimeOpInstr x) ∨ (∃ x ∈ e, ¬ LinkerNoRuntimeOpInstr x) := by
        apply Classical.byContradiction
        intro hNo
        apply hNot
        unfold LinkerNoRuntimeOpInstr
        constructor
        · intro x hx; apply Classical.byContradiction; intro hNx; exact hNo (Or.inl ⟨x, hx, hNx⟩)
        · intro x hx; apply Classical.byContradiction; intro hNx; exact hNo (Or.inr ⟨x, hx, hNx⟩)
      rcases hEx with hExT | hExE
      · exact Nat.lt_of_lt_of_le (hT.2.2 hInv hExT) hE.1
      · exact hE.2.2 (hT.2.1 hInv) hExE
  | _ =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact ⟨Nat.le_refl _, fun h => h, fun _ hN => absurd (by simp [LinkerNoRuntimeOpInstr]) hN⟩
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

theorem noRuntimeOpInstr_of_collectRuntimeOps_empty {fns : Array Function}
    (hEmpty : collectRuntimeOps fns = #[]) :
    ∀ f ∈ fns, ∀ i ∈ f.body, LinkerNoRuntimeOpInstr i := by
  have hList : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
          0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        (∃ x ∈ xs, ¬ LinkerNoRuntimeOpInstr x) →
        0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
    intro xs
    induction xs with
    | nil => intro o st; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
    | cons x rest ih =>
        intro o st
        have h1 := collectInstruction_preserves_inv x o st
        have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
          (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
        simp only [List.foldl_cons]
        refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
        intro hInv ⟨y, hy, hNot⟩
        rcases List.mem_cons.mp hy with rfl | hMemR
        · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
        · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      o.size ≤ (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, st)).1.size ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        (∃ f ∈ fs, ∃ i ∈ f.body, ¬ LinkerNoRuntimeOpInstr i) →
        0 < (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, st)).1.size) := by
    intro fs
    induction fs with
    | nil => intro o st; exact ⟨Nat.le_refl _, fun _ ⟨_, h, _⟩ => by cases h⟩
    | cons f rest ih =>
        intro o st
        have hB := hList f.body o st
        have hR := ih (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1
          (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2
        simp only [List.foldl_cons]
        refine ⟨Nat.le_trans hB.1 hR.1, ?_⟩
        intro hInv ⟨g, hg, i, hi, hNot⟩
        rcases List.mem_cons.mp hg with rfl | hMemR
        · exact Nat.lt_of_lt_of_le (hB.2.2 hInv ⟨i, hi, hNot⟩) hR.1
        · exact hR.2 (hB.2.1 hInv) ⟨g, hMemR, i, hi, hNot⟩
  intro f hf i hi
  apply Classical.byContradiction
  intro hNot
  have hPos : 0 < (collectRuntimeOps fns).size := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    dsimp only
    rw [← Array.foldl_toList]
    exact (hFns fns.toList #[] _).2 (fun op hop => by simp at hop)
      ⟨f, Array.mem_toList_iff.mpr hf, i, hi, hNot⟩
  rw [hEmpty] at hPos
  simp at hPos

private theorem beq_self_alloc_and_rpr :
    (ResidentAllocator.allocateFunction 0 == ResidentAllocator.allocateFunction 0) = true ∧
    (ResidentAllocator.frontierFunction 0 == ResidentAllocator.frontierFunction 0) = true ∧
    (ResidentAllocator.setFrontierFunction 0 == ResidentAllocator.setFrontierFunction 0) = true ∧
    (ResidentAllocator.rewindFunction 0 == ResidentAllocator.rewindFunction 0) = true ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor == ResidentPanicReport.appendFunction floorReportDescriptor) = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor == ResidentPanicReport.resetFunction floorReportDescriptor) = true := by
  decide

/-- **Part 3C (General `ResidentPanicReport.installBounds` + `reserveRange` Coverage):**
For ANY validated linked module `m` with:
- `m.runtimeOperations = #[]`, `m.memory = some ResidentRuntime.residentMemory`,
  `m.dataSegments = #[]`, `m.initializers = #[]`, `m.globals = #[rprHeapStartGlobal]`,
- `ResidentPanicReport.resetName ∈ m.exports`,
- any panic-report function present in `m.functions` matches `floorReportDescriptor`
  (and no `appendBoundsName` function is present),
- no `ResidentFallback.helperNames` and no `ResidentArray.boundsFunctions` in `m.functions`,
- the 4 public allocator functions (`frontier`, `setFrontier`, `rewind`, `allocate`) present
  at frontier index `0`:
1. `ResidentPanicReport.installBounds floorReportDescriptor m = m` (no-op);
2. `ResidentPanicReport.reserveRange floorReportDescriptor m = .ok final` with
   `Fir.Wasm.validateModule final = .ok ()`,
   `final.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }`,
   `final.imports = m.imports`, `final.runtimeOperations = #[]`, `final.exports = m.exports`,
   and `final.functions.map (·.name) = m.functions.map (·.name)`. -/
theorem reserveRange_ok_of_linked_noBounds
    {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hOpsEmpty : m.runtimeOperations = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hDataEmpty : m.dataSegments = #[])
    (hInitEmpty : m.initializers = #[])
    (hGlobals : m.globals = #[rprHeapStartGlobal])
    (hResetExp : ResidentPanicReport.resetName ∈ m.exports)
    (hRprMatch : ∀ f ∈ m.functions,
      (f.name = ResidentPanicReport.appendName → f = ResidentPanicReport.appendFunction floorReportDescriptor) ∧
      f.name ≠ ResidentPanicReport.appendBoundsName ∧
      (f.name = ResidentPanicReport.resetName → f = ResidentPanicReport.resetFunction floorReportDescriptor))
    (hNoFallback : ∀ f ∈ m.functions, f.name ∉ ResidentFallback.helperNames)
    (hNoBounds : ∀ f ∈ m.functions,
      ∀ bf ∈ ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName), f.name ≠ bf.name)
    (hAlloc : ResidentAllocator.frontierFunction 0 ∈ m.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ m.functions ∧
      ResidentAllocator.rewindFunction 0 ∈ m.functions ∧
      ResidentAllocator.allocateFunction 0 ∈ m.functions) :
    ResidentPanicReport.installBounds floorReportDescriptor m = m ∧
    ∃ final,
      ResidentPanicReport.reserveRange floorReportDescriptor m = .ok final ∧
      Fir.Wasm.validateModule final = .ok () ∧
      final.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      final.imports = m.imports ∧
      final.runtimeOperations = #[] ∧
      final.exports = m.exports ∧
      final.functions.map (·.name) = m.functions.map (·.name) := by
  have ⟨hFnNd, hCDNd, hCDsNd, hOC, hCov, hOWF, hONC, hIP, hIK, hIN, hDN, hExpNd, hExpIn,
      hINd, hIS, hLV, hGO, hFO⟩ := validateModuleShape_facts hValid
  have hMemFacts := validateModule_memory_ok_of_valid hValid
  rw [hMem] at hMemFacts
  have hFindUnique : ∀ fn ∈ m.functions, m.functions.find? (·.name == fn.name) = some fn := by
    intro fn hfn
    have hNE : m.functions.find? (·.name == fn.name) ≠ none := by
      intro hN
      exact (Array.find?_eq_none.mp hN fn hfn) (by simp)
    cases hF : m.functions.find? (·.name == fn.name) with
    | none => exact absurd hF hNE
    | some g =>
        have hMemG := Array.mem_of_find?_eq_some hF
        have hEqG : g.name = fn.name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == fn.name) hF)
        obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemG
        obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hfn
        have hIdxEq : i1 = i2 := by
          have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = g.name := by simp [hAt1]
          have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = fn.name := by simp [hAt2]
          exact nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqG])
        subst hIdxEq; rw [← hAt1, hAt2]
  have hBoundsNamesEq :
      (ResidentArray.boundsFunctions none).map (·.name) =
      (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).map (·.name) := by
    apply Array.ext'
    simp only [ResidentArray.boundsFunctions, Array.toList_map, Array.toList_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_cons, List.map_nil]
    rfl
  have hInstBounds : ResidentPanicReport.installBounds floorReportDescriptor m = m := by
    unfold ResidentPanicReport.installBounds
    dsimp only
    have hNoChange : (m.functions.map fun function =>
        match (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == function) with
        | some (_, reporting) => reporting
        | none => function) = m.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall
      intro f hf
      have hNone : (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == f) = none := by
        rw [Array.find?_eq_none]
        intro pair hPair hEq
        have hEqNm : pair.1.name = f.name := by
          have hLaw : ∀ (a b : Function), (a == b) = true → a.name = b.name := by
            intro a b h
            cases a; cases b
            unfold BEq.beq instBEqFunction instBEqFunction.beq at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact h.1
          exact hLaw pair.1 f hEq
        obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hPair
        have hIdx1 : idx < ResidentArray.boundsFunctions.size := by
          simp [Array.size_zip] at hIdx; omega
        have hPair1 : pair.1 = ResidentArray.boundsFunctions[idx]'hIdx1 := by
          rw [← hAt]; simp [Array.getElem_zip]
        have hIn1 : pair.1 ∈ ResidentArray.boundsFunctions := hPair1 ▸ Array.getElem_mem hIdx1
        have hInNames : pair.1.name ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).map (·.name) := by
          rw [← hBoundsNamesEq]
          exact Array.mem_map.mpr ⟨pair.1, hIn1, rfl⟩
        obtain ⟨bf, hbf, hBfNm⟩ := Array.mem_map.mp hInNames
        exact hNoBounds f (Array.mem_toList_iff.mp hf) bf hbf (by rw [← hEqNm, hBfNm])
      simp [hNone]
    change (if (m.functions.map fun function =>
        match (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == function) with
        | some (_, reporting) => reporting
        | none => function) == m.functions then m else _) = m
    rw [hNoChange, beq_self_eq_true]
    rfl
  have hAllocGlob : rprAllocatorGlobals? m = some (rprAllocatorGlobalsMk 0 none) := by
    unfold rprAllocatorGlobals?
    have hCacheSize : m.cacheGlobalKinds.size = 0 := by simp [Module.cacheGlobalKinds, hInitEmpty]
    have hGlobSize : m.globals.size = 1 := by simp [hGlobals]
    have hFAlloc := hFindUnique _ hAlloc.2.2.2
    have hFFront := hFindUnique _ hAlloc.1
    have hFSetF := hFindUnique _ hAlloc.2.1
    have hFRew := hFindUnique _ hAlloc.2.2.1
    change (do
      let indices := (List.range m.globals.size).map (m.cacheGlobalKinds.size + ·)
      let allocate ← m.functions.find? (·.name == ResidentAllocator.allocateName)
      let frontier ← indices.find? fun index => ResidentAllocator.allocateFunction index == allocate
      let same := fun (function : Function) =>
        (m.functions.find? (·.name == function.name)).all (· == function)
      guard (same (ResidentAllocator.frontierFunction frontier))
      guard (same (ResidentAllocator.setFrontierFunction frontier))
      if same (ResidentAllocator.rewindFunction frontier) then
        return rprAllocatorGlobalsMk frontier none
      else
        let floor ← indices.find? fun index =>
          same (ResidentAllocator.cacheAwareRewindFunction frontier index)
        return rprAllocatorGlobalsMk frontier (some floor) : Option rprAllocatorGlobals) = _
    rw [hCacheSize, hGlobSize]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.zero_add]
    have hFAlloc' : m.functions.find? (·.name == ResidentAllocator.allocateName) =
        some (ResidentAllocator.allocateFunction 0) := hFAlloc
    rw [hFAlloc']
    simp only [Bind.bind, Option.bind, List.find?_cons, beq_self_alloc_and_rpr.1,
      Option.all, guard, pure, Pure.pure]
    have hFF' : m.functions.find? (·.name == (ResidentAllocator.frontierFunction 0).name) =
        some (ResidentAllocator.frontierFunction 0) := hFFront
    have hSF' : m.functions.find? (·.name == (ResidentAllocator.setFrontierFunction 0).name) =
        some (ResidentAllocator.setFrontierFunction 0) := hFSetF
    have hRW' : m.functions.find? (·.name == (ResidentAllocator.rewindFunction 0).name) =
        some (ResidentAllocator.rewindFunction 0) := hFRew
    rw [hFF', hSF', hRW']
    simp
  let finalFns := m.functions.map fun fn =>
    if (fn.name == ResidentAllocator.rewindName && true) = true then
      rprBoundedRewind floorReportDescriptor fn
    else fn
  let final : Fir.Wasm.Module := {
    m with
    functions := finalFns
    globals := #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }]
    memory := some { ResidentRuntime.residentMemory with pagesMin := 2 } }
  have hFinalNames : final.functions.map (·.name) = m.functions.map (·.name) := by
    apply Array.ext'; simp only [final, finalFns, Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro f _
    dsimp only [Function.comp]
    split
    · unfold rprBoundedRewind; cases f.params[0]? <;> rfl
    · rfl
  have hFinalCheckIdx : ∀ t, final.checkIndex.callSignature? t = m.checkIndex.callSignature? t := by
    intro t
    cases t with
    | runtime op =>
        rfl
    | declaration nm =>
        simp only [CheckIndex.callSignature?, Module.checkIndex, final, finalFns,
          ← Array.foldl_toList, Array.toList_map, Std.HashMap.get?_eq_getElem?]
        have hMapEq : ∀ (fs : List Function) (acc : Std.HashMap Name Signature),
            (fs.map fun fn => if (fn.name == ResidentAllocator.rewindName && true) = true then
                rprBoundedRewind floorReportDescriptor fn else fn).foldl
              (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc =
            fs.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc := by
          intro fs
          induction fs with
          | nil => intro acc; rfl
          | cons f rest ih =>
              intro acc
              simp only [List.map_cons, List.foldl_cons]
              have hSigEq : (if (f.name == ResidentAllocator.rewindName && true) = true then
                  rprBoundedRewind floorReportDescriptor f else f).name = f.name ∧
                (if (f.name == ResidentAllocator.rewindName && true) = true then
                  rprBoundedRewind floorReportDescriptor f else f).signature = f.signature := by
                split
                · unfold rprBoundedRewind Function.signature; cases f.params[0]? <;> exact ⟨rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
              rw [hSigEq.1, hSigEq.2]
              exact ih _
        rw [hMapEq]
        have hSizeEq : (m.functions.map fun fn =>
            if (fn.name == ResidentAllocator.rewindName && true) = true then
              rprBoundedRewind floorReportDescriptor fn else fn).size = m.functions.size := by simp
        rw [hSizeEq]
  have hOldOps : collectRuntimeOps m.functions = #[] := by
    have hC := hCov
    rw [hOpsEmpty] at hC
    unfold runtimeOperationsCover at hC
    by_cases hEq : ((#[] : Array RuntimeOp) == collectRuntimeOps m.functions) = true
    · exact (beq_iff_eq.mp hEq).symm
    · rw [ite_eq_right hEq] at hC
      simp only [Bool.and_eq_true] at hC
      cases hList : collectRuntimeOps m.functions with
      | mk xs =>
          cases xs with
          | nil => rfl
          | cons op rest =>
              have hIn := List.all_eq_true.mp hC.1 op (by simp [hList])
              simp at hIn
  have hFinalOps : collectRuntimeOps final.functions = #[] := by
    have hNoM := noRuntimeOpInstr_of_collectRuntimeOps_empty hOldOps
    apply collectRuntimeOps_eq_empty_of_no_ops
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
    split
    · intro i hi
      cases hP : f0.params[0]? with
      | none => simp [rprBoundedRewind, hP] at hi; exact hNoM f0 hf0 i hi
      | some p =>
          simp only [rprBoundedRewind, hP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (rfl | rfl | rfl | rfl) | hOld
          · simp [LinkerNoRuntimeOpInstr]
          · simp [LinkerNoRuntimeOpInstr]
          · simp [LinkerNoRuntimeOpInstr]
          · simp [LinkerNoRuntimeOpInstr]
          · exact hNoM f0 hf0 i hOld
    · exact hNoM f0 hf0
  have hValFinal : Fir.Wasm.validateModule final = .ok () := by
    apply validateModule_ok_of_parts
    · rw [hFinalNames]; exact hFnNd
    · exact hCDNd
    · exact hCDsNd
    · exact hOC
    · simp [final, hOpsEmpty, hFinalOps, runtimeOperationsCover]
    · exact hOWF
    · exact hONC
    · exact hIP
    · exact hIK
    · exact hIN
    · simpa [final, hFinalNames] using hDN
    · exact hExpNd
    · simpa [final, hFinalNames] using hExpIn
    · refine ⟨by decide, fun _ h => by simp [ResidentRuntime.residentMemory] at h,
        fun expName hEN e he => hMemFacts.2.2.1 expName hEN e he,
        fun _ h => by simp [final, hDataEmpty] at h⟩
    · exact hINd
    · intro init hinit; simp [final, hInitEmpty] at hinit
    · simp [final, hInitEmpty, Module.lazyCacheInitializersValid, listAllUnique]
    · intro g hg
      simp only [final, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · intro f hf
      obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
      by_cases hIsRew : (f0.name == ResidentAllocator.rewindName && true) = true
      · rw [ite_eq_left hIsRew]
        have hNmEq : f0.name = ResidentAllocator.rewindName := by
          simp only [Bool.and_true, beq_iff_eq] at hIsRew; exact hIsRew
        have hF0Eq : f0 = ResidentAllocator.rewindFunction 0 := by
          have h1 := hFindUnique f0 hf0
          have h2 := hFindUnique _ hAlloc.2.2.1
          rw [hNmEq] at h1
          exact Option.some.inj (h1.symm.trans h2)
        rw [hF0Eq]
        exact linker_validateFunction_boundedRewind floorReportDescriptor
          (by simp [final])
          (by simp [final, Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, rprHeapStartGlobal])
      · rw [ite_eq_right hIsRew]
        have hGKEq : final.globalKinds = m.globalKinds := by
          simp [final, Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, hGlobals,
            rprHeapStartGlobal]
        exact validateFunction_mono (m1 := m) (m2 := final)
          (fun _ => by simp [final])
          (fun i k hk => by
            simp only [validationContext, CheckContext.globalKinds, Module.checkIndex] at hk ⊢
            rw [hGKEq]; exact hk)
          (fun t s hs => by
            simp only [validationContext, CheckContext.callSignature?] at hs ⊢
            rw [hFinalCheckIdx t]; exact hs)
          (hFO f0 hf0)
  refine ⟨hInstBounds, final, ?_, hValFinal, rfl, rfl, hOpsEmpty, rfl, hFinalNames⟩
  unfold ResidentPanicReport.reserveRange rprValidateInput rprValidateOutput
  simp only [hValid, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
    hOpsEmpty, Array.any_empty, Bool.false_eq_true, ↓reduceIte, hMem, beq_self_eq_true,
    hDataEmpty, Array.toList_empty, List.zipIdx_nil, List.forIn_nil]
  have hResetCont : m.exports.contains ResidentPanicReport.resetName = true :=
    array_contains_of_mem hResetExp
  have hExpAll : (#[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor].all fun function =>
        m.functions.all fun candidate =>
          candidate.name != function.name || candidate == function) = true := by
    rw [Array.all_eq_true']
    intro fn hfn
    rw [Array.all_eq_true']
    intro cand hcand
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · by_cases hEq : cand.name = ResidentPanicReport.appendName
      · rw [(hRprMatch cand hcand).1 hEq, beq_self_alloc_and_rpr.2.2.2.2.1]; simp
      · simp [ResidentPanicReport.appendFunction, bne_iff_ne, hEq]
    · simp [ResidentPanicReport.appendBoundsFunction, bne_iff_ne, (hRprMatch cand hcand).2.1]
    · by_cases hEq : cand.name = ResidentPanicReport.resetName
      · rw [(hRprMatch cand hcand).2.2 hEq, beq_self_alloc_and_rpr.2.2.2.2.2]; simp
      · simp [ResidentPanicReport.resetFunction, bne_iff_ne, hEq]
  have hNoFb : (ResidentFallback.helperNames.any fun name => m.functions.any (·.name == name)) = false := by
    cases hA : (ResidentFallback.helperNames.any fun name => m.functions.any (·.name == name)) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hIn⟩ := Array.any_eq_true.mp hA
        obtain ⟨j, hj, hEq⟩ := Array.any_eq_true.mp hIn
        have hNmEq := beq_iff_eq.mp hEq
        exact absurd (hNmEq ▸ Array.getElem_mem hi) (hNoFallback _ (Array.getElem_mem hj))
  rw [hResetCont, hExpAll, hNoFb]
  simp only [Bool.and_self, ↓reduceIte, Bool.false_eq_true]
  rw [forIn_array_except_ok (h := by
    intro f hf
    have hAny : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
        (·.name == f.name)) = false := by
      cases hA : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
          (·.name == f.name)) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq).symm (hNoBounds f hf _ (Array.getElem_mem hi))
    simp [hAny])]
  dsimp only
  rw [hAllocGlob]
  dsimp only
  have hCacheZero : m.cacheGlobalKinds.size = 0 := by simp [Module.cacheGlobalKinds, hInitEmpty]
  have hSetGlob : (#[rprHeapStartGlobal]).set! 0
      { rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } =
      #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }] := rfl
  have hGetGlob : (#[rprHeapStartGlobal])[0]? = some rprHeapStartGlobal := rfl
  have hSomeGlobSelf : (some rprHeapStartGlobal == some rprHeapStartGlobal) = true := rfl
  have hPages : (floorReportDescriptor.finish + 65536 - 1) / 65536 = 2 := by decide
  simp only [hGlobals, hCacheZero, Option.toList_none, List.append_nil, List.forIn_cons,
    List.forIn_nil, Nat.sub_zero, hGetGlob, hSomeGlobSelf, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure, Option.isNone_none]
  have hModEq : ({
      imports := m.imports
      functions := m.functions.map fun function =>
        if (function.name == ResidentAllocator.rewindName && true) = true then
          rprBoundedRewind floorReportDescriptor function
        else function
      exports := m.exports
      initializers := m.initializers
      runtimeOperations := #[]
      closureDispatch := m.closureDispatch
      closureDescriptors := m.closureDescriptors
      memory := some {
        pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
        pagesMax := ResidentRuntime.residentMemory.pagesMax
        exportName := ResidentRuntime.residentMemory.exportName }
      dataSegments := #[]
      globals := (#[rprHeapStartGlobal]).set! 0
        { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } } : Fir.Wasm.Module) = final := by
    have hSet2 : (#[rprHeapStartGlobal]).set! 0
        { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } =
        #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }] := rfl
    rw [hSet2, hPages]
    simp [final, finalFns, hOpsEmpty, hDataEmpty, rprHeapStartGlobal]
  have hTargetEq :
      Except.map (fun _ => {
        imports := m.imports
        functions := m.functions.map fun function =>
          if (function.name == ResidentAllocator.rewindName && true) = true then
            rprBoundedRewind floorReportDescriptor function
          else function
        exports := m.exports
        initializers := m.initializers
        runtimeOperations := #[]
        closureDispatch := m.closureDispatch
        closureDescriptors := m.closureDescriptors
        memory := some {
          pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
          pagesMax := ResidentRuntime.residentMemory.pagesMax
          exportName := ResidentRuntime.residentMemory.exportName }
        dataSegments := #[]
        globals := (#[rprHeapStartGlobal]).set! 0
          { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } })
        (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule {
          imports := m.imports
          functions := m.functions.map fun function =>
            if (function.name == ResidentAllocator.rewindName && true) = true then
              rprBoundedRewind floorReportDescriptor function
            else function
          exports := m.exports
          initializers := m.initializers
          runtimeOperations := #[]
          closureDispatch := m.closureDispatch
          closureDescriptors := m.closureDescriptors
          memory := some {
            pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
            pagesMax := ResidentRuntime.residentMemory.pagesMax
            exportName := ResidentRuntime.residentMemory.exportName }
          dataSegments := #[]
          globals := (#[rprHeapStartGlobal]).set! 0
            { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } })) =
      Except.map (fun _ => final)
        (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule final)) :=
    congrArg (fun mod => Except.map (fun _ => mod)
      (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule mod))) hModEq
  exact hTargetEq.trans (by rw [hValFinal]; rfl)

end Fir.Compiler.LinkCoverage
