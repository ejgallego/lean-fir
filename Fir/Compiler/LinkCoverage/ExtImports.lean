import Fir.Compiler.LinkCoverage.ExtNatSource

/-!
# Checked external imports and local replacements

The first batch uses unreachable stubs to plan the core helpers.
Declaration providers can also take over a single import, preserving
its name and validated signature.
-/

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

/-! ## Section 1: Safe External Imports & Unreachable Stub Equivalence -/

/-- External declaration name safe to carry unchanged through Plan 1 and Phase B:
disjoint from all core resident helper families (`1..19`), the rewrite probe,
and `getObjTagNatDeclaration`. -/
def SafePlan1ExtName (d : Name) : Prop :=
  coreFamilyOfName d = 0 ∧
  d ≠ rlRewriteProbeName ∧
  d ≠ ResidentRuntime.getObjTagNatDeclaration

/-- Well-formedness invariants on an array of external (non-runtime) imports. -/
structure ValidExtImps (extImps : Array Fir.Wasm.Import) : Prop where
  allExternal : ∀ imp ∈ extImps.toList,
    ∃ d types, imp.key = .external d ∧
      imp.externalTypes? = some types ∧
      types.signature = .ok imp.signature ∧
      imp.moduleName ≠ "fir"
  declsNodup : (extImps.filterMap (·.declaration?)).toList.Nodup
  modItemsNodup : (extImps.map fun i => (i.moduleName, i.itemName)).toList.Nodup

theorem ValidExtImps.allOpNone {extImps : Array Fir.Wasm.Import} (h : ValidExtImps extImps) :
    ∀ imp ∈ extImps.toList, imp.operation? = none := by
  intro imp himp
  obtain ⟨d, _, hK, _, _, _⟩ := h.allExternal imp himp
  simp [Fir.Wasm.Import.operation?, hK]

theorem ValidExtImps.filter_subset {extImps : Array Fir.Wasm.Import} (h : ValidExtImps extImps)
    (p : Fir.Wasm.Import → Bool) : ValidExtImps (extImps.filter p) where
  allExternal := fun imp himp => by
    rw [Array.toList_filter, List.mem_filter] at himp
    exact h.allExternal imp himp.1
  declsNodup := by
    have hSub : ((extImps.filter p).filterMap (·.declaration?)).toList.Sublist
        (extImps.filterMap (·.declaration?)).toList := by
      rw [Array.toList_filterMap, Array.toList_filterMap, Array.toList_filter]
      exact (List.filter_sublist).filterMap _
    exact h.declsNodup.sublist hSub
  modItemsNodup := by
    have hSub : ((extImps.filter p).map fun i => (i.moduleName, i.itemName)).toList.Sublist
        (extImps.map fun i => (i.moduleName, i.itemName)).toList := by
      rw [Array.toList_map, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map _
    exact h.modItemsNodup.sublist hSub

/-- Helper: structural equality from `BEq` on `Fir.Wasm.Import` when `externalTypes? = none`. -/
theorem wasmImport_eq_of_beq {a b : Fir.Wasm.Import} (hNone : b.externalTypes? = none)
    (h : (a == b) = true) : a = b := by
  cases a with
  | mk k1 m1 i1 s1 e1 =>
      cases b with
      | mk k2 m2 i2 s2 e2 =>
          dsimp only at hNone; subst hNone
          change Fir.Wasm.instBEqImport.beq
            { key := k1, moduleName := m1, itemName := i1, signature := s1, externalTypes? := e1 }
            { key := k2, moduleName := m2, itemName := i2, signature := s2, externalTypes? := none } = true at h
          unfold Fir.Wasm.instBEqImport.beq at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨hkB, hmB, hiB, hsB, heB⟩ := h
          have hk : k1 = k2 := LawfulBEq.eq_of_beq hkB
          have hm : m1 = m2 := beq_iff_eq.mp hmB
          have hi : i1 = i2 := beq_iff_eq.mp hiB
          have hs : s1 = s2 := sig_eq_of_beq s1 s2 hsB
          have he : e1 = none := by cases e1 with | none => rfl | some _ => cases heB
          subst hk; subst hm; subst hi; subst hs; subst he; rfl

/-- Extract prefix/tail decomposition and external-import validity from `validateImportPrefix`. -/
theorem validateImportPrefix_split (expected actual : List Fir.Wasm.Import) (idx : Nat)
    (hRt : ∀ imp ∈ expected, (∃ op, imp.key = .runtime op) ∧ imp.externalTypes? = none)
    (hOk : validateImportPrefix expected actual idx = .ok ()) :
    actual = expected ++ actual.filter (·.operation?.isNone) ∧
    ∀ imp ∈ actual.filter (·.operation?.isNone),
      ∃ d types, imp.key = .external d ∧
        imp.externalTypes? = some types ∧
        types.signature = .ok imp.signature := by
  induction expected generalizing actual idx with
  | nil =>
      have hGo : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
          validateImportPrefix.go xs k = .ok () →
          xs.filter (·.operation?.isNone) = xs ∧
          ∀ imp ∈ xs, ∃ d types, imp.key = .external d ∧
            imp.externalTypes? = some types ∧ types.signature = .ok imp.signature := by
        intro xs; induction xs with
        | nil => intro _ _; exact ⟨rfl, fun _ h => by cases h⟩
        | cons a tl ih =>
            intro k hG
            unfold validateImportPrefix.go at hG
            cases hK : a.key with
            | runtime _ => rw [hK] at hG; simp [Bind.bind, Except.bind] at hG
            | external d =>
                rw [hK] at hG; dsimp only at hG
                cases hT : a.externalTypes? with
                | none => rw [hT] at hG; simp [Bind.bind, Except.bind] at hG
                | some types =>
                    rw [hT] at hG; dsimp only at hG
                    cases hS : types.signature with
                    | error _ => rw [hS] at hG; simp [Bind.bind, Except.bind] at hG
                    | ok sig =>
                        rw [hS] at hG; dsimp only at hG
                        by_cases hEq : (sig == a.signature) = true
                        · simp only [hEq, ↓reduceIte] at hG
                          obtain ⟨hF, hAll⟩ := ih (k + 1) hG
                          have hOp : a.operation?.isNone = true := by simp [Fir.Wasm.Import.operation?, hK]
                          refine ⟨by simp [hOp, hF], fun imp himp => ?_⟩
                          rcases List.mem_cons.mp himp with rfl | hTl
                          · exact ⟨d, types, hK, hT, by rw [sig_eq_of_beq sig imp.signature hEq] at hS; exact hS⟩
                          · exact hAll imp hTl
                        · simp [hEq, Bind.bind, Except.bind] at hG
      obtain ⟨hF, hAll⟩ := hGo actual idx hOk
      exact ⟨by simp [hF], fun imp himp => hAll imp (by rw [hF] at himp; exact himp)⟩
  | cons e er ih =>
      cases actual with
      | nil => unfold validateImportPrefix at hOk; cases hOk
      | cons a ar =>
          unfold validateImportPrefix at hOk
          simp only [Bind.bind, Except.bind] at hOk
          by_cases hEq : (a == e) = true
          · simp only [hEq, ↓reduceIte] at hOk
            have hAE : a = e := wasmImport_eq_of_beq (hRt e List.mem_cons_self).2 hEq
            subst hAE
            obtain ⟨hTail, hAll⟩ := ih ar (idx + 1) (fun x hx => hRt x (List.mem_cons_of_mem _ hx)) hOk
            obtain ⟨op, hOp⟩ := (hRt a List.mem_cons_self).1
            have hNoneF : a.operation?.isNone = false := by simp [Fir.Wasm.Import.operation?, hOp]
            refine ⟨?_, ?_⟩
            · simp only [List.filter_cons, hNoneF, Bool.false_eq_true, ↓reduceIte, List.cons_append]
              exact congrArg (a :: ·) hTail
            · intro imp himp
              simp only [List.filter_cons, hNoneF, Bool.false_eq_true, ↓reduceIte] at himp
              exact hAll imp himp
          · simp [hEq] at hOk

/-- Converse: build `validateImportPrefix` for `rtImps ++ extImps` from `ValidExtImps extImps`. -/
theorem validateImportPrefix_of_rt_append_ext (rtOps : Array RuntimeOp) (extImps : Array Fir.Wasm.Import)
    (hExt : ValidExtImps extImps) :
    validateImportPrefix (rtOps.mapIdx runtimeImport).toList
      ((rtOps.mapIdx runtimeImport ++ extImps).toList) 0 = .ok () := by
  have hGo : ∀ (xs : List Fir.Wasm.Import) (k : Nat),
      (∀ imp ∈ xs, ∃ d types, imp.key = .external d ∧
        imp.externalTypes? = some types ∧ types.signature = .ok imp.signature) →
      validateImportPrefix.go xs k = .ok () := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons a tl ih =>
        intro k hAll
        obtain ⟨d, types, hK, hT, hS⟩ := hAll a List.mem_cons_self
        have hSigRefl : (a.signature == a.signature) = true := signature_beq_refl a.signature
        unfold validateImportPrefix.go
        rw [hK]; dsimp only; rw [hT]; dsimp only; rw [hS]; dsimp only
        simp only [hSigRefl, ↓reduceIte]
        exact ih (k + 1) fun y hy => hAll y (List.mem_cons_of_mem _ hy)
  have hPref : ∀ (es : List Fir.Wasm.Import) (k : Nat),
      (∀ a ∈ es, (a == a) = true) →
      validateImportPrefix es (es ++ extImps.toList) k = .ok () := by
    intro es; induction es with
    | nil =>
        intro k _
        exact hGo extImps.toList k fun imp himp =>
          let ⟨d, types, h1, h2, h3, _⟩ := hExt.allExternal imp himp; ⟨d, types, h1, h2, h3⟩
    | cons a tl ih =>
        intro k hRefl
        simp only [List.cons_append, validateImportPrefix, hRefl a List.mem_cons_self, ↓reduceIte]
        exact ih (k + 1) fun y hy => hRefl y (List.mem_cons_of_mem _ hy)
  rw [Array.toList_append]
  exact hPref (rtOps.mapIdx runtimeImport).toList 0 fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simp only [Array.getElem_toList, Array.getElem_mapIdx]
    exact runtimeImport_beq_refl i _

/-- Extract `m.imports = m.runtimeOperations.mapIdx runtimeImport ++ extImps` and `ValidExtImps`
directly from `validateModule m = .ok ()` plus `moduleName ≠ "fir"` on externals. -/
theorem imports_and_validExtImps_of_validate (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hModName : ∀ imp ∈ (m.imports.filter (·.operation?.isNone)).toList, imp.moduleName ≠ "fir") :
    m.imports = m.runtimeOperations.mapIdx runtimeImport ++ m.imports.filter (·.operation?.isNone) ∧
    ValidExtImps (m.imports.filter (·.operation?.isNone)) ∧
    (∀ d ∈ ((m.imports.filter (·.operation?.isNone)).filterMap (·.declaration?)).toList,
      d ∉ (m.functions.map (·.name)).toList ∧ d ∉ m.exports.toList) := by
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
  have hRtList : ∀ imp ∈ (m.runtimeOperations.mapIdx runtimeImport).toList,
      (∃ op, imp.key = .runtime op) ∧ imp.externalTypes? = none := by
    intro imp himp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    exact ⟨⟨m.runtimeOperations[i]'(by simpa using hi), by simp [runtimeImport]⟩, by simp [runtimeImport]⟩
  obtain ⟨hSplitList, hAllExt⟩ := validateImportPrefix_split _ _ 0 hRtList hFacts.importPrefixValid
  have hSplit : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ m.imports.filter (·.operation?.isNone) := by
    apply Array.ext'
    simpa [Array.toList_append, Array.toList_filter] using hSplitList
  have hDeclAllNd : (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.declNamesNodup
  have hRtNoDecl : (m.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro imp himp; obtain ⟨⟨op, hK⟩, _⟩ := hRtList imp himp; simp [Fir.Wasm.Import.declaration?, hK]
  have hImpDeclEq : (m.imports.filterMap (·.declaration?)).toList =
      ((m.imports.filter (·.operation?.isNone)).filterMap (·.declaration?)).toList := by
    rw [Array.toList_filterMap, Array.toList_filterMap]
    have hS := congrArg (List.filterMap (·.declaration?)) (congrArg Array.toList hSplit)
    rw [Array.toList_append, List.filterMap_append, hRtNoDecl, List.nil_append] at hS
    exact hS
  rw [Array.toList_append, List.nodup_append, hImpDeclEq] at hDeclAllNd
  have hModItemsAllNd : (m.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFacts.importNamesNodup
  have hModItemsExtNd : ((m.imports.filter (·.operation?.isNone)).map fun i => (i.moduleName, i.itemName)).toList.Nodup := by
    rw [hSplit, Array.map_append, Array.toList_append, List.nodup_append] at hModItemsAllNd
    exact hModItemsAllNd.2.1
  have hValidExt : ValidExtImps (m.imports.filter (·.operation?.isNone)) := {
    allExternal := fun imp himp => by
      obtain ⟨d, types, h1, h2, h3⟩ := hAllExt imp (by simpa [Array.toList_filter] using himp)
      exact ⟨d, types, h1, h2, h3, hModName imp himp⟩
    declsNodup := hDeclAllNd.1
    modItemsNodup := hModItemsExtNd }
  refine ⟨hSplit, hValidExt, fun d hd => ?_⟩
  have hNotFn : d ∉ (m.functions.map (·.name)).toList := fun hIn => hDeclAllNd.2.2 d hd d hIn rfl
  have hNotExp : d ∉ m.exports.toList := fun hIn => hNotFn (hFacts.exportsInFns d hIn)
  exact ⟨hNotFn, hNotExp⟩

/-- Parameter FVarId used in unreachable external stub functions. -/
def stubParamId (i : Nat) : FVarId := ⟨Name.mkNum `_stub_p i⟩

theorem stubParamId_inj {i j : Nat} (h : stubParamId i = stubParamId j) : i = j :=
  (Name.num.inj (FVarId.mk.inj h)).2

theorem stubParamId_not_getTag_locals (i : Nat) :
    stubParamId i ≠ rrInlineGetTagObjectLocal ∧ stubParamId i ≠ rrInlineGetTagResultLocal := by
  constructor <;> intro h <;> have hN := FVarId.mk.inj h <;> cases hN

/-- Unreachable stub function having the exact name and signature of an external import. -/
def stubFnOfExt (imp : Fir.Wasm.Import) (d : Name) : Function := {
  name := d
  params := imp.signature.params.mapIdx fun i k => (stubParamId i, k)
  results := imp.signature.results
  locals := #[]
  body := [.unreachable] }

theorem stubFnOfExt_name (imp : Fir.Wasm.Import) (d : Name) : (stubFnOfExt imp d).name = d := rfl

theorem stubFnOfExt_signature (imp : Fir.Wasm.Import) (d : Name) :
    (stubFnOfExt imp d).signature = imp.signature := by
  unfold Function.signature stubFnOfExt
  dsimp only; congr 1
  apply Array.ext (by simp)
  intro i h1 h2; simp

theorem stubFnOfExt_params_nodup (imp : Fir.Wasm.Import) (d : Name) :
    ((stubFnOfExt imp d).params.map (·.fst)).toList.Nodup := by
  rw [list_nodup_iff_getElem_inj]
  intro i j hi hj hEq
  simp only [stubFnOfExt, Array.toList_map, List.getElem_map, Array.getElem_toList,
    Array.getElem_mapIdx] at hEq
  exact stubParamId_inj hEq

theorem stubFnOfExt_validate (idx : CheckIndex) (m : Fir.Wasm.Module) (imp : Fir.Wasm.Import) (d : Name) :
    validateFunctionWithIndex idx m (stubFnOfExt imp d) = .ok () := by
  unfold validateFunctionWithIndex
  have hLocs : ((stubFnOfExt imp d).params ++ (stubFnOfExt imp d).locals).map (·.fst) =
      (stubFnOfExt imp d).params.map (·.fst) := by simp [stubFnOfExt]
  have hDup : firstDuplicateIndexed? (((stubFnOfExt imp d).params ++ (stubFnOfExt imp d).locals).map (·.fst)) = none := by
    rw [hLocs]
    exact firstDuplicateIndexed?_none_of_nodup_poly _ (stubFnOfExt_params_nodup imp d)
  simp only [hDup, Bind.bind, Except.bind]
  have hLab : firstDuplicateIndexed? (collectLabels (stubFnOfExt imp d).body).toArray = none := by
    change firstDuplicateIndexed? (collectLabels [.unreachable]).toArray = none
    decide +kernel
  simp only [hLab]
  have hChk : checkInstructions (validationContext idx m (stubFnOfExt imp d)) (some []) (stubFnOfExt imp d).body =
      .ok { fallthrough := none, branches := [] } := by
    simp [stubFnOfExt, checkInstructions, checkInstruction, pure, Except.pure, Bind.bind, Except.bind]
  rw [hChk]; simp [pure, Except.pure]

/-- Array of unreachable stub functions built from external imports. -/
def stubFnsOf (extImps : Array Fir.Wasm.Import) : Array Function :=
  extImps.filterMap fun imp => imp.declaration?.map (stubFnOfExt imp)

theorem stubFnsOf_names (extImps : Array Fir.Wasm.Import) :
    (stubFnsOf extImps).map (·.name) = extImps.filterMap (·.declaration?) := by
  unfold stubFnsOf
  apply Array.ext'
  rw [Array.toList_map, Array.toList_filterMap, Array.toList_filterMap]
  induction extImps.toList with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filterMap_cons]
      cases hD : a.declaration? with
      | none => exact ih
      | some d => simp [stubFnOfExt, ih]

theorem stubFnsOf_mem_iff (extImps : Array Fir.Wasm.Import) (f : Function) :
    f ∈ (stubFnsOf extImps).toList ↔
      ∃ imp ∈ extImps.toList, ∃ d, imp.declaration? = some d ∧ f = stubFnOfExt imp d := by
  unfold stubFnsOf
  rw [Array.toList_filterMap, List.mem_filterMap]
  constructor
  · rintro ⟨imp, himp, hMap⟩
    cases hD : imp.declaration? with
    | none => rw [hD] at hMap; cases hMap
    | some d => rw [hD] at hMap; cases hMap; exact ⟨imp, himp, d, hD, rfl⟩
  · rintro ⟨imp, himp, d, hD, rfl⟩
    exact ⟨imp, himp, by simp [hD]⟩

theorem stubFnsOf_noRuntimeOp (extImps : Array Fir.Wasm.Import) :
    ∀ f ∈ (stubFnsOf extImps).toList, ∀ x ∈ f.body, NoRuntimeOpInstr x := by
  intro f hf x hx
  obtain ⟨imp, _, d, _, rfl⟩ := (stubFnsOf_mem_iff extImps f).mp hf
  simp only [stubFnOfExt, List.mem_singleton] at hx
  rw [hx]; simp [NoRuntimeOpInstr]

/-- Move all external imports of `m` into unreachable stub functions appended to `m.functions`. -/
def stubModuleOf (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  { m with
    imports := m.runtimeOperations.mapIdx runtimeImport
    functions := m.functions ++ stubFnsOf (m.imports.filter (·.operation?.isNone)) }

/-- Folding `insertDeclarationCall` over an import list when external names are nodup. -/
theorem foldl_insertDeclarationCall_imports (xs : List Fir.Wasm.Import) (acc : Std.HashMap Name Signature)
    (hNd : (xs.filterMap (·.declaration?)).Nodup)
    (hDisj : ∀ d ∈ xs.filterMap (·.declaration?), acc.get? d = none) (c : Name) :
    (xs.foldl (fun calls imp =>
      match imp.declaration? with
      | some name => insertDeclarationCall calls name imp.signature
      | none => calls) acc).get? c =
      match xs.find? (·.declaration? == some c) with
      | some imp => some imp.signature
      | none => acc.get? c := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tl ih =>
      cases hD : a.declaration? with
      | none =>
          simp only [List.filterMap_cons, hD] at hNd hDisj
          simp only [List.foldl_cons, hD, List.find?_cons]
          exact ih acc hNd hDisj
      | some d =>
          simp only [List.filterMap_cons, hD, List.nodup_cons] at hNd
          simp only [List.filterMap_cons, hD, List.mem_cons] at hDisj
          simp only [List.foldl_cons, hD, List.find?_cons]
          have hAccD : acc.get? d = none := hDisj d (Or.inl rfl)
          have hIns : insertDeclarationCall acc d a.signature = acc.insert d a.signature := by
            unfold insertDeclarationCall
            have hC : acc.contains d = false := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hAccD]; rfl
            simp [hC]
          rw [hIns]
          have hDisj' : ∀ x ∈ tl.filterMap (·.declaration?), (acc.insert d a.signature).get? x = none := by
            intro x hx
            have hNe : d ≠ x := fun h => hNd.1 (h ▸ hx)
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
            simp only [Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
            exact hDisj x (Or.inr hx)
          rw [ih (acc.insert d a.signature) hNd.2 hDisj']
          by_cases hEq : d = c
          · subst hEq
            simp only [beq_self_eq_true]
            have hNone : tl.find? (·.declaration? == some d) = none := by
              rw [List.find?_eq_none]
              intro y hy hB
              exact hNd.1 (List.mem_filterMap.mpr ⟨y, hy, beq_iff_eq.mp hB⟩)
            rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
          · have hB : (some d == some c) = false := beq_false_of_ne (fun h => hEq (Option.some.inj h))
            rw [hB]
            cases tl.find? (·.declaration? == some c) with
            | some imp => rfl
            | none =>
                rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hEq]
                simp [← Std.HashMap.get?_eq_getElem?]

/-- Folding `insertDeclarationCall` over a function list when function names are nodup. -/
theorem foldl_insertDeclarationCall_fns (fs : List Function) (acc : Std.HashMap Name Signature)
    (hNd : (fs.map (·.name)).Nodup)
    (hDisj : ∀ nm ∈ fs.map (·.name), acc.get? nm = none) (c : Name) :
    (fs.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? c =
      match fs.find? (·.name == c) with
      | some fn => some fn.signature
      | none => acc.get? c := by
  induction fs generalizing acc with
  | nil => simp
  | cons f tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNd
      simp only [List.map_cons, List.mem_cons] at hDisj
      simp only [List.foldl_cons, List.find?_cons]
      have hAccF : acc.get? f.name = none := hDisj f.name (Or.inl rfl)
      have hIns : insertDeclarationCall acc f.name f.signature = acc.insert f.name f.signature := by
        unfold insertDeclarationCall
        have hC : acc.contains f.name = false := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, hAccF]; rfl
        simp [hC]
      rw [hIns]
      have hDisj' : ∀ x ∈ tl.map (·.name), (acc.insert f.name f.signature).get? x = none := by
        intro x hx
        have hNe : f.name ≠ x := fun h => hNd.1 (h ▸ hx)
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
        simp only [Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
        exact hDisj x (Or.inr hx)
      rw [ih (acc.insert f.name f.signature) hNd.2 hDisj']
      by_cases hEq : f.name = c
      · subst hEq
        simp only [beq_self_eq_true]
        have hNone : tl.find? (·.name == f.name) = none := by
          rw [List.find?_eq_none]
          intro y hy hB
          exact hNd.1 (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp hB⟩)
        rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
      · rw [beq_false_of_ne hEq]
        cases tl.find? (·.name == c) with
        | some fn => rfl
        | none =>
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hEq]
            simp [← Std.HashMap.get?_eq_getElem?]

/-- Exact `checkIndex` specification for any module whose imports are `rtImps ++ extImps`
with nodup external names, nodup function names, and disjointness between them. -/
theorem checkIndex_eq_of_rt_and_ext (m : Fir.Wasm.Module) (extImps : Array Fir.Wasm.Import)
    (hImps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hAllOpNone : ∀ imp ∈ extImps.toList, imp.operation? = none)
    (hExtNd : (extImps.filterMap (·.declaration?)).toList.Nodup)
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hDisj : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (m.functions.map (·.name)).toList) :
    (∀ op, m.checkIndex.callSignature? (.runtime op) =
      if op ∈ m.runtimeOperations.toList then some op.signature else none) ∧
    (∀ c, m.checkIndex.callSignature? (.declaration c) =
      match extImps.find? (·.declaration? == some c) with
      | some imp => some imp.signature
      | none => (m.functions.find? (·.name == c)).map Function.signature) ∧
    (∀ t, m.checkIndex.callSignature? t = m.callSignature? t) := by
  have hRtNoDecl : (m.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro imp himp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp [runtimeImport, Fir.Wasm.Import.declaration?]
  have hImpsDeclNd : (m.imports.toList.filterMap (·.declaration?)).Nodup := by
    rw [hImps, Array.toList_append, List.filterMap_append, hRtNoDecl, List.nil_append]
    simpa [Array.toList_filterMap] using hExtNd
  have hRtNoDeclFind : ∀ c, (m.runtimeOperations.mapIdx runtimeImport).toList.find? (·.declaration? == some c) = none := by
    intro c; rw [List.find?_eq_none]
    intro imp himp hB
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp [runtimeImport, Fir.Wasm.Import.declaration?] at hB
  have hImpFind : ∀ c, m.imports.toList.find? (·.declaration? == some c) = extImps.toList.find? (·.declaration? == some c) := by
    intro c; rw [hImps, Array.toList_append, List.find?_append, hRtNoDeclFind c]; rfl
  have hImpFold := foldl_insertDeclarationCall_imports m.imports.toList
    (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))
    hImpsDeclNd (fun _ _ => by simp [Std.HashMap.get?_eq_getElem?])
  have hDisjFns : ∀ nm ∈ m.functions.toList.map (·.name),
      (m.imports.toList.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclarationCall calls name imp.signature
        | none => calls) (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))).get? nm = none := by
    intro nm hnm
    rw [hImpFold nm, hImpFind nm]
    have hNone : extImps.toList.find? (·.declaration? == some nm) = none := by
      rw [List.find?_eq_none]
      intro imp himp hB
      have hIn : nm ∈ (extImps.filterMap (·.declaration?)).toList := by
        rw [Array.toList_filterMap, List.mem_filterMap]
        exact ⟨imp, himp, beq_iff_eq.mp hB⟩
      exact hDisj nm hIn (by simpa [Array.toList_map] using hnm)
    rw [hNone]; simp [Std.HashMap.get?_eq_getElem?]
  have hFnFold := foldl_insertDeclarationCall_fns m.functions.toList _
    (by simpa [Array.toList_map] using hFnNd) hDisjFns
  have hDecl : ∀ c, m.checkIndex.callSignature? (.declaration c) =
      match extImps.find? (·.declaration? == some c) with
      | some imp => some imp.signature
      | none => (m.functions.find? (·.name == c)).map Function.signature := by
    intro c
    change (m.functions.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature)
      (m.imports.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => insertDeclarationCall calls name imp.signature
        | none => calls) (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size)))).get? c = _
    rw [← Array.foldl_toList, ← Array.foldl_toList, hFnFold c, hImpFold c, hImpFind c]
    rw [← Array.find?_toList, ← Array.find?_toList]
    cases hExtF : extImps.toList.find? (·.declaration? == some c) with
    | some imp =>
        have hIn : c ∈ (extImps.filterMap (·.declaration?)).toList := by
          rw [Array.toList_filterMap, List.mem_filterMap]
          exact ⟨imp, List.mem_of_find?_eq_some hExtF, beq_iff_eq.mp (List.find?_some (p := fun x : Fir.Wasm.Import => x.declaration? == some c) hExtF)⟩
        have hNoneFn : m.functions.toList.find? (·.name == c) = none := by
          rw [List.find?_eq_none]
          intro fn hfn hB
          exact hDisj c hIn (by rw [Array.toList_map]; exact List.mem_map.mpr ⟨fn, hfn, beq_iff_eq.mp hB⟩)
        rw [hNoneFn]
    | none =>
        cases m.functions.toList.find? (·.name == c) with
        | some fn => rfl
        | none => simp [Std.HashMap.get?_eq_getElem?]
  have hRt : ∀ op, m.checkIndex.callSignature? (.runtime op) =
      if op ∈ m.runtimeOperations.toList then some op.signature else none := by
    intro op
    change (if (m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
      (fun calls imp => match imp.operation? with | some o => calls.insert o | none => calls)).contains op
      then some op.signature else none) = _
    have hFoldExt : ∀ (xs : List Fir.Wasm.Import) (acc : Std.HashSet RuntimeOp),
        (∀ imp ∈ xs, imp.operation? = none) →
        xs.foldl (fun calls imp => match imp.operation? with | some o => calls.insert o | none => calls) acc = acc := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons a tl ih =>
          intro acc hNone; rw [List.foldl_cons, hNone a List.mem_cons_self]
          exact ih acc fun y hy => hNone y (List.mem_cons_of_mem _ hy)
    have hFoldRt : ∀ (xs : List Fir.Wasm.Import) (acc : Std.HashSet RuntimeOp),
        (xs.foldl (fun calls imp => match imp.operation? with | some o => calls.insert o | none => calls) acc).contains op =
        (acc.contains op || xs.any (·.operation? == some op)) := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons a tl ih =>
          intro acc; rw [List.foldl_cons, ih, List.any_cons]
          cases hO : a.operation? with
          | none => simp
          | some o =>
              rw [Std.HashSet.contains_insert]
              by_cases hEq : o = op
              · subst hEq; simp
              · have hB1 : (o == op) = false := beq_false_of_ne hEq
                have hB2 : (some o == some op) = false := beq_false_of_ne (fun h => hEq (Option.some.inj h))
                simp [hB1, hB2]
    have hC : (m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
        (fun calls imp => match imp.operation? with | some o => calls.insert o | none => calls)).contains op =
        decide (op ∈ m.runtimeOperations.toList) := by
      rw [← Array.foldl_toList, hImps, Array.toList_append, List.foldl_append,
        hFoldExt extImps.toList _ hAllOpNone, hFoldRt]
      simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or]
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
      constructor
      · rintro ⟨imp, himp, hB⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
        simp only [Array.getElem_toList, Array.getElem_mapIdx, runtimeImport, Fir.Wasm.Import.operation?,
          beq_iff_eq, Option.some.injEq] at hB
        exact hB ▸ Array.getElem_mem_toList (by simpa using hi)
      · intro hMem
        obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hMem
        exact ⟨runtimeImport i op, List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [hAt]⟩,
          by simp [runtimeImport, Fir.Wasm.Import.operation?]⟩
    rw [hC]; by_cases h : op ∈ m.runtimeOperations.toList <;> simp [h]
  refine ⟨hRt, hDecl, fun t => ?_⟩
  cases t with
  | runtime op =>
      rw [hRt op]
      unfold Module.callSignature?; dsimp only
      have hAnyIff : (m.imports.any fun x => x.key == ImportKey.runtime op) = true ↔ op ∈ m.runtimeOperations.toList := by
        rw [← Array.any_toList, List.any_eq_true, hImps, Array.toList_append]
        constructor
        · rintro ⟨imp, himp, hB⟩
          have hKey : imp.key = .runtime op := LawfulBEq.eq_of_beq hB
          rcases List.mem_append.mp himp with hR | hE
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hR
            simp only [Array.getElem_toList, Array.getElem_mapIdx, runtimeImport, ImportKey.runtime.injEq] at hKey
            exact hKey ▸ Array.getElem_mem_toList (by simpa using hi)
          · have hNone := hAllOpNone imp hE
            simp [Fir.Wasm.Import.operation?, hKey] at hNone
        · intro hMem
          obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hMem
          exact ⟨runtimeImport i op, List.mem_append.mpr (Or.inl (List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp [hAt]⟩)),
            by simp [runtimeImport]⟩
      by_cases hMem : op ∈ m.runtimeOperations.toList
      · simp [hMem, hAnyIff.mpr hMem]
      · have hF : (m.imports.any fun x => x.key == ImportKey.runtime op) = false :=
          Bool.eq_false_iff.mpr fun hT => hMem (hAnyIff.mp hT)
        simp [hMem, hF]
  | declaration c =>
      rw [hDecl c]
      unfold Module.callSignature?; dsimp only
      have hFindEq : m.imports.find? (·.declaration? == some c) = extImps.find? (·.declaration? == some c) := by
        rw [← Array.find?_toList, ← Array.find?_toList, hImpFind c]
      rw [hFindEq]
      cases extImps.find? (·.declaration? == some c) <;> rfl

/-- Moving external imports `extImps` into `stubFnsOf extImps` preserves `checkIndex.callSignature?` identically. -/
theorem checkIndex_eq_of_stub_swap (mA mB : Fir.Wasm.Module)
    (pref tail : Array Function) (extImps : Array Fir.Wasm.Import)
    (hFnsA : mA.functions = pref ++ tail)
    (hFnsB : mB.functions = pref ++ stubFnsOf extImps ++ tail)
    (hImpsA : mA.imports = mA.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hImpsB : mB.imports = mB.runtimeOperations.mapIdx runtimeImport)
    (hRtEq : mA.runtimeOperations = mB.runtimeOperations)
    (hExtValid : ValidExtImps extImps)
    (hFnNdA : (mA.functions.map (·.name)).toList.Nodup)
    (hDisj : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (mA.functions.map (·.name)).toList) :
    (mB.functions.map (·.name)).toList.Nodup ∧
    ∀ t, mA.checkIndex.callSignature? t = mB.checkIndex.callSignature? t := by
  have hFnNdB : (mB.functions.map (·.name)).toList.Nodup := by
    have hPrefTail : ((pref.map (·.name)).toList ++ (tail.map (·.name)).toList).Nodup := by
      simpa [hFnsA, Array.map_append, Array.toList_append] using hFnNdA
    rw [List.nodup_append] at hPrefTail
    have hStubNd : ((stubFnsOf extImps).map (·.name)).toList.Nodup := by
      rw [stubFnsOf_names]; exact hExtValid.declsNodup
    rw [hFnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
      List.nodup_append, List.nodup_append]
    refine ⟨⟨hPrefTail.1, hStubNd, fun x hx y hy hEq => ?_⟩, hPrefTail.2.1, fun x hx y hy hEq => ?_⟩
    · rw [stubFnsOf_names] at hy
      exact hDisj y hy (by rw [hFnsA, Array.map_append, Array.toList_append, List.mem_append]; exact Or.inl (hEq ▸ hx))
    · rw [List.mem_append] at hx
      rcases hx with hP | hS
      · exact hPrefTail.2.2 x hP y hy hEq
      · rw [stubFnsOf_names] at hS
        exact hDisj x hS (by rw [hFnsA, Array.map_append, Array.toList_append, List.mem_append]; exact Or.inr (hEq ▸ hy))
  have ⟨hARt, hADecl, _⟩ := checkIndex_eq_of_rt_and_ext mA extImps hImpsA hExtValid.allOpNone hExtValid.declsNodup hFnNdA hDisj
  have ⟨hBRt, hBDecl, _⟩ := checkIndex_eq_of_runtimeImports mB hImpsB hFnNdB
  refine ⟨hFnNdB, fun t => ?_⟩
  cases t with
  | runtime op => rw [hARt, hBRt, hRtEq]
  | declaration c =>
      rw [hADecl, hBDecl]
      cases hExtF : extImps.find? (·.declaration? == some c) with
      | some imp =>
          have hExtFL : extImps.toList.find? (·.declaration? == some c) = some imp := by rwa [← Array.find?_toList] at hExtF
          have hIn : imp ∈ extImps.toList := List.mem_of_find?_eq_some hExtFL
          have hDeclEq : imp.declaration? = some c := beq_iff_eq.mp (List.find?_some (p := fun x : Fir.Wasm.Import => x.declaration? == some c) hExtFL)
          have hStubMem : stubFnOfExt imp c ∈ (stubFnsOf extImps).toList :=
            (stubFnsOf_mem_iff extImps _).mpr ⟨imp, hIn, c, hDeclEq, rfl⟩
          have hInB : stubFnOfExt imp c ∈ mB.functions.toList := by
            rw [hFnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
            exact Or.inl (Or.inr hStubMem)
          have hFindB : mB.functions.find? (·.name == c) = some (stubFnOfExt imp c) := by
            rw [← Array.find?_toList]
            obtain ⟨k, hk, hAt⟩ := List.mem_iff_getElem.mp hInB
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by simp [stubFnOfExt], k, hk, hAt, fun j hj => ?_⟩
            have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hFnNdB)
            have hNe := hPw j k (by simpa using Nat.lt_trans hj hk) (by simpa using hk) hj
            simp only [Array.toList_map, List.getElem_map] at hNe
            rw [hAt] at hNe
            simp [beq_false_of_ne (by simpa [stubFnOfExt, Array.getElem_toList] using hNe)]
          rw [hFindB, Option.map_some, stubFnOfExt_signature]
      | none =>
          have hNotStub : (stubFnsOf extImps).toList.find? (·.name == c) = none := by
            rw [List.find?_eq_none]
            intro f hf hB
            obtain ⟨imp, himp, d, hD, rfl⟩ := (stubFnsOf_mem_iff extImps f).mp hf
            have hEq : d = c := beq_iff_eq.mp hB
            rw [← Array.find?_toList, List.find?_eq_none] at hExtF
            have := hExtF imp himp
            simp [hD, hEq] at this
          have hFindEq : mB.functions.find? (·.name == c) = mA.functions.find? (·.name == c) := by
            rw [← Array.find?_toList, ← Array.find?_toList, hFnsA, hFnsB,
              Array.toList_append, Array.toList_append, Array.toList_append,
              List.find?_append, List.find?_append, List.find?_append]
            cases pref.toList.find? (·.name == c) with
            | some fn => rfl
            | none => rw [hNotStub]; rfl
          rw [hFindEq]

/-- Folding `collectRuntimeOpsFrom.collectInstruction` over `NoRuntimeOpInstr` instructions is the identity. -/
theorem collectRuntimeOps_noRuntimeOp_foldl (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    (hNo : ∀ i ∈ xs, NoRuntimeOpInstr i) :
    xs.foldl collectRuntimeOpsFrom.collectInstruction st = st := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs st with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => rfl
      | cons i rest =>
          rw [List.foldl_cons]
          have hI := hNo i List.mem_cons_self
          have hOne : collectRuntimeOpsFrom.collectInstruction st i = st := by
            cases i with
            | call t =>
                cases t with
                | runtime op => simp [NoRuntimeOpInstr] at hI
                | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            | block _ b =>
                simp only [NoRuntimeOpInstr] at hI
                unfold collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b st hI rfl
            | loop _ b =>
                simp only [NoRuntimeOpInstr] at hI
                unfold collectRuntimeOpsFrom.collectInstruction
                exact ih (sizeOf b) (by simp +arith) b st hI rfl
            | ifElse t e =>
                simp only [NoRuntimeOpInstr] at hI
                unfold collectRuntimeOpsFrom.collectInstruction
                rw [ih (sizeOf t) (by simp +arith) t st hI.1 rfl]
                exact ih (sizeOf e) (by simp +arith) e st hI.2 rfl
            | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
          rw [hOne]
          exact ih (sizeOf rest) (by simp +arith) rest st (fun x hx => hNo x (List.mem_cons_of_mem _ hx)) rfl

/-- Folding `collectRuntimeOpsFrom.collectInstruction` over a function list depends on the
initial HashSet only via its membership predicate (not bucket capacity). -/
theorem collectRuntimeOps_foldl_equiv (fs : List Function)
    (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp)
    (h1 : s1.1 = s2.1) (h2 : ∀ op, s1.2.contains op = s2.2.contains op) :
    (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) s1).1 =
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) s2).1 ∧
    (∀ op, (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) s1).2.contains op =
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) s2).2.contains op) := by
  have hEquivInstrs : ∀ (xs : List Instruction) (s1 s2 : Array RuntimeOp × Std.HashSet RuntimeOp),
      s1.1 = s2.1 → (∀ op, s1.2.contains op = s2.2.contains op) →
      (xs.foldl collectRuntimeOpsFrom.collectInstruction s1).1 =
        (xs.foldl collectRuntimeOpsFrom.collectInstruction s2).1 ∧
      (∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction s1).2.contains op =
        (xs.foldl collectRuntimeOpsFrom.collectInstruction s2).2.contains op) := by
    intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz; intro s1 s2 h1 h2; cases xs with
        | nil => exact ⟨h1, h2⟩
        | cons i rest =>
            rw [List.foldl_cons, List.foldl_cons]
            have hStep : (collectRuntimeOpsFrom.collectInstruction s1 i).1 =
                (collectRuntimeOpsFrom.collectInstruction s2 i).1 ∧
                (∀ op, (collectRuntimeOpsFrom.collectInstruction s1 i).2.contains op =
                  (collectRuntimeOpsFrom.collectInstruction s2 i).2.contains op) := by
              cases i with
              | call t =>
                  cases t with
                  | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨h1, h2⟩
                  | runtime op =>
                      unfold collectRuntimeOpsFrom.collectInstruction
                      rw [h2 op]
                      cases s2.2.contains op with
                      | true => exact ⟨h1, h2⟩
                      | false =>
                          refine ⟨by simp [h1], fun o => by simp [Std.HashSet.contains_insert, h2 o]⟩
              | block _ b =>
                  unfold collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl s1 s2 h1 h2
              | loop _ b =>
                  unfold collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl s1 s2 h1 h2
              | ifElse t e =>
                  unfold collectRuntimeOpsFrom.collectInstruction
                  have hT := ih (sizeOf t) (by simp +arith) t rfl s1 s2 h1 h2
                  exact ih (sizeOf e) (by simp +arith) e rfl _ _ hT.1 hT.2
              | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨h1, h2⟩
            exact ih (sizeOf rest) (by simp +arith) rest rfl _ _ hStep.1 hStep.2
  induction fs generalizing s1 s2 with
  | nil => exact ⟨h1, h2⟩
  | cons a tl ih =>
      rw [List.foldl_cons, List.foldl_cons]
      have hA := hEquivInstrs a.body s1 s2 h1 h2
      exact ih _ _ hA.1 hA.2

/-- `collectRuntimeOps` is unchanged when inserting or removing unreachable stub functions. -/
theorem collectRuntimeOps_stub_swap (pref tail : Array Function) (extImps : Array Fir.Wasm.Import) :
    collectRuntimeOps (pref ++ stubFnsOf extImps ++ tail) = collectRuntimeOps (pref ++ tail) := by
  have hFns : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ x ∈ f.body, NoRuntimeOpInstr x) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro fs; induction fs with
    | nil => intro st _; rfl
    | cons a tl ih =>
        intro st hNR
        rw [List.foldl_cons, collectRuntimeOps_noRuntimeOp_foldl a.body st (hNR a List.mem_cons_self)]
        exact ih st fun g hg => hNR g (List.mem_cons_of_mem _ hg)
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  simp only [List.foldl_nil, Array.toList_append, List.foldl_append]
  rw [hFns (stubFnsOf extImps).toList _ (stubFnsOf_noRuntimeOp extImps), ← List.foldl_append, ← List.foldl_append]
  have hInit : ∀ op, (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (pref ++ stubFnsOf extImps ++ tail).size) : Std.HashSet RuntimeOp).contains op =
      (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (pref ++ tail).size) : Std.HashSet RuntimeOp).contains op :=
    fun _ => by rw [Std.HashSet.contains_emptyWithCapacity, Std.HashSet.contains_emptyWithCapacity]
  exact (collectRuntimeOps_foldl_equiv (pref.toList ++ tail.toList)
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (pref ++ stubFnsOf extImps ++ tail).size) : Std.HashSet RuntimeOp))
    ((#[] : Array RuntimeOp), (Std.HashSet.emptyWithCapacity ((#[] : Array RuntimeOp).size + (pref ++ tail).size) : Std.HashSet RuntimeOp)) rfl hInit).1

namespace ImportFacts

theorem functions_forM : ∀ (m : Fir.Wasm.Module),
    (∀ fn ∈ m.functions.toList, validateFunctionWithIndex m.checkIndex m fn = .ok ()) →
    m.functions.forM (validateFunctionWithIndex m.checkIndex m) = .ok () := by
  intro m hAll
  have hGo : ∀ (xs : List Function),
      (∀ fn ∈ xs, validateFunctionWithIndex m.checkIndex m fn = .ok ()) →
      xs.foldlM (fun _ fn => validateFunctionWithIndex m.checkIndex m fn) PUnit.unit = .ok PUnit.unit := by
    intro xs hX; induction xs with
    | nil => rfl
    | cons a tl ih =>
        rw [List.foldlM_cons, hX a List.mem_cons_self]
        exact ih fun b hb => hX b (List.mem_cons_of_mem _ hb)
  simpa [Array.forM, Array.foldlM_toList] using hGo m.functions.toList hAll

theorem runtime_items_nodup : ∀ (ops : Array RuntimeOp),
    ((ops.mapIdx runtimeImport).map fun i => (i.moduleName, i.itemName)).toList.Nodup :=
  fun ops => firstDuplicateIndexed?_none_nodup _ (runtimeImports_names_nodup ops)

theorem runtime_keys_nodup : ∀ (ops : Array RuntimeOp),
    ops.toList.Nodup →
    ((ops.mapIdx runtimeImport).map (·.key)).toList.Nodup :=
  fun ops hNd => firstDuplicateIndexed?_none_nodup _ (runtimeImports_keys_nodup ops hNd)

theorem runtime_no_decls : ∀ (ops : Array RuntimeOp),
    (ops.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
  intro ops; rw [List.filterMap_eq_nil_iff]
  intro imp himp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
  simp [runtimeImport, Fir.Wasm.Import.declaration?]

theorem operations_nodup : ∀ (m : Fir.Wasm.Module), ModuleShapeFacts m → m.runtimeOperations.toList.Nodup := by
  intro m hF
  have hK : (m.imports.map (·.key)).toList.Nodup := firstDuplicateIndexed?_none_nodup _ hF.importKeysNodup
  have hRtList : ∀ imp ∈ (m.runtimeOperations.mapIdx runtimeImport).toList,
      (∃ op, imp.key = .runtime op) ∧ imp.externalTypes? = none := by
    intro imp himp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    exact ⟨⟨m.runtimeOperations[i]'(by simpa using hi), by simp [runtimeImport]⟩, by simp [runtimeImport]⟩
  have hSp := (validateImportPrefix_split _ _ 0 hRtList hF.importPrefixValid).1
  rw [Array.toList_map, hSp, List.map_append, List.nodup_append] at hK
  have hPrefK : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key)).Nodup := hK.1
  rw [list_nodup_iff_getElem_inj]
  intro i j hi hj hEq
  have hEqK : ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key))[i]'(by simpa using hi) =
      ((m.runtimeOperations.mapIdx runtimeImport).toList.map (·.key))[j]'(by simpa using hj) := by
    simp [runtimeImport, hEq]
  exact (list_nodup_iff_getElem_inj _).mp hPrefK i j (by simpa using hi) (by simpa using hj) hEqK

theorem cache_of_initializers_eq : ∀ (x y : Fir.Wasm.Module) (fnName : Name) (calls : List Name) (xs : List Instruction),
    x.initializers = y.initializers →
    CacheGlobalIndicesBackedInInstrs x fnName calls xs →
    CacheGlobalIndicesBackedInInstrs y fnName calls xs := by
  intro x y fnName calls xs hI
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz; cases xs with
      | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
      | cons hd tl =>
          intro hAll
          unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
          refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
          cases hd with
          | globalGet _ _ | globalSet _ _ => simpa [Module.cacheGlobalCount, hI] using hAll.1
          | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
          | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1,
              ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
          | _ => trivial

theorem unique (mA : Fir.Wasm.Module) (extImps : Array Fir.Wasm.Import)
    (hImpsA : mA.imports = mA.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hExtValid : ValidExtImps extImps)
    (hRtNdA : mA.runtimeOperations.toList.Nodup)
    (hFnNdA : (mA.functions.map (·.name)).toList.Nodup)
    (hDisjA : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (mA.functions.map (·.name)).toList) :
    (mA.imports.map (·.key)).toList.Nodup ∧
    (mA.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup ∧
    (mA.imports.filterMap (·.declaration?) ++ mA.functions.map (·.name)).toList.Nodup := by
  have hImpKeysNdA : (mA.imports.map (·.key)).toList.Nodup := by
    rw [hImpsA, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨ImportFacts.runtime_keys_nodup mA.runtimeOperations hRtNdA, ?_, ?_⟩
    · have hExtKeysEq : (extImps.map (·.key)).toList = (extImps.filterMap (·.declaration?)).toList.map ImportKey.external := by
        rw [Array.toList_map, Array.toList_filterMap]
        have go : ∀ (xs : List Fir.Wasm.Import), (∀ imp ∈ xs, ∃ d, imp.key = .external d) →
            xs.map (·.key) = (xs.filterMap (·.declaration?)).map ImportKey.external := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hxs; obtain ⟨d, hK⟩ := hxs a List.mem_cons_self
              simp [hK, Fir.Wasm.Import.declaration?, ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
        exact go extImps.toList fun imp himp => let ⟨d, _, hK, _, _, _⟩ := hExtValid.allExternal imp himp; ⟨d, hK⟩
      rw [hExtKeysEq]
      rw [list_nodup_iff_getElem_inj]
      intro i j hi hj hEq
      simp only [List.getElem_map] at hEq
      exact (list_nodup_iff_getElem_inj _).mp hExtValid.declsNodup i j (by simpa using hi) (by simpa using hj) (ImportKey.external.inj hEq)
    · intro k1 hk1 k2 hk2 hEq
      rw [Array.toList_map] at hk1 hk2
      obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hk1
      obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hk2
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi1
      obtain ⟨d, _, hK2, _, _, _⟩ := hExtValid.allExternal i2 hi2
      simp [runtimeImport, hK2] at hEq
  have hImpNamesNdA : (mA.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup := by
    rw [hImpsA, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨ImportFacts.runtime_items_nodup mA.runtimeOperations, hExtValid.modItemsNodup, ?_⟩
    intro p1 hp1 p2 hp2 hEq
    rw [Array.toList_map] at hp1 hp2
    obtain ⟨i1, hi1, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨i2, hi2, rfl⟩ := List.mem_map.mp hp2
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi1
    obtain ⟨_, _, _, _, _, hModNe⟩ := hExtValid.allExternal i2 hi2
    have hM : "fir" = i2.moduleName := by
      simpa [runtimeImport] using congrArg Prod.fst hEq
    exact hModNe hM.symm
  have hDeclNdA : (mA.imports.filterMap (·.declaration?) ++ mA.functions.map (·.name)).toList.Nodup := by
    rw [Array.toList_append, Array.toList_filterMap, hImpsA, Array.toList_append,
      List.filterMap_append, ImportFacts.runtime_no_decls, List.nil_append, List.nodup_append]
    exact ⟨by simpa [Array.toList_filterMap] using hExtValid.declsNodup, hFnNdA,
      fun x hx y hy hEq => hDisjA x (by simpa [Array.toList_filterMap] using hx) (hEq ▸ hy)⟩
  exact ⟨hImpKeysNdA, hImpNamesNdA, hDeclNdA⟩

end ImportFacts

/-- `validateModule` transfers in BOTH directions between an extern-carrying module `mA`
and its stubbed counterpart `mB`! -/
theorem validateModule_stub_iff (mA mB : Fir.Wasm.Module)
    (pref tail : Array Function) (extImps : Array Fir.Wasm.Import)
    (hFnsA : mA.functions = pref ++ tail)
    (hFnsB : mB.functions = pref ++ stubFnsOf extImps ++ tail)
    (hImpsA : mA.imports = mA.runtimeOperations.mapIdx runtimeImport ++ extImps)
    (hImpsB : mB.imports = mB.runtimeOperations.mapIdx runtimeImport)
    (hRtEq : mA.runtimeOperations = mB.runtimeOperations)
    (hExpEq : mA.exports = mB.exports)
    (hInitEq : mA.initializers = mB.initializers)
    (hGlobEq : mA.globals = mB.globals)
    (hMemEq : mA.memory = mB.memory)
    (hDataEq : mA.dataSegments = mB.dataSegments)
    (hCDEq : mA.closureDispatch = mB.closureDispatch)
    (hCDescEq : mA.closureDescriptors = mB.closureDescriptors)
    (hExtValid : ValidExtImps extImps)
    (hExtDisjExp : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ mA.exports.toList)
    (hDisjA : ∀ d ∈ (extImps.filterMap (·.declaration?)).toList, d ∉ (mA.functions.map (·.name)).toList) :
    validateModule mA = .ok () ↔ validateModule mB = .ok () := by
  have hColEq : collectRuntimeOps mB.functions = collectRuntimeOps mA.functions := by
    rw [hFnsB, hFnsA]; exact collectRuntimeOps_stub_swap pref tail extImps
  have hValFnIff : ∀ (fn : Function),
      (∀ t, mA.checkIndex.callSignature? t = mB.checkIndex.callSignature? t) →
      (∀ t, mA.callSignature? t = mB.callSignature? t) →
      (validateFunctionWithIndex mA.checkIndex mA fn = .ok () ↔
       validateFunctionWithIndex mB.checkIndex mB fn = .ok ()) := by
    intro fn hSig hCall
    have hDir : ∀ (x y : Fir.Wasm.Module),
        x.memory = y.memory → x.globals = y.globals → x.initializers = y.initializers →
        (∀ t, x.checkIndex.callSignature? t = y.checkIndex.callSignature? t) →
        (∀ t, x.callSignature? t = y.callSignature? t) →
        validateFunctionWithIndex x.checkIndex x fn = .ok () →
        validateFunctionWithIndex y.checkIndex y fn = .ok () := by
      intro x y hM hG hI hS hCeq hVal
      unfold validateFunctionWithIndex at hVal ⊢
      dsimp only at hVal ⊢
      cases hD : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
      | some _ => rw [hD] at hVal; simp [Bind.bind, Except.bind] at hVal
      | none =>
          rw [hD] at hVal; dsimp only at hVal ⊢
          cases hL : firstDuplicateIndexed? (collectLabels fn.body).toArray with
          | some _ => rw [hL] at hVal; simp [Bind.bind, Except.bind] at hVal
          | none =>
              rw [hL] at hVal; dsimp only at hVal ⊢
              simp only [Bind.bind, Except.bind] at hVal ⊢
              cases hC : checkInstructions (validationContext x.checkIndex x fn) (some []) fn.body with
              | error _ => rw [hC] at hVal; simp at hVal
              | ok flow =>
                  rw [hC] at hVal
                  have hCGK : x.cacheGlobalKinds = y.cacheGlobalKinds := by
                    unfold Module.cacheGlobalKinds; rw [hI]
                    congr 1; funext kinds name; rw [hCeq (.declaration name)]
                  have hC2 : checkInstructions (validationContext y.checkIndex y fn) (some []) fn.body = .ok flow := by
                    rw [← checkInstructions_norm_id]
                    exact checkInstructions_normRemap_mono (ctx1 := validationContext x.checkIndex x fn)
                      (ctx2 := validationContext y.checkIndex y fn) id rfl
                      (fun v k hK => by simpa [validationContext, CheckContext.localKind?] using hK) rfl
                      (by simp [validationContext, hM])
                      (fun idx k hK => by simpa [validationContext, CheckContext.globalKinds, Module.checkIndex, Module.globalKinds, hCGK, hG] using hK)
                      (fun t s hT => by simpa [validationContext, CheckContext.callSignature?, hS t] using hT)
                      hC
                  rw [hC2]; exact hVal
    exact ⟨hDir mA mB hMemEq hGlobEq hInitEq hSig hCall,
      hDir mB mA hMemEq.symm hGlobEq.symm hInitEq.symm (fun t => (hSig t).symm) (fun t => (hCall t).symm)⟩
  have hLazyOfSig : (∀ t, mA.callSignature? t = mB.callSignature? t) →
      mA.lazyCacheInitializersValid = mB.lazyCacheInitializersValid := by
    intro hCallEq
    unfold Module.lazyCacheInitializersValid
    rw [hInitEq]; congr 1
    rw [← Array.all_toList, ← Array.all_toList]
    have hCongr : ∀ (ls : List Name),
        ls.all (fun d => match mA.callSignature? (.declaration d) with
          | some sig => sig.params.isEmpty && sig.results.size == 1 | none => false) =
        ls.all (fun d => match mB.callSignature? (.declaration d) with
          | some sig => sig.params.isEmpty && sig.results.size == 1 | none => false) := by
      intro ls; induction ls with
      | nil => rfl
      | cons a tl ih => simp [hCallEq (.declaration a), ih]
    exact hCongr mB.initializers.toList
  constructor
  · intro hValA
    have ⟨hShapeA, hLazyA, hFnsAVal⟩ := ecValidateModuleParts hValA
    have hFactsA : ModuleShapeFacts mA := (moduleShapeFacts_iff mA).mp hShapeA
    have hFnNdA : (mA.functions.map (·.name)).toList.Nodup :=
      firstDuplicateIndexed?_none_nodup _ hFactsA.fnNamesNodup
    have ⟨hFnNdB, hSigEq⟩ := checkIndex_eq_of_stub_swap mA mB pref tail extImps
      hFnsA hFnsB hImpsA hImpsB hRtEq hExtValid hFnNdA hDisjA
    have hCallEq : ∀ t, mA.callSignature? t = mB.callSignature? t := by
      have hEA := (checkIndex_eq_of_rt_and_ext mA extImps hImpsA hExtValid.allOpNone hExtValid.declsNodup hFnNdA hDisjA).2.2
      have hEB := (checkIndex_eq_of_runtimeImports mB hImpsB hFnNdB).2.2
      intro t; rw [← hEA t, hEB t, hSigEq t]
    have hRtNdB : mB.runtimeOperations.toList.Nodup := hRtEq ▸ ImportFacts.operations_nodup mA hFactsA
    have hFactsB : ModuleShapeFacts mB := {
      fnNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ hFnNdB
      closureDispatchNodup := hCDEq ▸ hFactsA.closureDispatchNodup
      closureDescriptorsNodup := hCDescEq ▸ hFactsA.closureDescriptorsNodup
      rtOpsClosures := fun op hop => by
        rw [← hCDEq, ← hCDescEq]; exact hFactsA.rtOpsClosures op (hRtEq ▸ hop)
      rtOpsCover := by
        have hCov := (runtimeOperationsValid_iff _ _ _ _).mp hFactsA.rtOpsCover
        refine (runtimeOperationsValid_iff _ _ _ _).mpr ⟨by rw [← hRtEq, hColEq]; exact hCov.1, fun op hop => ?_⟩
        rw [← hRtEq] at hop
        rcases hCov.2 op hop with hIn | hDC
        · exact .inl (hColEq ▸ hIn)
        · right
          cases op with
          | cacheSet n k =>
            simpa [isDeclaredInitializerCacheSet, hInitEq, hSigEq (.declaration n)] using hDC
          | _ => simp [isDeclaredInitializerCacheSet] at hDC
      rtOpsValid := hRtEq ▸ hFactsA.rtOpsValid
      importPrefixValid := by
        rw [hImpsB]
        have hEmptyExt : ValidExtImps #[] := {
          allExternal := fun _ h => by cases h
          declsNodup := by simp
          modItemsNodup := by simp }
        simpa using validateImportPrefix_of_rt_append_ext mB.runtimeOperations #[] hEmptyExt
      importKeysNodup := by
        rw [hImpsB]; exact firstDuplicateIndexed?_none_of_nodup_poly _ (ImportFacts.runtime_keys_nodup mB.runtimeOperations hRtNdB)
      importNamesNodup := by
        rw [hImpsB]; exact firstDuplicateIndexed?_none_of_nodup_poly _ (ImportFacts.runtime_items_nodup mB.runtimeOperations)
      declNamesNodup := by
        apply firstDuplicateIndexed?_none_of_nodup_poly
        rw [Array.toList_append, Array.toList_filterMap, hImpsB, ImportFacts.runtime_no_decls, List.nil_append]
        exact hFnNdB
      exportsNodup := hExpEq ▸ hFactsA.exportsNodup
      exportsInFns := fun e he => by
        have hInA := hFactsA.exportsInFns e (hExpEq ▸ he)
        rw [hFnsA, Array.map_append, Array.toList_append, List.mem_append] at hInA
        rw [hFnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
          List.mem_append, List.mem_append]
        rcases hInA with hP | hT
        · exact Or.inl (Or.inl hP)
        · exact Or.inr hT
      noDataWithoutMem := by rw [← hMemEq, ← hDataEq]; exact hFactsA.noDataWithoutMem
      memValid := fun mem hmem => by
        rw [← hExpEq, ← hDataEq]; exact hFactsA.memValid mem (hMemEq.trans hmem)
      initializersNodup := hInitEq ▸ hFactsA.initializersNodup
      initializersValid := fun init hinit => by
        obtain ⟨sig, hSig, hP, hR⟩ := hFactsA.initializersValid init (hInitEq ▸ hinit)
        exact ⟨sig, (hSigEq (.declaration init)).symm.trans hSig, hP, hR⟩
      globalsValid := hGlobEq ▸ hFactsA.globalsValid }
    unfold validateModule; dsimp only
    have hLazyB : validateLazyCacheInitializers mB = .ok () := by
      unfold validateLazyCacheInitializers
      rw [← hLazyOfSig hCallEq, hLazyA]; rfl
    rw [(moduleShapeFacts_iff mB).mpr hFactsB, hLazyB]
    simp only [Bind.bind, Except.bind]
    apply ImportFacts.functions_forM mB
    intro fn hfn
    rw [hFnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hfn
    rcases hfn with (hP | hS) | hT
    · exact (hValFnIff fn hSigEq hCallEq).mp (hFnsAVal fn (Array.mem_toList_iff.mp (by rw [hFnsA, Array.toList_append, List.mem_append]; exact Or.inl hP)))
    · obtain ⟨imp, _, d, _, rfl⟩ := (stubFnsOf_mem_iff extImps fn).mp hS
      exact stubFnOfExt_validate mB.checkIndex mB imp d
    · exact (hValFnIff fn hSigEq hCallEq).mp (hFnsAVal fn (Array.mem_toList_iff.mp (by rw [hFnsA, Array.toList_append, List.mem_append]; exact Or.inr hT)))
  · intro hValB
    have ⟨hShapeB, hLazyB, hFnsBVal⟩ := ecValidateModuleParts hValB
    have hFactsB : ModuleShapeFacts mB := (moduleShapeFacts_iff mB).mp hShapeB
    have hFnNdB : (mB.functions.map (·.name)).toList.Nodup :=
      firstDuplicateIndexed?_none_nodup _ hFactsB.fnNamesNodup
    have hFnNdA : (mA.functions.map (·.name)).toList.Nodup := by
      rw [hFnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
        List.nodup_append, List.nodup_append] at hFnNdB
      rw [hFnsA, Array.map_append, Array.toList_append, List.nodup_append]
      exact ⟨hFnNdB.1.1, hFnNdB.2.1, fun x hx y hy hEq => hFnNdB.2.2 x (List.mem_append.mpr (Or.inl hx)) y hy hEq⟩
    have ⟨_, hSigEq⟩ := checkIndex_eq_of_stub_swap mA mB pref tail extImps
      hFnsA hFnsB hImpsA hImpsB hRtEq hExtValid hFnNdA hDisjA
    have hCallEq : ∀ t, mA.callSignature? t = mB.callSignature? t := by
      have hEA := (checkIndex_eq_of_rt_and_ext mA extImps hImpsA hExtValid.allOpNone hExtValid.declsNodup hFnNdA hDisjA).2.2
      have hEB := (checkIndex_eq_of_runtimeImports mB hImpsB hFnNdB).2.2
      intro t; rw [← hEA t, hEB t, hSigEq t]
    have hRtNdA : mA.runtimeOperations.toList.Nodup := hRtEq.symm ▸ ImportFacts.operations_nodup mB hFactsB
    obtain ⟨hImpKeysNdA, hImpNamesNdA, hDeclNdA⟩ := ImportFacts.unique mA extImps hImpsA hExtValid hRtNdA hFnNdA hDisjA
    have hFactsA : ModuleShapeFacts mA := {
      fnNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ hFnNdA
      closureDispatchNodup := hCDEq.symm ▸ hFactsB.closureDispatchNodup
      closureDescriptorsNodup := hCDescEq.symm ▸ hFactsB.closureDescriptorsNodup
      rtOpsClosures := fun op hop => by
        rw [hCDEq, hCDescEq]; exact hFactsB.rtOpsClosures op (hRtEq ▸ hop)
      rtOpsCover := by
        have hCov := (runtimeOperationsValid_iff _ _ _ _).mp hFactsB.rtOpsCover
        refine (runtimeOperationsValid_iff _ _ _ _).mpr ⟨by rw [hRtEq, ← hColEq]; exact hCov.1, fun op hop => ?_⟩
        rw [hRtEq] at hop
        rcases hCov.2 op hop with hIn | hDC
        · exact .inl (hColEq.symm ▸ hIn)
        · right
          cases op with
          | cacheSet n k =>
            simpa [isDeclaredInitializerCacheSet, hInitEq, hSigEq (.declaration n)] using hDC
          | _ => simp [isDeclaredInitializerCacheSet] at hDC
      rtOpsValid := hRtEq.symm ▸ hFactsB.rtOpsValid
      importPrefixValid := by
        rw [hImpsA]; exact validateImportPrefix_of_rt_append_ext mA.runtimeOperations extImps hExtValid
      importKeysNodup := firstDuplicateIndexed?_none_of_nodup_poly _ hImpKeysNdA
      importNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ hImpNamesNdA
      declNamesNodup := firstDuplicateIndexed?_none_of_nodup_poly _ hDeclNdA
      exportsNodup := hExpEq.symm ▸ hFactsB.exportsNodup
      exportsInFns := fun e he => by
        have hInB := hFactsB.exportsInFns e (hExpEq ▸ he)
        rw [hFnsB, Array.map_append, Array.map_append, Array.toList_append, Array.toList_append,
          List.mem_append, List.mem_append] at hInB
        rw [hFnsA, Array.map_append, Array.toList_append, List.mem_append]
        rcases hInB with (hP | hS) | hT
        · exact Or.inl hP
        · rw [stubFnsOf_names] at hS
          exact absurd he (hExtDisjExp e hS)
        · exact Or.inr hT
      noDataWithoutMem := by rw [hMemEq, hDataEq]; exact hFactsB.noDataWithoutMem
      memValid := fun mem hmem => by
        rw [hExpEq, hDataEq]; exact hFactsB.memValid mem (hMemEq.symm.trans hmem)
      initializersNodup := hInitEq.symm ▸ hFactsB.initializersNodup
      initializersValid := fun init hinit => by
        obtain ⟨sig, hSig, hP, hR⟩ := hFactsB.initializersValid init (hInitEq ▸ hinit)
        exact ⟨sig, (hSigEq (.declaration init)).trans hSig, hP, hR⟩
      globalsValid := hGlobEq.symm ▸ hFactsB.globalsValid }
    unfold validateModule; dsimp only
    have hLazyA : validateLazyCacheInitializers mA = .ok () := by
      unfold validateLazyCacheInitializers
      rw [hLazyOfSig hCallEq, hLazyB]; rfl
    rw [(moduleShapeFacts_iff mA).mpr hFactsA, hLazyA]
    simp only [Bind.bind, Except.bind]
    apply ImportFacts.functions_forM mA
    intro fn hfn
    apply (hValFnIff fn hSigEq hCallEq).mpr
    rw [hFnsA, Array.toList_append, List.mem_append] at hfn
    apply hFnsBVal fn (Array.mem_toList_iff.mp _)
    rw [hFnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
    rcases hfn with hP | hT
    · exact Or.inl (Or.inl hP)
    · exact Or.inr hT

/-- `CacheGlobalsBacked` transfers in BOTH directions across unreachable stub swaps. -/
theorem cacheGlobalsBacked_stub_iff (mA mB : Fir.Wasm.Module)
    (pref tail : Array Function) (extImps : Array Fir.Wasm.Import)
    (hFnsA : mA.functions = pref ++ tail)
    (hFnsB : mB.functions = pref ++ stubFnsOf extImps ++ tail)
    (hInitEq : mA.initializers = mB.initializers) :
    CacheGlobalsBacked mA ↔ CacheGlobalsBacked mB := by
  constructor
  · intro hA fn hfn
    have hIn : fn ∈ mB.functions.toList := Array.mem_toList_iff.mpr hfn
    rw [hFnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hIn
    rcases hIn with (hP | hS) | hT
    · exact ImportFacts.cache_of_initializers_eq mA mB _ _ _ hInitEq (hA fn (Array.mem_toList_iff.mp (by rw [hFnsA, Array.toList_append, List.mem_append]; exact Or.inl hP)))
    · obtain ⟨imp, _, d, _, rfl⟩ := (stubFnsOf_mem_iff extImps fn).mp hS
      simp [stubFnOfExt, CacheGlobalIndicesBackedInInstrs]
    · exact ImportFacts.cache_of_initializers_eq mA mB _ _ _ hInitEq (hA fn (Array.mem_toList_iff.mp (by rw [hFnsA, Array.toList_append, List.mem_append]; exact Or.inr hT)))
  · intro hB fn hfn
    have hIn : fn ∈ mA.functions.toList := Array.mem_toList_iff.mpr hfn
    rw [hFnsA, Array.toList_append, List.mem_append] at hIn
    apply ImportFacts.cache_of_initializers_eq mB mA _ _ _ hInitEq.symm
    apply hB fn (Array.mem_toList_iff.mp _)
    rw [hFnsB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
    rcases hIn with hP | hT
    · exact Or.inl (Or.inl hP)
    · exact Or.inr hT

theorem imp_filter_single_of_valid
    (pm : Fir.Wasm.Module) (remExtImps : Array Fir.Wasm.Import)
    (hImps : pm.imports = pm.runtimeOperations.mapIdx runtimeImport ++ remExtImps)
    (hExtValid : ValidExtImps remExtImps)
    (d : Name) (imp : Fir.Wasm.Import) (himp : imp ∈ remExtImps.toList) (hD : imp.declaration? = some d) :
    pm.imports.filter (·.declaration? == some d) = #[imp] := by
  apply Array.ext'
  rw [Array.toList_filter, hImps, Array.toList_append, List.filter_append]
  have hRtNil : (pm.runtimeOperations.mapIdx runtimeImport).toList.filter (·.declaration? == some d) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt
    simp [← hAt, runtimeImport, Import.declaration?]
  rw [hRtNil, List.nil_append]
  have hMapEq : (remExtImps.filterMap (·.declaration?)).toList =
      remExtImps.toList.map (fun y => y.declaration?.getD .anonymous) := by
    rw [Array.toList_filterMap]
    have go : ∀ (ls : List Fir.Wasm.Import), (∀ y ∈ ls, ∃ dy, y.declaration? = some dy) →
        ls.filterMap (·.declaration?) = ls.map (fun y => y.declaration?.getD .anonymous) := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hAll
          obtain ⟨dh, hDh⟩ := hAll hd List.mem_cons_self
          simp only [List.filterMap_cons, hDh, List.map_cons, Option.getD_some]
          rw [ih fun y hy => hAll y (List.mem_cons_of_mem _ hy)]
    exact go remExtImps.toList fun y hy => by
      obtain ⟨dy, _, hK, _, _, _⟩ := hExtValid.allExternal y hy
      exact ⟨dy, by simp [Import.declaration?, hK]⟩
  have hUniq : ∀ x ∈ remExtImps.toList, (x.declaration? == some d) = true → x = imp := by
    intro x hx hEq
    have hDx : x.declaration? = some d := beq_iff_eq.mp hEq
    obtain ⟨ix, hix, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    obtain ⟨ii, hii, hAti⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    by_cases hSame : ix = ii
    · subst hSame; exact hAti
    · exfalso
      have hFM := hExtValid.declsNodup
      rw [hMapEq] at hFM
      have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hFM)
      rcases Nat.lt_or_gt_of_ne hSame with hLt | hGt
      · have hNe := hPw ix ii (by simpa using hix) (by simpa using hii) hLt
        simp only [List.getElem_map, Array.getElem_toList, hDx, hAti, hD, Option.getD_some] at hNe
        exact hNe rfl
      · have hNe := hPw ii ix (by simpa using hii) (by simpa using hix) hGt
        simp only [List.getElem_map, Array.getElem_toList, hDx, hAti, hD, Option.getD_some] at hNe
        exact hNe rfl
  have hGo : ∀ (ls : List Fir.Wasm.Import), ls.Nodup → imp ∈ ls →
      (∀ x ∈ ls, (x.declaration? == some d) = true → x = imp) →
      ls.filter (·.declaration? == some d) = [imp] := by
    intro ls; induction ls with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
        intro hNd hMem hU
        rw [List.nodup_cons] at hNd
        rw [List.filter_cons]
        by_cases hHd : hd = imp
        · subst hHd
          simp only [hD, beq_self_eq_true, ↓reduceIte]
          congr 1; rw [List.filter_eq_nil_iff]
          intro x hx hEq
          exact hNd.1 ((hU x (List.mem_cons_of_mem _ hx) hEq) ▸ hx)
        · have hB : (hd.declaration? == some d) = false := by
            cases hC : (hd.declaration? == some d) with
            | false => rfl
            | true => exact absurd (hU hd List.mem_cons_self hC) hHd
          simp only [hB, Bool.false_eq_true, ↓reduceIte]
          exact ih hNd.2 ((List.mem_cons.mp hMem).resolve_left (Ne.symm hHd))
            (fun x hx => hU x (List.mem_cons_of_mem _ hx))
  have hRemNd : remExtImps.toList.Nodup := by
    have hFM := hExtValid.declsNodup; rw [hMapEq] at hFM
    have ofMap : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).Nodup → l.Nodup := by
      intro α β f l; induction l with
      | nil => intro _; exact List.nodup_nil
      | cons hd tl ih =>
          intro hNd; rw [List.map_cons, List.nodup_cons] at hNd
          rw [List.nodup_cons]
          exact ⟨fun hMem => hNd.1 (List.mem_map.mpr ⟨hd, hMem, rfl⟩), ih hNd.2⟩
    exact ofMap _ _ hFM
  exact hGo remExtImps.toList hRemNd himp hUniq

/-- Boolean checker matching `validateFunction_of_normRemap` for BOTH `.ret`-terminated
functions (`fallthrough = none`) and void fallthrough functions (`fallthrough = some []`,
`results = #[]`), with zero `Std.HashMap` overhead in `decide +kernel`. -/
def checkFnOk (m : Fir.Wasm.Module) (fn : Function) : Bool :=
  match checkInstructions (plainCheckContext m fn) (some []) fn.body with
  | .ok { fallthrough := none, branches := [] } => true
  | .ok { fallthrough := some actual, branches := [] } => stackMatches actual fn.results.toList
  | _ => false

theorem validateFunction_of_checkFnOk
    (refMod res : Fir.Wasm.Module) (fn : Function)
    (hLD : (((fn.params ++ fn.locals).map (·.fst.name)).toList).Nodup)
    (hLab : ((collectLabels fn.body).map (·.name)).Nodup)
    (hMem : refMod.memory.isSome = true → res.memory.isSome = true)
    (hGlobs : ∀ (idx : Nat) (k : AbiKind), refMod.globalKinds[idx]? = some k → res.globalKinds[idx]? = some k)
    (hCalls : ∀ t s, refMod.callSignature? t = some s → res.checkIndex.callSignature? t = some s)
    (hCheck : checkFnOk refMod fn = true) :
    validateFunctionWithIndex res.checkIndex res fn = .ok () := by
  unfold checkFnOk at hCheck
  cases hC : checkInstructions (plainCheckContext refMod fn) (some []) fn.body with
  | error _ => rw [hC] at hCheck; cases hCheck
  | ok fl =>
      rw [hC] at hCheck
      cases fl with
      | mk ft br =>
          cases br with
          | cons _ _ => cases ft <;> cases hCheck
          | nil =>
              cases ft with
              | none =>
                  exact validateFunction_of_normRemap id refMod res fn fn
                    { fallthrough := none, branches := [] }
                    hLD hLab rfl rfl rfl hMem hGlobs hCalls hC rfl trivial
              | some actual =>
                  exact validateFunction_of_normRemap id refMod res fn fn
                    { fallthrough := some actual, branches := [] }
                    hLD hLab rfl rfl rfl hMem hGlobs hCalls hC rfl hCheck

theorem imp_filter_drop_owned
    (pm : Fir.Wasm.Module) (remExtImps : Array Fir.Wasm.Import)
    (hImps : pm.imports = pm.runtimeOperations.mapIdx runtimeImport ++ remExtImps)
    (owns : Name → Bool) (decls : Array Name)
    (hDeclsSub : ∀ d ∈ decls.toList, owns d = true)
    (hRemOwnedInDecls : ∀ imp ∈ remExtImps.toList, ∀ d, imp.declaration? = some d →
      owns d = true → d ∈ decls.toList) :
    pm.imports.filter (fun imp => match imp.declaration? with | some d => !decls.contains d | none => true) =
    pm.runtimeOperations.mapIdx runtimeImport ++
      remExtImps.filter (fun imp => match imp.declaration? with | some d => !owns d | none => true) := by
  apply Array.ext'
  rw [Array.toList_filter, hImps, Array.toList_append, Array.toList_append, Array.toList_filter, List.filter_append]
  congr 1
  · rw [List.filter_eq_self]; intro imp himp
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp himp)
    rw [Array.size_mapIdx] at hk; rw [Array.getElem_mapIdx] at hAt
    simp [← hAt, runtimeImport, Import.declaration?]
  · apply List.filter_congr; intro imp himp
    cases hD : imp.declaration? with
    | none => rfl
    | some d =>
        cases hO : owns d with
        | true =>
            have hInD := hRemOwnedInDecls imp himp d hD hO
            have hC : decls.contains d = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hInD)
            simp only [hO, hC]
        | false =>
            have hNotC : decls.contains d = false := by
              cases hC : decls.contains d with
              | false => rfl
              | true =>
                  have hT := hDeclsSub d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
                  rw [hT] at hO; cases hO
            simp only [hO, hNotC]

theorem optSig_eq_of_beq : ∀ (a b : Option Signature), (a == b) = true → a = b := by
  intro a b h
  cases a with
  | none => cases b with | none => rfl | some _ => cases h
  | some sa =>
      cases b with
      | none => cases h
      | some sb =>
          have hS : (sa == sb) = true := h
          cases sa with
          | mk pa ra =>
              cases sb with
              | mk pb rb =>
                  change (pa == pb && ra == rb) = true at hS
                  rw [Bool.and_eq_true] at hS
                  rw [beq_iff_eq.mp hS.1, beq_iff_eq.mp hS.2]

theorem list_find?_of_map_nodup {α : Type} (f : α → Name) (ls : List α)
    (hNd : (ls.map f).Nodup) (k : Nat) (hk : k < ls.length) :
    ls.find? (fun x => f x == f ls[k]) = some ls[k] := by
  induction ls generalizing k with
  | nil => cases hk
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      cases k with
      | zero => simp [List.find?]
      | succ k' =>
          have hk' : k' < tl.length := Nat.lt_of_succ_lt_succ hk
          have hNe : (f hd == f tl[k']) = false := by
            cases hC : (f hd == f tl[k']) with
            | false => rfl
            | true =>
                exact absurd (List.mem_map.mpr ⟨tl[k'], List.getElem_mem hk', (beq_iff_eq.mp hC).symm⟩) hNd.1
          simp only [List.getElem_cons_succ, List.find?_cons, hNe]
          exact ih hNd.2 k' hk'

theorem list_find?_eq_some_prop {α : Type} {p : α → Bool} {ls : List α} {x : α}
    (h : ls.find? p = some x) : p x = true := by
  induction ls with
  | nil => cases h
  | cons hd tl ih =>
      rw [List.find?_cons] at h
      cases hp : p hd with
      | true => rw [hp] at h; cases h; exact hp
      | false => rw [hp] at h; exact ih h

end Fir.Compiler.LinkCoverageGeneral
