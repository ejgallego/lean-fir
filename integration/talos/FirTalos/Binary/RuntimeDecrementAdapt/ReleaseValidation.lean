module

public import FirTalos.Binary.NonAllocatingCoreContract
public import FirTalos.Binary.DecrementTypes
public import FirTalos.Binary.DecrementSlots
public import FirTalos.HostedAdapterCoverage
public import FirTalos.HostedProtocolRoutedAdapt
import all Fir.Wasm.Emit.ResidentRelease
import all Fir.Wasm.Validate

/-!
# Symbolic validation after checked decrement specialization

The pass reconstructs the runtime import prefix from the surviving
operations. This proof covers runtime-only modules and permits the
last use of an operation to disappear.
-/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Binary.RuntimeDecrementAdapt

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm (CallTarget Function Instruction RuntimeOp AbiKind CheckContext OperandStack Flow
  validateModule validateFunction checkInstruction checkInstructions collectLabels)
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentRelease (specializeCheckedDecrements specializeCheckedDecrementFunction)
open FirTalos.DecrementPass
open FirTalos.Linking
open FirTalos.Renaming (Mod Separate renMod renFun renImport renOp renTarget renMod_eq
  valid_shape valid_names shape_eq names_iff imports_iff exports_iff memory_iff data_iff
  checkIndex_signature collect_eq addUnique_mem operations callees adapt_iff moduleOf
  exportsAs ok_bind)
open private forM_ok_of_all from Fir.Wasm.Validate
open Fir.Wasm (firstDuplicateIndexed? validateLazyCacheInitializers validateModuleShapeWithIndex
  checkLoadPhysical checkStorePhysical checkUnaryPhysical checkBinaryPhysical)

section SpecializeAdapt

private def afterLastUnderscore (cs : List Char) : List Char :=
  cs.foldl (fun acc c => if c == '_' then [] else acc ++ [c]) []

private theorem afterLastUnderscore_append_no_under (acc ys : List Char)
    (hNo : '_' ∉ ys) :
    ys.foldl (fun acc c => if c == '_' then [] else acc ++ [c]) acc = acc ++ ys := by
  induction ys generalizing acc with
  | nil => simp
  | cons y ys ih =>
    have hy : y ≠ '_' := fun h => hNo (h ▸ List.mem_cons_self)
    have hRest : '_' ∉ ys := fun h => hNo (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, beq_eq_false_iff_ne.mpr hy]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (acc ++ [y]) hRest, List.append_assoc, List.singleton_append]

private theorem afterLastUnderscore_suffix (xs ys : List Char) (hNo : '_' ∉ ys) :
    afterLastUnderscore (xs ++ '_' :: ys) = ys := by
  unfold afterLastUnderscore
  rw [List.foldl_append, List.foldl_cons]
  simp only [beq_self_eq_true, ↓reduceIte]
  simpa using afterLastUnderscore_append_no_under [] ys hNo

private def parseDec (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => parseDec (acc * 10 + (c.toNat - 48)) cs

private theorem parseDec_append (acc : Nat) (xs ys : List Char) :
    parseDec acc (xs ++ ys) = parseDec (parseDec acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih => exact ih _

private theorem digitChar_val (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).toNat - 48 = d ∧ Nat.digitChar d ≠ '_' := by
  have value := Nat.toNat_digitChar_of_lt_ten hd
  have bar : '_'.toNat = 95 := by decide
  refine ⟨by omega, fun eq => ?_⟩
  rw [eq] at value
  omega

private theorem toDigits_facts (n : Nat) :
    '_' ∉ Nat.toDigits 10 n ∧ parseDec 0 (Nat.toDigits 10 n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 10
    · have hD : Nat.toDigits 10 n = [n.digitChar] := by
        rw [Nat.toDigits_eq_ite (by omega)]; simp only [hlt, ↓reduceIte]
      rw [hD]
      obtain ⟨hVal, hNe⟩ := digitChar_val n hlt
      refine ⟨fun hm => hNe (List.mem_singleton.mp hm).symm, ?_⟩
      change parseDec (0 * 10 + (n.digitChar.toNat - 48)) [] = n
      rw [hVal]; exact Nat.zero_add n
    · have hD : Nat.toDigits 10 n = Nat.toDigits 10 (n / 10) ++ [(n % 10).digitChar] := by
        rw [Nat.toDigits_eq_ite (by omega)]; simp only [hlt, ↓reduceIte]
      rw [hD]
      have hDivLt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      obtain ⟨hNo1, hVal1⟩ := ih (n / 10) hDivLt
      obtain ⟨hVal2, hNe2⟩ := digitChar_val (n % 10) (Nat.mod_lt n (by omega))
      refine ⟨fun hm => ?_, ?_⟩
      · rcases List.mem_append.mp hm with h1 | h2
        · exact hNo1 h1
        · exact hNe2 (List.mem_singleton.mp h2).symm
      · rw [parseDec_append, hVal1]
        change parseDec (n / 10 * 10 + ((n % 10).digitChar.toNat - 48)) [] = n
        rw [hVal2]; change n / 10 * 10 + n % 10 = n; omega

private theorem nat_repr_facts (n : Nat) :
    '_' ∉ (Nat.repr n).toList ∧ parseDec 0 (Nat.repr n).toList = n := by
  have hStr : (Nat.repr n).toList = Nat.toDigits 10 n := Nat.toList_repr
  rw [hStr]
  exact toDigits_facts n

private theorem stem_index_inj {a b : String} {m n : Nat}
    (h : s!"{a}_{m}" = s!"{b}_{n}") : m = n := by
  have hList : (a ++ "_" ++ Nat.repr m).toList = (b ++ "_" ++ Nat.repr n).toList := by
    simpa [toString] using congrArg String.toList h
  have h1 : (a ++ "_" ++ Nat.repr m).toList = a.toList ++ ('_' :: (Nat.repr m).toList) := by
    simp [String.toList_append]
  have h2 : (b ++ "_" ++ Nat.repr n).toList = b.toList ++ ('_' :: (Nat.repr n).toList) := by
    simp [String.toList_append]
  rw [h1, h2] at hList
  have hAfter := congrArg afterLastUnderscore hList
  rw [afterLastUnderscore_suffix _ _ (nat_repr_facts m).1,
      afterLastUnderscore_suffix _ _ (nat_repr_facts n).1] at hAfter
  have hVal := congrArg (parseDec 0) hAfter
  rw [(nat_repr_facts m).2, (nat_repr_facts n).2] at hVal
  exact hVal

private theorem runtimeImport_name_nodup (ops : Array RuntimeOp) :
    firstDuplicateIndexed?
      ((ops.mapIdx Fir.Wasm.runtimeImport).map fun i => (i.moduleName, i.itemName)) = none := by
  have hNd : (((ops.mapIdx Fir.Wasm.runtimeImport).map fun i =>
      (i.moduleName, i.itemName)).toList).Nodup := by
    have hEq : ((ops.mapIdx Fir.Wasm.runtimeImport).map fun i =>
        (i.moduleName, i.itemName)).toList =
        ops.toList.zipIdx.map fun p => ("fir", s!"{p.1.stem}_{p.2}") := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp [Fir.Wasm.runtimeImport]
    rw [hEq, List.nodup_iff_injective_getElem]
    intro i j hEq'
    simp only [List.getElem_map, List.getElem_zipIdx, Prod.mk.injEq, Nat.zero_add] at hEq'
    exact Fin.ext (stem_index_inj hEq'.2)
  exact (FirTalos.Renaming.noDuplicate _).mpr hNd

private theorem spec_callees_subset {l : Fir.Wasm.LocalKinds} {p q : List Instruction}
    (h : Spec l p q) : ∀ t ∈ callees q, t ∈ callees p := by
  induction h with
  | nil => intro _ ht; exact ht
  | drop _ _ ih =>
    intro t ht
    rw [FirTalos.Renaming.callees_flat rfl, callees]
    exact List.mem_cons_of_mem _ (ih t ht)
  | @keep i _ _ flat _ ih =>
    intro t ht
    cases i with
    | call u =>
      rw [callees] at ht ⊢
      rcases List.mem_cons.mp ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih t ht)
    | block _ _ | loop _ _ | ifElse _ _ => exact absurd trivial flat
    | _ =>
      rw [FirTalos.Renaming.callees_flat rfl] at ht ⊢
      exact ih t ht
  | block _ _ ihc ihp =>
    intro t ht
    rw [callees] at ht ⊢
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (ihc t h)
    · exact List.mem_append_right _ (ihp t h)
  | loop _ _ ihc ihp =>
    intro t ht
    rw [callees] at ht ⊢
    rcases List.mem_append.mp ht with h | h
    · exact List.mem_append_left _ (ihc t h)
    · exact List.mem_append_right _ (ihp t h)
  | ifElse _ _ _ ihc ihd ihp =>
    intro t ht
    rw [callees] at ht ⊢
    rcases List.mem_append.mp ht with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (ihc t h))
      · exact List.mem_append_left _ (List.mem_append_right _ (ihd t h))
    · exact List.mem_append_right _ (ihp t h)

private theorem spec_operations_subset {l : Fir.Wasm.LocalKinds} {p q : List Instruction}
    (h : Spec l p q) : ∀ op ∈ operations q, op ∈ operations p := by
  intro op hop
  unfold operations at hop ⊢
  obtain ⟨t, ht, hEq⟩ := List.mem_filterMap.mp hop
  exact List.mem_filterMap.mpr ⟨t, spec_callees_subset h t ht, hEq⟩

private theorem spec_labels_sublist {l : Fir.Wasm.LocalKinds} {p q : List Instruction}
    (h : Spec l p q) : (collectLabels q).Sublist (collectLabels p) := by
  induction h with
  | nil => exact List.Sublist.refl _
  | drop _ _ ih =>
    rw [Fir.Wasm.collectLabels_eq_flatMap (instructions := _ :: _ :: _)]
    simp only [List.flatMap_cons, Fir.Wasm.collectLabelsInstruction, List.nil_append]
    rw [← Fir.Wasm.collectLabels_eq_flatMap]
    exact ih
  | keep _ _ ih =>
    rw [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabels_eq_flatMap]
    rw [List.flatMap_cons, List.flatMap_cons, ← Fir.Wasm.collectLabels_eq_flatMap,
        ← Fir.Wasm.collectLabels_eq_flatMap]
    exact List.Sublist.append (List.Sublist.refl _) ih
  | block _ _ ihc ihp =>
    rw [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabels_eq_flatMap]
    simp only [List.flatMap_cons, Fir.Wasm.collectLabelsInstruction]
    rw [← Fir.Wasm.collectLabels_eq_flatMap, ← Fir.Wasm.collectLabels_eq_flatMap]
    exact List.Sublist.append (List.Sublist.cons_cons _ ihc) ihp
  | loop _ _ ihc ihp =>
    rw [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabels_eq_flatMap]
    simp only [List.flatMap_cons, Fir.Wasm.collectLabelsInstruction]
    rw [← Fir.Wasm.collectLabels_eq_flatMap, ← Fir.Wasm.collectLabels_eq_flatMap]
    exact List.Sublist.append (List.Sublist.cons_cons _ ihc) ihp
  | ifElse _ _ _ ihc ihd ihp =>
    rw [Fir.Wasm.collectLabels_eq_flatMap, Fir.Wasm.collectLabels_eq_flatMap]
    simp only [List.flatMap_cons, Fir.Wasm.collectLabelsInstruction]
    rw [← Fir.Wasm.collectLabels_eq_flatMap, ← Fir.Wasm.collectLabels_eq_flatMap]
    exact List.Sublist.append (List.Sublist.append ihc ihd) ihp

private theorem addUnique_mem_iff {xs : List RuntimeOp} {acc : Array RuntimeOp} {op : RuntimeOp} :
    op ∈ xs.foldl Fir.Wasm.addUnique acc ↔ op ∈ xs ∨ op ∈ acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    have hAcc : op ∈ Fir.Wasm.addUnique acc a ↔ op = a ∨ op ∈ acc := by
      unfold Fir.Wasm.addUnique
      split
      · next h =>
        have ha : a ∈ acc := Array.contains_iff_mem.mp h
        exact ⟨fun hm => .inr hm, fun hm => by rcases hm with rfl | hm; exact ha; exact hm⟩
      · rw [Array.mem_push]; exact or_comm
    rw [hAcc, List.mem_cons]; tauto

private theorem addUnique_nodup {xs : List RuntimeOp} {acc : Array RuntimeOp}
    (hAcc : acc.toList.Nodup) : (xs.foldl Fir.Wasm.addUnique acc).toList.Nodup := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons a xs ih =>
    rw [List.foldl_cons]
    refine ih ?_
    unfold Fir.Wasm.addUnique
    split
    · exact hAcc
    · next hNot =>
      have hNotMem : a ∉ acc.toList := fun hm =>
        hNot (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hm))
      rw [Array.toList_push, List.nodup_append]
      exact ⟨hAcc, List.nodup_singleton _, fun x hx y hy eq => by
        rw [List.mem_singleton.mp hy] at eq; subst eq; exact hNotMem hx⟩

private theorem collectRuntimeOps_nodup (fs : Array Function) :
    (Fir.Wasm.collectRuntimeOps fs).toList.Nodup := by
  rw [collect_eq]; exact addUnique_nodup (by simp)

private theorem collectRuntimeOps_mem_iff {fs : Array Function} {op : RuntimeOp} :
    op ∈ Fir.Wasm.collectRuntimeOps fs ↔ ∃ f ∈ fs.toList, op ∈ operations f.body := by
  rw [collect_eq, addUnique_mem_iff]
  simp only [Array.not_mem_empty, or_false, List.mem_flatMap]

private theorem specialize_runtimeOps_subset {m : Mod} (ok : validateModule m = .ok ()) :
    ∀ op ∈ (specializeCheckedDecrements m).runtimeOperations, op ∈ m.runtimeOperations := by
  intro op hOp
  apply (((imports_iff m).mp (valid_shape ok).2.1).1.1 op)
  rw [collectRuntimeOps_mem_iff]
  have hMem : op ∈ Fir.Wasm.collectRuntimeOps (m.functions.map specializeCheckedDecrementFunction) := hOp
  rw [collectRuntimeOps_mem_iff] at hMem
  obtain ⟨g, hg, hOpG⟩ := hMem
  rw [Array.toList_map] at hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  exact ⟨f, hf, spec_operations_subset (spec_specialize _ f.body) op hOpG⟩

private theorem validateOperations_of_subset {xs ys : List RuntimeOp} {i j : Nat}
    (hY : Fir.Wasm.validateOperations ys j = .ok ())
    (hSub : ∀ op ∈ xs, op ∈ ys) :
    Fir.Wasm.validateOperations xs i = .ok () := by
  have hAll : ∀ op ∈ ys, op.abiWellFormed = true ∧ op.isClosure = false := by
    clear hSub xs i
    induction ys generalizing j with
    | nil => intro _ h; cases h
    | cons y ys ih =>
      simp only [Fir.Wasm.validateOperations, bind, Except.bind] at hY
      cases hWf : y.abiWellFormed with
      | false => simp [hWf, throw, throwThe, MonadExceptOf.throw] at hY
      | true =>
        cases hCl : y.isClosure with
        | true => simp [hWf, hCl, throw, throwThe, MonadExceptOf.throw] at hY
        | false =>
          simp only [hWf, hCl, ↓reduceIte, Bool.false_eq_true] at hY
          intro op hop
          rcases List.mem_cons.mp hop with rfl | hop
          · exact ⟨hWf, hCl⟩
          · exact ih hY op hop
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hWf, hCl⟩ := hAll x (hSub x List.mem_cons_self)
    simp only [Fir.Wasm.validateOperations, hWf, hCl, ↓reduceIte, Bool.false_eq_true]
    exact ih fun op hop => hSub op (List.mem_cons_of_mem _ hop)

private theorem validateImportPrefix_self (xs : List Fir.Wasm.Import) (i : Nat)
    (hNoExt : ∀ x ∈ xs, x.externalTypes? = none) :
    Fir.Wasm.validateImportPrefix xs xs i = .ok () := by
  have hRefl : ∀ x : Fir.Wasm.Import, x.externalTypes? = none → (x == x) = true := by
    intro x hE
    cases x with | mk k mn in_ s e =>
      simp only at hE; subst hE
      change (k == k && (mn == mn && (in_ == in_ && (s == s && (none == (none : Option Fir.Wasm.ExternalTypes)))))) = true
      simp
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Fir.Wasm.validateImportPrefix]
    simp only [hRefl x (hNoExt x List.mem_cons_self), ↓reduceIte]
    exact ih (i + 1) (fun y hy => hNoExt y (List.mem_cons_of_mem _ hy))

private theorem runtimeImport_key_nodup {ops : Array RuntimeOp} (hNd : ops.toList.Nodup) :
    ((ops.mapIdx Fir.Wasm.runtimeImport).toList.map (·.key)).Nodup := by
  have hEq : (ops.mapIdx Fir.Wasm.runtimeImport).toList.map (·.key) =
      ops.toList.map Fir.Wasm.ImportKey.runtime := by
    apply List.ext_getElem (by simp)
    intro i hi hj; simp [Fir.Wasm.runtimeImport]
  rw [hEq]
  exact FirTalos.Renaming.nodup_map hNd fun _ _ _ _ h => Fir.Wasm.ImportKey.runtime.inj h

private theorem specialize_imports_runtimeOnly {m : Mod} (rt : RuntimeOnly m) :
    (specializeCheckedDecrements m).imports =
      (specializeCheckedDecrements m).runtimeOperations.mapIdx Fir.Wasm.runtimeImport := by
  unfold specializeCheckedDecrements; dsimp only
  have hFilt : m.imports.filter (·.operation?.isNone) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro i hi; obtain ⟨op, hKey⟩ := rt i hi
    simp [Fir.Wasm.Import.operation?, hKey]
  rw [hFilt, Array.append_empty]

private theorem specialize_callSignature_decl {m : Mod} (rt : RuntimeOnly m) (n : Name) :
    (specializeCheckedDecrements m).callSignature? (.declaration n) =
      m.callSignature? (.declaration n) := by
  unfold Fir.Wasm.Module.callSignature?; dsimp only
  have hNoExtM : m.imports.find? (·.declaration? == some n) = none := by
    rw [Array.find?_eq_none]
    intro i hi; obtain ⟨op, hKey⟩ := rt i hi
    simp [Fir.Wasm.Import.declaration?, hKey]
  have hNoExtM' : (specializeCheckedDecrements m).imports.find? (·.declaration? == some n) = none := by
    rw [specialize_imports_runtimeOnly rt, Array.find?_eq_none]
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hi
    rw [Array.getElem_mapIdx]
    simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?]
  rw [hNoExtM, hNoExtM']
  have hFns : (specializeCheckedDecrements m).functions =
      m.functions.map specializeCheckedDecrementFunction := rfl
  rw [hFns]
  have hFind : (m.functions.map specializeCheckedDecrementFunction).find? (·.name == n) =
      (m.functions.find? (·.name == n)).map specializeCheckedDecrementFunction := by
    rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_map]
    induction m.functions.toList with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.map_cons, List.find?_cons]
      have hName : (specializeCheckedDecrementFunction f).name = f.name := rfl
      rw [hName]
      cases hEqN : (f.name == n) <;> simp [ih]
  rw [hFind, Option.map_map]; rfl

private theorem specialize_callSignature_runtime {m : Mod} (rt : RuntimeOnly m)
    {op : RuntimeOp} (hMem : op ∈ (specializeCheckedDecrements m).runtimeOperations) :
    (specializeCheckedDecrements m).callSignature? (.runtime op) = some op.signature := by
  unfold Fir.Wasm.Module.callSignature?; dsimp only
  have hAny : (specializeCheckedDecrements m).imports.any (·.key == .runtime op) = true := by
    rw [specialize_imports_runtimeOnly rt, Array.any_eq_true']
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hMem
    refine ⟨Fir.Wasm.runtimeImport j (specializeCheckedDecrements m).runtimeOperations[j],
      ?_, by simp [Fir.Wasm.runtimeImport]⟩
    have hLt : j < ((specializeCheckedDecrements m).runtimeOperations.mapIdx Fir.Wasm.runtimeImport).size := by
      simpa using hj
    simpa [Array.getElem_mapIdx] using Array.getElem_mem hLt
  simp [hAny]

private theorem specialize_cacheGlobalKinds {m : Mod} (rt : RuntimeOnly m) :
    (specializeCheckedDecrements m).cacheGlobalKinds = m.cacheGlobalKinds := by
  unfold Fir.Wasm.Module.cacheGlobalKinds
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hInit : (specializeCheckedDecrements m).initializers = m.initializers := rfl
  rw [hInit]
  generalize m.initializers.toList = xs
  generalize (#[] : Array AbiKind) = acc
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, specialize_callSignature_decl rt]

private theorem specialize_globalKinds {m : Mod} (rt : RuntimeOnly m) :
    (specializeCheckedDecrements m).globalKinds = m.globalKinds := by
  unfold Fir.Wasm.Module.globalKinds
  rw [specialize_cacheGlobalKinds rt]; rfl

private theorem checkInstructions_spec {ctx ctx' : CheckContext}
    (hModMem : ctx'.module.memory = ctx.module.memory)
    (hFnName : ctx'.function.name = ctx.function.name)
    (hFnRes : ctx'.function.results = ctx.function.results)
    (hLocs : ∀ x, ctx'.localKind? x = ctx.localKind? x)
    (hGlobs : ctx'.globalKinds = ctx.globalKinds)
    (hLabels : ctx'.labels = ctx.labels)
    (hDecSig : ∀ a o sig, ctx.callSignature? (checked a o) = some sig →
      sig = (RuntimeOp.dec a true o).signature)
    {l : Fir.Wasm.LocalKinds} {p q : List Instruction}
    (hSpec : Spec l p q)
    (hCalls : ∀ t ∈ callees q, ctx'.callSignature? t = ctx.callSignature? t)
    {s : Option OperandStack} {fl : Flow}
    (hOk : checkInstructions ctx s p = .ok fl) :
    checkInstructions ctx' s q = .ok fl := by
  induction hSpec generalizing ctx ctx' s fl with
  | nil =>
    rw [Fir.Wasm.checkInstructions_nil] at hOk ⊢; exact hOk
  | drop _ _ ih =>
    rename_i v a o p' q' _ _
    obtain ⟨x1, y1, h1, hy1, hFall1, hBr1⟩ := check_cons hOk
    obtain ⟨x2, y2, h2, hy2, hFall2, hBr2⟩ := check_cons hy1
    have hDrop : x2.fallthrough = s ∧ x1.branches = [] ∧ x2.branches = [] := by
      simp only [checkInstruction] at h1 h2
      cases hLk : ctx.localKind? v with
      | none => simp [hLk, throw, throwThe, MonadExceptOf.throw] at h1
      | some k =>
        rw [hLk] at h1
        simp only [pure, Except.pure, Except.ok.injEq] at h1
        have hx1 : x1 = { fallthrough := s.map (· ++ [k]) } := h1.symm
        subst hx1
        cases hSig : ctx.callSignature? (checked a o) with
        | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at h2
        | some sig =>
          have hSigEq := hDecSig a o sig hSig
          subst hSigEq
          rw [hSig] at h2
          simp only [RuntimeOp.signature] at h2
          cases s with
          | none =>
            simp only [Option.map_none, Option.mapM_none, pure, Except.pure, bind, Except.bind,
              Except.ok.injEq] at h2
            subst h2; exact ⟨rfl, rfl, rfl⟩
          | some stk =>
            simp only [Option.map_some, Option.mapM_some, Functor.map, Except.map,
              bind, Except.bind, pure, Except.pure] at h2
            cases hPop : Fir.Wasm.popKinds ctx.function.name (stk ++ [k]) [.tobject] with
            | error e => simp [hPop] at h2
            | ok rem =>
              rw [hPop] at h2
              simp only [List.append_nil, Except.ok.injEq] at h2
              subst h2
              have hRem : rem = stk := by
                unfold Fir.Wasm.popKinds at hPop
                simp only [List.length_append, List.length_singleton,
                  show ¬(stk.length + 1 < 1) by omega, ↓reduceIte,
                  Nat.add_sub_cancel, List.take_left] at hPop
                split at hPop
                · simp [pure, Except.pure] at hPop; exact hPop.symm
                · simp [throw, throwThe, MonadExceptOf.throw] at hPop
              exact ⟨congrArg some hRem, rfl, rfl⟩
    rw [hDrop.1] at hy2
    have hEq := ih hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig hCalls hy2
    have hFlEq : y2 = fl := by cases fl; cases y2; simp_all
    rwa [hFlEq] at hEq
  | @keep i p' q' flat _ ih =>
    obtain ⟨x1, y1, h1, hy1, hFall1, hBr1⟩ := check_cons hOk
    have hCallsQ' : ∀ t ∈ callees q', ctx'.callSignature? t = ctx.callSignature? t := fun t ht =>
      hCalls t (by
        cases i with
        | call _ => rw [callees]; exact List.mem_cons_of_mem _ ht
        | block _ _ | loop _ _ | ifElse _ _ => exact absurd trivial flat
        | _ => rw [FirTalos.Renaming.callees_flat rfl]; exact ht)
    have hOne : checkInstruction ctx' s i = .ok x1 := by
      have hSameInst : checkInstruction ctx' s i = checkInstruction ctx s i := by
        cases i with
        | block _ _ | loop _ _ | ifElse _ _ => exact absurd trivial flat
        | call t =>
          have hT := hCalls t (by rw [callees]; exact List.mem_cons_self)
          simp only [checkInstruction, hT, hFnName]
        | localGet _ | localGetObject _ | localSet _ =>
          simp only [checkInstruction, hLocs, hFnName]
        | globalGet _ _ | globalSet _ _ =>
          simp only [checkInstruction, hGlobs, hFnName]
        | br _ =>
          simp only [checkInstruction, CheckContext.findLabel?, hLabels, hFnName]
        | ret =>
          simp only [checkInstruction, hFnRes, hFnName]
        | memorySize | memoryGrow =>
          simp only [checkInstruction, hModMem, hFnName]
        | i32Load _ _ | i32Load8S _ _ | i32Load8U _ _ | i32Load16S _ _ | i32Load16U _ _
        | i64Load _ _ | i64Load8S _ _ | i64Load8U _ _ | i64Load16S _ _ | i64Load16U _ _
        | i64Load32S _ _ | i64Load32U _ _ | f32Load _ | f64Load _ =>
          simp only [checkInstruction, checkLoadPhysical, hModMem, hFnName]
        | i32Store _ _ | i32Store8 _ _ | i32Store16 _ _
        | i64Store _ _ | i64Store8 _ _ | i64Store16 _ _ | i64Store32 _ _
        | f32Store _ | f64Store _ =>
          simp only [checkInstruction, checkStorePhysical, hModMem, hFnName]
        | _ =>
          simp only [checkInstruction, checkUnaryPhysical, checkBinaryPhysical, hFnName]
      rw [hSameInst]; exact h1
    have hTail := ih hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig hCallsQ' hy1
    rw [Fir.Wasm.checkInstructions_cons, hOne]
    simp only [bind, Except.bind, hTail, pure, Except.pure]
    cases fl; simp_all
  | block _ _ ihc ihp =>
    rename_i b c c' p' q' _ _
    obtain ⟨x1, y1, h1, hy1, hFall1, hBr1⟩ := check_cons hOk
    simp only [checkInstruction, bind, Except.bind] at h1
    obtain ⟨inner, hIn, hX1⟩ := ok_bind h1
    have hIn' := ihc (ctx := { ctx with labels := ⟨b, s⟩ :: ctx.labels })
      (ctx' := { ctx' with labels := ⟨b, s⟩ :: ctx'.labels })
      hModMem hFnName hFnRes (fun x => hLocs x) hGlobs (by simp [hLabels]) hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_left _ ht)) hIn
    have hOne : checkInstruction ctx' s (.block b c') = .ok x1 := by
      simp only [checkInstruction, bind, Except.bind, hIn', hFnName]; exact hX1
    have hTail := ihp hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_right _ ht)) hy1
    rw [Fir.Wasm.checkInstructions_cons, hOne]
    simp only [bind, Except.bind, hTail, pure, Except.pure]
    cases fl; simp_all
  | loop _ _ ihc ihp =>
    rename_i b c c' p' q' _ _
    obtain ⟨x1, y1, h1, hy1, hFall1, hBr1⟩ := check_cons hOk
    simp only [checkInstruction, bind, Except.bind] at h1
    obtain ⟨inner, hIn, hX1⟩ := ok_bind h1
    have hIn' := ihc (ctx := { ctx with labels := ⟨b, s⟩ :: ctx.labels })
      (ctx' := { ctx' with labels := ⟨b, s⟩ :: ctx'.labels })
      hModMem hFnName hFnRes (fun x => hLocs x) hGlobs (by simp [hLabels]) hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_left _ ht)) hIn
    have hOne : checkInstruction ctx' s (.loop b c') = .ok x1 := by
      simp only [checkInstruction, bind, Except.bind, hIn', hFnName]; exact hX1
    have hTail := ihp hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_right _ ht)) hy1
    rw [Fir.Wasm.checkInstructions_cons, hOne]
    simp only [bind, Except.bind, hTail, pure, Except.pure]
    cases fl; simp_all
  | ifElse _ _ _ ihc ihd ihp =>
    rename_i c c' d d' p' q' _ _ _
    obtain ⟨x1, y1, h1, hy1, hFall1, hBr1⟩ := check_cons hOk
    simp only [checkInstruction, bind, Except.bind] at h1
    obtain ⟨bIn, hPop, h1⟩ := ok_bind h1
    obtain ⟨tc, hTc, h1⟩ := ok_bind h1
    obtain ⟨ec, hEc, hX1⟩ := ok_bind h1
    have hTc' := ihc hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_left _ (List.mem_append_left _ ht))) hTc
    have hEc' := ihd hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_left _ (List.mem_append_right _ ht))) hEc
    have hOne : checkInstruction ctx' s (.ifElse c' d') = .ok x1 := by
      simp only [checkInstruction, bind, Except.bind, hFnName, hPop, hTc', hEc']; exact hX1
    have hTail := ihp hModMem hFnName hFnRes hLocs hGlobs hLabels hDecSig
      (fun t ht => hCalls t (by rw [callees]; exact List.mem_append_right _ ht)) hy1
    rw [Fir.Wasm.checkInstructions_cons, hOne]
    simp only [bind, Except.bind, hTail, pure, Except.pure]
    cases fl; simp_all

/-- Symbolic validation is preserved by `ResidentRelease.specializeCheckedDecrements`
on every `RuntimeOnly` module. -/
theorem validateModule_specializeCheckedDecrements {m : Mod}
    (rt : RuntimeOnly m) (ok : validateModule m = .ok ()) :
    validateModule (specializeCheckedDecrements m) = .ok () := by
  let m' := specializeCheckedDecrements m
  have hSubOps := specialize_runtimeOps_subset ok
  obtain ⟨hN, hI, hE, hM, hD, hG⟩ := valid_shape ok
  have hDefEq : FirTalos.Renaming.defined m' = FirTalos.Renaming.defined m := by
    simp [FirTalos.Renaming.defined, m', specializeCheckedDecrements,
      specializeCheckedDecrementFunction]
  have hShapeNames : FirTalos.Renaming.shapeNames m' = .ok () := by
    obtain ⟨hFnNd, hDispNd, hDescNd, hOpsTab⟩ := (names_iff m).mp hN
    refine (names_iff m').mpr ⟨by rw [hDefEq]; exact hFnNd, hDispNd, hDescNd,
      fun op hop => hOpsTab op (Array.mem_toList_iff.mpr (hSubOps op (Array.mem_toList_iff.mp hop)))⟩
  have hShapeImports : FirTalos.Renaming.shapeImportsWith m'.checkIndex m' = .ok () := by
    obtain ⟨_, hValOps, _, _, _, hDeclNd⟩ := (imports_iff m).mp hI
    have hOpsNd : m'.runtimeOperations.toList.Nodup := collectRuntimeOps_nodup _
    refine (imports_iff m').mpr ⟨⟨fun _ => id, fun _ h => .inl h⟩,
      validateOperations_of_subset hValOps
        (fun op hop => Array.mem_toList_iff.mpr (hSubOps op (Array.mem_toList_iff.mp hop))),
      ?_, ?_, ?_, ?_⟩
    · rw [specialize_imports_runtimeOnly rt]
      refine validateImportPrefix_self _ 0 fun imp hImp => ?_
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hImp)
      rw [Array.getElem_mapIdx]; rfl
    · rw [specialize_imports_runtimeOnly rt]; exact runtimeImport_key_nodup hOpsNd
    · rw [specialize_imports_runtimeOnly rt]; exact runtimeImport_name_nodup _
    · have hExt1 : FirTalos.Renaming.externals m = [] := by
        unfold FirTalos.Renaming.externals
        rw [List.filterMap_eq_nil_iff]
        intro i hi; obtain ⟨op, hKey⟩ := rt i (Array.mem_toList_iff.mp hi)
        simp [Fir.Wasm.Import.declaration?, hKey]
      have hExt2 : FirTalos.Renaming.externals m' = [] := by
        unfold FirTalos.Renaming.externals
        rw [specialize_imports_runtimeOnly rt, List.filterMap_eq_nil_iff]
        intro i hi
        obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hi)
        rw [Array.getElem_mapIdx]
        simp [Fir.Wasm.runtimeImport, Fir.Wasm.Import.declaration?]
      rw [hExt2, ← hExt1, hDefEq]; exact hDeclNd
  have hShapeExports : FirTalos.Renaming.shapeExports m' = .ok () := by
    obtain ⟨hExpNd, hExpDef⟩ := (exports_iff m).mp hE
    refine (exports_iff m').mpr ⟨hExpNd, fun n hn => by rw [hDefEq]; exact hExpDef n hn⟩
  have hShapeData : FirTalos.Renaming.shapeData m'.checkIndex m' = .ok () := by
    obtain ⟨hSeg, hInitNd, hInitSig⟩ := (data_iff m.checkIndex m).mp hD
    refine (data_iff m'.checkIndex m').mpr ⟨hSeg, hInitNd, fun n hn => ?_⟩
    obtain ⟨s, hSig, hConst⟩ := hInitSig n hn
    rw [checkIndex_signature] at hSig
    exact ⟨s, by rw [checkIndex_signature, specialize_callSignature_decl rt]; exact hSig, hConst⟩
  have hShape : validateModuleShapeWithIndex m'.checkIndex m' = .ok () := by
    have hM' : FirTalos.Renaming.shapeMemory m' = .ok () := hM
    have hG' : FirTalos.Renaming.shapeGlobals m' = .ok () := hG
    rw [shape_eq, hShapeNames, hShapeImports, hShapeExports, hM', hShapeData, hG']; rfl
  have hLazy : validateLazyCacheInitializers m' = .ok () := by
    obtain ⟨_, hInitNd, hInitSig⟩ := (data_iff m'.checkIndex m').mp hShapeData
    have hValid : m'.lazyCacheInitializersValid = true := by
      unfold Fir.Wasm.Module.lazyCacheInitializersValid
      rw [Bool.and_eq_true, FirTalos.Renaming.allUnique_iff, Array.all_eq_true']
      refine ⟨hInitNd, fun n hn => ?_⟩
      obtain ⟨s, hSig, hConst⟩ := hInitSig n (Array.mem_toList_iff.mpr hn)
      rw [checkIndex_signature] at hSig; rw [hSig]; exact hConst
    unfold validateLazyCacheInitializers; rw [hValid]; rfl
  have hFuncs : m'.functions.forM (validateFunction m') = .ok () := by
    refine forM_ok_of_all _ _ fun g hg => ?_
    have hg' : g ∈ (m.functions.map specializeCheckedDecrementFunction).toList := hg
    rw [Array.toList_map] at hg'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg'
    have hValF := Fir.Wasm.validateFunction_ok_of_validateModule m f ok hf
    obtain ⟨hLocNd, hLabNd, fl, hChk, hBrNil, hRes⟩ := Fir.Wasm.validateFunction_facts hValF
    have hSpec := spec_specialize (Fir.Wasm.Emit.ResidentRelease.droppableKinds f) f.body
    have hChk' : checkInstructions (Fir.Wasm.validationContext m'.checkIndex m'
        (specializeCheckedDecrementFunction f)) (some [])
        (specializeCheckedDecrementFunction f).body = .ok fl := by
      refine checkInstructions_spec (ctx := Fir.Wasm.validationContext m.checkIndex m f)
        (ctx' := Fir.Wasm.validationContext m'.checkIndex m' (specializeCheckedDecrementFunction f))
        rfl rfl rfl (fun _ => rfl) (specialize_globalKinds rt) rfl
        (fun a o sig hSig => by
          change m.checkIndex.callSignature? (checked a o) = some sig at hSig
          rw [checkIndex_signature] at hSig
          unfold Fir.Wasm.Module.callSignature? at hSig; dsimp only at hSig
          split at hSig
          · exact (Option.some.inj hSig).symm
          · cases hSig)
        hSpec (fun t ht => ?_) hChk
      change m'.checkIndex.callSignature? t = m.checkIndex.callSignature? t
      rw [checkIndex_signature, checkIndex_signature]
      cases t with
      | declaration n => exact specialize_callSignature_decl rt n
      | runtime op =>
        have hOpIn : op ∈ m'.runtimeOperations := by
          change op ∈ Fir.Wasm.collectRuntimeOps (m.functions.map specializeCheckedDecrementFunction)
          rw [collectRuntimeOps_mem_iff]
          refine ⟨specializeCheckedDecrementFunction f, ?_, ?_⟩
          · rw [Array.toList_map]; exact List.mem_map_of_mem hf
          · unfold operations; exact List.mem_filterMap.mpr ⟨.runtime op, ht, rfl⟩
        rw [specialize_callSignature_runtime rt hOpIn]
        have hOpM : op ∈ m.runtimeOperations := hSubOps op hOpIn
        have hPref := ((imports_iff m).mp hI).2.2.1
        have hSubKeys := FirTalos.Renaming.prefix_keys _ _ _ hPref
        have hKeyIn : Fir.Wasm.ImportKey.runtime op ∈ m.imports.toList.map (·.key) := by
          apply hSubKeys.sublist.subset
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hOpM
          refine List.mem_map.mpr ⟨Fir.Wasm.runtimeImport j m.runtimeOperations[j], ?_, rfl⟩
          have hLt : j < (m.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).size := by simpa using hj
          simpa [Array.getElem_mapIdx] using Array.mem_toList_iff.mpr (Array.getElem_mem hLt)
        obtain ⟨imp, hImpMem, hImpKey⟩ := List.mem_map.mp hKeyIn
        have hAnyM : m.imports.any (·.key == .runtime op) = true := by
          rw [Array.any_eq_true']
          exact ⟨imp, Array.mem_toList_iff.mp hImpMem, by simp [hImpKey]⟩
        simp [Fir.Wasm.Module.callSignature?, hAnyM]
    exact Fir.Wasm.validateFunction_ok_of_nodup m' (specializeCheckedDecrementFunction f)
      hLocNd (hLabNd.sublist (spec_labels_sublist hSpec)) fl hChk' (by rw [hBrNil]; rfl) hRes
  change (do validateModuleShapeWithIndex m'.checkIndex m'
             validateLazyCacheInitializers m'
             m'.functions.forM (validateFunction m')) = .ok ()
  rw [hShape, hLazy, hFuncs]; rfl

end SpecializeAdapt

end FirTalos.Binary.RuntimeDecrementAdapt
