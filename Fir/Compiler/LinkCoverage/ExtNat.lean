import Fir.Compiler.LinkCoverage.ExtNatShift

/-!
# Coverage of resident natural arithmetic and integer multiplication

The arithmetic step adds generic fallbacks, and may supply multiplication
and exponentiation even when neither occurs as an import. Its validation
proof uses exactly those dependencies that the selected providers need.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace NatCoverage
open ExtNames (plainExtName)
open ResidentNatArithmetic

open Lean Elab Command in
local elab "arithmetic_private " decl:ident " as " aliasName:ident : command => do
  let env ← getEnv
  let mod := `Fir.Wasm.Emit.ResidentNatArithmetic
  let full := mkPrivateNameCore mod (mod ++ decl.getId)
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ aliasName.getId) full

arithmetic_private requiredHelpers as required
arithmetic_private powGeneric as genericPow
arithmetic_private powDispatch as dispatchPow
arithmetic_private powSingleBit as singleBitPow
arithmetic_private powTryWord as tryWordPow
arithmetic_private powComputeLimbBounds as computeLimbBoundsPow
arithmetic_private powInitBounds as initBoundsPow
arithmetic_private powSelectBuffer as selectBufferPow
arithmetic_private powCombaRun as combaRunPow
arithmetic_private powFinalize as finalizePow

def needsMul (ds : Array Name) : Bool :=
  ds.contains `Nat.pow || ds.contains `Nat.shiftLeft || ds.contains `Int.mul

def enabled (ds : Array Name) (n : Name) : Bool :=
  (n == mulGenericName && (ds.contains `Nat.mul || ds.contains `Nat.pow ||
    ds.contains `Nat.shiftLeft || ds.contains `Int.mul)) ||
  (n == divGenericName && ds.contains `Nat.div) ||
  (n == modGenericName && ds.contains `Nat.mod)

def internal (ds : Array Name) : Array Function :=
  internalFunctions.filter fun f => enabled ds f.name

def ensure (fs : Array Function) (on : Bool) (f : Function) :=
  if on && !fs.any (·.name == f.name) then fs.push f else fs

def primary (ds : Array Name) := InlineFamily.Table.selectFunctions externalFunctions ds

def supplied (ds : Array Name) :=
  ensure (ensure (primary ds) (needsMul ds) mulFunction) (ds.contains `Nat.shiftLeft) powFunction

def table : InlineFamily.Table where
  step := .natArithmeticAvailable
  declarations := externalDeclarations
  helpers := internalHelperNames ++ externalDeclarations.map plainExtName
  expected := expectedSignature?
  added := fun ds => internal ds ++ supplied ds

theorem checks : table.Checked := by
  unfold InlineFamily.Table.Checked
  decide +kernel

theorem names : externalFunctions.map Function.name = externalDeclarations.map plainExtName := by
  have raw : externalFunctions.map Function.name =
      externalDeclarations.map ResidentNumeric.externalName := by
    apply Array.ext'
    rw [Array.toList_map, Array.toList_map]
    rfl
  exact raw.trans (checks.names (ds := externalDeclarations) (List.Subset.refl _))

private theorem mulName : externalName `Nat.mul = `fir_ext_Nat_mul :=
  checks.extName (d := `Nat.mul) (by decide +kernel)

private theorem powName : externalName `Nat.pow = `fir_ext_Nat_pow :=
  checks.extName (d := `Nat.pow) (by decide +kernel)

private theorem mul_fn : mulFunction.name = `fir_ext_Nat_mul := mulName
private theorem pow_fn : powFunction.name = `fir_ext_Nat_pow := powName

private theorem ensure_sub (fs : Array Function) (on : Bool) (g : Function) :
    fs.toList ⊆ (ensure fs on g).toList := by
  unfold ensure; split
  · rw [Array.toList_push]; exact List.subset_append_left _ _
  · exact List.Subset.refl _

private theorem ensure_cases {fs : Array Function} {on : Bool} {g f : Function}
    (h : f ∈ (ensure fs on g).toList) : f ∈ fs.toList ∨ on = true ∧ f = g := by
  unfold ensure at h
  split at h
  · rename_i he
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at h
    exact h.imp_right fun h => ⟨(Bool.and_eq_true _ _).mp he |>.1, h⟩
  · exact .inl h

private theorem ensure_has (fs : Array Function) (g : Function) :
    g.name ∈ ((ensure fs true g).map Function.name).toList := by
  cases h : fs.any (·.name == g.name) with
  | false => simp [ensure, h]
  | true =>
    obtain ⟨k, hk, he⟩ := Array.any_eq_true.mp h
    simp only [ensure, h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Array.toList_map]
    exact List.mem_map.mpr ⟨_, Array.getElem_mem_toList hk, beq_iff_eq.mp he⟩

private theorem ensure_unique {fs : Array Function}
    (nd : (fs.map Function.name).toList.Nodup) (on : Bool) (g : Function) :
    ((ensure fs on g).map Function.name).toList.Nodup := by
  unfold ensure; split
  · rename_i he
    rw [Bool.and_eq_true, Bool.not_eq_true', Array.any_eq_false] at he
    rw [Array.toList_map, Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨by simpa only [Array.toList_map] using nd, by simp, ?_⟩
    intro x hx y hy eq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    exact he.2 _ hk (beq_iff_eq.mpr (eq.trans hy))
  · exact nd

private theorem primary_sub {ds : Array Name} :
    (primary ds).toList ⊆ (table.added ds).toList := by
  intro f hf
  rw [show table.added ds = internal ds ++ supplied ds from rfl, Array.toList_append]
  exact List.mem_append_right _ (ensure_sub _ _ _ (ensure_sub _ _ _ hf))

private theorem suppliers (ds : Array Name) (sub : ds.toList ⊆ externalDeclarations.toList)
    (d : Name) (hd : d ∈ ds.toList) :
    ∃ f ∈ (table.added ds).toList, f.name = plainExtName d ∧ expectedSignature? d = some f.signature := by
  obtain ⟨f, hf, he⟩ := InlineFamily.Table.supplies table externalFunctions names
    (by decide +kernel) ds sub d hd
  exact ⟨f, primary_sub hf, he⟩

private theorem internal_names : internalFunctions.toList.map Function.name = internalHelperNames.toList := rfl

private theorem auxiliary {ds : Array Name} {f : Function} (h : f ∈ (internal ds).toList) :
    f ∈ internalFunctions.toList ∧ f.name ∈ internalHelperNames.toList := by
  rw [internal, Array.toList_filter, List.mem_filter] at h
  exact ⟨h.1, by rw [← internal_names]; exact List.mem_map.mpr ⟨f, h.1, rfl⟩⟩

private theorem primary_cases {ds : Array Name} {f : Function} (h : f ∈ (primary ds).toList) :
    f ∈ externalFunctions.toList ∧ ∃ d ∈ ds.toList, f.name = plainExtName d := by
  rw [primary, InlineFamily.Table.selectFunctions, Array.toList_filter, List.mem_filter] at h
  obtain ⟨d, hd, he⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp h.2)
  exact ⟨h.1, d, Array.mem_toList_iff.mpr hd, he.symm⟩

private theorem supplemental {ds : Array Name} {f : Function} (h : f ∈ (supplied ds).toList) :
    f ∈ externalFunctions.toList ∧
    ((∃ d ∈ ds.toList, f.name = plainExtName d) ∨
      (needsMul ds = true ∧ f.name = `fir_ext_Nat_mul) ∨
      (ds.contains `Nat.shiftLeft = true ∧ f.name = `fir_ext_Nat_pow)) := by
  rcases ensure_cases h with h | ⟨on, rfl⟩
  · rcases ensure_cases h with h | ⟨on, rfl⟩
    · exact ⟨(primary_cases h).1, .inl (primary_cases h).2⟩
    · exact ⟨List.mem_cons_self, .inr (.inl ⟨on, mul_fn⟩)⟩
  · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, .inr (.inr ⟨on, pow_fn⟩)⟩

private theorem external_names :
    externalFunctions.toList.map Function.name = (externalDeclarations.map plainExtName).toList := by
  rw [← Array.toList_map, names]

private theorem selected {ds : Array Name} {f : Function} (h : f ∈ (table.added ds).toList) :
    (f ∈ internalFunctions.toList ∨ f ∈ externalFunctions.toList) ∧ f.name ∈ table.helpers.toList := by
  change f ∈ (internal ds ++ supplied ds).toList at h
  rw [Array.toList_append, List.mem_append] at h
  change _ ∧ f.name ∈ (internalHelperNames ++ externalDeclarations.map plainExtName).toList
  rw [Array.toList_append, List.mem_append]
  rcases h with hi | he
  · exact ⟨.inl (auxiliary hi).1, .inl (auxiliary hi).2⟩
  · have hm := (supplemental he).1
    exact ⟨.inr hm, .inr (by rw [← external_names]; exact List.mem_map.mpr ⟨f, hm, rfl⟩)⟩

private theorem unique (ds : Array Name) : ((table.added ds).map Function.name).toList.Nodup := by
  have nd : (internalHelperNames.toList ++ (externalDeclarations.map plainExtName).toList).Nodup :=
    by decide +kernel
  rw [List.nodup_append, ← internal_names, ← external_names] at nd
  change ((internal ds ++ supplied ds).map Function.name).toList.Nodup
  rw [Array.toList_map, Array.toList_append, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [internal, Array.toList_filter]; exact nd.1.sublist (List.filter_sublist.map _)
  · rw [← Array.toList_map, supplied]
    apply ensure_unique; apply ensure_unique
    rw [primary, InlineFamily.Table.selectFunctions, Array.toList_map, Array.toList_filter]
    exact nd.2.1.sublist (List.filter_sublist.map _)
  · intro x hx y hy eq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hy
    exact nd.2.2 _ (List.mem_map.mpr ⟨f, (auxiliary hf).1, rfl⟩) _
      (List.mem_map.mpr ⟨g, (supplemental hg).1, rfl⟩) eq

def dependencies (n : Name) : Array Name :=
  if n == `fir_ext_Nat_mul then #[mulGenericName]
  else if n == `fir_ext_Nat_div then #[divGenericName]
  else if n == `fir_ext_Nat_mod then #[modGenericName]
  else if n == `fir_ext_Nat_pow || n == `fir_ext_Int_mul then #[`fir_ext_Nat_mul]
  else if n == `fir_ext_Nat_shiftLeft then #[`fir_ext_Nat_mul, `fir_ext_Nat_pow]
  else #[]

private theorem enabled_in {ds : Array Name} (n : Name) (hn : n ∈ internalHelperNames.toList)
    (on : enabled ds n = true) : n ∈ ((table.added ds).map Function.name).toList := by
  rw [← internal_names] at hn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
  change f.name ∈ ((internal ds ++ supplied ds).map Function.name).toList
  rw [Array.toList_map, Array.toList_append, internal, Array.toList_filter]
  exact List.mem_map.mpr ⟨f, List.mem_append_left _ (List.mem_filter.mpr ⟨hf, on⟩), rfl⟩

private theorem mul_in {ds : Array Name} (on : needsMul ds = true) :
    `fir_ext_Nat_mul ∈ ((table.added ds).map Function.name).toList := by
  have h := ensure_has (primary ds) mulFunction
  rw [Array.toList_map, mul_fn, ← on] at h
  obtain ⟨g, hg, eq⟩ := List.mem_map.mp h
  change _ ∈ ((internal ds ++ supplied ds).map Function.name).toList
  rw [Array.toList_map, Array.toList_append]
  exact List.mem_map.mpr ⟨g, List.mem_append_right _ (ensure_sub _ _ _ hg), eq⟩

private theorem pow_in {ds : Array Name} (on : ds.contains `Nat.shiftLeft = true) :
    `fir_ext_Nat_pow ∈ ((table.added ds).map Function.name).toList := by
  have h := ensure_has (ensure (primary ds) (needsMul ds) mulFunction) powFunction
  rw [Array.toList_map, pow_fn, ← on] at h
  change _ ∈ ((internal ds ++ supplied ds).map Function.name).toList
  rw [Array.toList_map, Array.toList_append, List.map_append]
  exact List.mem_append_right _ h

private theorem mulGeneric_in {ds : Array Name}
    (h : ds.contains `Nat.mul = true ∨ needsMul ds = true) :
    mulGenericName ∈ ((table.added ds).map Function.name).toList := by
  apply enabled_in _ (by decide +kernel)
  have he : ds.contains `Nat.mul = true ∨ ds.contains `Nat.pow = true ∨
      ds.contains `Nat.shiftLeft = true ∨ ds.contains `Int.mul = true := by
    simpa only [needsMul, Bool.or_eq_true, or_assoc] using h
  simp only [enabled, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, or_assoc]
  grind

private theorem required_in {ds : Array Name} {f : Function} (sub : ds.toList ⊆ externalDeclarations.toList)
    (hf : f ∈ (table.added ds).toList) (n : Name) (hn : n ∈ (dependencies f.name).toList) :
    n ∈ ((table.added ds).map Function.name).toList := by
  change f ∈ (internal ds ++ supplied ds).toList at hf
  rw [Array.toList_append, List.mem_append] at hf
  rcases hf with h | h
  · have off : internalHelperNames.toList.all (fun x => (dependencies x).isEmpty) = true :=
      by decide +kernel
    rw [Array.isEmpty_iff.mp (List.all_eq_true.mp off _ (auxiliary h).2)] at hn
    cases hn
  rcases (supplemental h).2 with ⟨d, hd, he⟩ | ⟨on, he⟩ | ⟨on, he⟩
  · rw [he] at hn
    have mem : ds.contains d = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hd)
    have hd' := sub hd
    change d ∈ [`Nat.mul, `Nat.pow, `Nat.land, `Nat.lor, `Nat.div, `Nat.mod, `Nat.shiftLeft, `Int.mul] at hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change n ∈ [mulGenericName] at hn
      rw [List.mem_singleton.mp hn]; exact mulGeneric_in (.inl mem)
    · change n ∈ [`fir_ext_Nat_mul] at hn
      rw [List.mem_singleton.mp hn]; exact mul_in (by unfold needsMul; rw [mem]; simp)
    · change n ∈ ([] : List Name) at hn; cases hn
    · change n ∈ ([] : List Name) at hn; cases hn
    · change n ∈ [divGenericName] at hn
      rw [List.mem_singleton.mp hn]
      exact enabled_in _ (by decide +kernel) (by unfold enabled; rw [mem]; simp)
    · change n ∈ [modGenericName] at hn
      rw [List.mem_singleton.mp hn]
      exact enabled_in _ (by decide +kernel) (by unfold enabled; rw [mem]; simp)
    · change n ∈ [`fir_ext_Nat_mul, `fir_ext_Nat_pow] at hn
      rcases List.mem_cons.mp hn with rfl | h
      · exact mul_in (by unfold needsMul; rw [mem]; simp)
      · rw [List.mem_singleton.mp h]; exact pow_in mem
    · change n ∈ [`fir_ext_Nat_mul] at hn
      rw [List.mem_singleton.mp hn]; exact mul_in (by unfold needsMul; rw [mem]; simp)
  · rw [he] at hn
    change n ∈ [mulGenericName] at hn
    rw [List.mem_singleton.mp hn]; exact mulGeneric_in (.inr on)
  · rw [he] at hn
    change n ∈ [`fir_ext_Nat_mul] at hn
    rw [List.mem_singleton.mp hn]; exact mul_in (by unfold needsMul; rw [on]; simp)
/-- Every arithmetic entry and generic fallback uses two object operands. -/
private def binarySignature : Signature := ⟨#[.tobject, .tobject], #[.tobject]⟩

private def stub (n : Name) : Function := {
  name := n
  params := #[(⟨`left⟩, .tobject), (⟨`right⟩, .tobject)]
  results := #[.tobject]
  locals := #[]
  body := [] }

private def reference (n : Name) : Fir.Wasm.Module :=
  { coreExtRefMod with functions := coreExtRefMod.functions ++ (dependencies n).map stub }

private def bodyChecked (f : Function) : Bool :=
  (f.signature == binarySignature) && f.body.all noRuntimeOpBool && f.body.all noGlobalAccessBool &&
  callsAllFirInstr.callsAllFirList f.body &&
  decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
  decide ((collectLabels f.body).map (·.name)).Nodup &&
  checkFnOk (reference f.name) f

set_option maxHeartbeats 1500000 in
private theorem internal_checked {f : Function} (h : f ∈ internalFunctions.toList) :
    bodyChecked f = true := by
  change f ∈ [mulGenericFunction, divGenericFunction, modGenericFunction] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 1500000 in
private theorem external_checked {f : Function} (h : f ∈ externalFunctions.toList) :
    bodyChecked f = true := by
  change f ∈ [mulFunction, powFunction, landFunction, lorFunction, divFunction, modFunction,
    shiftLeftFunction, intMulFunction] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mulFunction, mulName]; decide +kernel
  · simp only [powFunction, powName, dispatchPow, tryWordPow, singleBitPow, genericPow,
      computeLimbBoundsPow, initBoundsPow, selectBufferPow, combaRunPow, finalizePow]
    decide +kernel
  · have eq : externalName `Nat.land = `fir_ext_Nat_land :=
      checks.extName (d := `Nat.land) (by decide +kernel)
    simp only [landFunction, eq]; decide +kernel
  · have eq : externalName `Nat.lor = `fir_ext_Nat_lor :=
      checks.extName (d := `Nat.lor) (by decide +kernel)
    simp only [lorFunction, eq]; decide +kernel
  · have eq : externalName `Nat.div = `fir_ext_Nat_div :=
      checks.extName (d := `Nat.div) (by decide +kernel)
    simp only [divFunction, eq]; decide +kernel
  · have eq : externalName `Nat.mod = `fir_ext_Nat_mod :=
      checks.extName (d := `Nat.mod) (by decide +kernel)
    simp only [modFunction, eq]; decide +kernel
  · have eq : externalName `Nat.shiftLeft = `fir_ext_Nat_shiftLeft :=
      checks.extName (d := `Nat.shiftLeft) (by decide +kernel)
    simp only [shiftLeftFunction, eq, mulName, powName]; decide +kernel
  · have eq : externalName `Int.mul = `fir_ext_Int_mul :=
      checks.extName (d := `Int.mul) (by decide +kernel)
    obtain ⟨ofNat, _, natAbs, _, _, _, _, _, _, _, _, neg, _, _⟩ := lcRbnExtEval
    simp only [intMulFunction, eq, mulName, ofNat, natAbs, neg]
    decide +kernel

private theorem provider {ds : Array Name} {f : Function} (hf : f ∈ (table.added ds).toList) :
    f.signature = binarySignature ∧ (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧
    f.body.all noGlobalAccessBool = true ∧ callsAllFirInstr.callsAllFirList f.body = true ∧
    ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup ∧
    ((collectLabels f.body).map (·.name)).Nodup ∧ checkFnOk (reference f.name) f = true := by
  have hc := (selected hf).1.elim internal_checked external_checked
  simp only [bodyChecked, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hc
  exact ⟨sig_eq_of_beq _ _ hc.1, fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp hc.2.1 i hi),
    hc.2.2⟩

theorem providers (ds : Array Name) (sub : ds.toList.Sublist table.declarations.toList) :
    table.Providers ds := by
  refine ⟨unique ds, ?_, suppliers ds sub.subset, ?_⟩
  · intro f hf
    obtain ⟨_, nr, ng, cf, _⟩ := provider hf
    exact ⟨(selected hf).2, nr, ng, cf⟩
  intro dst core sig all f hf
  obtain ⟨_, _, _, _, localIds, labs, ok⟩ := provider hf
  refine validateFunction_of_checkFnOk (reference f.name) dst f localIds labs
    (fun _ => by simp [core.mem]) (fun idx ty hg => by
      simp [reference, coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at hg)
    (refMod_calls_of_fns _ _ rfl ?_) ok
  intro g hg
  rw [reference, Array.toList_append] at hg
  rcases List.mem_append.mp hg with h | h
  · exact coreExtRefMod_calls dst core g h
  rw [Array.toList_map] at h
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
  have mem := required_in sub.subset hf n hn
  rw [Array.toList_map] at mem
  obtain ⟨g, member, rfl⟩ := List.mem_map.mp mem
  have eq : binarySignature = (stub g.name).signature := by
    apply sig_eq_of_beq
    change (binarySignature == (stub .anonymous).signature) = true
    decide +kernel
  exact (sig g (all g member)).trans (congrArg some ((provider member).1.trans eq))

private theorem required_present {m : Fir.Wasm.Module} {ds : Array Name} (h : table.Inputs m ds) :
    ∀ n ∈ required.toList, m.functions.any (·.name == n) = true := by
  intro n hn
  simp only [required, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.big _ (by decide +kernel)
  · exact h.big _ (by decide +kernel)
  · exact h.big _ (by decide +kernel)
  · exact h.big _ (by decide +kernel)
  · exact h.big _ (by decide +kernel)
  · exact h.big _ (by decide +kernel)
  · apply h.big
    rw [ResidentBigNumeric.helperNames, Array.toList_append, ResidentBigNumeric.externalHelperNames,
      Array.toList_map]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨`Nat.add, by decide +kernel, rfl⟩)
  · apply h.big
    rw [ResidentBigNumeric.helperNames, Array.toList_append, ResidentBigNumeric.externalHelperNames,
      Array.toList_map]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨`Nat.sub, by decide +kernel, rfl⟩)
  · exact h.numeric _ (by decide +kernel)
  · exact h.increment
  · exact h.decrement

private theorem added_empty : table.added #[] = #[] := by
  have pr : primary #[] = #[] := by
    apply Array.ext'
    rw [primary, InlineFamily.Table.selectFunctions, Array.toList_filter]
    simp
  have aux : internal #[] = #[] := by
    apply Array.ext'
    rw [internal, Array.toList_filter]
    simp [enabled]
  change internal #[] ++ supplied #[] = _
  simp [aux, supplied, ensure, needsMul, pr]

private theorem selected_eq (ds : Array Name) (sub : ds.toList ⊆ externalDeclarations.toList) :
    (externalFunctions.filter fun f => ds.any (fun d => externalName d == f.name)) = primary ds := by
  have names : ds.map externalName = ds.map plainExtName := checks.names sub
  unfold primary InlineFamily.Table.selectFunctions
  rw [← names]
  congr 1
  funext f
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, Array.contains_iff_mem, Array.mem_map]
  simp only [Array.mem_toList_iff, beq_iff_eq]

private theorem exports (es ds : Array Name) (sub : ds.toList ⊆ externalDeclarations.toList) :
    ds.foldl (fun acc d => Fir.Wasm.addUnique acc (externalName d)) es =
      (ds.map plainExtName).foldl Fir.Wasm.addUnique es := by
  have names : ds.map externalName = ds.map plainExtName := checks.names sub
  rw [← names, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]

set_option maxHeartbeats 600000 in
private theorem perform (m : Fir.Wasm.Module) (ds : Array Name) (callers : Array Function)
    (h : table.Inputs m ds)
    (run : ResidentCallSite.rewriteModuleFunctions (SiteTable.selected table.step ds) m = .ok callers)
    (changeNone : ds = #[] → callers.map (InlineFamily.replace ds plainExtName) = m.functions)
    (col : collectRuntimeOps m.functions = m.runtimeOperations) :
    internalizeAvailable m false =
      .ok (table.output m ds (callers.map (InlineFamily.replace ds plainExtName))) := by
  have mem : (m.memory == some ResidentRuntime.residentMemory) = true := by
    rw [h.memory]; decide +kernel
  have active : externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d)) = ds := h.present.symm
  unfold internalizeAvailable
  simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
    mem, active]
  cases off : ds.isEmpty with
  | true =>
    have he := Array.isEmpty_iff.mp off
    rw [changeNone he, he, InlineFamily.Table.output_empty table m added_empty col]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [forIn_array_unit_ok required _ (fun n hn => by
      simp only [required_present h n hn, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_array_unit_ok ds _ (fun d hd => by
      obtain ⟨i, hi, hs⟩ := h.imports d hd
      change expectedSignature? d = _ at hs
      have nm : externalName d = plainExtName d := checks.extName (h.sub.subset hd)
      have owned := (checks.facts (h.sub.subset hd)).2.2.2.2.2.1.1
      obtain ⟨a, b, c⟩ := h.free _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp owned))
      have sig : (expectedSignature? d == some i.signature) = true := by rw [hs]; exact signature_beq_refl _
      simp only [hi, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
        beq_self_eq_true, ↓reduceIte, sig, getElem!_pos #[i] 0 (by simp),
        List.getElem_toArray, List.getElem_cons_zero, nm, a, b, c, Bool.false_or,
        Bool.and_self, Bool.false_eq_true]; rfl)]
    dsimp only [Bind.bind, Except.bind]
    erw [forIn_array_unit_ok (internal ds) _ (fun f hf => by
      have hn : f.name ∈ table.helpers.toList := by
        change f.name ∈ (internalHelperNames ++ externalDeclarations.map plainExtName).toList
        rw [Array.toList_append]; exact List.mem_append_left _ (auxiliary hf).2
      obtain ⟨a, b, c⟩ := h.free _ hn
      simp only [a, b, c, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl)]
    dsimp only [Bind.bind, Except.bind, Except.mapError, pure, Except.pure]
    erw [run]
    have caller : InlineFamily.replace ds externalName = InlineFamily.replace ds plainExtName :=
      checks.caller h.sub.subset
    rw [selected_eq ds h.sub.subset, exports _ ds h.sub.subset, ← caller]
    simp only [Array.append_assoc]
    rfl

theorem verified : table.Verified where
  checks := checks
  providers := providers
  run := by
    intro m ds callers h run changeNone col
    change rlApplyStep false .natArithmeticAvailable m = _
    unfold rlApplyStep rlTransform
    dsimp only
    erw [perform m ds callers h run changeNone col]
    rfl

def arithmetic : SuiteCatalog :=
  InlineFamily.Table.catalog verified (by decide +kernel)

def withArithmetic : SuiteCatalog :=
  SuiteCatalog.join NatShiftCoverage.withShifts arithmetic (by decide +kernel)

/-- The remaining linker slots run before or outside the ordinary
external-family traversal. The split is derived from the runtime's actual
family table, so a newly supported name cannot silently bypass a proof. -/
theorem implemented_cases (d : Name) (sig : Signature)
    (h : ResidentLinker.implements d sig = true) :
    withArithmetic.suite.ownsDecl d = true ∨
    d ∈ ResidentNumeric.externalDeclarations.toList ∨
    d = ResidentRuntime.getObjTagNatDeclaration ∨ d = `UInt32.decEq ∨ d = `panicCore := by
  let early := ResidentNumeric.externalDeclarations.toList ++
    [ResidentRuntime.getObjTagNatDeclaration, `UInt32.decEq, `panicCore]
  let covered := fun n => withArithmetic.declarations.contains n || early.contains n
  have hc : (ResidentLinker.residentFamilies.all fun p => p.1.toList.all covered) = true := by
    unfold covered early
    decide +kernel
  have loop (xs : List (Array Name × (Name → Option Signature)))
      (ok : (xs.all fun p => p.1.toList.all covered) = true)
      (found : (xs.findSome? fun (ns, f) => if ns.contains d then f d else none) = some sig) :
      covered d = true := by
    induction xs with
    | nil => cases found
    | cons p xs ih =>
      rw [List.all_cons, Bool.and_eq_true] at ok
      cases p with
      | mk ns f =>
        cases hit : ns.contains d with
        | true => exact List.all_eq_true.mp ok.1 _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hit))
        | false =>
          apply ih ok.2
          simpa only [List.findSome?, hit, Bool.false_eq_true, ↓reduceIte] using found
  have imp : ResidentLinker.residentSignature? d = some sig := optSig_eq_of_beq _ _ h
  unfold ResidentLinker.residentSignature? at imp
  split at imp
  · cases imp
  have mem := loop _ hc imp
  rw [← withArithmetic.coversDecl]
  simpa [covered, early, or_assoc] using mem

theorem resident_cases {d : Spec.Decl} (h : Fir.Compiler.Contract.residentExtern d = true) :
    withArithmetic.suite.ownsDecl d.name = true ∨
    d.name ∈ ResidentNumeric.externalDeclarations.toList ∨
    d.name = ResidentRuntime.getObjTagNatDeclaration ∨ d.name = `UInt32.decEq ∨ d.name = `panicCore := by
  unfold Fir.Compiler.Contract.residentExtern at h
  split at h
  · exact implemented_cases _ _ h
  · cases h


theorem box_free : withArithmetic.suite.ownsHelper ResidentScalarBox.uint32DecEqName = false := by
  rw [Bool.eq_false_iff]
  intro own
  have off : withArithmetic.helpers.contains ResidentScalarBox.uint32DecEqName = false := by
    decide +kernel
  rw [List.contains_iff_mem.mpr (withArithmetic.coversHelper _ own)] at off
  cases off

/-- After dispatching the scalar and numeric prefixes, all remaining
external imports except the two installed before the second batch have
a provider in that batch. -/
theorem planned_cases {d : Spec.Decl} (h : Fir.Compiler.Contract.residentExtern d = true) :
    withArithmetic.suite.planned d.name ∨
    d.name = ResidentRuntime.getObjTagNatDeclaration ∨ d.name = `panicCore := by
  rcases resident_cases h with slot | num | tag | box | panic
  · exact .inl (.inl slot)
  · exact .inl (.inr (.inl (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp num))))
  · exact .inr (.inl tag)
  · exact .inl (.inr (.inr ⟨box, box_free⟩))
  · exact .inr (.inr panic)

end NatCoverage
end Fir.Compiler.LinkCoverageGeneral
