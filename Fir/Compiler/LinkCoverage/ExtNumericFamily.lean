import Fir.Compiler.LinkCoverage.ExtMisc

/-!
# Shared installation proof for numeric families

USize, natural shifts, and natural and integer arithmetic preflight the
imports, run the active inline rules and rename every remaining call. They
differ in their selection of providers and dependencies. A table records
that choice and the proof below connects it to the actual linker probe.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace InlineFamily
open SiteTable (Step Rewrite selected)
open ExtNames (plainExtName isTwoPartIdent)
open FlatCoverage (hits hits_iff)

structure Table where
  step : Step
  declarations : Array Name
  helpers : Array Name
  expected : Name → Option Signature
  added : Array Name → Array Function

namespace Table

def active (t : Table) (m : Fir.Wasm.Module) : Array Name :=
  t.declarations.filter (hits m)

def output (t : Table) (m : Fir.Wasm.Module) (ds : Array Name) (linked : Array Function) :
    Fir.Wasm.Module :=
  { m with
    imports := m.imports.filter (fun i => match i.declaration? with
      | some n => !ds.contains n
      | none => true)
    functions := linked ++ t.added ds
    exports := (ds.map plainExtName).foldl Fir.Wasm.addUnique m.exports
    runtimeOperations := collectRuntimeOps (linked ++ t.added ds) }

structure Inputs (t : Table) (m : Fir.Wasm.Module) (ds : Array Name) : Prop where
  present : ds = t.active m
  memory : m.memory = some ResidentRuntime.residentMemory
  increment : m.functions.any (·.name == ResidentReferenceCount.incrementOnceName) = true
  decrement : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true
  numeric : ∀ n ∈ ResidentNumeric.helperNames.toList, m.functions.any (·.name == n) = true
  big : ∀ n ∈ ResidentBigNumeric.helperNames.toList, m.functions.any (·.name == n) = true
  imports : ∀ d ∈ ds.toList, ∃ i : Fir.Wasm.Import,
    m.imports.filter (·.declaration? == some d) = #[i] ∧ t.expected d = some i.signature
  free : ∀ n ∈ t.helpers.toList,
    m.imports.any (·.declaration? == some n) = false ∧
    m.functions.any (·.name == n) = false ∧ m.exports.contains n = false

def checkDecl (t : Table) (d : Name) : Bool :=
  decide (coreFamilyOfName d = 0) && (d != rlRewriteProbeName) &&
    (d != ResidentRuntime.getObjTagNatDeclaration) && !isFirSimpleName d && isTwoPartIdent d &&
    (ResidentLinker.residentSignature? d == t.expected d) &&
    (t.expected d).any (fun sig => !sig.params.isEmpty) &&
    t.helpers.contains (plainExtName d) && (plainExtName d != d) &&
    (rlCallSiteRewritesForStep t.step).toList.all fun r =>
      r.target != .declaration d || (t.expected d == some r.signature)

def checked (t : Table) : Bool :=
  (t.step == .natArithmeticAvailable || t.step == .natShiftAvailable || t.step == .usizeAvailable) &&
    SiteTable.covers t.step t.declarations.contains &&
    t.declarations.toList.all t.checkDecl && t.helpers.toList.all FlatCoverage.helperCheck

structure Providers (t : Table) (ds : Array Name) : Prop where
  unique : ((t.added ds).map (·.name)).toList.Nodup
  owned : ∀ f ∈ (t.added ds).toList, f.name ∈ t.helpers.toList ∧
    (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true
  cover : ∀ d ∈ ds.toList, ∃ f ∈ (t.added ds).toList,
    f.name = plainExtName d ∧ t.expected d = some f.signature
  valid : ∀ (dst : Fir.Wasm.Module), CoreHelpersInModule dst →
    (∀ f ∈ dst.functions.toList, dst.checkIndex.callSignature? (.declaration f.name) = some f.signature) →
    (∀ f ∈ (t.added ds).toList, f ∈ dst.functions.toList) →
    ∀ f ∈ (t.added ds).toList, validateFunctionWithIndex dst.checkIndex dst f = .ok ()

def Checked (t : Table) := t.checked = true

structure Verified (t : Table) : Prop where
  checks : t.Checked
  providers : ∀ ds, ds.toList.Sublist t.declarations.toList → t.Providers ds
  run : ∀ m ds callers, t.Inputs m ds →
    ResidentCallSite.rewriteModuleFunctions (selected t.step ds) m = .ok callers →
    (ds = #[] → callers.map (replace ds plainExtName) = m.functions) →
    collectRuntimeOps m.functions = m.runtimeOperations →
    rlApplyStep false t.step m = .ok (t.output m ds (callers.map (replace ds plainExtName)))

variable {t : Table} {m : Fir.Wasm.Module} {ds : Array Name}

theorem Inputs.sub (h : t.Inputs m ds) : ds.toList.Sublist t.declarations.toList := by
  rw [h.present, active, Array.toList_filter]; exact List.filter_sublist

theorem output_empty (t : Table) (m : Fir.Wasm.Module) (added : t.added #[] = #[])
    (col : collectRuntimeOps m.functions = m.runtimeOperations) :
    t.output m #[] m.functions = m := by
  have keep : m.imports.filter (fun i => match i.declaration? with
      | some n => !(#[] : Array Name).contains n | none => true) = m.imports := by
    apply Array.filter_eq_self.mpr
    intro i _
    cases i.declaration? <;> simp
  unfold output
  rw [keep]
  simp [added, col]

theorem active_iff {d : Name} :
    d ∈ (t.active m).toList ↔ d ∈ t.declarations.toList ∧ hits m d = true := by
  rw [active, Array.toList_filter, List.mem_filter]

namespace Checked

variable (v : t.Checked)

include v

theorem steps : t.step = .natArithmeticAvailable ∨ t.step = .natShiftAvailable ∨
    t.step = .usizeAvailable := by
  have h : t.checked = true := v
  simp only [checked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  exact h.1.1.1

theorem stage : t.step ∈ SiteTable.stages := by
  rcases v.steps with h | h | h <;> rw [h] <;> decide +kernel

theorem clear {b : Bool} {P : Prop} (h : SlotClear t.step b P) : b = false := by
  rcases v.steps with e | e | e <;> rw [e] at h <;> exact h

theorem origin (fs : Array Function) : ProviderOrigin t.step fs := by
  rcases v.steps with e | e | e <;> rw [e] <;> intro he <;> cases he

theorem facts {d : Name} (hd : d ∈ t.declarations.toList) :
    SafePlan1ExtName d ∧ isFirSimpleName d = false ∧ isTwoPartIdent d = true ∧
    ResidentLinker.residentSignature? d = t.expected d ∧
    (∀ sig, t.expected d = some sig → sig.params ≠ #[]) ∧
    (t.helpers.contains (plainExtName d) = true ∧ plainExtName d ≠ d) ∧
    (∀ r ∈ (rlCallSiteRewritesForStep t.step).toList, r.target = .declaration d →
      t.expected d = some r.signature) := by
  have h : t.checked = true := v
  simp only [checked, Bool.and_eq_true] at h
  have f := List.all_eq_true.mp h.1.2 d hd
  simp only [checkDecl, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, and_assoc] at f
  obtain ⟨z, probe, tag, fir, two, sig, params, owns, ne, sites⟩ := f
  refine ⟨⟨z, probe, tag⟩, fir, two, optSig_eq_of_beq _ _ sig, ?_, ⟨owns, ne⟩, ?_⟩
  · intro s hs he; simp [hs, he] at params
  · intro r hr he
    have hh := List.all_eq_true.mp sites r hr
    apply optSig_eq_of_beq
    simpa only [he, bne_self_eq_false, Bool.false_or] using hh

theorem helper {n : Name} (hn : n ∈ t.helpers.toList) :
    FlatCoverage.helperCheck n = true := by
  have h : t.checked = true := v
  simp only [checked, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 n hn

theorem extName {d : Name} (hd : d ∈ t.declarations.toList) :
    ResidentNumeric.externalName d = plainExtName d :=
  ExtNames.externalName_eq_plain (v.facts hd).2.2.1

theorem names (sub : ds.toList ⊆ t.declarations.toList) :
    ds.map ResidentNumeric.externalName = ds.map plainExtName := by
  apply Array.ext'
  rw [Array.toList_map, Array.toList_map]
  exact List.map_congr_left fun _ h => v.extName (sub h)

theorem caller (sub : ds.toList ⊆ t.declarations.toList) :
    replace ds ResidentNumeric.externalName = replace ds plainExtName := by
  have eq : rename ds ResidentNumeric.externalName = rename ds plainExtName := by
    funext d; unfold rename; split
    · rename_i h; exact v.extName (sub (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)))
    · rfl
  funext f; simp only [replace, eq]

omit v in
private theorem find_single {i : Fir.Wasm.Import} {d : Name}
    (h : m.imports.filter (·.declaration? == some d) = #[i]) :
    m.imports.find? (·.declaration? == some d) = some i := by
  have eq : ∀ (ls : List Fir.Wasm.Import) (p : Fir.Wasm.Import → Bool),
      ls.find? p = (ls.filter p).head? := by
    intro ls p; induction ls with
    | nil => rfl
    | cons x xs ih =>
      rw [List.find?_cons, List.filter_cons]; cases he : p x <;>
        simp only [↓reduceIte, Bool.false_eq_true, ih, List.head?_cons]
  rw [← Array.find?_toList, eq, ← Array.toList_filter, h]; rfl

theorem signature (h : t.Inputs m ds)
    (r : Rewrite) (hr : r ∈ (selected t.step ds).toList) :
    m.callSignature? r.target = some r.signature := by
  obtain ⟨d, hd, he⟩ := SiteTable.selected_target v.stage hr
  obtain ⟨i, hi, hs⟩ := h.imports d hd
  rw [he, Module.callSignature?, find_single hi]
  exact hs.symm.trans ((v.facts (h.sub.subset hd)).2.2.2.2.2.2 r
    (Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp hr)).1) he)

end Checked

def family (v : t.Verified) : OutOfLineExternalFamily where
  step := t.step
  ownsDecl := t.declarations.contains
  expectedSig := t.expected
  helperNameOf := plainExtName
  ownsHelper := t.helpers.contains
  declSafe := fun _ h => (v.checks.facts (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))).1
  sigAgrees := by
    intro d sig h hi
    have e := (v.checks.facts (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))).2.2.2.1
    exact e.symm.trans (optSig_eq_of_beq _ _ hi)
  paramsNonEmpty := fun _ _ h => (v.checks.facts
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))).2.2.2.2.1 _
  helperOfOwned := fun _ h => (v.checks.facts
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))).2.2.2.2.2.1
  helperDisjoint := fun _ h => FlatCoverage.helper_facts _
    (v.checks.helper (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)))
  step_ok := by
    intro m sk ops decls rt ext pre rem before shape empty nr fir imps col mem valid hRem hOrig
      noFn noExp noImp _ _ _ _ _ _ _ _ inc dec num big _ _ rtFir extFir _
    let ds := t.active m
    have active_of (i : Fir.Wasm.Import) (hi : i ∈ rem.toList) (d : Name)
        (he : i.declaration? = some d) (ho : t.declarations.contains d = true) :
        d ∈ ds.toList :=
      active_iff.mpr ⟨Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ho),
        (hits_iff imps d).mpr ⟨i, hi, he⟩⟩
    have owns (d : Name) (h : d ∈ ds.toList) : t.declarations.contains d = true :=
      Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (active_iff.mp h).1)
    have present (d : Name) (h : d ∈ ds.toList) :
        ∃ i ∈ rem.toList, i.declaration? = some d := (hits_iff imps d).mp (active_iff.mp h).2
    have inp : t.Inputs m ds := by
      refine ⟨rfl, mem, inc, dec, num, big, ?_, ?_⟩
      · intro d hd
        obtain ⟨i, hi, he⟩ := present d hd
        exact ⟨i, imp_filter_single_of_valid m rem imps valid _ _ hi he, (hRem i hi d he).2.2 (owns d hd)⟩
      intro n hn
      have hh := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hn)
      refine ⟨Bool.eq_false_iff.mpr ?_, Bool.eq_false_iff.mpr ?_, Bool.eq_false_iff.mpr ?_⟩
      · intro h
        obtain ⟨i, hi, he⟩ := (hits_iff imps n).mp h
        rw [noImp i hi n he] at hh; cases hh
      · intro h
        obtain ⟨j, hj, he⟩ := Array.any_eq_true.mp h
        have off := v.checks.clear (noFn _ (Array.getElem_mem_toList hj))
        rw [beq_iff_eq.mp he, hh] at off; cases off
      · intro h
        rw [v.checks.clear (noExp n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)))] at hh
        cases hh
    have p : Pending t.step t.declarations.contains ds decls ext := by
      have hc : t.checked = true := v.checks
      simp only [checked, Bool.and_eq_true] at hc
      refine ⟨v.checks.stage, before, hc.1.1.2, owns, ?_, ?_, fun _ hd => (v.checks.facts (inp.sub.subset hd)).2.1⟩
      · intro d hd
        obtain ⟨i, hi, he⟩ := present d hd
        exact ⟨(hRem i hi d he).1, (hRem i hi d he).2.1⟩
      intro d hd ho
      obtain ⟨i, hi, he⟩ := (hOrig d hd ho).2
      exact active_of i hi d he ho
    obtain ⟨callers, run, linked⟩ := p.run plainExtName m sk pre shape empty nr fir rtFir extFir (v.checks.signature inp)
    have idle (he : ds = #[]) : callers.map (replace ds plainExtName) = m.functions := by
      rw [linked, shape]
      have eq : plan2ExtProbe ops decls rt (resolve t.declarations.contains plainExtName ext) =
          plan2ExtProbe ops decls rt ext := by
        apply plan2ExtProbe_congr
        intro d hd; unfold resolve; split
        · rename_i ho; have := p.select d hd ho; rw [he] at this; cases this
        · rfl
      rw [eq]
    have prov := v.providers ds inp.sub
    refine ⟨_, t.added ds, v.run m ds callers inp run idle col, ?_, ?_, ?_, mem,
      rfl, rfl, rfl, rfl, rfl, foldl_addUnique_nodup _ _, foldl_addUnique_sub _ _,
      ?_, prov.unique, ?_, ?_, ?_, v.checks.origin _, ?_⟩
    · simp only [output, linked]; rfl
    · simp only [output, linked]
      rw [FlatCoverage.runtime sk pre _ ops decls rt ext _ empty nr
        (fun f hf => (prov.owned f hf).2.1), ← shape, col]
    · exact imp_filter_drop_owned m rem imps t.declarations.contains ds owns active_of
    · intro e he
      rcases foldl_addUnique_mem (ds.map plainExtName) m.exports e he with h | h
      · exact .inl h
      rw [Array.toList_map] at h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      obtain ⟨f, hf, he, _⟩ := prov.cover d hd
      right; rw [Array.toList_map]; exact List.mem_map.mpr ⟨f, hf, he⟩
    · intro f hf g hg he
      have off := v.checks.clear (noFn g hg)
      rw [← he, Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (prov.owned f hf).1)] at off
      cases off
    · intro f hf
      exact ⟨.inl (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (prov.owned f hf).1)), (prov.owned f hf).2⟩
    · intro i hi d he ho
      obtain ⟨f, hf, eq, sig⟩ := prov.cover d (active_of i hi d he ho)
      exact ⟨f, hf, eq, Option.some.inj (sig.symm.trans ((hRem i hi d he).2.2 ho))⟩
    · intro dst core sig _ incl
      exact prov.valid dst core sig incl

def catalog (v : t.Verified)
    (clean : (t.declarations.toList.all fun d => !t.helpers.contains d &&
      FlatCoverage.clean t.step plainExtName t.expected d) = true) : SuiteCatalog :=
  FlatCoverage.catalog (family v) t.declarations t.helpers (by
    change t.step ∈ plan2AllExtSteps
    rcases v.checks.steps with h | h | h <;> rw [h] <;> decide +kernel)
    (fun _ => rfl) (fun _ => rfl) clean

/-- A provider that needs only the already installed core signatures. -/
def coreOnly (f : Function) : Bool :=
  f.body.all noRuntimeOpBool && f.body.all noGlobalAccessBool &&
  callsAllFirInstr.callsAllFirList f.body &&
  decide ((f.params ++ f.locals).map (·.fst.name)).toList.Nodup &&
  decide ((collectLabels f.body).map (·.name)).Nodup &&
  checkFnOk coreExtRefMod f

theorem coreOnly_spec {f : Function} (h : coreOnly f = true) :
    (∀ i ∈ f.body, NoRuntimeOpInstr i) ∧ f.body.all noGlobalAccessBool = true ∧
    callsAllFirInstr.callsAllFirList f.body = true ∧
    (∀ dst, CoreHelpersInModule dst → validateFunctionWithIndex dst.checkIndex dst f = .ok ()) := by
  simp only [coreOnly, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨nr, ng, cf, nd, labs, ok⟩ := h
  refine ⟨fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp nr i hi), ng, cf, ?_⟩
  intro dst core
  exact validateFunction_of_checkFnOk coreExtRefMod dst f nd labs (fun _ => by simp [core.mem])
    (fun idx k h => by simp [coreExtRefMod, coreMemRefModule, Module.globalKinds, Module.cacheGlobalKinds] at h)
    (refMod_calls_of_fns coreExtRefMod dst rfl (coreExtRefMod_calls dst core)) ok

def selectFunctions (fs : Array Function) (ds : Array Name) : Array Function :=
  fs.filter fun f => (ds.map plainExtName).contains f.name

/-- The selected parallel table contains the provider with the expected signature. -/
theorem supplies (t : Table) (fs : Array Function)
    (names : fs.map Function.name = t.declarations.map plainExtName)
    (sigs : ((List.range fs.size).all fun k =>
      t.expected t.declarations[k]! == some fs[k]!.signature) = true)
    (ds : Array Name) (sub : ds.toList ⊆ t.declarations.toList)
    (d : Name) (hd : d ∈ ds.toList) :
    ∃ f ∈ (selectFunctions fs ds).toList, f.name = plainExtName d ∧ t.expected d = some f.signature := by
  obtain ⟨k, hk, he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp (sub hd))
  have len := congrArg Array.size names
  simp only [Array.size_map] at len
  have hf : k < fs.size := len.symm ▸ hk
  have nm := congrArg (fun a => a[k]?) names
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hf, Array.getElem?_eq_getElem hk,
    Option.map_some, Option.some.injEq, he] at nm
  have hs := List.all_eq_true.mp sigs k (List.mem_range.mpr hf)
  rw [getElem!_pos t.declarations k hk, he, getElem!_pos fs k hf] at hs
  refine ⟨fs[k], ?_, nm, optSig_eq_of_beq _ _ hs⟩
  rw [selectFunctions, Array.toList_filter, List.mem_filter]
  exact ⟨Array.getElem_mem_toList hf, Array.contains_iff_mem.mpr
    (Array.mem_map.mpr ⟨d, Array.mem_toList_iff.mp hd, nm.symm⟩)⟩

/-- When all functions are independent, filtering the parallel tables
selects a unique, checked provider for every import. -/
theorem independent (t : Table) (fs : Array Function)
    (select : t.added = selectFunctions fs)
    (names : fs.map Function.name = t.declarations.map plainExtName)
    (helpers : t.helpers = t.declarations.map plainExtName)
    (distinct : t.helpers.toList.Nodup)
    (sigs : ((List.range fs.size).all fun k =>
      t.expected t.declarations[k]! == some fs[k]!.signature) = true)
    (checks : fs.toList.all coreOnly = true)
    (ds : Array Name) (sub : ds.toList.Sublist t.declarations.toList) : t.Providers ds := by
  have named : (fs.map Function.name).toList = t.helpers.toList := by rw [names, helpers]
  have part (f : Function) (hf : f ∈ (t.added ds).toList) : f ∈ fs.toList := by
    rw [select, selectFunctions, Array.toList_filter] at hf
    exact (List.mem_filter.mp hf).1
  constructor
  · rw [select, selectFunctions, Array.toList_map, Array.toList_filter]
    rw [← named, Array.toList_map] at distinct
    exact distinct.sublist (List.filter_sublist.map _)
  · intro f hf
    have mem := part _ hf
    have h := coreOnly_spec (List.all_eq_true.mp checks f mem)
    refine ⟨?_, h.1, h.2.1, h.2.2.1⟩
    rw [← named, Array.toList_map]
    exact List.mem_map.mpr ⟨f, mem, rfl⟩
  · rw [select]
    exact supplies t fs names sigs ds sub.subset
  · intro dst core _ _ f hf
    exact (coreOnly_spec (List.all_eq_true.mp checks f (part _ hf))).2.2.2 dst core

end Table

end InlineFamily
end Fir.Compiler.LinkCoverageGeneral
