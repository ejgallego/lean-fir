import Fir.Compiler.LinkCoverage.ExtDispatch
import Fir.Compiler.LinkCoverage.ExtNatInline

/-!
# The two numeric steps on the external-call probe

The first step redirects imported names to small-number providers. The
second matches the five inline rules against those redirected names. Its
remaining calls use the corresponding big-number providers, which are
already validated by the core linker proof.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace Early
open SiteTable (Rewrite)
open ResidentNumeric (externalDeclarations)

private abbrev rules := rlCallSiteRewritesForStep .bigNumeric

def redirect (r : Rewrite) : Rewrite :=
  { r with target := match r.target with
    | .declaration d => .declaration (ResidentNumeric.externalName d)
    | .runtime op => .runtime op }

theorem redirected : rbnIntRew.toList = rules.toList.map redirect := rfl

private theorem target {r : Rewrite} (hr : r ∈ rules.toList) :
    ∃ d, r.target = .declaration d ∧ numeric d = true := by
  obtain ⟨d, eq⟩ := SiteTable.all_decl r (SiteTable.group_sub (s := .bigNumeric) (by decide) hr)
  exact ⟨d, eq, (SiteTable.covers_eq covers (by decide : .bigNumeric ∈ SiteTable.stages)
    hr eq).trans (by decide)⟩

private theorem injective {a b : Name} (ha : numeric a = true) (hb : numeric b = true)
    (eq : ResidentNumeric.externalName a = ResidentNumeric.externalName b) : a = b := by
  have inv : externalDeclarations.toList.all (fun d => externalDeclarations.toList.all fun e =>
      ExtNames.plainExtName d != ExtNames.plainExtName e || d == e) = true := by decide +kernel
  have v := List.all_eq_true.mp (List.all_eq_true.mp inv a
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp ha))) b
    (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hb))
  rw [(facts ha).small, (facts hb).small] at eq
  simpa only [eq, bne_self_eq_false, Bool.false_or, beq_iff_eq] using v

private theorem here {d : Name} {r : Rewrite} (on : numeric d = true)
    (hr : r ∈ SiteTable.all.toList) (ht : r.target = .declaration d) : r ∈ rules.toList := by
  rw [SiteTable.grouped] at hr
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp hr
  have e := beq_iff_eq.mp ((SiteTable.covers_eq covers hs h ht).symm.trans on)
  subst s; exact h

theorem internal_lookup {d : Name} (on : numeric d = true) :
    rbnIntRew.find? (·.target == .declaration (ResidentNumeric.externalName d)) =
      (SiteTable.lookup d).map redirect := by
  rw [← Array.find?_toList, redirected]
  cases h : (rules.toList.map redirect).find?
      (·.target == .declaration (ResidentNumeric.externalName d)) with
  | none =>
    rw [List.find?_eq_none] at h
    cases ex : SiteTable.lookup d with
    | none => rfl
    | some r =>
      obtain ⟨hr, ht⟩ := SiteTable.found ex
      exact False.elim (h _ (List.mem_map.mpr ⟨r, here on hr ht, rfl⟩)
        (by simp [redirect, ht]))
  | some t =>
    have eq := beq_iff_eq.mp (List.find?_some
      (p := fun r : Rewrite => r.target == .declaration (ResidentNumeric.externalName d)) h)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨a, ht, ha⟩ := target hr
    simp only [redirect, ht, CallTarget.declaration.injEq] at eq
    have e := injective ha on eq
    subst a
    have all := SiteTable.group_sub (s := .bigNumeric) (by decide) hr
    cases ex : SiteTable.lookup d with
    | none =>
      rw [SiteTable.lookup, ← Array.find?_toList, List.find?_eq_none] at ex
      exact False.elim (ex r all (beq_iff_eq.mpr ht))
    | some t =>
      obtain ⟨ht', eq'⟩ := SiteTable.found ex
      rw [SiteTable.target_unique all ht' (ht.trans eq'.symm)]
      rfl

private theorem body_closed {r : Rewrite} (hr : r ∈ rules.toList) :
    r.body.map (rbnRewriteInstr rbnReplacementNames) = r.body := by
  have inv : rbnIntRew.toList.all (fun t =>
      (t.body.foldl instructionCalls []).all fun n => coreFamilyOfName n != 16) = true := by
    rw [rbnIntRew_eq_lit]; decide +kernel
  rw [redirected] at inv
  have hit := List.all_eq_true.mp inv (redirect r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact (rbn_rewrites_id_of_no_fam16_instrs _ (fun n hn =>
    bne_iff_ne.mp (List.all_eq_true.mp hit n hn))).2.2

structure Active (ds decls : Array Name) : Prop where
  belongs : ∀ d ∈ ds.toList, d ∈ decls.toList ∧ numeric d = true
  all : ∀ d ∈ decls.toList, numeric d = true → d ∈ ds.toList
  zero : ∀ d ∈ decls.toList, coreFamilyOfName d = 0

def smallTarget (ds : Array Name) : CallTarget → CallTarget
  | .declaration d =>
    if ds.contains d then .declaration (ResidentNumeric.externalName d)
    else .declaration ((box d).getD d)
  | .runtime op => match rsbRuntimeName? op with
    | some n => .declaration n
    | none => .runtime op

def smallProbe (ops : Array RuntimeOp) (decls ds : Array Name) :=
  InlineFamily.replace ds ResidentNumeric.externalName (plan2ExtProbe ops decls rsbRuntimeName? box)

private def targets (ops : Array RuntimeOp) (decls : Array Name) :=
  ops.toList.map CallTarget.runtime ++ decls.toList.map CallTarget.declaration

namespace Active

variable {ds decls : Array Name} {ops : Array RuntimeOp} (a : Active ds decls)

include a

theorem pending : InlineFamily.Pending .bigNumeric numeric ds decls box := by
  refine ⟨by decide, before_box _ _, covers, fun d h => (a.belongs d h).2, ?_, a.all,
    fun d h => (facts (a.belongs d h).2).plain⟩
  intro d h
  exact ⟨(a.belongs d h).1, by simp [box, (facts (a.belongs d h).2).noBox]⟩

theorem small_body (ops : Array RuntimeOp) :
    (smallProbe ops decls ds).body = (targets ops decls).zipIdx.map fun p =>
      .block (rlRewriteProbeLabel p.2) [.call (smallTarget ds p.1)] := by
  have same (t : CallTarget) :
      (plan2Block rsbRuntimeName? box t).map
        (Instruction.mapCalls (InlineFamily.rename ds ResidentNumeric.externalName) (fun _ => none)) =
          [.call (smallTarget ds t)] := by
    cases t with
    | runtime op =>
      rw [plan2Block, smallTarget]
      cases he : rsbRuntimeName? op with
      | none => simp [Instruction.mapCalls]
      | some nm =>
        have off : nm ∉ ds := by
          intro h
          have := (a.belongs nm (Array.mem_toList_iff.mpr h)).2
          have h15 := (rsbRuntimeName?_facts op nm he).1
          rw [(facts this).safe.1] at h15; cases h15
        simp [Instruction.mapCalls, InlineFamily.rename, off]
    | declaration d =>
      by_cases eq : d = `UInt32.decEq
      · subst d
        have off : `UInt32.decEq ∉ ds :=
          fun h => (facts (a.belongs _ (Array.mem_toList_iff.mpr h)).2).noBox rfl
        have fix := a.pending.fix ResidentNumeric.externalName ResidentScalarBox.uint32DecEqName
          (by decide +kernel)
        simp [plan2Block, box, resolvedBody, box_lookup, off, smallTarget, Instruction.mapCalls, fix]
      · simp only [plan2Block, box, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, Instruction.mapCalls, smallTarget, Option.getD_none]
        unfold InlineFamily.rename; split <;> rfl
  change ((targets ops decls).zipIdx.map (fun p =>
      Instruction.block (rlRewriteProbeLabel p.2) (plan2Block rsbRuntimeName? box p.1))).map _ = _
  rw [List.map_map]; apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, Instruction.mapCalls, same]

private theorem not_small (d : Name) (hd : d ∈ decls.toList) :
    coreFamilyOfName ((box d).getD d) = 0 := by
  by_cases eq : d = `UInt32.decEq
  · rw [eq]; decide +kernel
  · simpa [box, eq] using a.zero d hd

private theorem hit {d : Name} (hd : numeric d = true)
    (t : CallTarget) (ht : t ∈ targets ops decls) :
    smallTarget ds t = .declaration (ResidentNumeric.externalName d) ↔
      t = .declaration d ∧ d ∈ ds.toList := by
  have old := (facts hd).old
  cases t with
  | runtime op =>
    rw [smallTarget]
    cases he : rsbRuntimeName? op with
    | none => simp
    | some n =>
      have ne : n ≠ ResidentNumeric.externalName d := by
        intro eq
        have h := (rsbRuntimeName?_facts op n he).1
        rw [eq, old] at h; contradiction
      simp [ne]
  | declaration n =>
    have hn : n ∈ decls.toList := by simpa [targets] using ht
    rw [smallTarget]; split
    · rename_i h
      have mem := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h)
      constructor
      · intro eq
        have e := injective (a.belongs n mem).2 hd (CallTarget.declaration.inj eq)
        subst n; exact ⟨rfl, mem⟩
      · rintro ⟨eq, _⟩; cases eq; rfl
    · rename_i h
      constructor
      · intro eq
        have z := a.not_small n hn
        rw [CallTarget.declaration.inj eq, old] at z; contradiction
      · rintro ⟨eq, mem⟩
        cases eq; exact False.elim (h (Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp mem)))

private theorem used {r : Rewrite} (hr : r ∈ rules.toList) :
    (smallProbe ops decls ds).body.any (rcsInstructionCalls (redirect r).target) =
      ArrayCoverage.active ds r := by
  obtain ⟨d, ht, hd⟩ := target hr
  rw [a.small_body, redirect, ArrayCoverage.active, ht]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, Array.contains_iff_mem]
  constructor
  · rintro ⟨i, hi, use⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    have eq : smallTarget ds p.1 = .declaration (ResidentNumeric.externalName d) := by
      simpa [rcsInstructionCalls, ht] using use
    exact Array.mem_toList_iff.mp ((a.hit hd _ (mem_fst_of_mem_zipIdx hp)).mp eq).2
  · intro mem
    have m := Array.mem_toList_iff.mpr mem
    have h : CallTarget.declaration d ∈ targets ops decls :=
      List.mem_append_right _ (List.mem_map.mpr ⟨d, (a.belongs d m).1, rfl⟩)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    have hz : (CallTarget.declaration d, i) ∈ (targets ops decls).zipIdx := by
      refine List.mem_iff_getElem.mpr ⟨i, by simpa using hi, ?_⟩
      simp [he]
    refine ⟨_, List.mem_map.mpr ⟨_, hz, rfl⟩, ?_⟩
    simp [rcsInstructionCalls, (a.hit hd _ h).mpr ⟨rfl, m⟩]

private theorem requirements (ops : Array RuntimeOp) :
    rbnIntRew.toList.flatMap (requestedLocals (smallProbe ops decls ds)) =
      (SiteTable.selected .bigNumeric ds).toList.flatMap (fun r => r.locals.toList) := by
  rw [redirected, SiteTable.selected, Array.toList_filter]
  have sub (xs : List Rewrite) (part : xs ⊆ rules.toList) :
      (xs.map redirect).flatMap (requestedLocals (smallProbe ops decls ds)) =
        (xs.filter (ArrayCoverage.active ds)).flatMap (fun r => r.locals.toList) := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      rw [List.map_cons, List.flatMap_cons, List.filter_cons, ih (fun _ hx => part (List.mem_cons_of_mem _ hx))]
      unfold requestedLocals
      rw [a.used (part List.mem_cons_self)]
      cases e : ArrayCoverage.active ds r <;> simp [redirect]
  exact sub _ (List.Subset.refl _)

private theorem local_names (ops : Array RuntimeOp) :
    SiteLocals.collect (rbnIntRew.toList.flatMap (requestedLocals (smallProbe ops decls ds))) =
      plan2ProbeLocals decls lookup := by
  rw [a.requirements]
  have sel := SiteTable.reserve_portion a.pending.stage a.pending.before numeric
    ResidentBigNumeric.externalName a.pending.matchesStep (ds := ds)
    (fun d hd => (a.belongs d hd).1) a.pending.select
  rw [box_empty, Array.empty_append] at sel
  exact sel.symm

private theorem reserve (ops : Array RuntimeOp) :
    rcsRewriteFn rbnIntRew (smallProbe ops decls ds) =
      .ok { (smallProbe ops decls ds) with
        locals := plan2ProbeLocals decls lookup
        body := rcsRewriteInstrs rbnIntRew (smallProbe ops decls ds).body } := by
  let f := smallProbe ops decls ds
  have stable : ResidentCallSite.refineFunctionLocals rbnIntRew f = f := by
    apply NumericRefinement.unchanged
    right
    intro r hr ref _ locals facts
    apply NumericRefinement.no_results_blocks
    intro i hi
    rw [show f.body = _ from a.small_body ops] at hi
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨_, _, rfl, .inl ⟨_, rfl⟩⟩
  have compat : SiteLocals.Compatible (rbnIntRew.toList.flatMap (requestedLocals f)) := by
    unfold f; rw [a.requirements]
    apply SiteTable.compatible.subset
    intro x hx
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨r, SiteTable.selected_sub a.pending.stage ds hr, hm⟩
  have noLocals : f.locals = #[] := box_empty decls
  have ok := SiteLocals.reserve rbnIntRew f compat (by
    intro r hr used l hl
    have noParams : f.params = #[] := rfl
    simp [noParams, noLocals])
  unfold rcsRewriteFn
  dsimp only
  rw [stable, ok, noLocals, Array.empty_append, a.local_names]
  rfl

omit a in
private theorem quiet (t : CallTarget)
    (no16 : ∀ c, t = .declaration c → coreFamilyOfName c ≠ 16) :
    (rcsRewriteInstrs rbnIntRew [.call t]).map (rbnRewriteInstr rbnReplacementNames) = [.call t] := by
  have inv : ∀ c ∈ [Instruction.call t].foldl instructionCalls [], coreFamilyOfName c ≠ 16 := by
    intro c hc
    cases t with
    | declaration n =>
      have e : c = n := by simpa [instructionCalls] using hc
      subst c; exact no16 _ rfl
    | runtime op => simp [instructionCalls] at hc
  obtain ⟨_, before, after⟩ := rbn_rewrites_id_of_no_fam16_instrs _ inv
  rw [before, after]

private theorem inlineBlock (t : CallTarget) (ht : t ∈ targets ops decls) :
    (rcsRewriteInstrs rbnIntRew [.call (smallTarget ds t)]).map
      (rbnRewriteInstr rbnReplacementNames) = plan2Block rsbRuntimeName? lookup t := by
  cases t with
  | runtime op =>
    rw [smallTarget, plan2Block]
    apply quiet
    intro c hc
    cases he : rsbRuntimeName? op with
    | none => rw [he] at hc; cases hc
    | some n =>
      rw [he] at hc; cases hc
      rw [(rsbRuntimeName?_facts op _ he).1]; decide
  | declaration d =>
    have hd : d ∈ decls.toList := by simpa [targets] using ht
    rw [plan2Block, lookup, smallTarget]
    cases on : numeric d with
    | false =>
      have off : ds.contains d = false := Bool.eq_false_iff.mpr (fun hm => by
        have h := (a.belongs d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hm))).2
        rw [on] at h; cases h)
      have done := quiet (.declaration ((box d).getD d)) (by
        intro c eq; cases eq; rw [a.not_small d hd]; decide)
      simp only [off, Bool.false_eq_true, ↓reduceIte, done]
      by_cases eq : d = `UInt32.decEq
      · subst d; simp [box, resolvedBody, box_lookup]
      · simp [box, eq]
    | true =>
      have hit : ds.contains d = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp (a.all d hd on))
      simp only [hit, ↓reduceIte, rcsRewriteInstrs, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, rcsRewriteInstr, internal_lookup on, resolvedBody]
      cases he : SiteTable.lookup d with
      | none =>
        have eq := (rbnReplLookup_eq_getD _).trans (facts on).map
        simp [rbnRewriteInstr, Instruction.mapCalls]; exact eq
      | some r =>
        obtain ⟨hr, ht⟩ := SiteTable.found he
        exact body_closed (r := r) (here on hr ht)

theorem rewrite (ops : Array RuntimeOp) :
    ∃ f, rcsRewriteFn rbnIntRew (smallProbe ops decls ds) = .ok f ∧
      rbnRewriteFn f = plan2ExtProbe ops decls rsbRuntimeName? lookup := by
  refine ⟨_, a.reserve ops, ?_⟩
  have fold (ps : List (CallTarget × Nat)) (part : ∀ p ∈ ps, p.1 ∈ targets ops decls) :
      (rcsRewriteInstrs rbnIntRew (ps.map fun p =>
        .block (rlRewriteProbeLabel p.2) [.call (smallTarget ds p.1)])).map
        (rbnRewriteInstr rbnReplacementNames) =
      ps.map fun p => .block (rlRewriteProbeLabel p.2) (plan2Block rsbRuntimeName? lookup p.1) := by
    induction ps with
    | nil => rw [rcsRewriteInstrs]; rfl
    | cons p ps ih =>
      have eq := a.inlineBlock p.1 (part p List.mem_cons_self)
      rw [List.map_cons, rcsRewriteInstrs, List.flatMap_cons, ← rcsRewriteInstrs,
        rcsRewriteInstr, List.singleton_append, List.map_cons, List.map_cons,
        ih (fun q hq => part q (List.mem_cons_of_mem _ hq))]
      change Instruction.mapCalls _ _ (.block _ _) :: _ = _
      rw [Instruction.mapCalls]
      exact congrArg (fun body => Instruction.block (rlRewriteProbeLabel p.2) body :: _) eq
  have eq := fold (targets ops decls).zipIdx (fun _ hp => mem_fst_of_mem_zipIdx hp)
  unfold rbnRewriteFn
  dsimp only
  rw [a.small_body, eq]
  rfl

end Active

private theorem map_identity (fs : Array Function)
    (id : ∀ f ∈ fs.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f) :
    fs.toList.mapM (rcsRewriteFn rbnIntRew) = .ok fs.toList ∧ fs.map rbnRewriteFn = fs := by
  constructor
  · have go (xs : List Function) (sub : xs ⊆ fs.toList) :
        xs.mapM (rcsRewriteFn rbnIntRew) = .ok xs := by
      induction xs with
      | nil => rfl
      | cons f xs ih =>
        rw [List.mapM_cons, (id _ (sub List.mem_cons_self)).1, ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))]
        rfl
    exact go _ (List.Subset.refl _)
  · apply Array.ext'
    rw [Array.toList_map]
    exact (List.map_congr_left (g := fun x => x) (fun f hf => (id f hf).2)).trans (List.map_id _)

private theorem num_map :
    rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) = .ok plan2NumRew.toList := by
  have h := plan2NumRew_ok
  rw [Array.mapM_eq_mapM_toList] at h
  cases eq : rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) with
  | error _ => rw [eq] at h; cases h
  | ok res =>
    rw [eq] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h; rw [← h]

private theorem small_table (f : Function) (hf : f ∈ rnumAllFns.toList) : coreFamilyOfName f.name = 16 := by
  rw [rnumAllFns_eq_lit] at hf
  have all : rnumAllFnsLit.toList.all (fun f => coreFamilyOfName f.name == 16) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all f hf)

private theorem small_name (n : Name) (h : n ∈ ResidentNumeric.helperNames.toList) :
    coreFamilyOfName n = 16 := by
  rw [lcRnumHelperNamesEqLit] at h
  have all : lcRnumHelperNamesLit.all (fun nm => coreFamilyOfName nm == 16) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ h)

private theorem large_name (n : Name) (h : n ∈ ResidentBigNumeric.helperNames.toList) :
    coreFamilyOfName n = 17 := by
  rw [lcRbnHelperNamesEqLit] at h
  have all : lcRbnHelperNamesLit.all (fun nm => coreFamilyOfName nm == 17) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp all _ h)

private theorem fresh_name {m : Fir.Wasm.Module} {k : Nat}
    (imps : ∀ i ∈ m.imports.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0)
    (fns : ∀ f ∈ m.functions.toList, coreFamilyOfName f.name ≤ k)
    (exps : ∀ e ∈ m.exports.toList, coreFamilyOfName e ≤ k)
    (n : Name) (later : k < coreFamilyOfName n) :
    m.imports.any (·.declaration? == some n) = false ∧
    m.functions.any (·.name == n) = false ∧ m.exports.contains n = false := by
  rw [Array.any_eq_false, Array.any_eq_false]
  refine ⟨?_, ?_, Bool.eq_false_iff.mpr ?_⟩
  · intro j hj he
    have := imps _ (Array.getElem_mem_toList hj) _ (beq_iff_eq.mp he); omega
  · intro j hj he
    have h := fns _ (Array.getElem_mem_toList hj)
    rw [beq_iff_eq.mp he] at h; omega
  · intro he
    exact Nat.not_le_of_lt later (exps n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp he)))

private theorem small_validation (m : Fir.Wasm.Module) (pre : Array Function)
    (shape : m.functions = pre ++ rnumAllFns)
    (early : ∀ f ∈ pre.toList, coreFamilyOfName f.name ≤ 15)
    (imps : ∀ i ∈ m.imports.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0) :
    ResidentCallSite.validateRewrites rbnIntRew m = .ok () := by
  let bare : Fir.Wasm.Module := { m with imports := #[] }
  have find (g : Function) (hg : g ∈ rnumAllFnsLit.toList) : bare.functions.find? (·.name == g.name) = some g := by
    have fam := small_table g (rnumAllFns_eq_lit.symm ▸ hg)
    have miss : pre.toList.find? (·.name == g.name) = none := by
      rw [List.find?_eq_none]
      intro f hf he
      have h := early f hf
      rw [beq_iff_eq.mp he, fam] at h; omega
    rw [← Array.find?_toList, show bare.functions = _ from shape, rnumAllFns_eq_lit,
      Array.toList_append, List.find?_append, miss]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact list_find?_of_map_nodup Function.name _ (by decide +kernel) i hi
  have valid := validateRewrites_rbnIntRew_ok bare (by simp [bare]) find
  have calls (r : Rewrite) (hr : r ∈ rbnIntRew.toList) :
      m.callSignature? r.target = bare.callSignature? r.target := by
    obtain ⟨n, ht, h16⟩ := rbn_targets_fam16 r hr
    have miss : m.imports.find? (·.declaration? == some n) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro i hi he
      rw [imps i hi n (beq_iff_eq.mp he)] at h16; cases h16
    simp [ht, Module.callSignature?, miss, bare]
  refine Eq.trans ?_ valid
  unfold ResidentCallSite.validateRewrites
  dsimp only
  apply congrArg (· >>= fun _ => pure ())
  apply array_forIn_congr_except
  intro ⟨r, idx⟩ hr _
  have mem : r ∈ rbnIntRew.toList := mem_fst_of_mem_zipIdx (by simpa [Array.toList_zipIdx] using hr)
  simp only [calls r mem]

def present (m : Fir.Wasm.Module) :=
  externalDeclarations.filter fun d => m.imports.any (·.declaration? == some d)

def intermediate (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import) : Fir.Wasm.Module :=
  { m with
    imports := m.runtimeOperations.mapIdx runtimeImport ++ afterNumeric rem
    functions := m.functions.map (rnumRewriteFn (present m)) ++ rnumAllFns
    exports := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m.exports }

private theorem present_iff {m : Fir.Wasm.Module} {rem : Array Fir.Wasm.Import}
    (shape : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem) (d : Name) :
    d ∈ (present m).toList ↔ numeric d = true ∧ ∃ i ∈ rem.toList, i.declaration? = some d := by
  rw [present, Array.toList_filter, List.mem_filter, ← Array.any_toList, List.any_eq_true,
    shape, Array.toList_append, numeric, Array.contains_iff_mem, Array.mem_toList_iff]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨i, hi, he⟩
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨j, hj, hj'⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
      simp [← hj', runtimeImport, Import.declaration?] at he
    exact ⟨i, h, beq_iff_eq.mp he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_append_right _ hi, beq_iff_eq.mpr he⟩

private theorem imports_zero {m : Fir.Wasm.Module} {rem : Array Fir.Wasm.Import}
    (shape : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (zero : ∀ i ∈ rem.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0) :
    ∀ i ∈ m.imports.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0 := by
  rw [shape, Array.toList_append]
  intro i hi n he
  rcases List.mem_append.mp hi with h | h
  · obtain ⟨j, hj, hj'⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
    simp [← hj', runtimeImport, Import.declaration?] at he
  · exact zero i h n he

private theorem install_small (m : Fir.Wasm.Module) (rem : Array Fir.Wasm.Import)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (shape : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (valid : ValidExtImps rem)
    (info : ∀ i ∈ rem.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0 ∧
      (numeric n = true → ResidentNumeric.expectedSignature? n = some i.signature))
    (early : ∀ f ∈ m.functions.toList, coreFamilyOfName f.name ≤ 15)
    (exps : ∀ n ∈ m.exports.toList, coreFamilyOfName n ≤ 15)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true) :
    rlApplyStep false .numericAvailable m = .ok (intermediate m rem) := by
  have zero := imports_zero shape (fun i hi n he => (info i hi n he).1)
  have noMem : (m.memory == some ResidentRuntime.residentMemory) = true := by rw [mem]; decide
  have drop := imp_filter_drop_owned m rem shape numeric (present m)
    (fun d hd => ((present_iff shape d).mp hd).1)
    (fun i hi d he on => (present_iff shape d).mpr ⟨on, i, hi, he⟩)
  have pre (d : Name) (hd : d ∈ (present m).toList) :
      ∃ i : Fir.Wasm.Import, m.imports.filter (·.declaration? == some d) = #[i] ∧
      ResidentNumeric.expectedSignature? d = some i.signature := by
    obtain ⟨on, i, hi, he⟩ := (present_iff shape d).mp hd
    exact ⟨i, imp_filter_single_of_valid m rem shape valid d i hi he, (info i hi d he).2 on⟩
  unfold rlApplyStep rlTransform ResidentNumeric.internalizeAvailable
  have picked : externalDeclarations.filter
      (fun d => m.imports.any (·.declaration? == some d)) = present m := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, alloc, dec, noMem, Bind.bind, Except.bind, pure, Except.pure,
    Except.mapError, picked]
  rw [forIn_array_unit_ok ResidentNumeric.helperNames _ (fun n hn => by
    obtain ⟨a,b,c⟩ := fresh_name zero early exps n (by rw [small_name n hn]; decide)
    simp only [a,b,c, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)]
  dsimp only
  rw [forIn_array_unit_ok (present m) _ (fun n hn => by
    obtain ⟨i, hi, hs⟩ := pre n hn
    simp only [hi, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add,
      beq_self_eq_true, ↓reduceIte, hs, signature_beq_refl, getElem!_pos #[i] 0 (by simp),
      List.getElem_toArray, List.getElem_cons_zero]; rfl)]
  dsimp only
  erw [drop]
  rw [Array.append_assoc]
  rfl

private theorem fixed_map (fs : Array Function) (decls ds : Array Name) (a : Active ds decls)
    (nr : ∀ f ∈ fs.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (cf : ∀ f ∈ fs.toList, callsAllFirInstr.callsAllFirList f.body = true) :
    fs.map (rnumRewriteFn ds) = fs := by
  apply Array.ext'
  rw [Array.toList_map]
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  intro f hf
  have same := mapCalls_id_of_callsAllFir _ (fun _ => none) (a.pending.fix ResidentNumeric.externalName) _ (cf f hf) (nr f hf)
  change InlineFamily.replace ds ResidentNumeric.externalName f = f
  simp only [InlineFamily.replace, same]

private theorem map_callers (m : Fir.Wasm.Module) (sk sb : Array Function)
    (ops : Array RuntimeOp) (decls ds : Array Name) (a : Active ds decls)
    (shape : m.functions = sk ++ #[smallProbe ops decls ds] ++ sb ++ rnumAllFns)
    (val : ResidentCallSite.validateRewrites rbnIntRew m = .ok ())
    (empty : ∀ f ∈ sk.toList, f.body = [])
    (id : ∀ f ∈ sb.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f) :
    ∃ callers, ResidentCallSite.rewriteModuleFunctions rbnIntRew m = .ok callers ∧
      callers.map rbnRewriteFn ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
        sk ++ #[plan2ExtProbe ops decls rsbRuntimeName? lookup] ++ sb ++ plan2BigHelpers := by
  obtain ⟨f, rewrite, final⟩ := a.rewrite ops
  obtain ⟨sk0, sk1⟩ := map_identity sk (fun g hg => rbn_rewrites_id_of_empty_body _ (empty g hg))
  obtain ⟨sb0, sb1⟩ := map_identity sb id
  refine ⟨sk ++ #[f] ++ sb ++ plan2NumRew, ?_, ?_⟩
  · unfold ResidentCallSite.rewriteModuleFunctions
    rw [val]
    simp only [Bind.bind, Except.bind]
    rw [Array.mapM_eq_mapM_toList, shape]
    simp only [Array.toList_append, List.mapM_append, sk0, sb0, num_map, List.mapM_cons, rewrite,
      List.mapM_nil, pure, Except.pure, Bind.bind, Except.bind, Functor.map, Except.map]
    simp
  · rw [Array.map_append, Array.map_append, Array.map_append, Array.map_singleton, final, sk1, sb1,
        ← plan2BigHelpers_eq_actual]
    simp only [Array.append_assoc]

private theorem install_big (m : Fir.Wasm.Module) (sk sb : Array Function)
    (ops : Array RuntimeOp) (decls ds : Array Name) (a : Active ds decls)
    (shape : m.functions = sk ++ #[smallProbe ops decls ds] ++ sb ++ rnumAllFns)
    (early : ∀ f ∈ (sk ++ #[smallProbe ops decls ds] ++ sb).toList, coreFamilyOfName f.name ≤ 15)
    (empty : ∀ f ∈ sk.toList, f.body = [])
    (id : ∀ f ∈ sb.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f)
    (zero : ∀ i ∈ m.imports.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0)
    (exps : ∀ n ∈ m.exports.toList, coreFamilyOfName n ≤ 16)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (oom : m.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true) :
    rlApplyStep false .bigNumeric m = .ok
      { m with
        functions := sk ++ #[plan2ExtProbe ops decls rsbRuntimeName? lookup] ++ sb ++ plan2BigHelpers
        exports := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique m.exports } := by
  have num (n : Name) (hn : n ∈ ResidentNumeric.helperNames.toList) :
      m.functions.any (·.name == n) = true := by
    rw [lcRnumHelperNamesEqLit] at hn
    have inLit := List.all_eq_true.mp plan2BigHelpers_names_facts.2.2.1 n hn
    rw [← rnumAllFns_eq_lit, ← Array.any_toList] at inLit
    rw [← Array.any_toList, shape, Array.toList_append, List.any_append, inLit, Bool.or_true]
  have prior (f : Function) (hf : f ∈ m.functions.toList) : coreFamilyOfName f.name ≤ 16 := by
    rw [shape, Array.toList_append, List.mem_append] at hf
    rcases hf with h | h
    · exact Nat.le_trans (early f h) (by decide)
    · exact Nat.le_of_eq (small_table f h)
  obtain ⟨callers, run, body⟩ := map_callers m sk sb ops decls ds a shape
    (small_validation m _ shape early zero) empty id
  have noMem : (m.memory == some ResidentRuntime.residentMemory) = true := by rw [mem]; decide
  unfold rlApplyStep rlTransform ResidentBigNumeric.internalize
  simp only [Bool.false_eq_true, ↓reduceIte, alloc, oom, dec, noMem, Bool.and_self,
    Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  rw [forIn_array_unit_ok ResidentNumeric.helperNames _ (fun n hn => by
    simp only [num n hn, ↓reduceIte]; rfl)]
  dsimp only
  rw [forIn_array_unit_ok ResidentBigNumeric.helperNames _ (fun n hn => by
    obtain ⟨b,c,d⟩ := fresh_name zero prior exps n (by rw [large_name n hn]; decide)
    simp only [b,c,d, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)]
  dsimp only
  rw [run]
  dsimp only
  rw [body]

/-- On any validated import slice, the two stages remove exactly the
numeric imports and realize the active rules and helpers in the probe. -/
theorem install (m : Fir.Wasm.Module) (sk sb : Array Function) (ops : Array RuntimeOp)
    (decls : Array Name) (rem : Array Fir.Wasm.Import)
    (shape : m.functions = sk ++ #[plan2ExtProbe ops decls rsbRuntimeName? box] ++ sb)
    (empty : ∀ f ∈ sk.toList, f.body = [])
    (nr : ∀ f ∈ sb.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (cf : ∀ f ∈ sb.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (id : ∀ f ∈ sb.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f)
    (mem : m.memory = some ResidentRuntime.residentMemory)
    (imps : m.imports = m.runtimeOperations.mapIdx runtimeImport ++ rem)
    (valid : ValidExtImps rem)
    (info : ∀ i ∈ rem.toList, ∀ d, i.declaration? = some d → d ∈ decls.toList ∧
      (numeric d = true → ResidentNumeric.expectedSignature? d = some i.signature))
    (complete : ∀ d ∈ decls.toList, numeric d = true → ∃ i ∈ rem.toList, i.declaration? = some d)
    (zero : ∀ d ∈ decls.toList, coreFamilyOfName d = 0)
    (early : ∀ f ∈ m.functions.toList, coreFamilyOfName f.name ≤ 15)
    (exps : ∀ n ∈ m.exports.toList, coreFamilyOfName n ≤ 15)
    (alloc : m.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (oom : m.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (dec : m.functions.any (·.name == ResidentRelease.decrementOnceName) = true) :
    ∃ pm2 pm3 : Fir.Wasm.Module,
      rlApplyStep false .numericAvailable m = .ok pm2 ∧
      rlApplyStep false .bigNumeric pm2 = .ok pm3 ∧
      pm3.functions = sk ++ #[plan2ExtProbe ops decls rsbRuntimeName? lookup] ++ sb ++ plan2BigHelpers ∧
      pm3.runtimeOperations = m.runtimeOperations ∧
      pm3.imports = pm3.runtimeOperations.mapIdx runtimeImport ++ afterNumeric rem ∧
      pm3.memory = some ResidentRuntime.residentMemory ∧
      pm3.globals = m.globals ∧ pm3.initializers = m.initializers ∧
      pm3.closureDispatch = m.closureDispatch ∧ pm3.closureDescriptors = m.closureDescriptors ∧
      pm3.dataSegments = m.dataSegments ∧
      pm3.exports = ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique
        (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m.exports) ∧
      (∀ e ∈ m.exports.toList, e ∈ pm3.exports.toList) ∧
      (∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17) := by
  let ds := present m
  let next := intermediate m rem
  have a : Active ds decls := by
    refine ⟨?_, fun d hd on => (present_iff imps d).mpr ⟨on, complete d hd on⟩, zero⟩
    intro d hd
    obtain ⟨on, i, hi, he⟩ := (present_iff imps d).mp hd
    exact ⟨(info i hi d he).1, on⟩
  have first := install_small m rem mem imps valid (fun i hi n he =>
    ⟨zero n (info i hi n he).1, (info i hi n he).2⟩) early exps alloc dec
  have small : m.functions.map (rnumRewriteFn ds) = sk ++ #[smallProbe ops decls ds] ++ sb := by
    rw [shape, Array.map_append, Array.map_append, Array.map_singleton,
      fixed_map sb decls ds a nr cf, fixed_map sk decls ds a
        (by intro f hf; rw [empty f hf]; simp) (by intro f hf; rw [empty f hf]; rfl)]
    rfl
  have pre (f : Function) (hf : f ∈ (sk ++ #[smallProbe ops decls ds] ++ sb).toList) :
      coreFamilyOfName f.name ≤ 15 := by
    rw [← small, Array.toList_map] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact early g hg
  have fn : next.functions = sk ++ #[smallProbe ops decls ds] ++ sb ++ rnumAllFns := by
    exact congrArg (· ++ rnumAllFns) small
  have exp (n : Name) (hn : n ∈ next.exports.toList) : coreFamilyOfName n ≤ 16 := by
    rcases foldl_addUnique_mem _ _ n hn with h | h
    · exact Nat.le_trans (exps n h) (by decide)
    · exact Nat.le_of_eq (small_name n h)
  have imp : ∀ i ∈ next.imports.toList, ∀ n, i.declaration? = some n → coreFamilyOfName n = 0 := by
    apply imports_zero (rem := afterNumeric rem) (m := next) rfl
    intro i hi n he
    rw [afterNumeric, Array.toList_filter] at hi
    exact zero n (info i (List.mem_filter.mp hi).1 n he).1
  have keep (n : Name) (hn : m.functions.any (·.name == n) = true) :
      next.functions.any (·.name == n) = true := by
    rw [← Array.any_toList, List.any_eq_true] at hn ⊢
    obtain ⟨f, hf, he⟩ := hn
    rw [fn, ← small, Array.toList_append, Array.toList_map]
    exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨f, hf, rfl⟩), he⟩
  have second := install_big next sk sb ops decls ds a fn pre empty id imp exp mem
    (keep _ alloc) (keep _ oom) (keep _ dec)
  refine ⟨next, _, first, second, rfl, rfl, rfl, mem, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro e he
    exact foldl_addUnique_sub ResidentBigNumeric.helperNames next.exports e
      (foldl_addUnique_sub ResidentNumeric.helperNames m.exports e he)
  · intro e he
    rcases foldl_addUnique_mem ResidentBigNumeric.helperNames next.exports e he with h | h
    · exact Nat.le_trans (exp e h) (by decide)
    · exact Nat.le_of_eq (large_name e h)

end Early
end Fir.Compiler.LinkCoverageGeneral
