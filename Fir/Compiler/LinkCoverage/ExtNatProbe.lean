import Fir.Compiler.LinkCoverage.ExtNatSites

/-!
# Resolving inline external call sites on the planning probe

The linker resolves whole families at a time. It allocates only the
temporaries of imported calls, in table order, sharing a local within a
family when its name and type agree. The proof below relates the set of
declarations already resolved on the probe to that ordered reservation.
-/

namespace Fir.Compiler.LinkCoverageGeneral

open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace SiteTable

abbrev Step := ResidentLinker.Step
abbrev Rewrite := ResidentCallSite.Rewrite

/-- All the inline stages of the second batch, in linker order. -/
def stages : List Step := [.bigNumeric, .natArithmeticAvailable, .arraysTrustedAvailable,
  .natShiftAvailable, .usizeAvailable]

def rank (s : Step) := plan2Batch.toList.idxOf s

theorem ordered : stages.Pairwise (fun a b => rank a < rank b) := by decide +kernel

theorem stages_sub : stages ⊆ plan2Batch.toList := by
  intro s hs
  exact Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp
    (List.all_eq_true.mp (by decide +kernel : stages.all (plan2Batch.contains ·) = true) s hs))

theorem group_sub {s : Step} (hs : s ∈ stages) :
    (rlCallSiteRewritesForStep s).toList ⊆ all.toList := by
  rw [all, Array.toList_flatMap]
  exact fun _ hr => List.mem_flatMap.mpr ⟨s, stages_sub hs, hr⟩

def lookup (d : Name) := all.find? (·.target == .declaration d)

theorem found {d : Name} {r : Rewrite} (e : lookup d = some r) :
    r ∈ all.toList ∧ r.target = .declaration d := by
  rw [lookup, ← Array.find?_toList] at e
  exact ⟨List.mem_of_find?_eq_some e, beq_iff_eq.mp (List.find?_some (p := fun x : Rewrite => x.target == .declaration d) e)⟩

def flat (owns : Name → Bool) : Bool :=
  all.all fun r => match r.target with
    | .declaration d => !owns d
    | .runtime _ => true

theorem flat_not {owns : Name → Bool} (h : flat owns = true) {d : Name}
    (used : CallTarget.declaration d ∈ all.toList.map (·.target)) : owns d = false := by
  obtain ⟨r, hr, ht⟩ := List.mem_map.mp used
  rw [flat, ← Array.all_toList] at h
  have off := List.all_eq_true.mp h r hr
  rw [ht] at off
  simpa using off

theorem flat_lookup {owns : Name → Bool} (h : flat owns = true)
    {d : Name} (hd : owns d = true) : lookup d = none := by
  cases e : lookup d with
  | none => rfl
  | some r =>
    obtain ⟨hr, ht⟩ := found e
    have := flat_not h (d := d) (List.mem_map.mpr ⟨r, hr, ht⟩)
    rw [hd] at this; cases this

def enabled (decls : Array Name) (ext : Name → Option Name) (r : Rewrite) : Bool :=
  match r.target with
  | .declaration n => decls.contains n && (ext n).isSome
  | .runtime _ => false

def portion (decls : Array Name) (ext : Name → Option Name) (s : Step) :=
  SiteLocals.collect (((rlCallSiteRewritesForStep s).toList.filter
    (enabled decls ext)).flatMap (·.locals.toList))

/-- Each resolved inline site belongs to a step strictly before the next
step of the planning loop. -/
def Before (s : Step) (decls : Array Name) (ext : Name → Option Name) : Prop :=
  ∀ t ∈ stages, ∀ r ∈ (rlCallSiteRewritesForStep t).toList,
    enabled decls ext r = true → rank t < rank s

theorem enabled_iff {decls : Array Name} {ext : Name → Option Name}
    {r : Rewrite} {d : Name} (ht : r.target = .declaration d) :
    enabled decls ext r = true ↔ d ∈ decls.toList ∧ (ext d).isSome = true := by
  simp [enabled, ht]

theorem Before.empty (s : Step) (decls : Array Name) : Before s decls (fun _ => none) := by
  intro t ht r hr act
  obtain ⟨d, eq⟩ := all_decl r (group_sub ht hr)
  cases ((enabled_iff eq).mp act).2

theorem Before.forward {s : Step} {decls : Array Name} {ext : Name → Option Name}
    (old : Before s decls ext) {later : Step} (next : rank s < rank later)
    (owns : Name → Bool) (helper : Name → Name)
    (owner : ∀ t ∈ stages, ∀ r ∈ (rlCallSiteRewritesForStep t).toList,
      ∀ d, r.target = .declaration d → owns d = true → t = s) :
    Before later decls (fun d => if owns d then some (helper d) else ext d) := by
  intro t ht r hr act
  obtain ⟨d, eq⟩ := all_decl r (group_sub ht hr)
  rw [enabled_iff eq] at act
  by_cases yes : owns d = true
  · rw [owner t ht r hr d eq yes]; exact next
  apply Nat.lt_trans (old t ht r hr ((enabled_iff eq).mpr ⟨act.1, ?_⟩)) next
  simpa only [ite_eq_right yes] using act.2

theorem portion_nil {s t : Step} {decls : Array Name} {ext : Name → Option Name}
    (old : Before s decls ext) (ht : t ∈ stages) (le : rank s ≤ rank t) :
    portion decls ext t = #[] := by
  have empty : (rlCallSiteRewritesForStep t).toList.filter (enabled decls ext) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr act => Nat.not_lt_of_le le (old t ht r hr act))
  rw [portion, empty]
  rfl

end SiteTable

/-- The selected rewrite, or a call to the out-of-line helper. -/
def resolvedBody (d nm : Name) : List Instruction :=
  match SiteTable.lookup d with
  | some r => r.body
  | none => [.call (.declaration nm)]

def plan2ProbeLocals (decls : Array Name) (ext : Name → Option Name) : Array (FVarId × AbiKind) :=
  (SiteTable.stages.flatMap fun s => (SiteTable.portion decls ext s).toList).toArray

theorem plan2ProbeLocals_congr (decls : Array Name) (ext ext' : Name → Option Name)
    (eq : ∀ d ∈ decls.toList, CallTarget.declaration d ∈ SiteTable.all.toList.map (·.target) →
      ext d = ext' d) :
    plan2ProbeLocals decls ext = plan2ProbeLocals decls ext' := by
  unfold plan2ProbeLocals
  apply congrArg List.toArray
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  have same : (rlCallSiteRewritesForStep s).toList.filter (SiteTable.enabled decls ext) =
      (rlCallSiteRewritesForStep s).toList.filter (SiteTable.enabled decls ext') := by
    apply List.filter_congr
    intro r hr
    have h := SiteTable.group_sub hs hr
    obtain ⟨d, ht⟩ := SiteTable.all_decl _ h
    simp only [SiteTable.enabled, ht]
    cases hit : decls.contains d with
    | true => rw [eq d (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hit))
        (List.mem_map.mpr ⟨r, h, ht⟩)]
    | false => rfl
  simp only [SiteTable.portion, same]

theorem plan2ProbeLocals_empty (decls : Array Name) :
    plan2ProbeLocals decls (fun _ => none) = #[] := by
  apply Array.ext'
  rw [plan2ProbeLocals, List.toList_toArray]
  apply List.flatMap_eq_nil_iff.mpr
  intro s hs
  rw [SiteTable.portion_nil (SiteTable.Before.empty s decls) hs (Nat.le_refl _)]

namespace SiteTable

/-- Resolving one step leaves the already allocated portion intact.
Each later group is empty by the order invariant. -/
theorem append_portion {s : Step} {decls : Array Name} {ext ext' : Name → Option Name}
    (hs : s ∈ stages) (old : Before s decls ext)
    (same : ∀ t ∈ stages, t ≠ s → ∀ r ∈ (rlCallSiteRewritesForStep t).toList,
      enabled decls ext r = enabled decls ext' r) :
    plan2ProbeLocals decls ext' = plan2ProbeLocals decls ext ++ portion decls ext' s := by
  obtain ⟨pre, post, e⟩ := List.mem_iff_append.mp hs
  have ord := ordered
  rw [e, List.pairwise_append, List.pairwise_cons] at ord
  have unchanged (xs : List Step) (sub : xs ⊆ stages) (ne : ∀ t ∈ xs, t ≠ s) :
      xs.flatMap (fun t => (portion decls ext' t).toList) =
      xs.flatMap (fun t => (portion decls ext t).toList) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t ht
    have eq := List.filter_congr (same t (sub ht) (ne t ht))
    simp only [portion, eq]
  have preEq := unchanged pre (by rw [e]; exact List.subset_append_left _ _)
    (fun t ht => fun he => Nat.ne_of_lt (ord.2.2 t ht s List.mem_cons_self) (congrArg rank he))
  have sub : post ⊆ stages := by
    rw [e]; exact fun _ ht => List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  have postEq := unchanged post sub
    (fun t ht => fun he => Nat.ne_of_lt (ord.2.1.1 t ht) (congrArg rank he.symm))
  have postNil : post.flatMap (fun t => (portion decls ext t).toList) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro t ht
    rw [portion_nil old (sub ht) (Nat.le_of_lt (ord.2.1.1 t ht))]
  apply Array.ext'
  simp only [plan2ProbeLocals, Array.toList_append, List.toList_toArray, e, List.flatMap_append,
    List.flatMap_cons, preEq, postEq, postNil, portion_nil old hs (Nat.le_refl _),
    List.append_nil]

/-- Every stage is given its own local namespace. Multiple entries of a
single stage may share their typed temporaries. -/
def localsOf (s : Step) :=
  ((rlCallSiteRewritesForStep s).toList.flatMap (·.locals.toList)).map Prod.fst

private theorem separate :
    stages.all (fun s => stages.all (fun t => s == t ||
      (localsOf s).all (fun v => !(localsOf t).contains v))) = true := by
  decide +kernel

theorem portion_mem {decls : Array Name} {ext : Name → Option Name} {s : Step}
    (hs : s ∈ stages) {l : FVarId × AbiKind} (hl : l ∈ (portion decls ext s).toList) :
    l.1 ∈ localsOf s := by
  let rules := (rlCallSiteRewritesForStep s).toList.filter (enabled decls ext)
  have sub : rules.flatMap (·.locals.toList) ⊆ all.toList.flatMap (·.locals.toList) := by
    intro v hv
    obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr ⟨r, group_sub hs (List.mem_filter.mp hr).1, hm⟩
  have comp := compatible.subset sub
  obtain ⟨r, hr, hm⟩ := List.mem_flatMap.mp ((SiteLocals.mem_collect comp).mp hl)
  exact List.mem_map.mpr ⟨l, List.mem_flatMap.mpr ⟨r, (List.mem_filter.mp hr).1, hm⟩, rfl⟩

theorem fresh {s : Step} {decls : Array Name} {ext : Name → Option Name}
    (hs : s ∈ stages) (old : Before s decls ext)
    (r : Rewrite) (hr : r ∈ (rlCallSiteRewritesForStep s).toList)
    (l : FVarId × AbiKind) (hl : l ∈ r.locals.toList) :
    (plan2ProbeLocals decls ext).any (·.1 == l.1) = false := by
  have mem : l.1 ∈ localsOf s := List.mem_map.mpr ⟨l, List.mem_flatMap.mpr ⟨r, hr, hl⟩, rfl⟩
  rw [← Array.any_toList, List.any_eq_false, plan2ProbeLocals, List.toList_toArray]
  intro y hy he
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hy
  have h := List.all_eq_true.mp (List.all_eq_true.mp separate s hs) t ht
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · rw [portion_nil old hs (Nat.le_refl _)] at hm
    cases hm
  · have off := List.all_eq_true.mp h l.1 mem
    have hit := portion_mem ht hm
    rw [beq_iff_eq.mp he] at hit
    simp [hit] at off

end SiteTable

namespace ArrayCoverage

def active (ds : Array Name) (r : ResidentCallSite.Rewrite) : Bool :=
  match r.target with
  | .declaration n => ds.contains n
  | .runtime _ => false

end ArrayCoverage

namespace SiteTable

/-- All and only the inline targets of this stage belong to the family. -/
def covers (s : Step) (owns : Name → Bool) : Bool :=
  stages.all fun t => (rlCallSiteRewritesForStep t).all fun r =>
    match r.target with
    | .declaration d => owns d == (t == s)
    | .runtime _ => false

theorem covers_eq {s t : Step} {owns : Name → Bool}
    (own : covers s owns = true) (ht : t ∈ stages)
    {r : Rewrite} (hr : r ∈ (rlCallSiteRewritesForStep t).toList)
    {d : Name} (eq : r.target = .declaration d) : owns d = (t == s) := by
  have h := List.all_eq_true.mp own t ht
  rw [← Array.all_toList] at h
  have test := List.all_eq_true.mp h r hr
  rw [eq] at test
  exact beq_iff_eq.mp test

def selected (s : Step) (ds : Array Name) :=
  (rlCallSiteRewritesForStep s).filter (ArrayCoverage.active ds)

theorem reserve_portion {s : Step} {decls ds : Array Name} {ext : Name → Option Name}
    (hs : s ∈ stages) (old : Before s decls ext)
    (owns : Name → Bool) (helper : Name → Name) (matchesStep : covers s owns = true)
    (orig : ∀ d ∈ ds.toList, d ∈ decls.toList)
    (select : ∀ d ∈ decls.toList, owns d = true → d ∈ ds.toList) :
    plan2ProbeLocals decls (fun d => if owns d then some (helper d) else ext d) =
      plan2ProbeLocals decls ext ++ SiteLocals.collect ((selected s ds).toList.flatMap (·.locals.toList)) := by
  let next := fun d => if owns d then some (helper d) else ext d
  have same (t : Step) (ht : t ∈ stages) (ne : t ≠ s)
      (r : Rewrite) (hr : r ∈ (rlCallSiteRewritesForStep t).toList) :
      enabled decls ext r = enabled decls next r := by
    obtain ⟨d, e⟩ := all_decl r (group_sub ht hr)
    have h := covers_eq matchesStep ht hr e
    simp [enabled, e, next, h, ne]
  have selectedEq : (rlCallSiteRewritesForStep s).toList.filter (enabled decls next) =
      (selected s ds).toList := by
    rw [selected, Array.toList_filter]
    apply List.filter_congr
    intro r hr
    obtain ⟨d, e⟩ := all_decl r (group_sub hs hr)
    have h : owns d = true := (covers_eq matchesStep hs hr e).trans (beq_self_eq_true _)
    have iff : d ∈ decls ↔ d ∈ ds := by
      simpa using (show d ∈ decls.toList ↔ d ∈ ds.toList from ⟨fun h' => select d h' h, orig d⟩)
    simp [enabled, e, next, ArrayCoverage.active, h, iff]
  rw [append_portion hs old same, portion, selectedEq]

theorem selected_sub {s : Step} (hs : s ∈ stages) (ds : Array Name) :
    (selected s ds).toList ⊆ all.toList := by
  rw [selected, Array.toList_filter]
  exact fun _ h => group_sub hs (List.mem_filter.mp h).1

theorem selected_target {s : Step} (hs : s ∈ stages) {ds : Array Name} {r : Rewrite}
    (hr : r ∈ (selected s ds).toList) : ∃ d ∈ ds.toList, r.target = .declaration d := by
  obtain ⟨d, hd⟩ := all_decl r (selected_sub hs ds hr)
  rw [selected, Array.toList_filter, List.mem_filter, ArrayCoverage.active, hd] at hr
  exact ⟨d, Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hr.2), hd⟩

theorem grouped : all.toList = stages.flatMap (fun t => (rlCallSiteRewritesForStep t).toList) := rfl

theorem selected_sublist {s : Step} (hs : s ∈ stages) (ds : Array Name) :
    (selected s ds).toList.Sublist all.toList := by
  obtain ⟨pre, post, he⟩ := List.mem_iff_append.mp hs
  rw [grouped, he, List.flatMap_append, List.flatMap_cons, selected, Array.toList_filter]
  exact List.sublist_append_of_sublist_right (List.sublist_append_of_sublist_left List.filter_sublist)

theorem target_unique {r r' : Rewrite} (hr : r ∈ all.toList) (hr' : r' ∈ all.toList)
    (eq : r.target = r'.target) : r = r' := by
  have nd := distinct
  rw [List.map_cons, List.nodup_cons] at nd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr'
  have ij := (list_nodup_iff_getElem_inj _).mp nd.2 i j
    (by simpa using hi) (by simpa using hj) (by simpa using eq)
  subst j
  rfl

theorem selected_find {s : Step} {ds : Array Name} {d : Name}
    {owns : Name → Bool} (hs : s ∈ stages) (own : covers s owns = true)
    (hd : d ∈ ds.toList) (ho : owns d = true) :
    (selected s ds).find? (·.target == .declaration d) = lookup d := by
  cases h : (selected s ds).find? (·.target == .declaration d) with
  | none =>
    rw [← Array.find?_toList, List.find?_eq_none] at h
    cases e : lookup d with
    | none => rfl
    | some r =>
      obtain ⟨hr, ht⟩ := found e
      rw [grouped] at hr
      obtain ⟨t, hmem, hin⟩ := List.mem_flatMap.mp hr
      have et := beq_iff_eq.mp ((covers_eq own hmem hin ht).symm.trans ho)
      subst t
      have sel : r ∈ (selected s ds).toList := by
        rw [selected, Array.toList_filter, List.mem_filter]
        exact ⟨hin, by simp [ArrayCoverage.active, ht, Array.mem_toList_iff.mp hd]⟩
      exact False.elim (h r sel (beq_iff_eq.mpr ht))
  | some r =>
    rw [← Array.find?_toList] at h
    have hr := selected_sub hs ds (List.mem_of_find?_eq_some h)
    have ht := beq_iff_eq.mp (List.find?_some (p := fun x : Rewrite => x.target == .declaration d) h)
    cases e : lookup d with
    | none =>
      rw [lookup, ← Array.find?_toList, List.find?_eq_none] at e
      exact False.elim (e r hr (beq_iff_eq.mpr ht))
    | some r' =>
      obtain ⟨hr', ht'⟩ := found e
      exact congrArg some (target_unique hr hr' (ht.trans ht'.symm))

theorem selected_miss {s : Step} (hs : s ∈ stages) {ds : Array Name}
    {t : CallTarget} (absent : ∀ d ∈ ds.toList, t ≠ .declaration d) :
    (selected s ds).find? (·.target == t) = none := by
  rw [← Array.find?_toList, List.find?_eq_none]
  intro r hr eq
  obtain ⟨d, hd, ht⟩ := selected_target hs hr
  exact absent d hd ((beq_iff_eq.mp eq).symm.trans ht)

theorem fir_unchanged (rws : Array Rewrite) (sub : rws.toList ⊆ all.toList) (xs : List Instruction)
    (fir : callsAllFirInstr.callsAllFirList xs = true) :
    rcsRewriteInstrs rws xs = xs ∧
    ∀ r ∈ rws.toList, xs.any (rcsInstructionCalls r.target) = false := by
  induction hsz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
    subst hsz
    cases xs with
    | nil => exact ⟨by rw [rcsRewriteInstrs]; rfl, fun _ _ => rfl⟩
    | cons i rest =>
      rw [callsAllFirInstr.callsAllFirList, Bool.and_eq_true] at fir
      have tail := ih (sizeOf rest) (by simp +arith) rest fir.2 rfl
      have head : rcsRewriteInstr rws i = [i] ∧
          ∀ r ∈ rws.toList, rcsInstructionCalls r.target i = false := by
        have h := fir.1
        cases i with
        | call t =>
          have ne : ∀ r ∈ rws.toList, r.target ≠ t := by
            intro r hr he
            have neg : all.toList.all (fun r => !callsAllFirInstr (.call r.target)) = true := by
              decide +kernel
            have off := List.all_eq_true.mp neg r (sub hr)
            rw [he, h] at off; cases off
          have hn : rws.find? (·.target == t) = none := by
            rw [← Array.find?_toList, List.find?_eq_none]
            exact fun r hr he => ne r hr (beq_iff_eq.mp he)
          exact ⟨by simp [rcsRewriteInstr, hn], fun r hr => by simp [rcsInstructionCalls, Ne.symm (ne r hr)]⟩
        | block _ b | loop _ b =>
          rw [callsAllFirInstr] at h
          have hb := ih (sizeOf b) (by simp +arith) b h rfl
          exact ⟨by simp only [rcsRewriteInstr, hb.1], fun r hr => by rw [rcsInstructionCalls, hb.2 r hr]⟩
        | ifElse t e =>
          rw [callsAllFirInstr, Bool.and_eq_true] at h
          have ht := ih (sizeOf t) (by simp +arith) t h.1 rfl
          have he := ih (sizeOf e) (by simp +arith) e h.2 rfl
          exact ⟨by simp only [rcsRewriteInstr, ht.1, he.1],
            fun r hr => by simp [rcsInstructionCalls, ht.2 r hr, he.2 r hr]⟩
        | _ => simp only [rcsRewriteInstr, rcsInstructionCalls, implies_true, and_self]
      rw [rcsRewriteInstrs, List.flatMap_cons, ← rcsRewriteInstrs, head.1, tail.1]
      exact ⟨rfl, fun r hr => by rw [List.any_cons, head.2 r hr, tail.2 r hr]; rfl⟩

end SiteTable

end Fir.Compiler.LinkCoverageGeneral
