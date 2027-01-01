import Fir.Compiler.LinkCoverage.ExternalFamilyBase

/-!
# Installing a family with inline replacements on the linker probe

Each selected rule is checked against the actual import signature. Skeletons
and existing helpers are left alone. Every unresolved call lives in its own
probe block, so it cannot produce a result-local assignment, even after
the previous stages introduced temporary locals in other blocks.
-/

namespace Fir.Compiler.LinkCoverageGeneral
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.LinkCoverage Internal

namespace InlineFamily

open SiteTable (Before Rewrite Step selected)

structure Pending (s : Step) (owns : Name → Bool) (ds decls : Array Name)
    (ext : Name → Option Name) : Prop where
  stage : s ∈ SiteTable.stages
  before : Before s decls ext
  matchesStep : SiteTable.covers s owns = true
  owned : ∀ d ∈ ds.toList, owns d = true
  first : ∀ d ∈ ds.toList, d ∈ decls.toList ∧ ext d = none
  select : ∀ d ∈ decls.toList, owns d = true → d ∈ ds.toList
  external : ∀ d ∈ ds.toList, isFirSimpleName d = false

def resolve (owns : Name → Bool) (helper : Name → Name) (ext : Name → Option Name) (d : Name) :=
  if owns d then some (helper d) else ext d

def rename (ds : Array Name) (helper : Name → Name) (n : Name) :=
  if ds.contains n then helper n else n

def localRewrite (rws : Array Rewrite) (f : Function) : Function :=
  { f with
    body := rcsRewriteInstrs rws f.body
    locals := f.locals ++ SiteLocals.collect (rws.toList.flatMap (requestedLocals f)) }

def replace (ds : Array Name) (helper : Name → Name) (f : Function) : Function :=
  { f with body := f.body.map (Instruction.mapCalls (rename ds helper) (fun _ => none)) }

variable {s : Step} {owns : Name → Bool} {ds decls : Array Name} {ext : Name → Option Name}
  {ops : Array RuntimeOp} {rt : RuntimeOp → Option Name}

theorem Pending.fix (p : Pending s owns ds decls ext) (helper : Name → Name)
    (n : Name) (h : isFirSimpleName n = true) : rename ds helper n = n := by
  unfold rename
  split
  · rename_i hn
    rw [p.external n (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hn))] at h
    cases h
  · rfl

theorem Pending.uses (p : Pending s owns ds decls ext)
    (r : Rewrite) (hr : r ∈ (selected s ds).toList) :
    (plan2ExtProbe ops decls rt ext).body.any (rcsInstructionCalls r.target) = true := by
  obtain ⟨d, hd, ht⟩ := SiteTable.selected_target p.stage hr
  obtain ⟨inOrig, unresolved⟩ := p.first d hd
  let ts := ops.toList.map CallTarget.runtime ++ decls.toList.map CallTarget.declaration
  have h : CallTarget.declaration d ∈ ts := List.mem_append_right _ (List.mem_map.mpr ⟨d, inOrig, rfl⟩)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  have hz : (CallTarget.declaration d, i) ∈ ts.zipIdx := by
    refine List.mem_iff_getElem.mpr ⟨i, by simpa using hi, ?_⟩
    simp [he]
  rw [ht]
  apply List.any_eq_true.mpr
  refine ⟨_, List.mem_map.mpr ⟨(.declaration d, i), hz, rfl⟩, ?_⟩
  simp [rcsInstructionCalls, plan2Block, unresolved]

theorem Pending.temporaries (p : Pending s owns ds decls ext) (helper : Name → Name) :
    (localRewrite (selected s ds) (plan2ExtProbe ops decls rt ext)).locals =
      plan2ProbeLocals decls (resolve owns helper ext) := by
  have used : (selected s ds).toList.flatMap (requestedLocals (plan2ExtProbe ops decls rt ext)) =
      (selected s ds).toList.flatMap (fun r => r.locals.toList) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r hr
    simp [requestedLocals, p.uses (ops := ops) (rt := rt) r hr]
  change plan2ProbeLocals decls ext ++ SiteLocals.collect ((selected s ds).toList.flatMap
    (requestedLocals (plan2ExtProbe ops decls rt ext))) = _
  rw [used]
  exact (SiteTable.reserve_portion p.stage p.before owns helper p.matchesStep
    (fun d hd => (p.first d hd).1) p.select).symm

theorem Pending.noRefinement (p : Pending s owns ds decls ext) :
    NumericRefinement.NoChange (selected s ds) (plan2ExtProbe ops decls rt ext) := by
  right
  intro r hr ref _ locals facts
  apply NumericRefinement.no_results_blocks
  intro i hi
  obtain ⟨⟨t, k⟩, _, rfl⟩ := List.mem_map.mp hi
  refine ⟨_, _, rfl, ?_⟩
  cases t with
  | runtime op => exact .inl ⟨_, rfl⟩
  | declaration d =>
    change (∃ dest, plan2Block rt ext (.declaration d) = [.call dest]) ∨ _
    simp only [plan2Block]
    cases ext d with
    | none => exact .inl ⟨_, rfl⟩
    | some nm =>
      simp only [resolvedBody]
      cases he : SiteTable.lookup d with
      | none => exact .inl ⟨_, rfl⟩
      | some r' =>
        have safe := (SiteTable.rewrite_safe _ (SiteTable.found he).1).2
        exact .inr ((SiteTable.fir_unchanged _ (SiteTable.selected_sub p.stage ds)
          _ safe).2 r (Array.mem_toList_iff.mpr hr))

theorem Pending.block (p : Pending s owns ds decls ext) (helper : Name → Name)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true)
    (t : CallTarget) (orig : ∀ d, t = .declaration d → d ∈ decls.toList) :
    (rcsRewriteInstrs (selected s ds) (plan2Block rt ext t)).map
      (Instruction.mapCalls (rename ds helper) (fun _ => none)) =
      plan2Block rt (resolve owns helper ext) t := by
  have stay (xs : List Instruction) (nr : ∀ i ∈ xs, NoRuntimeOpInstr i)
      (cf : callsAllFirInstr.callsAllFirList xs = true) :
      (rcsRewriteInstrs (selected s ds) xs).map
        (Instruction.mapCalls (rename ds helper) (fun _ => none)) = xs := by
    rw [(SiteTable.fir_unchanged _ (SiteTable.selected_sub p.stage ds) _ cf).1]
    exact mapCalls_id_of_callsAllFir _ _ (p.fix helper) _ cf nr
  cases t with
  | runtime op =>
    rw [plan2Block, plan2Block]
    cases he : rt op with
    | some nm =>
      apply stay
      · simp [NoRuntimeOpInstr]
      · simp [callsAllFirInstr.callsAllFirList, callsAllFirInstr, rtFir _ _ he]
    | none =>
      have miss := SiteTable.selected_miss p.stage (ds := ds) (t := .runtime op) (by simp)
      simp [rcsRewriteInstrs, rcsRewriteInstr, miss, Instruction.mapCalls]
  | declaration d =>
    have hd := orig d rfl
    by_cases h : owns d = true
    · have hds := p.select d hd h
      simp only [plan2Block, resolve, h, ↓reduceIte, (p.first d hds).2, rcsRewriteInstrs,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, rcsRewriteInstr,
        SiteTable.selected_find p.stage p.matchesStep hds h, resolvedBody]
      cases he : SiteTable.lookup d with
      | none => simp [Instruction.mapCalls, rename, Array.mem_toList_iff.mp hds]
      | some r =>
        obtain ⟨nr, cf⟩ := SiteTable.rewrite_safe _ (SiteTable.found he).1
        exact mapCalls_id_of_callsAllFir _ _ (p.fix helper) _ cf nr
    · have absent : d ∉ ds.toList := fun hd => h (p.owned d hd)
      have miss := SiteTable.selected_miss p.stage (ds := ds) (t := .declaration d)
        (by intro n hn eq; cases eq; exact absent hn)
      simp only [plan2Block, resolve, ite_eq_right h]
      cases he : ext d with
      | none => simp [rcsRewriteInstrs, rcsRewriteInstr, miss, Instruction.mapCalls, rename,
          show d ∉ ds by simpa using absent]
      | some nm =>
        apply stay _ (resolvedBody_nr _ _)
        unfold resolvedBody
        split
        · rename_i r hr
          exact (SiteTable.rewrite_safe r (SiteTable.found hr).1).2
        · simp [callsAllFirInstr.callsAllFirList, callsAllFirInstr, extFir _ _ he]

theorem Pending.probe (p : Pending s owns ds decls ext) (helper : Name → Name)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true) :
    replace ds helper (localRewrite (selected s ds) (plan2ExtProbe ops decls rt ext)) =
      plan2ExtProbe ops decls rt (resolve owns helper ext) := by
  let map := Instruction.mapCalls (rename ds helper) (fun _ => none)
  have body : ((localRewrite (selected s ds) (plan2ExtProbe ops decls rt ext)).body.map map) =
      (plan2ExtProbe ops decls rt (resolve owns helper ext)).body := by
    let ts := ops.toList.map CallTarget.runtime ++ decls.toList.map CallTarget.declaration
    have fold : ∀ ps : List (CallTarget × Nat), (∀ pair ∈ ps, pair.1 ∈ ts) →
        (rcsRewriteInstrs (selected s ds) (ps.map fun pair =>
          .block (rlRewriteProbeLabel pair.2) (plan2Block rt ext pair.1))).map map =
        ps.map fun pair => .block (rlRewriteProbeLabel pair.2)
          (plan2Block rt (resolve owns helper ext) pair.1) := by
      intro ps
      induction ps with
      | nil => intro _; rw [rcsRewriteInstrs]; rfl
      | cons pair ps ih =>
        intro sub
        have eq := p.block helper rtFir extFir pair.1 (by
          intro d h; have hd := sub pair List.mem_cons_self; rw [h] at hd; simpa [ts] using hd)
        rw [List.map_cons, rcsRewriteInstrs, List.flatMap_cons, ← rcsRewriteInstrs,
          rcsRewriteInstr, List.singleton_append, List.map_cons, List.map_cons,
          ih (fun q hq => sub q (List.mem_cons_of_mem _ hq))]
        change (Instruction.mapCalls _ _ (.block _ _) :: _) = _
        rw [Instruction.mapCalls, eq]
    exact fold ts.zipIdx (fun pair h => mem_fst_of_mem_zipIdx h)
  have loc := p.temporaries (ops := ops) (rt := rt) helper
  dsimp only [replace, map] at body ⊢
  rw [body]
  simp only [localRewrite, plan2ExtProbe] at loc ⊢
  rw [loc]

theorem Pending.stay (p : Pending s owns ds decls ext) (helper : Name → Name)
    (f : Function) (nr : ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (cf : callsAllFirInstr.callsAllFirList f.body = true) :
    replace ds helper (localRewrite (selected s ds) f) = f := by
  obtain ⟨eq, off⟩ := SiteTable.fir_unchanged _ (SiteTable.selected_sub p.stage ds) _ cf
  have empty : (selected s ds).toList.flatMap (requestedLocals f) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro r hr
    simp [requestedLocals, off r hr]
  simp only [replace, localRewrite, eq, empty,
    mapCalls_id_of_callsAllFir _ _ (p.fix helper) _ cf nr]
  simp [SiteLocals.collect]

theorem Pending.run (p : Pending s owns ds decls ext) (helper : Name → Name)
    (m : Fir.Wasm.Module) (sk pre : Array Function)
    (shape : m.functions = sk ++ #[plan2ExtProbe ops decls rt ext] ++ pre)
    (empty : ∀ f ∈ sk.toList, f.body = [])
    (nr : ∀ f ∈ pre.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (cf : ∀ f ∈ pre.toList, callsAllFirInstr.callsAllFirList f.body = true)
    (rtFir : ∀ op nm, rt op = some nm → isFirSimpleName nm = true)
    (extFir : ∀ d nm, ext d = some nm → isFirSimpleName nm = true)
    (sig : ∀ r ∈ (selected s ds).toList, m.callSignature? r.target = some r.signature) :
    ∃ callers, ResidentCallSite.rewriteModuleFunctions (selected s ds) m = .ok callers ∧
      callers.map (replace ds helper) = sk ++ #[plan2ExtProbe ops decls rt (resolve owns helper ext)] ++ pre := by
  let rws := selected s ds
  let probe := plan2ExtProbe ops decls rt ext
  have valid := SiteTable.validate m rws (.cons _ (SiteTable.selected_sublist p.stage ds)) sig
  have splitFns : ∀ f ∈ m.functions.toList,
      f = probe ∨ callsAllFirInstr.callsAllFirList f.body = true := by
    intro f hf
    rw [shape, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append] at hf
    rcases hf with (h | h) | h
    · right; rw [empty f h]; rfl
    · exact .inl (List.mem_singleton.mp h)
    · exact .inr (cf _ h)
  have run (f : Function) (hf : f ∈ m.functions.toList) :
      rcsRewriteFn rws f = .ok (localRewrite rws f) := by
    have fixed : ResidentCallSite.refineFunctionLocals rws f = f := by
      rcases splitFns f hf with eq | fir
      · rw [eq]
        exact NumericRefinement.unchanged _ _ p.noRefinement
      · apply NumericRefinement.inactive
        exact .inr (fun r hr _ => (SiteTable.fir_unchanged _ (SiteTable.selected_sub p.stage ds)
          _ fir).2 r (Array.mem_toList_iff.mpr hr))
    have reserved := SiteLocals.reserve rws f
      (SiteTable.requested_compatible f _ (SiteTable.selected_sub p.stage ds)) (by
        intro r hr used l hl
        rcases splitFns _ hf with eq | fir
        · rw [eq]
          exact ⟨by simp [probe, plan2ExtProbe], SiteTable.fresh p.stage p.before _ (Array.mem_toList_iff.mpr
            (Array.mem_filter.mp (Array.mem_toList_iff.mp hr)).1) _ hl⟩
        · rw [(SiteTable.fir_unchanged _ (SiteTable.selected_sub p.stage ds) _ fir).2 r hr] at used
          cases used)
    unfold rcsRewriteFn
    dsimp only
    rw [fixed, reserved]
    rfl
  refine ⟨m.functions.map (localRewrite rws), ?_, ?_⟩
  · unfold ResidentCallSite.rewriteModuleFunctions
    rw [valid]
    simp only [Bind.bind, Except.bind]
    apply array_mapM_eq_ok_of_forall _ _ _ (by simp)
    intro i hi _
    rw [Array.getElem_map]
    exact run _ (Array.getElem_mem_toList hi)
  · have stay (a : Array Function) (no : ∀ f ∈ a.toList, ∀ i ∈ f.body, NoRuntimeOpInstr i)
        (fir : ∀ f ∈ a.toList, callsAllFirInstr.callsAllFirList f.body = true) :
        (a.map (localRewrite rws)).map (replace ds helper) = a := by
      apply Array.ext'
      rw [Array.toList_map, Array.toList_map, List.map_map]
      exact (List.map_congr_left (g := id) (fun f hf =>
        p.stay helper f (no f hf) (fir f hf))).trans (List.map_id _)
    rw [shape, Array.map_append, Array.map_append, Array.map_append, Array.map_append,
      stay pre nr cf, stay sk (by intro f hf; rw [empty f hf]; simp) (by intro f hf; rw [empty f hf]; rfl)]
    rw [Array.map_singleton, Array.map_singleton, p.probe helper rtFir extFir]

end InlineFamily

end Fir.Compiler.LinkCoverageGeneral
