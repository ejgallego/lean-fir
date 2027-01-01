import Fir.Compiler.LinkCoverage.CoreSites

/-!
# How the local types used in support checks reach a scalar store
-/

namespace Fir.Compiler.LinkCoverageGeneral.CoreCoverage
open Lean Lean.Compiler Fir.LeanIR Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Symbol
open Fir.Compiler.Contract Fir.Compiler.GeneralCoverage Fir.Compiler.LinkCoverage Internal

open Lean Elab Command in
local elab "local_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.localKindsAgree_insert as insertAgree
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.localKindsAgree_joinParams as joinAgree
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.letValueKind_and_effective_of_supported as effective
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.collectEffectiveLocalKindUpdatesAlts_names_sublist as altSub

/-- Effective let types take precedence over their original declarations.
Join parameters have no updates and keep the original binding. -/
structure Bindings (globals raw updates : LocalKinds) : Prop where
  unique : (raw.map Prod.fst).Pairwise fun x y => x.name ≠ y.name
  updated : ∀ x k, (x,k) ∈ updates → findLocalKind? globals x = some k
  original : ∀ x k, (x,k) ∈ raw → (∀ u ∈ updates, u.fst.name ≠ x.name) →
    findLocalKind? globals x = some k

variable {globals i j u v : LocalKinds}

private theorem Bindings.split (h : Bindings globals (i ++ j) (u ++ v))
    (ui : (u.map Prod.fst).Sublist (i.map Prod.fst))
    (vj : (v.map Prod.fst).Sublist (j.map Prod.fst)) :
    Bindings globals i u ∧ Bindings globals j v := by
  obtain ⟨uniq,updated,original⟩ := h
  rw [List.map_append, List.pairwise_append] at uniq
  obtain ⟨a,b,cross⟩ := uniq
  constructor
  · refine ⟨a, fun x k m => updated x k (List.mem_append_left _ m), ?_⟩
    intro x k m avoid
    apply original x k (List.mem_append_left _ m)
    intro y my
    rcases List.mem_append.mp my with left | right
    · exact avoid y left
    · exact (cross x (List.mem_map.mpr ⟨_,m,rfl⟩) y.1
        (vj.mem (List.mem_map_of_mem right))).symm
  · refine ⟨b, fun x k m => updated x k (List.mem_append_right _ m), ?_⟩
    intro x k m avoid
    apply original x k (List.mem_append_right _ m)
    intro y my
    rcases List.mem_append.mp my with left | right
    · exact cross y.1 (ui.mem (List.mem_map_of_mem left)) x (List.mem_map.mpr ⟨_,m,rfl⟩)
    · exact avoid y right

def Locals (p : ImpureProgram) (globals : LocalKinds) (c : LCNF.Code .impure) : Prop :=
  ∃ raw updates, collectLocalKindInsertions c = .ok raw ∧
    collectEffectiveLocalKindUpdates p c = .ok updates ∧ Bindings globals raw updates

variable {p : ImpureProgram} {locals : LocalKinds} {c : LCNF.Code .impure}

theorem Locals.let_ {d : LCNF.LetDecl .impure} {k : AbiKind}
    (h : Locals p globals (.let d c)) (agree : LocalKindsAgree globals locals)
    (kind : supportedLetDeclKind? p locals d = some k) :
    Locals p globals c ∧ LocalKindsAgree globals (insertLocal locals d.fvarId k) := by
  obtain ⟨_,_,a,b,h⟩ := h
  obtain ⟨⟨t,raw⟩,eff⟩ := effective kind
  rw [collectLocalKindInsertions, raw] at a
  rw [collectEffectiveLocalKindUpdates, eff] at b
  simp only [Bind.bind, Except.bind] at a b
  cases hi : collectLocalKindInsertions c with
  | error _ => rw [hi] at a; cases a
  | ok ins =>
    rw [hi] at a
    cases a
    cases hu : collectEffectiveLocalKindUpdates p c with
    | error _ => rw [hu] at b; cases b
    | ok upd =>
      rw [hu] at b
      cases b
      have sub := collectEffectiveLocalKindUpdates_names_sublist p c ins upd hi hu
      have tails := Bindings.split (i := [(d.fvarId,t)]) (u := [(d.fvarId,k)]) h
        (List.Sublist.refl _) sub
      exact ⟨⟨_,_,hi,hu,tails.2⟩, insertAgree agree (h.updated _ _ List.mem_cons_self)⟩

theorem Locals.join {d : LCNF.FunDecl .impure} {body : LocalKinds}
    (h : Locals p globals (.jp d c)) (agree : LocalKindsAgree globals locals)
    (fold : d.params.foldlM (fun ls par => do
      let k ← joinParamAbiKind? d par
      some (insertLocal ls par.fvarId k)) locals = some body) :
    Locals p globals d.value ∧ Locals p globals c ∧ LocalKindsAgree globals body := by
  obtain ⟨_,_,a,b,h⟩ := h
  rw [collectLocalKindInsertions] at a
  obtain ⟨ps,hp,a⟩ := bindSuccess a
  obtain ⟨bi,ai,a⟩ := bindSuccess a
  obtain ⟨ci,ac,a⟩ := bindSuccess a
  cases a
  rw [collectEffectiveLocalKindUpdates] at b
  obtain ⟨bu,ub,b⟩ := bindSuccess b
  obtain ⟨cu,uc,b⟩ := bindSuccess b
  cases b
  rw [List.append_assoc] at h
  have B := collectEffectiveLocalKindUpdates_names_sublist p d.value bi bu ai ub
  have C := collectEffectiveLocalKindUpdates_names_sublist p c ci cu ac uc
  have sub : ((bu ++ cu).map Prod.fst).Sublist ((bi ++ ci).map Prod.fst) := by
    rw [List.map_append, List.map_append]
    exact B.append C
  have cut := Bindings.split (u := []) (v := bu ++ cu) h (List.nil_sublist _) sub
  have halves := cut.2.split B C
  rw [← Array.foldlM_toList] at fold
  exact ⟨⟨_,_,ai,ub,halves.1⟩,⟨_,_,ac,uc,halves.2⟩,
    joinAgree agree fold hp (fun x k hx => cut.1.original x k hx (by simp))⟩

theorem Locals.cases_ {cs : LCNF.Cases .impure} (h : Locals p globals (.cases cs)) :
    ∀ a ∈ cs.alts.toList, Locals p globals a.getCode := by
  obtain ⟨i,u,raw,upd,bound⟩ := h
  rw [collectLocalKindInsertions] at raw
  rw [collectEffectiveLocalKindUpdates] at upd
  generalize cs.alts.toList = alts at raw upd ⊢
  induction alts generalizing i u with
  | nil => simp
  | cons a rest ih =>
    rw [collectLocalKindInsertionsAlts] at raw
    obtain ⟨ai,h1,raw⟩ := bindSuccess raw
    obtain ⟨bi,h2,raw⟩ := bindSuccess raw
    cases raw
    rw [collectEffectiveLocalKindUpdatesAlts] at upd
    obtain ⟨au,h3,upd⟩ := bindSuccess upd
    obtain ⟨bu,h4,upd⟩ := bindSuccess upd
    cases upd
    have parts := bound.split (collectEffectiveLocalKindUpdates_names_sublist p _ _ _ h1 h3)
      (altSub p rest _ _ h2 h4)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact ⟨ai,au,h1,h3,parts.1⟩
    · exact ih bi bu parts.2 h2 h4 x m

local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.declHygienic_to_binderNamesUnique as hygienic
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.binderNamesUnique_split_append as splitHyg
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.addDeclarationParams_of_supported as addParams
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.declLocalKinds_of_refined as declLocals
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.findLocalKind?_append as findAppend
local_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.findLocalKind?_reverse_of_names_nodup as findReverse

/-- Recover both the supported local environment and the one passed to the
compiler from a successfully lowered declaration. -/
theorem declaration {d : LCNF.Decl .impure} {fn : Function} {cached : Array Name}
    (value : d.value = .code c) (sup : supportedDecl p d = true)
    (low : lowerDeclWithClosureCandidates p cached none d = .ok (some fn)) :
    ∃ globals params, globals? p d = some globals ∧
      supportedCode p params (effectiveDeclarationResultKind? d) c = true ∧
      Locals p globals c ∧ LocalKindsAgree globals params ∧
      compileCode (Fir.Wasm.Context.mk p globals [] cached none) c = .ok fn.body := by
  simp only [supportedDecl, Bool.and_eq_true] at sup
  obtain ⟨hp,hc,disj⟩ := splitHyg (hygienic value sup.1)
  have body := sup.2.2
  cases hParams : addSupportedDeclarationParams? p d with
  | none => simp [hParams] at body
  | some params =>
    simp only [hParams, value] at body
    obtain ⟨add,⟨_,_,names,_⟩,_⟩ := addParams hParams hp
    obtain ⟨⟨i,raw⟩,⟨u,upd⟩⟩ :=
      collectLocals_and_effective_of_supported p [] params (effectiveDeclarationResultKind? d) [] [] c body
    let collected := applyLocalKindInsertions [] i
    let refined := applyEffectiveLocalKindUpdates collected u
    let globals := params.reverse ++ refined.reverse
    have co : collectLocals [] c = .ok collected := by
      simp [collectLocals, raw, Bind.bind, Except.bind, pure, Except.pure, collected]
    have re : refineNamedCallLocalKinds p collected c = .ok refined := by
      simp [refineNamedCallLocalKinds, upd, Bind.bind, Except.bind, pure, Except.pure, refined]
    have ids : params.reverse.map Prod.fst = ImpureHygiene.paramIds d.params := by
      simpa [ImpureHygiene.paramIds] using names
    have cross : ∀ row ∈ params, ∀ b ∈ ImpureHygiene.codeBinders c, row.fst.name ≠ b.name := by
      intro row mem b mb
      apply disj row.fst _ b mb
      rw [← ids]
      exact List.mem_map.mpr ⟨row,List.mem_reverse.mpr mem,rfl⟩
    have nd : (params.map fun row => row.fst.name).Nodup := by
      have h := List.Pairwise.map (fun x : FVarId => x.name) (fun _ _ h => h) hp
      rw [← ids, List.map_map, List.map_reverse] at h
      exact List.pairwise_reverse.mp (h.imp fun ne => ne.symm)
    have agree : LocalKindsAgree globals params := by
      intro x k m
      rw [findAppend, findReverse params x nd, m]
    have ⟨up,orig⟩ := declLocals params collected refined c i u raw upd rfl rfl cross hc
    have uq := List.Pairwise.sublist (collectLocalKindInsertions_names_sublist c i raw) hc
    have domain : globals? p d = some globals := by
      simp only [globals?, value, hParams, Bind.bind, Option.bind, co, re, Except.toOption, pure, globals]
    refine ⟨globals,params,domain,body,⟨i,u,raw,upd,uq,up,orig⟩,agree,?_⟩
    unfold lowerDeclWithClosureCandidates at low
    simp only [value, add, co, re, Bind.bind, Except.bind] at low
    cases compiled : compileCode (Fir.Wasm.Context.mk p globals [] cached none) c with
    | error _ => unfold globals at compiled; rw [compiled] at low; cases low
    | ok xs =>
      unfold globals at compiled
      rw [compiled] at low
      dsimp only at low
      split at low
      · cases low; rfl
      · split at low <;> cases low
        rfl

end Fir.Compiler.LinkCoverageGeneral.CoreCoverage
