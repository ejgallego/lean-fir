module

public import Fir.LeanIR.Spec.Ownership.Pass
public import Fir.LeanIR.Spec.Ownership.Constants

/-! ## Constants that a join borrows

A constant is a cell that is never freed. It has as many shares as the checker asks for. When a jump lends it to a join,
its shares would stay behind and the parameter would need an owner. So the parameter becomes an owner with spare shares. -/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}
  {Φ : Facts} {Γ : Context} {result : ImpureType} {base : List Location} {γ : Locals a}

/-- Give the innermost binding of each name spare shares. -/
def boost : List FVarId → Context → Context
  | _, [] => []
  | xs, b :: Γ => (if xs.contains b.name && b.role == .own 0 then {b with role := .own plenty} else b) ::
      boost (xs.filter (· != b.name)) Γ

theorem boost_models {Big : Location → Prop} {xs : List FVarId} (model : Models base Γ γ)
    (big : ∀ x ∈ xs, ∀ v, (env γ).lookup x = some v → ∀ l, v.loc? = some l → Big l) :
    ∃ δ, Models base (boost xs Γ) δ ∧ env δ = env γ ∧ holes δ = holes γ ∧
      (∀ frame, (locals δ frame).borrowed = (locals γ frame).borrowed) ∧ ∀ frame l,
        (locals γ frame).owned.count l ≤ (locals δ frame).owned.count l ∧
        ((locals δ frame).owned.count l = (locals γ frame).owned.count l ∨ Big l) := by
  induction model generalizing xs with
  | nil => exact ⟨[],.nil,rfl,rfl,fun _ => rfl,fun _ _ => ⟨Nat.le_refl _,.inl rfl⟩⟩
  | @cons x v t r Γ γ ty grant model ih =>
    obtain ⟨δ,post,same,still,loans,count⟩ := ih (xs := xs.filter (· != x)) fun y mem w look l e => by
      obtain ⟨mem,ne⟩ := List.mem_filter.mp mem
      exact big y mem w ((lookup_ne (by simpa using ne)).trans look) l e
    by_cases hit : (xs.contains x && r == .own 0) = true
    · obtain ⟨mem,zero⟩ := Bool.and_eq_true_iff.mp hit
      obtain rfl : r = .own 0 := by simpa using zero
      refine ⟨⟨x,v,.own plenty⟩ :: δ,by rw [boost,ite_eq_left hit]; exact .cons ty trivial post,congrArg ((x,v) :: ·) same,
        by funext i j; exact congrFun (congrFun still i) j,fun frame => by cases e : v.loc? <;> simp [locals,e,loans],
        fun frame l => ?_⟩
      have := count frame l
      cases e : v.loc? with
      | none => simpa [locals,e] using this
      | some i =>
        by_cases eq : i = l
        · subst i
          refine ⟨by simp [locals,e,List.count_append]; omega,.inr ?_⟩
          exact big x (by simpa using mem) v (by simp [env]) l e
        · simpa [locals,e,List.count_append,List.count_replicate,eq] using this
    · refine ⟨⟨x,v,r⟩ :: δ,by rw [boost,ite_eq_right hit]; exact .cons ty grant post,congrArg ((x,v) :: ·) same,
        by funext i j; exact congrArg (_ || ·) (congrFun (congrFun still i) j),
        fun frame => by cases r <;> cases e : v.loc? <;> simp [locals,e,loans],fun frame l => ?_⟩
      have := count frame l
      cases r <;> cases e : v.loc? <;> simp [locals,e,List.count_append,List.count_cons] <;> omega

/-- A jump whose join only borrows a constant. The parameter gets a share of it, and as many more as it wants. -/
theorem jumpConstant {j : FVarId} {d : LCNF.FunDecl .impure} {n : Nat} {L : Sites} {args : Array Arg} {Δ Δ' Θ : Context}
    {Ψ : Facts} {xs : List FVarId} {big : FVarId → Bool} (soft : tier = true) (ok : Spare Γ Δ) (firm : steady Φ Δ)
    (ev : site j J = some (d,n,L)) {ps : List Param}
    (params : ps = takeParams big (specializeParams d.params.toList args.toList) args.toList)
    (arg : arguments Δ (callSignature tier ps) args.toList = some Δ')
    (lent : held Δ' ps args.toList) (drop : spent (Δ'.take (Δ'.length - n)))
    (ctx : Θ = parameters ps (Δ'.drop (Δ'.length - n)))
    (after : Ψ = jumpFacts ((Δ'.take (Δ'.length - n)).map (·.name)) ps args.toList Φ) (steadies : steady Ψ Θ)
    (once : distinct (ps.map (·.fvarId)))
    (many : ∀ x ∈ xs, ∃ y q t s, (y,q) ∈ passes ps args.toList ∧ q.fvarId = x ∧ roleOf y Γ = some (t,.own s) ∧ maxExactRC ≤ s)
    (tail : Body R m result (boost xs Θ) d.value L Ψ) : Body R m result Γ (.jmp j args) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨δ,post,same,still,sub,loans,count⟩ := ok.models here.model
  have names := here.names.trans same.symm
  obtain ⟨inputs,step⟩ := jumpStep (Φ := Φ) (rt := rt) ev arg lent drop ctx after steadies
    (fun h => by
      subst params
      obtain ⟨one,two⟩ := specialize_sound (takeParams_inputs.mp h)
      exact ⟨one,two.trans ((takeParams_ids big _ _).2 _).symm⟩)
    (fun pass bad => by
      subst params
      exact specialize_mismatch (takeParams_passed pass).choose_spec (takeParams_mismatch bad)) stack post names here.res here.joins
  rcases step with ⟨soft,guard,stop⟩ | ⟨out,scope,vs,act,⟨b,scopeEnv⟩,stillOut,go,rule⟩
  · exact readyWith ⟨inputs,fun _ p => stopped soft guard fun o next => stop o next p⟩
  apply readyWith
  refine ⟨inputs,fun pre p => ?_⟩
  have next := here.spend stack pre.heap post same still sub firm here.kept
  have shares : SameShares rt.heap (codeRoots m fr (γ ++ σ) base).shares
      (codeRoots m fr (δ ++ σ) base).shares := by
    intro l
    have total : ∀ γ : Locals a, (codeRoots m fr (γ ++ σ) base).shares l =
        hold.count l + (locals γ (locals σ base).owned).owned.count l := by
      intro γ; simp [Roots.shares,stack.owners,List.count_append]
    rcases count l with eq | many
    · left; rw [total,total,eq]
    · right
      exact spare_shared pre.heap.maintained.account (by
        show maxExactRC < (codeRoots m fr (γ ++ σ) base).shares l
        rw [total]; omega)
  have pre' : Owned m ⟨.code sc (.jmp j args),fr,rt⟩ (δ ++ σ) (holes (δ ++ σ)) base := by
    rw [holes_under still]
    have mine := pre.heap.maintained.relabel shares
    exact ⟨stack.align next.names,mine.ownership
      (pre.heap.permissions.relabel shares mine
        (stack.lenderLive (γ := δ ++ σ) (by rw [holes_under still]; exact mine) here.kept next.loans) fun i mem => by
        change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
        rw [stack.lenders] at mem ⊢; rwa [loans] at mem) pre.heap.global⟩
  obtain ⟨plain,there⟩ := rule pre'.heap stack next
  let Big : Location → Prop := fun l => ∃ c, rt.heap[l]? = some c ∧ c.live ∧ (c.persistent ∨ c.frozen)
  obtain ⟨out',model',env',holes',loans',counts⟩ := boost_models (Big := Big) (xs := xs) there.model fun x mem v look l e => by
    obtain ⟨y,q,t,s,pass,rfl,role,wide⟩ := many x mem
    obtain ⟨w,at_,to⟩ := passed_lookup (b := b) act pass
    rw [← there.names,scopeEnv,to once] at look; cases look
    obtain ⟨u,_,get,_,_,focus,_⟩ := here.model.focus role
    rw [here.names,get] at at_; cases at_
    refine spare_shared pre.heap.maintained.account (Nat.lt_of_lt_of_le ?_
      (Nat.le_of_eq (show hold.count l + (locals γ (locals σ base).owned).owned.count l =
        (codeRoots m fr (γ ++ σ) base).shares l by simp [Roots.shares,stack.owners,List.count_append])))
    have := focus.count (locals σ base).owned l
    rw [ite_eq_left (show pointsTo _ l from e)] at this
    simp only [Role.shares] at this
    omega
  have there' : Here L result Ψ F base σ rt.heap scope (boost xs Θ) out' G :=
    ⟨model',there.names.trans env'.symm,there.res,there.joins,there.more,there.kept,there.facts,fun i mem => by
      rw [holes_under holes']
      rw [(splitRoots _ _ _).2,loans',← (splitRoots _ _ _).2] at mem
      refine (there.loans i mem).mono (fun _ h => h) fun l own => ?_
      rw [(splitRoots _ _ _).1] at own ⊢
      exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr own) (counts _ l).1)⟩
  refine ⟨cut (out' ++ σ),.inr ⟨soft,.of_code nofun,fun o adm wf => ⟨fun t e => ?_,fun tr bad => ?_⟩⟩,fun o _ t e => ?_⟩
  · have run := plain.progress (policy := p) wf adm pre'
    rw [go] at e; cases e
    cases run with
    | done stop => rw [go] at stop; contradiction
    | more act paid done =>
      rw [go] at act; cases act
      refine ⟨stack.align there'.names,?_⟩
      obtain ⟨⟨u,v,r,s,enter,move,leave⟩,rights⟩ := paid
      have again : SameShares rt.heap (codeRoots m fr (out ++ σ) base).shares (codeRoots m fr (out' ++ σ) base).shares := by
        intro l
        have total : ∀ γ : Locals a, (codeRoots m fr (γ ++ σ) base).shares l =
            hold.count l + (locals γ (locals σ base).owned).owned.count l := by
          intro γ; simp [Roots.shares,stack.owners,List.count_append]
        exact (counts (locals σ base).owned l).2.imp (fun eq => by rw [total,total,eq]) id
      change Ghost _ (holes (δ ++ σ)) _ _ _ at enter
      rw [holes_under still] at enter
      have mine := done.heap.maintained.relabel again
      refine ⟨⟨u,v,r,s,.trans (.rebind shares) enter,move,?_⟩,?_⟩
      · change Ghost _ _ _ (holes (out' ++ σ)) _
        rw [holes_under holes']
        exact .trans leave (.rebind again)
      · change Permissions _ (holes (out' ++ σ)) _
        rw [holes_under holes']
        exact done.heap.permissions.relabel again mine
          (stack.lenderLive (γ := out' ++ σ) (by rw [holes_under holes']; exact mine) there.kept there'.loans) fun i mem => by
          change i ∈ (codeRoots m fr (out ++ σ) base).borrowed
          change i ∈ (codeRoots m fr (out' ++ σ) base).borrowed at mem
          rw [stack.lenders] at mem ⊢; rwa [loans'] at mem
  · rw [go] at bad; cases bad
  · rw [go] at e; cases e
    exact tail stack cont rt scope out' G there'

end Fir.LeanIR.Spec.RC
