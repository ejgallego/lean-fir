import Fir.LeanIR.Spec.OwnershipRead

/-! Ground and cached data in nonempty stacks. A hit is permanent even
if the initial cache supplies a value of the wrong representation. The
bind frame checks that representation before making the value available. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}
  {Γ : Context} {result t u : ImpureType} {k : Code} {d : Decl} {f : Name}
  {rt : Runtime a} {sc : Scope a} {fr : List (Frame a)} {v : Value a}
  {base : List Location} {γ σ : Locals a} {s next : State a} {c dst : Cut a}
  {p : ExclusivityPolicy a}

/-- Deterministic internal instructions choose the same annotation before
any reply. The ownership theorem uses the actual machine transition. -/
theorem advanceTo (soft : tier = true)
    (act : ∀ o, step m p o s = .inr next) (al : Aligned dst.vars next.control next.frames)
    (use : StepUse m s next c.slots dst.slots (locals c.vars base) (locals dst.vars base))
    (tail : Ready R m base next dst) :
    ∃ out, Permitted tier m base p s c out ∧ ∀ o, ExternalOracle.Admissible m o →
      ∀ st, step m p o s = .inr st → Ready R m base st out := by
  refine ⟨dst,.inr ⟨soft,.of_step act,fun o _ _ => ⟨?_,fun _ e => by rw [act] at e; contradiction⟩⟩,?_⟩
  · intro st e; rw [act] at e; cases e; exact ⟨al,use⟩
  · intro o _ st e; rw [act] at e; cases e; exact tail

theorem Stack.permissions (stack : Stack m base fr σ (held := hold)) (h : Heap a) (v : Value a) :
    Permissions h noSlots
      (Roots.add {locals σ base with owned := hold ++ (locals σ base).owned} v false) := by
  refine ⟨fun i mem => .inl ?_,by simp [noSlots]⟩
  cases e : v.loc? <;> simp [Roots.add,e] at mem ⊢
  · exact .inr (stack.loans i mem)
  · exact .inr (.inr (stack.loans i mem))

private theorem persistStack {frame : Frame a} (soft : tier = true)
    (stack : Stack m base fr σ (held := hold)) (plan : GroundFrame m rt f frame)
    (cont : Receives R m base fr σ #[] t) :
    Returns R m base (frame :: fr) σ t := by
  intro v out _
  apply readyWith
  intro pre p
  have live (i) (pt : pointsTo v i) : LiveAt out.heap i :=
    pre.heap.rootsLive i (Roots.add_live pt)
  obtain ⟨h,run⟩ := pre.heap.maintained.persist_progress live
  have perm := (pre.heap.maintained.persist run).2
  cases plan with
  | ground =>
    refine advanceTo (dst := cut σ) (next := ⟨.ret v,fr,{out with heap := h}⟩)
      soft ?_ stack.aligned ?_ (cont _ _ perm)
    · intro o; simp [step,advance,run,Bind.bind,Except.bind]; rfl
    · exact ⟨⟨_,_,_,_,.refl,⟨rfl,rfl⟩,.refl⟩,by
        simp only [State.roots,stack.saved]; exact stack.permissions _ _⟩
  | load =>
    refine advanceTo (dst := cut σ) (next := ⟨.ret v,fr,{out with heap := h, globals := (f,v)::out.globals}⟩)
      soft ?_ stack.aligned ?_ (cont _ _ perm)
    · intro o; simp [step,advance,cache,run,Bind.bind,Except.bind,pure,Except.pure]
    · exact ⟨⟨_,_,_,_,.refl,⟨rfl,rfl⟩,.refl⟩,by
        simp only [State.roots,stack.saved]; exact stack.permissions _ _⟩

private theorem loadStack {frame : Frame a} (soft : tier = true)
    (found : m.program.findDecl? f = some d) (empty : d.params = #[])
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t [] k) (plan : GroundFrame m rt f frame)
    (stack : Stack m base fr σ (held := hold)) (cont : Receives R m base fr σ #[] t) :
    Ready R m base ⟨.call f #[],fr,rt⟩ (cut σ) := by
  have more : Stack m base (frame :: fr) σ (held := hold) :=
    ⟨by cases plan <;> exact stack.aligned,by cases plan <;> exact stack.saved,stack.loans⟩
  apply readyWith
  intro pre p
  refine advanceTo (dst := cut σ) (next := ⟨.code {result := some t} k,frame :: fr,rt⟩) soft ?_
    more.aligned ?_ (proof more (persistStack soft stack plan cont) rt _ [] .nil rfl rfl .nil)
  · intro o; rw [step,plan.enter found empty ty body]
  · refine ⟨⟨_,_,_,_,.refl,⟨rfl,fun _ => ?_,fun q _ _ e => by cases e⟩,.refl⟩,?_⟩
    · simp [State.roots,more.saved,stack.saved,Roots.arguments,found,empty]
    · simp only [State.roots,more.saved]
      exact ⟨fun i mem => .inl (List.mem_append_right _ (stack.loans i mem)),by simp [noSlots]⟩

theorem enterConstant (soft : tier = true) (found : m.program.findDecl? f = some d)
    (empty : d.params = #[]) (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t [] k)
    (kind : (m.metaOf f).initClass = .simpleGround ∨
      (m.metaOf f).initClass = .closedLazy ∧ (m.metaOf f).eager = false) :
    Enters R m f d.params t := by
  rw [empty]
  intro base fr σ hold stack cont xs rt inputs _
  have nil : xs = #[] := by simpa using inputs.length.symm
  subst xs
  rcases kind with ground | ⟨lazyClass,eager⟩
  · exact loadStack soft found empty ty body proof (.ground ground) stack cont
  cases cached : rt.globals.lookup f with
  | none => exact loadStack soft found empty ty body proof (.load lazyClass eager cached) stack cont
  | some v =>
    apply readyWith
    intro pre p
    have per (i) (pt : pointsTo v i) : Permanent rt.heap i := by
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp cached
      exact pre.heap.global (f,v) (by simp [eq]) _ pt
    refine advanceTo (dst := cut σ) (next := ⟨.ret v,fr,rt⟩) soft ?_ stack.aligned ?_ (cont _ _ per)
    · intro o; rw [step,ground_hit found empty ty lazyClass cached]
    · refine ⟨⟨_,_,_,_,.refl,⟨rfl,fun _ => rfl,?_⟩,.rebind ?_⟩,?_⟩
      · rintro q w ⟨_,d',find,attr,_⟩ _
        change m.program.findDecl? f = some d' at find
        rw [found] at find; cases find; rw [body] at attr; contradiction
      · simp only [State.roots,stack.saved]
        rw [actual_roots found,empty]
        intro i
        show Roots.shares {locals σ base with owned := hold ++ (locals σ base).owned} i =
          Roots.shares (Roots.add {locals σ base with owned := hold ++ (locals σ base).owned}
            v false) i ∨ _
        by_cases pt : pointsTo v i
        · obtain ⟨c,cell,live,perm⟩ := per i pt
          exact .inr ⟨c,cell,live,.inl perm⟩
        left
        cases e : v.loc? with
        | none => simp [Roots.add,e]
        | some l =>
          have ne : l ≠ i := by simpa [pointsTo,e] using pt
          simp [Roots.add,e,Roots.shares,ne]
      · simp only [State.roots,stack.saved]; exact stack.permissions _ _

theorem resumeConstant {decl : LCNF.LetDecl .impure} {n : Nat}
    (soft : tier = true) (stack : Stack m base fr σ (held := hold)) (cont : Returns R m base fr σ result)
    (model : Models (locals σ base).owned Γ γ) (eq : sc.env = env γ) (res : sc.result = some result)
    (js : Captured J sc.joins sc.env) (repr : u ≠ .erased ∧ u ≠ .void)
    (tail : Body R m result (⟨decl.fvarId,u,.own n⟩::Γ) k J) :
    Receives R m base (.bind sc decl.fvarId u k :: fr) (γ ++ σ) #[] t := by
  intro v rt per
  change ∀ i, pointsTo v i → Permanent rt.heap i at per
  apply readyWith
  intro pre p
  have canonical : checkedValue v u = .ok v ∨ checkedValue v u = .error .invalid := by
    unfold checkedValue
    split
    · cases u <;> first | contradiction | simp at repr
    · cases e : v.matchesType u <;> simp [ensure,Bind.bind,Except.bind,pure,Except.pure]
  rcases canonical with ck | bad
  · let δ : Locals a := ⟨decl.fvarId,v,.own n⟩::γ
    have post : Models (locals σ base).owned (⟨decl.fvarId,u,.own n⟩::Γ) δ :=
      .cons ck (fun h => h.elim) model
    have al : (boundScope sc decl.fvarId v).env = env δ := congrArg ((decl.fvarId,v) :: ·) eq
    refine advanceTo (dst := cut (δ ++ σ)) (next := ⟨.code (boundScope sc decl.fvarId v) k,fr,rt⟩)
      soft ?_ (stack.align al) ?_ (tail stack cont rt _ δ post al res js.push)
    · intro o; simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure]; rfl
    · refine ⟨⟨_,_,_,_,.refl,⟨rfl,rfl⟩,.rebind ?_⟩,
        fun i mem => .inl (stack.backed post i mem),by simp [noSlots]⟩
      change SameShares rt.heap ((codeRoots m fr (γ ++ σ) base).add v false).shares
        (codeRoots m fr (δ ++ σ) base).shares
      rw [codeRoots,codeRoots,stack.saved,stack.saved]
      intro i
      by_cases pt : pointsTo v i
      · obtain ⟨c,cell,live,perm⟩ := per i pt
        exact .inr ⟨c,cell,live,.inl perm⟩
      left
      cases e : v.loc? with
      | none => simp [Roots.add,e,δ,locals]
      | some l =>
        have ne : l ≠ i := by simpa [pointsTo,e] using pt
        simp [Roots.add,e,δ,locals,Roots.shares,ne,List.count_eq_zero,Ne.symm ne]
  · refine stopped soft (.bind bad) ?_
    intro o next e
    simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at e

theorem sendConstant {decl : LCNF.LetDecl .impure} {n : Nat}
    (soft : tier = true) (rhs : decl.value = .fap f #[]) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d) (empty : d.params = #[])
    (call : Callable R m f d.params t) (body : ConstantBody m f) (repr : u ≠ .erased ∧ u ≠ .void)
    (tail : Body R m result (⟨decl.fvarId,u,.own n⟩::Γ) k J) :
    Body R m result Γ (.let decl k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  have saved := suspend (decl := decl) (t := u) (k := k) stack model eq
  apply soon
  refine ⟨?_,?_⟩
  · simp only [KeptProducer,rhs]
    refine ⟨namedArguments (vs := #[]) (used := []) (tier := tier) (loose := false) found ?_
      nofun ?_,fun _ => ⟨body,?_⟩⟩
    · simp; rfl
    · rw [empty]; exact .nil
    intro v eq
    cases ty.symm.trans eq
    exact repr
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.send (vs := #[]) rhs ty ⟨by simp; rfl,by simp⟩
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found,empty,codeRoots,stack.saved]
    exact ⟨.refl _,fun _ mem => .inl mem⟩
  · intro o _ next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,need,Bind.bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at run
    subst next
    rw [empty] at call
    exact call saved (resumeConstant soft stack cont model eq res js repr tail) #[] rt (.inl .nil) saved.loans

/-- Persistent annotations erase the RC instruction. Its share budget
was allocated by the constant resume rule, where permanence is known. -/
theorem skipped {body : Code}
    (soft : tier = true)
    (form : (∃ x n check, body = .inc x n check true k) ∨
      (∃ x check count, body = .dec x 1 check true count k))
    (tail : Body R m result Γ k J) : Body R m result Γ body J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  apply readyWith
  refine withCheck_iff.mpr ⟨?_,?_⟩
  · rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact True.intro
  intro pre p
  refine advanceTo (dst := cut (γ ++ σ)) (next := ⟨.code sc k,fr,rt⟩) soft ?_
    (stack.align eq) ?_ (tail stack cont rt sc γ model eq res js)
  · rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> intro o <;> rfl
  · refine ⟨⟨_,_,_,_,.refl,?_,.refl⟩,pre.heap.permissions⟩
    rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> exact ⟨rfl,rfl⟩

end Fir.LeanIR.Spec.RC
