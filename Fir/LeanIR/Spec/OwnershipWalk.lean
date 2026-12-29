import Fir.LeanIR.Spec.OwnershipSlots

/-! Suspended frames can contain field loans. Track the shares at the
original caller, and a growing set of locations backed by paths from
those shares. Self calls and leaf calls must restore those paths on
return. The returned value has a separate share. -/
namespace Fir.LeanIR.Spec.RC.Walk
open Lean Lean.Compiler Fields
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {f : Name} {d : Decl} {t u result : ImpureType} {k : Code} {x : FVarId}
  {base anchor fund : List Location} {γ δ σ : Locals a} {Γ Δ : Context} {v : Value a}
  {rt out : Runtime a} {fr : List (Frame a)} {sc : Scope a} {e : LCNF.LetDecl .impure}

def KeepsAt (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (anchor fund : List Location)
    (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ h0 v rt, HasType v t → Backing rt.heap anchor fund → RootFrame h0 rt.heap anchor →
    Ready R m base ⟨.ret v,fr,rt⟩ ⟨σ,o⟩

abbrev Keeps (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (anchor fund : List Location) (t : ImpureType) :=
  KeepsAt R m base fr σ anchor fund t noSlots

def Call (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl) (t : ImpureType)
    (b : List Location) (s : State a) (c : Cut a) : Prop :=
  ∃ (h0 : Heap a) (xs : Array (Value a)), ∃ fr rt σ anchor fund hold, s = ⟨.call f xs,fr,rt⟩ ∧ c = cut σ ∧
    Stack m b fr σ fund hold ∧ Keeps R m b fr σ anchor fund t ∧ Inputs d.params.toList xs.toList ∧
    RootFrame h0 rt.heap anchor ∧
    (∀ i ∈ anchor, i ∈ (locals σ b).owned) ∧ Backing rt.heap anchor fund ∧
    (∀ i ∈ (actuals d.params.toList xs.toList {}).borrowed, i ∈ fund)

def Recur (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl) (t : ImpureType) : Prop :=
  ∀ b s c, Call R m f d t b s c → R b s c

def SimpleSegment (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType)
    (Γ : Context) (k : Code) (o : OpenSlots := noSlots) : Prop :=
  ∀ {base fr σ anchor fund hold}, Stack m base fr σ fund hold →
    KeepsAt R m base fr σ anchor fund result o → (∀ i ∈ anchor, i ∈ (locals σ base).owned) →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a), Models fund Γ γ → sc.env = env γ →
      sc.result = some result → Backing rt.heap anchor fund → ∀ h0, RootFrame h0 rt.heap anchor →
      Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,o⟩

def Segment (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl) (result : ImpureType)
    (Γ : Context) (k : Code) : Prop := Recur R m f d result → SimpleSegment R m result Γ k noSlots

theorem choose {cs : LCNF.Cases .impure} (soft : tier = true)
    (get : access .read cs.discr Γ = some (t,Δ))
    (arms : ∀ alt ∈ cs.alts.toList, Segment R m f d result Γ alt.getCode) :
    Segment R m f d result Γ (.cases cs) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  exact branchAt stack eq read ty (.inl soft) fun alt mem =>
    arms alt mem again stack cont root rt sc γ model eq res back h0 sameHeap

/-- A field path can only be extended from a live loan. Shadowing stops
the search even if the older binding was also a loan. -/
def lent (x : FVarId) : Context → Bool
  | [] => false
  | b::bs => if x == b.name then match b.role with | .loan _ => true | _ => false
    else lent x bs

theorem lent_ok (model : Models fund Γ γ) (read : Reads x v γ) (src : lent x Γ) :
    ∀ i, pointsTo v i → i ∈ fund := by
  induction read generalizing Γ with
  | @here role rest _ =>
    cases model with
    | cons _ loan _ =>
      apply loan
      cases role <;> simp [lent,Role.borrows] at *
  | @there b rest ne _ ih =>
    cases model with
    | cons _ _ model => exact ih model (by simpa [lent,Ne.symm ne] using src)

/-- A value read from a live loan remains a borrowed root in the active
locals. This is stronger than `lent_ok`, which only records its sponsor. -/
theorem lent_root (model : Models fund Γ γ) (read : Reads x v γ) (src : lent x Γ = true) :
    ∀ i, pointsTo v i → i ∈ (locals γ fund).borrowed := by
  induction read generalizing Γ with
  | @here role rest _ =>
    cases model with
    | cons _ _ _ =>
      cases role with
      | moved => simp [lent] at src
      | own n => simp [lent] at src
      | loan n =>
        intro i points
        have pointEq : v.loc? = some i := points
        simp [locals, pointEq]
  | @there b rest ne _ ih =>
    cases model with
    | @cons y w u role tailΓ tailγ _ _ model =>
      intro i points
      have src' : lent x tailΓ = true := by simpa [lent,Ne.symm ne] using src
      have root := ih model src' i points
      cases role with
      | moved => cases e : w.loc? <;> simpa [locals,e] using root
      | own n => cases e : w.loc? <;> simpa [locals,e] using root
      | loan n =>
        cases e : w.loc? with
        | none => simpa [locals,e] using root
        | some child =>
          simpa [locals,e] using (List.mem_cons_of_mem child root)

theorem field {i : Nat}
    (soft : tier = true) (rhs : e.value = .oproj i x) (ty : ImpureType.ofExpr? e.type = some t)
    (small : t ≠ .erased ∧ t ≠ .void) (use : access .read x Γ = some (u,Δ)) (src : lent x Γ)
    (tail : Segment R m f d result (⟨e.fvarId,t,.loan⟩ :: Γ) k) :
    Segment R m f d result Γ (.let e k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,_,read,_⟩ := access_sound model use
  apply projectAt soft rhs ty small stack eq read
  intro w val fact
  let more := tokens w ++ fund
  have stack' : Stack m base fr σ more hold :=
    ⟨stack.aligned,stack.saved,fun _ h => List.mem_append_right _ (stack.loans _ h)⟩
  refine tail again stack'
    (fun old v rt ty h same => cont old v rt ty
      (fun l mem => h l (List.mem_append_right _ mem)) same)
    root rt (boundScope sc e.fvarId w) _ (.cons val ?_ (extendFund model _))
    (congrArg ((e.fvarId,w) :: ·) eq) res ?_ h0 sameHeap
  · intro _ i pt; simp [more,tokens,show w.loc? = some i from pt]
  · intro l mem
    rcases List.mem_append.mp mem with here | prev
    · obtain ⟨q,c,ptr,old,lc,edge,_⟩ := fact
      exact .field (back q (lent_ok model read src _ ptr)) old lc edge
        (by simpa [tokens,pointsTo] using here)
    · exact back l prev

theorem changeBase (γ : Locals a) (b : List Location) :
    (locals γ b).owned = (locals γ []).owned ++ b ∧
    (locals γ b).borrowed = (locals γ []).borrowed := by
  induction γ with
  | nil => exact ⟨rfl,rfl⟩
  | cons bnd γ ih =>
    cases bnd with
    | mk x v r => cases r <;> cases e : v.loc? <;> simp [locals,e,ih.1,ih.2]

theorem anchors (stack : Stack m base fr σ fund hold) (γ : Locals a)
    (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned) :
    ∀ i ∈ anchor, i ∈ (codeRoots m fr (γ ++ σ) base).owned := by
  rw [stack.owners,(changeBase γ _).1]
  exact fun _ h => List.mem_append_right _ (List.mem_append_right _ (root _ h))

theorem dest {h : Heap a} (stack : Stack m base fr σ fund hold) (model : Models fund Γ γ)
    (eq : sc.env = env γ) (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned)
    (back : Backing h anchor fund) :
    Destination m base h sc fr (γ ++ σ) := by
  refine ⟨fun _ => stack.align eq,fun i mem => ?_⟩
  rw [codeRoots,stack.saved,(splitRoots γ σ base).2] at mem
  have loan := (List.mem_append.mp mem).elim (Fields.loans model i) (stack.loans i)
  exact widen (r := {owned := anchor}) (anchors stack γ root) (back i loan)

theorem afterRC {h : Heap a} {r : Roots} (sg : Subgraph rt.heap h)
    (sub : ∀ i ∈ anchor, i ∈ r.owned) (ok : Maintained m h noSlots r.shares)
    (back : Backing rt.heap anchor fund) : Backing h anchor fund := by
  intro i mem
  apply nextBacked sg (fun _ h => h) (back _ mem)
  exact fun _ b => (widen (s := r) sub b).live sg ok

theorem RootFrame.retainRun {h k : Heap a} {v : Value a} {n : Nat} {check : Bool}
    {roots : List Location} (run : retains h v n check = .ok k) : RootFrame h k roots := by
  have carry : ∀ i, Backed h {owned := roots} i → Backed k {owned := roots} i := by
    intro i backed
    induction backed with
    | own mem => exact .own mem
    | @permanent i per =>
      obtain ⟨c,old,live,persistent⟩ := per
      obtain ⟨d,new,liveEq,_,keep,_⟩ := Fir.LeanIR.Spec.retainsPreserveCell run old
      exact .permanent ⟨d,new,by rw [liveEq]; exact live,keep persistent⟩
    | @field parent child slot c value prior old live edge points ih =>
      obtain ⟨d,new,liveEq,shape,_,_⟩ := Fir.LeanIR.Spec.retainsPreserveCell run old
      exact .field ih new (by rw [liveEq]; exact live) (by rw [shape]; exact edge) points
  intro i c old backed
  obtain ⟨d,new,_,shape,_,_⟩ := Fir.LeanIR.Spec.retainsPreserveCell run old
  exact ⟨d,new,shape,carry i backed⟩

theorem backing_retainRun {h k : Heap a} {v : Value a} {n : Nat} {check : Bool}
    {roots fund : List Location} (run : retains h v n check = .ok k)
    (back : Backing h roots fund) : Backing k roots fund := by
  have carry : ∀ i, Backed h {owned := roots} i → Backed k {owned := roots} i := by
    intro i backed
    induction backed with
    | own mem => exact .own mem
    | @permanent i per =>
      obtain ⟨c,old,live,persistent⟩ := per
      obtain ⟨d,new,liveEq,_,keep,_⟩ := Fir.LeanIR.Spec.retainsPreserveCell run old
      exact .permanent ⟨d,new,by rw [liveEq]; exact live,keep persistent⟩
    | @field parent child slot c value prior old live edge points ih =>
      obtain ⟨d,new,liveEq,shape,_,_⟩ := Fir.LeanIR.Spec.retainsPreserveCell run old
      exact .field ih new (by rw [liveEq]; exact live) (by rw [shape]; exact edge) points
  intro i mem
  exact carry i (back i mem)

theorem release {check : Bool}
    (get : access .spend x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Segment R m f d result Δ k) : Segment R m f d result Γ (.dec x 1 check false none k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_frame (locals σ base).owned model get
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  let r := codeRoots m fr (δ ++ σ) base
  have paid : (codeRoots m fr (γ ++ σ) base).owned.Perm (tokens v ++ r.owned) := by
    unfold r; exact stack.under move
  apply ready
  intro pre p
  refine ⟨cut (δ ++ σ),.data (.dec ⟨op.lookup,extend read _⟩ obj guard
    (referenceFields pre.heap) (dest stack post align root back) paid),?_⟩
  intro o _ next stepEq
  have run := code_step stepEq
  simp only [runCode,op.lookup,Bind.bind,Except.bind,ensure,beq_self_eq_true,↓reduceIte] at run
  cases act : Spec.release rt.heap v check none <;> rw [act] at run
  · contradiction
  · cases run
    rename_i heap
    have before : Maintained m rt.heap noSlots (Spec.pay r.shares v) := by
      rw [← tokenShares paid]; exact pre.heap.maintained
    have after : Maintained m heap noSlots r.shares :=
      before.release (by simp [Reserved,Closed,noSlots]) act
    have sg := Subgraph.release_run act
    have live : ∀ i, Backed rt.heap {owned := anchor} i → LiveAt heap i :=
      fun i b => (widen (anchors stack δ root) b).live sg after
    have frame := sameHeap.trans (RootFrame.ofSubgraph (SameObjects.release_run act) sg live)
    exact tail again stack cont root _ sc δ post align res
      (afterRC sg (anchors stack δ root) after back) h0 frame

theorem ret (get : access .spend x Γ = some (t,Δ)) (fit : edgeFits tier t result)
    (done : spent Δ) : Segment R m f d result Γ (.return x) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_frame (locals σ base).owned model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    refine ⟨returnFixed_of_check res op.lookup (.inr bad),?_⟩
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun o next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  refine ⟨returnFixed_of_check res op.lookup (.inl val),?_⟩
  intro _ p
  refine ⟨cut σ,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    have nil := post.allSpent done
    rw [(changeBase δ _).1] at nil
    have nocost : (locals δ []).owned = [] := List.append_cancel_right (nil.trans (List.nil_append _).symm)
    rw [(changeBase δ _).1,nocost,List.nil_append] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
      refine (heldAdd (locals σ base) v false hold).1.trans (List.Perm.append_left hold ?_)
      change ((locals σ base).add v false).owned.Perm _
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using move.symm
    · intro i mem
      left
      rw [(splitRoots γ σ base).2]
      apply List.mem_append_right
      replace mem : i ∈ ((locals σ base).add v false).borrowed := by
        rw [← (heldAdd (locals σ base) v false hold).2]; exact mem
      cases e : v.loc? <;> simpa [Roots.add,e] using mem
  · intro o _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact cont h0 _ _ val back sameHeap

theorem retSimple (get : access .spend x Γ = some (t,Δ)) (fit : edgeFits tier t result)
    (done : spent Δ) (o : OpenSlots := noSlots) :
    SimpleSegment R m result Γ (.return x) o := by
  intro base fr σ anchor fund hold stack cont root rt sc γ model eq res back h0 sameHeap
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_frame (locals σ base).owned model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    refine ⟨returnFixed_of_check res op.lookup (.inr bad),?_⟩
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun o next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  refine ⟨returnFixed_of_check res op.lookup (.inl val),?_⟩
  intro _ p
  refine ⟨⟨σ,o⟩,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    have nil := post.allSpent done
    rw [(changeBase δ _).1] at nil
    have nocost : (locals δ []).owned = [] := List.append_cancel_right (nil.trans (List.nil_append _).symm)
    rw [(changeBase δ _).1,nocost,List.nil_append] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
      refine (heldAdd (locals σ base) v false hold).1.trans (List.Perm.append_left hold ?_)
      change ((locals σ base).add v false).owned.Perm _
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using move.symm
    · intro i mem
      left
      rw [(splitRoots γ σ base).2]
      apply List.mem_append_right
      replace mem : i ∈ ((locals σ base).add v false).borrowed := by
        rw [← (heldAdd (locals σ base) v false hold).2]; exact mem
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using mem
  · intro o _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact cont h0 _ _ val back sameHeap

theorem scalar {stp : ScalarType} (soft : tier = true) (rhs : ScalarRead e x)
    (ty : ImpureType.ofExpr? e.type = some (.scalar stp))
    (accessed : access .read x Γ = some (u,Δ))
    (tail : Segment R m f d result (bind Γ e (.scalar stp)) k) :
    Segment R m f d result Γ (.let e k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) rhs.direct,?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) e.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) rhs ty op.lookup ok
    have align : (boundScope sc e.fvarId w).env = env (⟨e.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((e.fvarId,w) :: ·) eq
    have post := model.own e.fvarId val
    apply readOnly run (stack.align align) _ (tail again stack cont root _ _ _ post align res back h0 sameHeap) soft pre
    · simp only [codeRoots,stack.saved,List.cons_append,locals,val.noLoc rfl]
      exact ⟨.refl _,fun _ mem => .inl mem⟩
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (rhs.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next h => ok (scalar_inv rhs ty op.lookup (code_step h)).1

theorem retain {n check} (use : access (.inc n) x Γ = some (t,Δ)) (valid : rcType t check)
    (tail : Segment R m f d result Δ k) : Segment R m f d result Γ (.inc x (n+1) check false k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_frame (locals σ base).owned model use
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  let r := codeRoots m fr (γ ++ σ) base
  let s := codeRoots m fr (δ ++ σ) base
  have paid : s.owned.Perm (tokens v (n+1) ++ r.owned) := by
    unfold s r; exact stack.under move
  apply ready
  intro pre p
  refine ⟨cut (δ ++ σ),.data (.inc ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    (dest stack post align root back) paid),?_⟩
  intro o _ next stepEq
  have run := code_step stepEq
  simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
  cases act : retains rt.heap v (n+1) check <;> rw [act] at run
  · contradiction
  · cases run
    rename_i heap
    have ok : Maintained m heap noSlots s.shares := by
      rw [tokenShares paid]; exact pre.heap.maintained.retain act
    have sg := Subgraph.retain_run act
    have live : ∀ i, Backed rt.heap {owned := anchor} i → LiveAt heap i :=
      fun i b => (widen (anchors stack δ root) b).live sg ok
    have frame := sameHeap.trans (RootFrame.ofSubgraph (SameObjects.retain_run act) sg live)
    exact tail again stack cont root _ sc δ post align res
      (afterRC sg (anchors stack δ root) ok back) h0 frame

theorem retainSimple {n check} {slots : OpenSlots} (use : access (.inc n) x Γ = some (t,Δ))
    (valid : rcType t check) (src : lent x Γ = true)
    (tail : SimpleSegment R m result Δ k slots) :
    SimpleSegment R m result Γ (.inc x (n+1) check false k) slots := by
  intro base fr σ anchor fund hold stack cont root rt sc γ model eq res back h0 sameHeap
  obtain ⟨v,δ,read,ty,post,same,_,move⟩ := access_frame (locals σ base).owned model use
  obtain ⟨obj,guard⟩ := rc_repr ty valid
  have op := operand read eq
  have align := eq.trans same.symm
  let r := codeRoots m fr (γ ++ σ) base
  let s := codeRoots m fr (δ ++ σ) base
  have paid : s.owned.Perm (tokens v (n+1) ++ r.owned) := by
    unfold s r; exact stack.under move
  have borrowKeep : ∀ i ∈ s.borrowed, i ∈ r.borrowed := by
    intro i mem
    change i ∈ (codeRoots m fr (δ ++ σ) base).borrowed at mem
    change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
    rw [codeRoots,stack.saved,(splitRoots δ σ base).2] at mem
    rw [codeRoots,stack.saved,(splitRoots γ σ base).2]
    rcases List.mem_append.mp mem with active | saved
    · exact List.mem_append_left _
        (borrowSubset model use post same (frame := (locals σ base).owned) i active)
    · exact List.mem_append_right _ saved
  apply ready
  intro pre p
  have away : ∀ i, (∃ j, slots i j) → v.loc? ≠ some i := by
    intro i opened sameLoc
    rcases opened with ⟨j,opened⟩
    obtain ⟨_,_,unloaned,_⟩ := pre.heap.permissions.openSlot i j opened
    have rooted : i ∈ (codeRoots m fr (γ ++ σ) base).borrowed := by
      rw [codeRoots,stack.saved,(splitRoots γ σ base).2]
      have fromFund := lent_root model read src i sameLoc
      have active : i ∈ (locals γ (locals σ base).owned).borrowed := by
        have eqBorrow : (locals γ (locals σ base).owned).borrowed =
            (locals γ fund).borrowed :=
          (changeBase γ (locals σ base).owned).2.trans (changeBase γ fund).2.symm
        rw [eqBorrow]
        exact fromFund
      exact List.mem_append_left _ active
    exact unloaned rooted
  refine ⟨⟨δ ++ σ,slots⟩,.framedRetain ⟨op.lookup,extend read _⟩ obj (Nat.succ_pos _) guard
    (dest stack post align root back) paid away borrowKeep,?_⟩
  intro oracle _ next stepEq
  have run := code_step stepEq
  simp only [runCode,op.lookup,Bind.bind,Except.bind] at run
  cases act : retains rt.heap v (n+1) check <;> rw [act] at run
  · contradiction
  · cases run
    rename_i heap
    have keep := RootFrame.retainRun (roots := anchor) act
    have frame := sameHeap.trans keep
    exact tail stack cont root _ sc δ post align res
      (backing_retainRun (roots := anchor) act back) h0 frame

theorem push {h : Heap a} (c : HeapCell a) (back : Backing h anchor fund) :
    Backing (h.push c) anchor fund := by
  have keep {i : Nat} {d : HeapCell a} (get : h[i]? = some d) : (h.push c)[i]? = some d := by
    have ne := Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp get).choose
    rw [Array.getElem?_push]; simp [ne,get]
  intro i mem
  have proof := back i mem
  clear mem
  induction proof with
  | own h => exact .own h
  | permanent h => obtain ⟨d,get,lc,per⟩ := h; exact .permanent ⟨_,keep get,lc,per⟩
  | field _ get lc field pt ih => exact .field ih (keep get) lc field pt

theorem atom (ty : ImpureType.ofExpr? e.type = some u) (fit : fits t u)
    (rhs : Atomic a m Γ e t) (tail : Segment R m f d result (bind Γ e t) k) :
    Segment R m f d result Γ (.let e k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨g,v,rule,effect,val⟩ := rhs rt.heap sc γ σ model eq
  have ck := fits_sound fit val
  have post := model.own e.fvarId val
  have align : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((e.fvarId,v) :: ·) eq
  have more : Backing g anchor fund := by
    cases effect
    · exact back
    · exact push _ back
  have shapeMore : RootFrame h0 g anchor := by
    cases effect with
    | immediate _ => exact sameHeap
    | @fresh obj _ _ => exact sameHeap.trans (RootFrame.push rt.heap {object := obj} anchor)
  apply ready
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro _ p
  refine ⟨cut ((⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ),.data (.leaf rule ty ck effect
    (dest stack post align root more) ?_),?_⟩
  · exact stack.bound _ _ _
  · intro o _ next act
    have run := code_step act
    rw [rule.run ty ck] at run
    cases run
    exact tail again stack cont root _ _ _ post align res more h0 shapeMore

theorem resume (stack : Stack m base fr σ fund hold)
    (cont : Keeps R m base fr σ anchor fund result)
    (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned)
    (model : Models fund Γ γ) (align : sc.env = env γ) (res : sc.result = some result)
    (fit : edgeFits tier t u) (again : Recur R m f d result)
    (tail : Segment R m f d result (bind Γ e (boundType t u)) k) :
    Keeps R m base (.bind sc e.fvarId u k :: fr) (γ ++ σ) anchor fund t := by
  intro h0 v rt val back sameHeap
  obtain ck | ⟨soft,_,_,bad⟩ := edge_type val fit
  case inr =>
    apply readyWith
    intro _ _
    exact stopped soft (.bind bad) fun o next h => by
      simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at h
  have repr : HasType v (boundType t u) := by unfold boundType; split <;> assumption
  have post := model.own e.fvarId repr
  have eq : (boundScope sc e.fvarId v).env = env (⟨e.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((e.fvarId,v) :: ·) align
  unfold HasType at ck
  apply ready
  intro _ p
  refine ⟨cut ((⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ),.control (.resume ck
    ⟨stack.align eq,?_,?_⟩),?_⟩
  · change (codeRoots m fr ((⟨e.fvarId,v,.own 0⟩ :: γ) ++ σ) base).owned.Perm
      ((codeRoots m fr (γ ++ σ) base).add v false).owned
    refine (stack.bound _ v _).trans ?_
    cases h : v.loc? <;> simp [tokens,h,Roots.add]
  · intro i mem
    left
    change i ∈ ((codeRoots m fr (γ ++ σ) base).add v false).borrowed
    cases h : v.loc? <;> simp [atCut,State.roots,codeRoots,locals,Roots.add,h,stack.saved] at mem ⊢ <;> exact mem
  · intro o _ next act
    simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at act
    subst next; exact tail again stack cont root _ _ _ post eq res back h0 sameHeap

private theorem requestRoots_owned (caller : Roots) (q : Request a) :
    ∀ i ∈ caller.owned, i ∈ (requestRoots caller q).owned := by
  intro i mem
  unfold requestRoots
  rw [← Array.foldl_toList, Array.toList_zip]
  generalize q.params.toList.zip q.args.toList = xs
  induction xs generalizing caller with
  | nil => exact mem
  | cons pair xs ih =>
    rcases pair with ⟨p,v⟩
    simp only [List.foldl_cons]
    have after : i ∈ (caller.add v p.borrow).owned := by
      cases loc : v.loc? with
      | none => simpa [Roots.add,loc] using mem
      | some l =>
        cases borrow : p.borrow with
        | true => simpa [Roots.add,loc,borrow] using mem
        | false =>
          simp [Roots.add,loc]
          exact Or.inr mem
    exact ih (caller.add v p.borrow) after

theorem hostBacking {q : Request a} {caller : Roots} {oracle : ExternalOracle a}
    (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q)
    (call : CallState m rt caller q noSlots)
    (sub : ∀ i ∈ anchor, i ∈ caller.owned) (back : Backing rt.heap anchor fund)
    (run : external oracle q rt = .ok (out,v)) :
    Backing out.heap anchor fund ∧ RootFrame rt.heap out.heap anchor := by
  have init := call.owned
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨reply,resp,run⟩ := bind_ok run
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    have post := adm.preserves rt caller q noSlots rule.valid call
      u h w report (Except.ok.inj resp)
    have prot (i : Location) (path : Backed rt.heap {owned := anchor} i) :
        Protected rt.heap noSlots caller q i := by
      induction path with
      | own mem => exact .root (.inl (sub _ mem))
      | permanent per =>
        obtain ⟨c,old,live,persistent⟩ := per
        exact .permanent old live (.inl persistent)
      | field _ old live edge pt ih => exact .field ih old live edge rfl pt
    have sourceLive : ∀ i {c : HeapCell a}, rt.heap[i]? = some c →
        Backed rt.heap {owned := anchor} i → c.live := by
      intro i c old path
      induction path generalizing c with
      | @own loc mem =>
        obtain ⟨d,get,live⟩ := init.rootsLive loc
          (List.mem_append_left _ (requestRoots_owned caller q loc (sub _ mem)))
        rw [old] at get; cases get; exact live
      | permanent per =>
        obtain ⟨d,get,live,persistent⟩ := per
        rw [old] at get; cases get; exact live
      | @field parent child slot cell value parentBack parentAt parentLive edge points ih =>
        obtain ⟨rank,graph⟩ := init.graph
        obtain ⟨d,get,live,_,_⟩ := graph parent cell slot value child parentAt parentLive edge rfl points
        rw [old] at get; cases get; exact live
    have backingOut : ∀ i, Backed rt.heap {owned := anchor} i → Backed h {owned := anchor} i := by
      intro i path
      induction path with
      | own mem => exact .own mem
      | @permanent loc per =>
        obtain ⟨c,old,live,persistent⟩ := per
        obtain ⟨d,new,ld,_,keep,_⟩ := post.immutable loc c old live
          (.permanent old live (.inl persistent))
        exact .permanent ⟨d,new,ld,keep persistent⟩
      | @field parent child slot cell value parentBack parentAt parentLive edge points ih =>
        obtain ⟨parentCell,newParent,newLive,parentShape,_,_⟩ :=
          post.immutable parent cell parentAt parentLive (prot parent parentBack)
        exact .field ih newParent newLive (parentShape ▸ edge) points
    have frame : RootFrame rt.heap h anchor := by
      intro i c old path
      have live := sourceLive i old path
      obtain ⟨d,new,_,shape,_,_⟩ := post.immutable i c old live (prot i path)
      exact ⟨d,new,shape,backingOut i path⟩
    have keep : Backing h anchor fund := by
      intro i mem
      suffices Protected rt.heap noSlots caller q i ∧ Backed h {owned := anchor} i from this.2
      have b := back i mem
      clear mem
      induction b with
      | own own => exact ⟨.root (.inl (sub _ own)),.own own⟩
      | permanent per =>
        obtain ⟨c,get,lc,per⟩ := per
        have prot : Protected rt.heap noSlots caller q _ := .permanent get lc (.inl per)
        obtain ⟨d,old,ld,_,pe,_⟩ := post.immutable _ c get lc prot
        exact ⟨prot,.permanent ⟨_,old,ld,pe per⟩⟩
      | field _ old lc field pt ih =>
        obtain ⟨d,e,ld,obj,_⟩ := post.immutable _ _ old lc ih.1
        exact ⟨.field ih.1 old lc field rfl pt,.field ih.2 e ld (obj ▸ field) pt⟩
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact ⟨keep,frame⟩
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact ⟨keep,frame⟩

def InvokeAt (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl)
    (t : ImpureType) (recursive : Bool) (o : OpenSlots) : Prop :=
  ∀ {base fr σ anchor fund hold}, Stack m base fr σ fund hold → KeepsAt R m base fr σ anchor fund t o →
    (∀ i ∈ anchor, i ∈ (locals σ base).owned) → ∀ (xs : Array (Value a)) rt,
      Inputs d.params.toList xs.toList → Backing rt.heap anchor fund →
      ∀ h0, RootFrame h0 rt.heap anchor →
      (∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed,
        Backed rt.heap (locals σ base) i) →
      (recursive → ∀ i ∈ (actuals d.params.toList xs.toList {}).borrowed, i ∈ fund) →
      Soon R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩

/-- A framed call additionally carries the disjointness witness for every
open receiver. The witness is an explicit part of the call contract, so a
pending store cannot silently be crossed by an unchecked alias. -/
def FramedInvokeAt (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl)
    (t : ImpureType) (recursive : Bool) (o : OpenSlots) : Prop :=
  ∀ {base fr σ anchor fund hold}, Stack m base fr σ fund hold →
    KeepsAt R m base fr σ anchor fund t o →
    (∀ i ∈ anchor, i ∈ (locals σ base).owned) → ∀ (xs : Array (Value a)) rt,
      Inputs d.params.toList xs.toList → NoOpenReceiver rt.heap o xs →
      Backing rt.heap anchor fund → ∀ h0, RootFrame h0 rt.heap anchor →
      (recursive → ∀ i ∈ (actuals d.params.toList xs.toList {}).borrowed, i ∈ fund) →
      Soon R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩

def Invoke (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl)
    (t : ImpureType) (recursive : Bool) : Prop :=
  InvokeAt R m f d t recursive noSlots

theorem foreign {attr : ExternAttrData} (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (kind : d.value = .extern attr)
    (unique : (d.params.toList.map (·.fvarId)).Nodup)
    (leaf : isPanicCore f attr = false) (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .owned)
    (free : (tier || unconditioned a f (m.metaOf f).publicIO) = true) : Invoke R m f d t false := by
  intro base fr σ anchor fund hold stack cont root xs rt ok back h0 sameHeap lent nonrecursive
  let q : Request a := ⟨f,d.params,t,xs,(m.metaOf f).publicIO,attr,.owned⟩
  have len : d.params.size = xs.size := by simpa using ok.length
  have host : HostRule m q :=
    ⟨reg,by simpa [q,Array.isEmpty,len] using ne,
      ⟨rfl,d,found,kind,rfl,ty,rfl,mode,_,ok.bind,ok.dispatch unique⟩,leaf,value⟩
  left
  apply readyWith
  intro pre p
  have backed := stack.callerBacked (q := q) lent
  refine hosted host free backed ?_
  rw [codeRoots,stack.saved] at backed
  intro o adm next act
  change step m p o ⟨.call q.name q.args,fr,rt⟩ = _ at act
  rw [step,host.advance_eq] at act
  cases reply : external o q rt with
  | error fault => rw [reply] at act; cases fault <;> contradiction
  | ok pair =>
    obtain ⟨out,v⟩ := pair
    rw [reply] at act; cases act
    have init : Ownership m rt (requestRoots
        {locals σ base with owned := hold ++ (locals σ base).owned} q) noSlots := by
      have initial := pre.heap
      simp only [State.roots,stack.saved,Roots.arguments,found] at initial
      exact initial
    obtain ⟨backOut,frame⟩ := hostBacking adm host ⟨init,fun _ _ _ => rfl,backed⟩
      (fun i mem => List.mem_append_right _ (root i mem)) back reply
    exact cont h0 v out (host_type host reply) backOut (sameHeap.trans frame)

def lentArgs (Γ : Context) (xs : Array Arg) : Bool :=
  xs.all fun | .fvar x => lent x Γ | .erased => true

private theorem loans {ps : List Param} {args : List Arg} {vs : List (Value a)}
    (act : args.mapM sc.arg = .ok vs) (model : Models fund Γ γ)
    (reads : ∀ x, .fvar x ∈ args → ∃ v, Reads x v γ) (eq : sc.env = env γ)
    (q : Roots) (i : Nat) (mem : i ∈ (actuals ps vs q).borrowed) :
    i ∈ q.borrowed ∨ ((i ∈ (locals γ base).owned ++ (locals γ base).borrowed) ∧
      ((∀ x, .fvar x ∈ args → lent x Γ) → i ∈ fund)) := by
  induction args generalizing vs ps q with
  | nil => cases act; cases ps <;> exact .inl mem
  | cons arg args ih =>
    rw [List.mapM_cons] at act
    obtain ⟨w,look,act⟩ := bind_ok act
    obtain ⟨ws,rest,act⟩ := bind_ok act
    cases act
    cases ps with
    | nil => exact .inl mem
    | cons p ps =>
      rcases ih (ps := ps) rest (fun _ h => reads _ (List.mem_cons_of_mem _ h))
          (q.add w p.borrow) mem with prev | kept
      · cases b : p.borrow <;> cases e : w.loc? <;> simp [Roots.add,e,b] at prev <;>
          try exact .inl prev
        rcases prev with rfl | h
        · right
          cases arg with
          | type => contradiction
          | erased => cases look; contradiction
          | fvar y =>
            obtain ⟨v,rd⟩ := reads y List.mem_cons_self
            have l : sc.arg (.fvar y) = .ok v := (operand rd eq).lookup
            rw [l] at look; cases look
            exact ⟨rd.root e, fun lentAll => lent_ok model rd (lentAll _ List.mem_cons_self) _ e⟩
        · exact .inl h
      · exact .inr ⟨kept.1,fun l => kept.2 (fun _ h => l _ (List.mem_cons_of_mem _ h))⟩

theorem send {args : Array Arg} {g : Name} {decl : Decl} {recursive : Bool}
    (found : m.program.findDecl? g = some decl) (rhs : e.value = .fap g args)
    (ty : ImpureType.ofExpr? e.type = some u) (fit : edgeFits tier t u)
    (nonempty : decl.params.isEmpty = false)
    (arg : arguments Γ (callSignature tier decl.params.toList) args.toList = some Γ)
    (source : recursive → lentArgs Γ args)
    (invokeProof : Recur R m f d result → Invoke R m g decl t recursive)
    (tail : Segment R m f d result (bind Γ e (boundType t u)) k) :
    Segment R m f d result Γ (.let e k) := by
  intro again base fr σ anchor fund hold stack cont root rt sc γ model eq res back
  intro h0 sameHeap
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model eq arg
  have same' := eq_of_model model post same
  subst δ
  have none : ls = [] := by
    have := move.length_eq
    simp at this; exact this
  subst ls
  let q := locals (γ ++ σ) base
  obtain ⟨inputs,perm⟩ := pass.edge q
  have saved : Stack m base (.bind sc e.fvarId u k :: fr) (γ ++ σ) fund hold := by
    refine ⟨stack.align (k := k) eq,stack.saved,?_⟩
    rw [(splitRoots γ σ base).2]
    exact fun i mem => (List.mem_append.mp mem).elim (Fields.loans model _) (stack.loans _)
  have seen : ∀ (r : Roots) i, i ∈ (actuals decl.params.toList vs.toList r).borrowed →
      i ∈ r.borrowed ∨ (i ∈ q.owned ++ q.borrowed ∧ (recursive → i ∈ fund)) := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases h : args.toList.mapM sc.arg with
    | error => rw [h] at act; contradiction
    | ok vals =>
      rw [h] at act; cases act
      rw [List.toList_toArray]
      intro r i mem
      rcases loans (base := (locals σ base).owned) h model (by simpa using ops.2) eq r i mem with old | new
      · exact .inl old
      · right
        refine ⟨?_,fun recur => new.2 (fun x hx => ?_)⟩
        · unfold q; rw [(splitRoots γ σ base).1,(splitRoots γ σ base).2,← List.append_assoc]
          exact List.mem_append_left _ new.1
        · have hs := source recur
          simp only [lentArgs,Array.all_eq_true_iff_forall_mem] at hs
          exact hs (.fvar x) (by simpa using hx)
  apply soon
  refine ⟨keptProducer_call rhs found nonempty ops.1 pass,?_⟩
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.send rhs ty (extendArgs ops σ) ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found,codeRoots,stack.saved]
    obtain ⟨own,lend⟩ := heldArgs decl.params.toList vs.toList q hold
    refine ⟨own.trans (List.Perm.append_left hold perm),?_⟩
    intro i mem
    rcases seen q i (by rw [← lend]; exact mem) with old | new
    · exact .inl old
    · exact (List.mem_append.mp new.1).elim (fun mem => .inr ⟨own.mem_iff.mpr
        (List.mem_append_right _ (perm.mem_iff.mpr mem)),fun _ => rfl⟩) Or.inl
  · intro o _ next act
    have run := code_step act
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨soft,bad⟩
    · have sub : ∀ i ∈ anchor, i ∈ (locals (γ ++ σ) base).owned := by
        rw [(splitRoots γ σ base).1,(changeBase γ _).1]
        exact fun _ h => List.mem_append_right _ (root _ h)
      have lent : ∀ i ∈ (actuals decl.params.toList vs.toList q).borrowed,
          Backed rt.heap q i := by
        have loan : ∀ i ∈ q.borrowed, Backed rt.heap q i := fun i mem =>
          widen (r := {owned := anchor}) sub (back i (saved.loans i mem))
        intro i mem
        rcases seen q i mem with old | new
        · exact loan i old
        · exact (List.mem_append.mp new.1).elim .own (loan i)
      apply invokeProof again saved (resume stack cont root model eq res fit again tail) sub vs rt good back
        h0 sameHeap lent (fun recur i mem => ((seen {} i mem).resolve_left (by simp)).2 recur)
    · left
      apply readyWith
      intro _ _
      refine stopped soft (.argument found bad) (closed := .mismatch found bad) fun o next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

theorem self (again : Recur R m f d result) : Invoke R m f d result true := by
  intro base fr σ anchor fund hold stack cont root xs rt ok back h0 sameHeap _ args
  exact .inr (again _ _ _ ⟨h0,xs,_,_,_,_,_,_,rfl,rfl,stack,cont,ok,sameHeap,root,back,args rfl⟩)

private theorem borrowedOnly (ps : List Param) (vs : List (Value a)) (r : Roots)
    (all : ps.all (·.borrow)) :
    actuals ps vs r = ⟨r.owned,(actuals ps vs ({} : Roots)).borrowed ++ r.borrowed⟩ := by
  suffices ∀ q : Roots, (actuals ps vs q).owned = q.owned ∧
      (actuals ps vs q).borrowed = (actuals ps vs ({} : Roots)).borrowed ++ q.borrowed by
    rw [← (this r).1,← (this r).2]
  induction ps generalizing vs with
  | nil => intro; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    cases vs with
    | nil => intro; exact ⟨rfl,rfl⟩
    | cons v vs =>
      simp only [List.all_cons,Bool.and_eq_true] at all
      specialize ih vs all.2
      intro q
      change (actuals ps vs (q.add v p.borrow)).owned = q.owned ∧
        (actuals ps vs (q.add v p.borrow)).borrowed =
          (actuals ps vs (Roots.add {} v p.borrow)).borrowed ++ q.borrowed
      rw [(ih _).1,(ih _).2,(ih (Roots.add {} v p.borrow)).2]
      cases e : v.loc? <;> simp [Roots.add,all.1,e]

private theorem enter (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : Segment R m f d result (parameters d.params.toList) k)
    (again : Recur R m f d result)
    (stack : Stack m base fr σ fund hold) (cont : Keeps R m base fr σ anchor fund result)
    {xs : Array (Value a)} (ok : Inputs d.params.toList xs.toList)
    (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned) (back : Backing rt.heap anchor fund)
    (h0 : Heap a) (sameHeap : RootFrame h0 rt.heap anchor)
    (args : ∀ i ∈ (actuals d.params.toList xs.toList {}).borrowed, i ∈ fund) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := fund) .nil
    (by rw [borrowedOnly _ _ _ all]; simpa [locals] using args)
  rw [borrowedOnly _ _ _ all] at localsEq
  have nodue := congrArg Roots.owned localsEq
  have lns := congrArg Roots.borrowed localsEq
  simp only [locals,(changeBase γ fund).1,(changeBase γ fund).2,List.append_nil] at nodue lns
  have nil : (locals γ []).owned = [] := List.append_cancel_right (nodue.trans (List.nil_append _).symm)
  have empty := (changeBase γ (locals σ base).owned).1
  rw [nil,List.nil_append] at empty
  let sc : Scope a := {env := (pairs d.params.toList xs.toList).reverse,result := some result}
  have al : sc.env = env γ := by simpa [env,sc] using eq.symm
  have len : d.params.size = xs.size := by simpa using ok.length
  have size : xs.isEmpty = false := by simpa [Array.isEmpty,len] using ne
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.enter ⟨found,reg,size,ty,ok.bind⟩ body
    ⟨stack.align al,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    rw [borrowedOnly _ _ _ all]
    refine ⟨by rw [(splitRoots γ σ base).1,empty],?_⟩
    rw [(splitRoots γ σ base).2,(changeBase γ _).2,lns]
    exact fun i mem => .inl mem
  · intro o _ next e
    simp [step,advance,invoke,found,ok.bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next; exact proof again stack cont root rt sc γ model al rfl back h0 sameHeap

private theorem enterSimple (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : SimpleSegment R m result (parameters d.params.toList) k o)
    (stack : Stack m base fr σ fund hold) (cont : KeepsAt R m base fr σ anchor fund result o)
    {xs : Array (Value a)} (ok : Inputs d.params.toList xs.toList)
    (root : ∀ i ∈ anchor, i ∈ (locals σ base).owned) (back : Backing rt.heap anchor fund)
    (h0 : Heap a) (sameHeap : RootFrame h0 rt.heap anchor)
    (args : ∀ i ∈ (actuals d.params.toList xs.toList {}).borrowed, i ∈ fund) :
    Ready R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩ := by
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := fund) .nil
    (by rw [borrowedOnly _ _ _ all]; simpa [locals] using args)
  rw [borrowedOnly _ _ _ all] at localsEq
  have nodue := congrArg Roots.owned localsEq
  have lns := congrArg Roots.borrowed localsEq
  simp only [locals,(changeBase γ fund).1,(changeBase γ fund).2,List.append_nil] at nodue lns
  have nil : (locals γ []).owned = [] := List.append_cancel_right (nodue.trans (List.nil_append _).symm)
  have empty := (changeBase γ (locals σ base).owned).1
  rw [nil,List.nil_append] at empty
  let sc : Scope a := {env := (pairs d.params.toList xs.toList).reverse,result := some result}
  have al : sc.env = env γ := by simpa [env,sc] using eq.symm
  have len : d.params.size = xs.size := by simpa using ok.length
  have size : xs.isEmpty = false := by simpa [Array.isEmpty,len] using ne
  apply ready
  intro _ p
  refine ⟨⟨γ ++ σ,o⟩,.control (.enter ⟨found,reg,size,ty,ok.bind⟩ body
    ⟨stack.align al,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    rw [borrowedOnly _ _ _ all]
    refine ⟨by rw [(splitRoots γ σ base).1,empty],?_⟩
    rw [(splitRoots γ σ base).2,(changeBase γ _).2,lns]
    exact fun i mem => .inl mem
  · intro o _ next e
    simp [step,advance,invoke,found,ok.bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next; exact proof stack cont root rt sc γ model al rfl back h0 sameHeap

theorem simpleInvokeAt (o : OpenSlots) (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : SimpleSegment R m result (parameters d.params.toList) k o) :
    InvokeAt R m f d result true o := by
  intro base fr σ anchor fund hold stack cont root xs rt ok back h0 sameHeap _ args
  exact .inl (enterSimple found reg ne ty body all proof stack cont ok root back h0 sameHeap (args rfl))

theorem simpleFrameInvokeAt (o : OpenSlots) (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : SimpleSegment R m result (parameters d.params.toList) k o) :
    FramedInvokeAt R m f d result true o := by
  intro base fr σ anchor fund hold stack cont root xs rt ok _ back h0 sameHeap args
  exact .inl (enterSimple found reg ne ty body all proof stack cont ok root back h0 sameHeap (args rfl))

theorem simpleInvoke (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : SimpleSegment R m result (parameters d.params.toList) k) :
    Invoke R m f d result true := by
  exact simpleInvokeAt noSlots found reg ne ty body all proof

def Pending (R : Assumptions a tier clo lax) (m : Module) (f : Name) (d : Decl) (t : ImpureType) :
    Assumptions a tier clo lax := ⟨fun b s c => ∃ S : Assumptions a tier clo lax,
      (∀ b s c, S b s c → R b s c ∨ Call S m f d t b s c) ∧ S b s c⟩

theorem liftCall {S : Assumptions a tier clo lax} {s : State a} {c : Cut a}
    (sub : ∀ b s c, R b s c → S b s c) (call : Call R m f d t base s c) :
    Call S m f d t base s c := by
  obtain ⟨h0,xs,fr,rt,σ,anchor,fund,hold,run,cutEq,stack,cont,inputs,sameHeap,root,back,rest⟩ := call
  exact ⟨h0,xs,fr,rt,σ,anchor,fund,hold,run,cutEq,stack,
    fun old v rt ty h shape => (cont old v rt ty h shape).mono sub,inputs,sameHeap,root,back,rest⟩

theorem sound (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some result) (body : d.value = .code k)
    (all : d.params.toList.all (·.borrow))
    (proof : ∀ S : Assumptions a tier clo lax, Segment S m f d result (parameters d.params.toList) k) :
    Enters R m f d.params result := by
  let P := Pending R m f d result
  let Q : Assumptions a tier clo lax := ⟨fun b s c => R b s c ∨ Call P m f d result b s c⟩
  have unroll : ∀ b s c, P b s c → Q b s c := by
    rintro b s c ⟨S,close,here⟩
    exact (close b s c here).imp_right (liftCall (fun _ _ _ h => ⟨S,close,h⟩))
  have roll : ∀ b s c, Q b s c → P b s c :=
    fun _ _ _ h => ⟨Q,fun _ _ _ h => Or.imp_right (liftCall unroll) h,h⟩
  have again : Recur P m f d result := fun _ _ _ call => roll _ _ _ (.inr call)
  intro base fr σ hold stack cont xs rt ok back
  have first := enter (rt := rt) found reg ne ty body all (proof P) again stack
    (anchor := (locals σ base).owned)
    (fun _ v r h _ _ => (cont v r (by simpa [ne] using h)).mono (fun _ _ _ h => roll _ _ _ (.inl h)))
    ok (fun _ h => h) (fun _ h => .own h) rt.heap (RootFrame.refl rt.heap (locals σ base).owned) (by
      rw [borrowedOnly _ _ _ all] at back
      exact fun _ h => back _ (List.mem_append_left _ h))
  refine ⟨Ready P m base,?_,first⟩
  intro s c here
  refine withCheck_iff.mpr ⟨here.represented,?_⟩
  intro pre p
  obtain ⟨dst,rule,tail⟩ := ready_step here pre p
  refine ⟨dst,rule,?_⟩
  intro o adm next act
  rcases tail o adm next act with ready | call
  · exact .inl ready
  rcases unroll _ _ _ call with ordinary |
    ⟨h0,xs,fr,rt,σ,anchor,fund,hold,rfl,rfl,stack,cont,inputs,sameHeap,root,back,args⟩
  · exact .inr ordinary
  · exact .inl (enter found reg ne ty body all (proof P) again stack cont inputs root back h0 sameHeap args)

end Fir.LeanIR.Spec.RC.Walk
