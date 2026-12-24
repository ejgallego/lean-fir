import Fir.LeanIR.Spec.OwnershipFields
import Fir.LeanIR.Spec.OwnershipExchange

/-! Moving the old contents of an exclusive field pays for its release.
The reservation survives control flow until a matching store. The old
value in the physical slot may be dead during this interval. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler Reset
variable {a : WordSize} {m : Module} {tier : Bool} {R : Assumptions a tier}
  {J : Sites} {d : LCNF.FunDecl .impure} {e : LCNF.LetDecl .impure}
  {x y z : FVarId} {t u result : ImpureType} {k : Code} {Γ Δ Θ : Context}
  {base fund : List Location} {γ δ σ : Locals a} {fr : List (Frame a)}
  {sc : Scope a} {rt : Runtime a} {cs : LCNF.Cases .impure}
  {tok flag : Param} {v w : Value a} {h g : Heap a} {i j : Nat} {c : HeapCell a}

private def Bound (i : Nat) (c : HeapCell a) (h : Heap a) : Prop :=
  ∃ d, h[i]? = some d ∧ d.object = c.object ∧ d.persistent = c.persistent ∧
    d.frozen = c.frozen ∧ d.rc ≤ c.rc

private theorem lower {l} {b d : HeapCell a} (bound : Bound i c h) (old : h[l]? = some b)
    (obj : d.object = b.object) (per : d.persistent = b.persistent)
    (frozen : d.frozen = b.frozen) (rc : d.rc ≤ b.rc) :
    Bound i c (h.setIfInBounds l d) := by
  obtain ⟨b',atI,ob,pe,fr,le⟩ := bound
  by_cases eq : l = i
  · subst l; rw [old] at atI; cases atI
    exact ⟨d,by simp [(Array.getElem?_eq_some_iff.mp old).choose],obj.trans ob,per.trans pe,
      frozen.trans fr,Nat.le_trans rc le⟩
  · exact ⟨b',by simp [eq,atI],ob,pe,fr,le⟩

private theorem releaseBound {n} (bound : Bound i c h) (run : releaseAt n h v = .ok g) :
    Bound i c g := by
  induction n generalizing v h g with
  | zero =>
    cases v with
    | object ref => cases ref <;> first | contradiction | (cases run; exact bound)
    | _ => first | contradiction | (cases run; exact bound)
  | succ n ih =>
    cases v with
    | erased => cases run; exact bound
    | scalar => contradiction
    | object ref =>
      cases ref with
      | tagged => cases run; exact bound
      | heap l =>
        rw [releaseAt] at run
        obtain ⟨cell,atL,run⟩ := bind_ok run
        dsimp only at run
        split at run
        · cases run; exact bound
        · obtain ⟨_,_,run⟩ := bind_ok run
          split at run
          · cases run
            exact lower bound (live_ok atL).1 rfl rfl rfl (Nat.sub_le _ _)
          · exact fold_ok (f := releaseAt n) (P := Bound i c) (fun _ _ _ => ih)
              (lower (d := {cell with live := false, rc := 0}) bound (live_ok atL).1 rfl rfl rfl (Nat.zero_le _)) run

/-- Release cannot create a new incoming edge or change the representation
of the reserved object. Its remaining share forces the count to stay one. -/
theorem reserve {b : Constructor a} (shape : c.object = .ctor b) {r : Roots} {check : Bool}
    (old : h[i]? = some c) (ex : c.exclusive) (field : c.object.fields[j]? = some w)
    (paid : Maintained m h noSlots r.shares) (owner : 0 < r.shares i)
    (noLoan : i ∉ r.borrowed) (back : ∀ l ∈ r.borrowed, l ∈ r.owned)
    (repr : w.matchesType .tobject) (guard : check || w.loc?.isSome)
    (refs : ReferenceFields h) :
    ∃ g, Spec.release h w check none = .ok g ∧ Reserved (expose i j) r.shares ∧
      Permissions g (expose i j) r := by
  have keep : Reserved (expose i j) r.shares := by
    intro l ne
    by_cases same : l = i
    · exact same ▸ owner
    · exact False.elim (ne (by simp [Closed,expose,same]))
  have opened := (takeField (r := r.shares) old ex field).preserves paid
  obtain ⟨g,run⟩ := opened.release_progress keep refs repr
  have act : releaseAt h.size h w = .ok g := run
  have actual : Spec.release h w check none = .ok g := by
    cases check
    · simp at guard; simpa [Spec.release,ensure,guard,Bind.bind,Except.bind] using act
    · exact run
  have post := opened.release keep actual
  obtain ⟨d,atI,obj,per,frozen,rc⟩ := releaseBound (i := i) (c := c) ⟨c,old,rfl,rfl,rfl,Nat.le_refl _⟩ act
  obtain ⟨d',found,lc⟩ := post.account.liveAt (Nat.add_pos_left owner _)
  rw [atI] at found; cases found
  have counts := (post.account.atCell atI lc).2
  simp [HeapCell.exclusive] at ex
  simp [ValidRC,per,frozen,ex.1.1.2,ex.1.2] at counts
  have num : r.shares i = 1 ∧ slotCount g (expose i j) i = 0 := by omega
  refine ⟨g,actual,keep,fun l mem => .inl (back _ mem),?_⟩
  intro l n op
  simp [expose] at op
  obtain ⟨rfl,rfl⟩ := op
  refine ⟨num.1,num.2,noLoan,fun cell found => ?_⟩
  rw [atI] at found; cases found
  refine ⟨per.trans ex.1.1.2,frozen.trans ex.1.2,?_⟩
  rw [shape] at field
  exact ⟨b,obj.trans shape,(Array.getElem?_eq_some_iff.mp field).choose⟩

def mask (i : Nat) (js : List Nat) : OpenSlots := fun l n => l == i && js.contains n

theorem mask_single : mask i [j] = expose i j := by funext l n; by_cases h : n = j <;> simp [mask,expose,h]
theorem mask_empty : mask i [] = noSlots := by funext l n; simp [mask,noSlots]
theorem mask_close {js : List Nat} (ne : j ∉ js) :
    (mask i (j::js)).close i j = mask i js := by
  funext l n
  by_cases a : l = i
  · subst l
    by_cases b : n = j
    · subst n; simp [mask,OpenSlots.close,ne]
    · simp [mask,OpenSlots.close,b]
  · simp [mask,OpenSlots.close,beq_eq_false_iff_ne.mpr a]

theorem rights {js : List Nat} {r : Roots} {b : Constructor a}
    (maint : Maintained m h (mask i js) r.shares) (old : h[i]? = some c) (ex : c.exclusive)
    (obj : c.object = .ctor b) (slots : ∀ n ∈ js, n < b.objectFields.size)
    (owner : 0 < r.shares i) (noLoan : i ∉ r.borrowed)
    (back : ∀ l ∈ r.borrowed, l ∈ r.owned) : Permissions h (mask i js) r := by
  simp [HeapCell.exclusive] at ex
  have counts := (maint.account.atCell old ex.1.1.1).2
  simp [ValidRC,ex.1.1.2,ex.1.2,ex.2] at counts
  have num : r.shares i = 1 ∧ slotCount h (mask i js) i = 0 := by omega
  refine ⟨fun l mem => .inl (back _ mem),?_⟩
  intro l n op
  simp [mask] at op
  obtain ⟨rfl,mem⟩ := op
  refine ⟨num.1,num.2,noLoan,fun cell eq => ?_⟩
  rw [old] at eq; cases eq
  exact ⟨ex.1.1.2,ex.1.2,b,obj,slots n mem⟩

variable {js : List Nat}

def Opened (R : Assumptions a tier) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (x : FVarId) (slots : List Nat) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → ∀ i, sc.get x = .ok (.object (.heap i)) →
      (slots = [] → Unique rt sc x) →
      Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,mask i slots⟩

theorem filled (tail : Reusing R m result J Γ x k) : Opened R m result J Γ x [] k := by
  intro base fr σ stack cont rt sc γ model eq res captured i _ ex
  rw [mask_empty]; exact tail stack cont rt sc γ model eq res captured (ex rfl)

theorem eq_of_model (model : Models fund Γ γ) (post : Models fund Γ δ) (eq : env δ = env γ) :
    δ = γ := by
  induction model generalizing δ with
  | nil => cases post; rfl
  | cons _ _ _ ih =>
    cases post with
    | cons _ _ more =>
      simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at eq
      rw [ih more eq.2,eq.1.2]

theorem borrowSubset {act : Action} {frame : List Location} (model : Models fund Γ γ)
    (use : access act x Γ = some (u,Δ)) (post : Models fund Δ δ) (same : env δ = env γ) :
    ∀ i, i ∈ (locals δ frame).borrowed → i ∈ (locals γ frame).borrowed := by
  induction model generalizing Δ δ with
  | nil => contradiction
  | @cons y v t r Γ γ ty loan model ih =>
    by_cases h : x = y
    · subst y
      cases adj : adjust act t r with
      | none => simp [access,adj] at use
      | some s =>
        simp [access,adj] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          have eq := eq_of_model model post same.2
          rw [same.1.2,eq]
          have imp : s.borrows → r.borrows := by
            rcases r with _ | n | (_|n)
            · contradiction
            · exact fun _ => trivial
            · cases act <;> cases h : Check.mayHeap t <;> simp [adjust,h] at adj <;> subst s <;> simp [Role.borrows]
            · cases act <;> simp [adjust] at adj <;> subst s <;> simp [Role.borrows]
          intro i mem
          cases r <;> cases s <;> cases e : v.loc? <;>
            simp [locals,e,Role.borrows] at imp mem ⊢ <;> grind
    · cases rest : access act x Γ with
      | none => simp [access,h,rest] at use
      | some pair =>
        obtain ⟨w,E⟩ := pair
        simp [access,h,rest] at use; obtain ⟨rfl,rfl⟩ := use
        cases post with
        | cons _ _ post =>
          simp only [env,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
          rw [same.1.2]
          intro i mem
          have sub := ih rest post same.2 i
          cases r <;> cases e : v.loc? <;> simp [locals,e] at mem ⊢ <;> grind

theorem fillSlot {ty} (soft : tier = true) (getVal : access .spend z Γ = some (u,Δ))
    (ref : u.isObjectField) (keep : access .read x Δ = some (ty,Θ))
    (ne : j ∉ js) (tail : Opened R m result J Δ x js k) :
    Opened R m result J Γ x (j::js) (.oset x j (.fvar z) k) := by
  intro base fr σ stack cont rt sc γ model eq res captured i get _
  obtain ⟨v,δ,read,repr,post,same,_,move⟩ := access_sound model getVal
  have vr := (repr.widen (u := .tobject) (.inr ⟨rfl,ref⟩)).matches
  have align := eq.trans same.symm
  have val := (operand read eq).lookup
  apply readyWith
  intro pre p
  obtain ⟨c,b,old,ex,_,_,obj,lt⟩ := pre.heap.opened i j (by simp [mask])
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  let next := {b with objectFields := b.objectFields.setIfInBounds j v}
  let outCell := {c with object := .ctor next}
  let out := {rt with heap := rt.heap.setIfInBounds i outCell}
  have paid : (codeRoots m fr (γ ++ σ) base).shares =
      Spec.pay (codeRoots m fr (δ ++ σ) base).shares v :=
    tokenShares (by rw [stack.owners,stack.owners]; exact move)
  have owner : 0 < (codeRoots m fr (δ ++ σ) base).shares i := by
    obtain ⟨v',_,r,_⟩ := access_sound post keep
    have e := (operand r align).lookup
    rw [get] at e; cases e
    apply List.count_pos_iff.mpr
    have mem := (extend r σ).root (base := base) (i := i) rfl
    rw [codeRoots,stack.saved]
    rcases List.mem_append.mp mem with yes | loan
    · exact yes
    · have h := stack.backed post
      rw [codeRoots,stack.saved] at h
      exact h _ loan
  have perm : Maintained m rt.heap (mask i (j::js)) (codeRoots m fr (γ ++ σ) base).shares :=
    pre.heap.maintained
  obtain ⟨layout,att⟩ := storeLayout (p := mask i js) perm
    (fun n diff h => by simpa [mask,diff] using h) old ex owner paid vr obj (Array.getElem?_eq_getElem lt)
  have row := RowChange.store (i := i) (j := j) (r := (codeRoots m fr (δ ++ σ) base).shares)
    (d := outCell) (o := mask i (j::js)) (v := v) live (by simp [mask])
    (by simp [outCell,next,HeapObject.fields,lt]) layout (by simp [outCell,next,obj,HeapObject.fields])
    (by intro n diff; simp [outCell,next,obj,HeapObject.fields,Ne.symm diff])
  rw [mask_close ne,← paid] at row
  have postOk := perm.row old ex row att
  have slots (n) (mem : n ∈ js) : n < next.objectFields.size := by
    obtain ⟨c',b',old',_,_,_,shape,bound⟩ := pre.heap.opened i n (by simp [mask,mem])
    rw [old] at old'; cases old'; rw [obj] at shape; cases shape
    simpa [next] using bound
  have noLoan : i ∉ (codeRoots m fr (δ ++ σ) base).borrowed := by
    intro mem
    apply (pre.heap.opened i j (by simp [mask])).choose_spec.choose_spec.2.2.1
    change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
    rw [codeRoots,stack.saved,(splitRoots γ σ base).2]
    rw [codeRoots,stack.saved,(splitRoots δ σ base).2] at mem
    exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (borrowSubset model getVal post same i))
  have written : out.heap[i]? = some outCell := by simp [out,(Array.getElem?_eq_some_iff.mp old).choose]
  refine advanceTo (dst := ⟨δ ++ σ, mask i js⟩) (next := ⟨.code sc k,fr,out⟩) soft ?_ (stack.align align) ?_
    (tail stack cont out sc δ post align res captured i get (fun _ => ⟨i,outCell,get,written,ex⟩))
  · intro o
    cases v with
    | scalar => contradiction
    | _ => simp [step,advance,runCode,Scope.arg,get,val,modifyCtor,Value.loc?,live_of old live,
        ex,obj,lt,need,ensure,Bind.bind,Except.bind,pure,Except.pure,out,outCell,next]
  · refine ⟨⟨_,_,_,_,.refl,?_,.refl⟩,
      rights postOk written ex rfl slots owner noLoan (stack.backed post)⟩
    change WriteUse m rt.heap out.heap (mask i (j::js)) (mask i js)
      (codeRoots m fr (γ ++ σ) base).shares (codeRoots m fr (δ ++ σ) base).shares sc x
    exact writeUse get old ex obj row att

def PendingStore (R : Assumptions a tier) (m : Module) (result : ImpureType) (J : Sites)
    (Δ : Context) (tok flag : Param) (slots : List Nat) (k : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (δ : Locals a) (i : Nat),
      Models (locals σ base).owned Δ δ → sc.env = env δ → sc.result = some result →
      Captured J sc.joins sc.env →
      let v := Value.object (a := a) (.heap i)
      Ready R m base ⟨.code (boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag true)) k,fr,rt⟩
        ⟨(⟨flag.fvarId,shareFlag true,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ) ++ σ,mask i slots⟩

theorem selectStore (nonempty : js ≠ []) (ne : flag.fvarId ≠ tok.fvarId) (name : cs.discr = flag.fvarId)
    (pick : Pick cs true k)
    (tail : Opened R m result ((d,(ctx tok flag true Δ).length)::J)
      (ctx tok flag true Δ) tok.fvarId js k) :
    PendingStore R m result J Δ tok flag js (.jp d (.cases cs)) := by
  intro base fr σ stack cont rt sc δ i model eq res captured
  let v := Value.object (a := a) (.heap i)
  let scope := boundScope (boundScope sc tok.fvarId v) flag.fvarId (shareFlag true)
  let dst : Locals a := ⟨flag.fvarId,shareFlag true,.own 0⟩ :: ⟨tok.fvarId,v,.own 0⟩ :: δ
  have post : Models (locals σ base).owned (ctx tok flag true Δ) dst :=
    (model.own tok.fvarId (show HasType v .object from rfl)).own _ rfl
  have al : scope.env = env dst := by simp [scope,boundScope,eq,env,dst]
  have look : scope.get tok.fvarId = .ok v := by
    simp [scope,boundScope,Scope.get,List.lookup,need,beq_eq_false_iff_ne.mpr (Ne.symm ne)]
  apply ready
  intro _ p
  refine ⟨⟨dst ++ σ,mask i js⟩,.control (.jp ⟨stack.align (sc := extendJoin scope d) al,
    .refl _,fun _ mem => .inl mem⟩),?_⟩
  intro o _ next ev
  have run := code_step ev
  cases run
  have op : Operand dst (extendJoin scope d) cs.discr (shareFlag true) := by
    rw [name]; exact ⟨by simp [scope,extendJoin,boundScope,Scope.get,need],.here (by decide)⟩
  apply select (sc := extendJoin scope d) stack al op pick
  apply tail stack cont rt (extendJoin scope d) dst post al res _ i look (fun h => (nonempty h).elim)
  have len : scope.env.length = (ctx tok flag true Δ).length := by rw [al,post.length]
  rw [← len]
  exact .cons d [] captured.push.push

theorem replace {fs : Facts} {check : Bool} (soft : tier = true) (params : d.params = #[tok,flag])
    (tokenTy : ImpureType.ofExpr? tok.type = some .tobject)
    (flagTy : ImpureType.ofExpr? flag.type = some (.scalar .uint8))
    (diff : y ≠ x) (use : access .spend x (close Γ) = some (.object,Δ))
    (rhs : e.value = .oproj j x) (ty : ImpureType.ofExpr? e.type = some t)
    (small : t ≠ .erased ∧ t ≠ .void) (valid : rcType t check)
    (nx : e.fvarId ≠ x) (ny : e.fvarId ≠ y)
    (tail : PendingStore R m result J Δ tok flag [j] d.value) :
    Edge R m result J Γ d x y true
      (.let e (.dec e.fvarId 1 check false none (Reset.send d.fvarId x y true))) fs := by
  intro base fr σ stack cont rt sc γ fund model eq res js _ _ ex
  obtain ⟨γ',plain,sameEnv,sub,paid⟩ := discharge model (locals σ base).owned
  obtain ⟨v,δ,seen,val,post,same,_,move⟩ := access_sound plain use
  have al := eq.trans (same.trans sameEnv).symm
  have read := sub _ _ seen
  obtain ⟨i,c,get,old,owner⟩ := ex rfl
  rw [(operand read eq).lookup] at get; cases get
  let v := Value.object (a := a) (.heap i)
  let w := shareFlag (a := a) true
  let scope := boundScope (extendJoin sc d) y w
  have align : scope.env = env (⟨y,w,.own 0⟩::γ) := congrArg ((y,w)::·) eq
  apply projectAt soft rhs ty small stack align (.there diff read)
  intro u fieldTy fact
  obtain ⟨l,c',ptr,atL,_,field,b,obj⟩ := fact
  have loc : i = l := Option.some.inj ptr
  subst l
  rw [old] at atL; cases atL
  let src := boundScope scope e.fvarId u
  let δ' : Locals a := ⟨e.fvarId,u,.moved⟩::⟨y,w,.own 0⟩::γ'
  let r := codeRoots m fr (δ' ++ σ) base
  have model' : Models (locals σ base).owned
      (⟨e.fvarId,t,.moved⟩::⟨y,.scalar .uint8,.own 0⟩::close Γ) δ' :=
    .cons fieldTy (fun h => h.elim) (plain.own _ rfl)
  have al' : src.env = env δ' := congrArg ((e.fvarId,u)::·) (congrArg ((y,w)::·) (eq.trans sameEnv.symm))
  have move' : r.owned.Perm (i::(locals δ (locals σ base).owned).owned) := by
    unfold r; rw [stack.owners]
    change (locals γ' (locals σ base).owned).owned.Perm _
    simpa [Change,tokens,Value.loc?] using move
  have count : r.owned.count i = (locals δ (locals σ base).owned).owned.count i + 1 := by
    rw [move'.count_eq]; simp
  have positive : 0 < r.shares i := by simp [Roots.shares,count]
  have look : src.get e.fvarId = .ok u := by simp [src,boundScope,Scope.get,need]
  have guard := rc_repr fieldTy valid
  apply readyWith
  intro pre p
  have shares : (codeRoots m fr ((⟨e.fvarId,u,.loan⟩::⟨y,w,.own 0⟩::γ) ++ σ) base).shares =
      r.shares := by
    unfold r Roots.shares
    rw [stack.owners,stack.owners]
    have imm : w.loc? = none := rfl
    cases h : u.loc? <;> simp [δ',locals,imm,paid,h]
  have maint : Maintained m rt.heap noSlots r.shares := by rw [← shares]; exact pre.heap.maintained
  have absent : i ∉ (locals σ base).owned := by
    intro mem
    have more := List.count_pos_iff.mpr (post.kept i mem)
    have h := owner
    simp [HeapCell.exclusive] at h
    have rc := (maint.account.atCell old h.1.1.1).2
    simp [ValidRC,h.1.1.2,h.1.2,h.2,Roots.shares,count] at rc
    omega
  have noLoan : i ∉ r.borrowed := by
    unfold r
    rw [codeRoots,stack.saved,(splitRoots δ' σ base).2]
    exact fun mem => absent ((List.mem_append.mp mem).elim (model'.loans i) (stack.loans i))
  obtain ⟨g,act,keep,perm⟩ := reserve obj old owner field maint positive noLoan (stack.backed model')
    guard.1 guard.2 (referenceFields pre.heap)
  let out := {rt with heap := g}
  refine advanceTo (dst := ⟨δ' ++ σ,expose i j⟩)
    (next := ⟨.code src (Reset.send d.fvarId x y true),fr,out⟩) soft ?_ (stack.align al') ?_ ?_
  · intro o
    change step _ _ _ ⟨.code src (.dec _ _ _ _ _ _),fr,rt⟩ = _
    simp [step,advance,runCode,look,act,ensure,Bind.bind,Except.bind,pure,Except.pure,out]
  · refine ⟨⟨_,_,_,_,takeField old owner field,?_,.refl⟩,perm⟩
    refine ⟨rfl,keep,fun z hit => ?_⟩
    change src.get e.fvarId = _ at hit
    rw [look] at hit; cases hit
    exact congrArg (fun s => Spec.pay s u) shares
  · have rx : Reads x v δ' := .there nx (.there diff seen)
    have ry : Reads y w δ' := .there ny (.here (by decide))
    refine jumpPairAt (fast := true) (v := v) params tokenTy flagTy stack post al rfl
      (by simp [src,scope,boundScope,extendJoin]) ?_ val ?_ move
      (by have h := tail stack cont out sc δ i post al res js; simpa only [mask_single] using h)
    · intro l mem n
      have ne : l ≠ i := by intro eq; subst l; contradiction
      simp [expose,ne]
    · refine ⟨?_,?_⟩
      · rw [Array.mapM_eq_mapM_toList]
        simp [Scope.arg,(operand rx al').lookup,(operand ry al').lookup,w,List.mapM_cons,
          Bind.bind,Except.bind,pure,Except.pure]; rfl
      · intro a mem; simp at mem; rcases mem with rfl | rfl
        · exact ⟨_,rx⟩
        · exact ⟨_,ry⟩

end Fir.LeanIR.Spec.RC.Fields
