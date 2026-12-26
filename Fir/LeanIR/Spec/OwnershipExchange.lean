import Fir.LeanIR.Spec.OwnershipWrite

/-! An exclusive receiver can transfer a projected field directly to the
caller. Open just that slot during the consuming instruction. An object
write closes it, and a shallow delete must retire every field. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo : Bool} {R : Assumptions a tier clo} {J : Sites}
  {Γ Δ Θ : Context} {result t u : ImpureType} {k body : Code} {x y z : FVarId}
  {rt : Runtime a} {sc : Scope a} {fr : List (Frame a)} {v w : Value a}
  {h : Heap a} {i j : Nat} {c : HeapCell a} {b d : Constructor a} {l : ConstructorLayout}
  {r s : Shares} {o : OpenSlots} {base : List Location} {σ γ : Locals a}

def expose (i j : Nat) : OpenSlots := fun k n => k == i && n == j

theorem closeExpose : (expose i j).close i j = noSlots := by
  funext k n
  simp only [expose,OpenSlots.close,noSlots]
  split <;> simp_all

theorem takeField (old : h[i]? = some c) (ex : c.exclusive) (field : c.object.fields[j]? = some w) :
    Ghost h noSlots r (expose i j) (pay r w) := by
  exact closeExpose ▸ Ghost.take (p := expose i j) old ex (by simp [expose]) field

/-- No incoming edge can point at an exclusive cell with a local share.
Raise its rank above every other cell when attaching a new child. -/
theorem storeLayout {p : OpenSlots} (ok : Maintained m h o r)
    (othersClosed : ∀ n, n ≠ j → p i n = false → o i n = false)
    (old : h[i]? = some c) (ex : c.exclusive) (owner : 0 < s i)
    (paid : r = pay s v) (val : v.matchesType .tobject)
    (obj : c.object = .ctor b) (field : b.objectFields[j]? = some w) :
    let next := {b with objectFields := b.objectFields.setIfInBounds j v}
    ObjectWF m (.ctor next) ∧
      Attaches h o p i (.ctor next) := by
  simp [HeapCell.exclusive] at ex
  obtain ⟨⟨⟨lc,hp⟩,hf⟩,one⟩ := ex
  obtain ⟨wf,rc⟩ := ok.account.atCell old lc
  simp [ValidRC,hp,hf,one] at rc
  have num : r i = s i + if v.loc? = some i then 1 else 0 := by rw [paid]; rfl
  have empty : slotCount h o i = 0 := by omega
  have neq : ¬ pointsTo v i := by
    intro pt
    rw [show v.loc? = some i from pt] at num; simp at num; omega
  have live (l) (pt : pointsTo v l) : LiveAt h l := by
    apply ok.account.liveAt
    rw [paid]; simp [pay,show v.loc? = some l from pt]; omega
  let next := {b with objectFields := b.objectFields.setIfInBounds j v}
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  have placed : next.objectFields[j]? = some v := by simp [next,lt]
  have others (n) (ne : n ≠ j) : next.objectFields[n]? = b.objectFields[n]? := by
    simp [next,Ne.symm ne]
  rw [obj] at wf
  have layout : ObjectWF m (.ctor next) := by
    have same : next.layout = b.layout := by simp [next,Constructor.layout]
    refine ⟨wf.1,same ▸ wf.2.1,same ▸ wf.2.2.1,same ▸ wf.2.2.2.1,?_⟩
    intro u mem
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp (show u ∈ next.objectFields.toList by simpa using mem)
    rw [Array.getElem?_toList] at e
    by_cases eq : n = j
    · subst n; rw [placed] at e; cases e; exact val
    · rw [others _ eq] at e
      exact wf.2.2.2.2 _ (Array.mem_of_getElem? e)
  constructor
  · exact layout
  · obtain ⟨rank,edges,bounded⟩ := ok.bounded
    have other {q : Nat} {c : HeapCell a} {n : Nat} {u l} (cell : h[q]? = some c) (alive : c.live)
        (get : c.object.fields[n]? = some u) (closed : o q n = false) (pt : pointsTo u l) : l ≠ i := by
      intro eq; subst l
      have pos := edge_count cell alive get closed pt
      omega
    refine ⟨fun l => if l = i then h.size else rank l,?_,?_⟩
    · intro q cell n u l atQ alive get cl pt
      obtain ⟨below,perm⟩ := edges q cell n u l atQ alive get cl pt
      dsimp only
      rw [ite_eq_right (other atQ alive get cl pt)]
      split
      · exact ⟨Nat.lt_trans below (bounded q ⟨cell,atQ,alive⟩),perm⟩
      · exact ⟨below,perm⟩
    · intro n u l get cl pt
      change next.objectFields[n]? = some u at get
      dsimp only
      rw [ite_eq_left rfl]
      by_cases eq : n = j
      · subst n; rw [placed] at get; cases get
        rw [ite_eq_right (show l ≠ i by intro e; subst l; exact neq pt)]
        exact bounded l (live l pt)
      · rw [others _ eq] at get
        have edge : c.object.fields[n]? = some u := by rw [obj]; exact get
        rw [ite_eq_right (other old lc edge (othersClosed n eq cl) pt)]
        exact Nat.lt_trans (edges i c n u l old lc edge (othersClosed n eq cl) pt).1 (bounded i ⟨c,old,lc⟩)

theorem storeEdge (ok : Maintained m h o r)
    (othersClosed : ∀ n, n ≠ j → o i n = false) (elsewhere : ∀ q n, q ≠ i → o q n = false)
    (old : h[i]? = some c) (ex : c.exclusive) (owner : 0 < s i)
    (paid : r = pay s v) (val : v.matchesType .tobject)
    (obj : c.object = .ctor b) (field : b.objectFields[j]? = some w) :
    let next := {b with objectFields := b.objectFields.setIfInBounds j v}
    RowChange m i c {c with object := .ctor next} (expose i j) noSlots (pay s v) s ∧
      Attaches h (expose i j) noSlots i (.ctor next) := by
  obtain ⟨layout,rank,edges,bounded⟩ := storeLayout (p := noSlots) ok (fun n h _ => othersClosed n h)
    old ex owner paid val obj field
  let next := {b with objectFields := b.objectFields.setIfInBounds j v}
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  have placed : next.objectFields[j]? = some v := by simp [next,lt]
  have others (n) (ne : n ≠ j) : next.objectFields[n]? = b.objectFields[n]? := by
    simp [next,Ne.symm ne]
  have lc : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  constructor
  · have row := RowChange.store (i := i) (j := j) (r := s) (d := {c with object := .ctor next}) (o := expose i j) lc
      (by simp [expose]) placed layout (by simp [obj,next,HeapObject.fields])
      (by rw [obj]; exact others)
    rw [closeExpose] at row
    exact row
  · refine ⟨rank,?_,bounded⟩
    intro q cell n u l atQ alive get cl pt
    apply edges q cell n u l atQ alive get _ pt
    by_cases same : q = i
    · subst q; exact othersClosed n (by intro e; subst n; simp [expose] at cl)
    · exact elsewhere q n same

/-- Freeze the projected binding until its source slot is consumed. -/
def Exchange (R : Assumptions a tier clo) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (x : FVarId) (l : ConstructorLayout) (z : FVarId) (t : ImpureType)
    (j : Nat) (body : Code) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → Returns R m base fr σ result →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) w,
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → HasType w t →
      ∀ i (c : HeapCell a) (b : Constructor a), sc.get x = .ok (.object (.heap i)) →
        rt.heap[i]? = some c → c.exclusive → c.object = .ctor b → b.layout = l →
        b.objectFields[j]? = some w →
        Ready R m base ⟨.code (boundScope sc z w) body,fr,rt⟩
          (cut ((⟨z,w,.moved⟩ :: γ) ++ σ))

theorem exposeField {d : LCNF.LetDecl .impure} (soft : tier = true)
    (rhs : d.value = .oproj j x) (ty : ImpureType.ofExpr? d.type = some t)
    (small : t ≠ .erased ∧ t ≠ .void)
    (tail : Exchange R m result J Γ x l d.fvarId t j body) :
    Initializing R m result J Γ x l (.let d body) := by
  intro base fr σ stack cont rt sc γ model eq res js i c b get old ex obj lay
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have ct : ctorAt rt.heap (.object (.heap i)) = .ok b := by
    simp [ctorAt,Value.loc?,need,live_of old live,obj,Bind.bind,Except.bind,pure,Except.pure]
  apply readyWith
  refine ⟨keptProducer_of_type ty small (by rw [rhs]; trivial),?_⟩
  intro pre p
  by_cases shape : ReadShape rt.heap (.object (.heap i)) t d.value
  · rw [rhs] at shape
    obtain ⟨b',w,e,field,ck⟩ := shape
    rw [ct] at e; cases e
    have al : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.moved⟩::γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    refine readOnly ?_ (stack.align al) ⟨.refl _,fun _ h => .inl h⟩
      (tail stack cont rt sc γ w model eq res js ck i c b get old ex obj lay field) soft pre
    simp [runCode,evalLet,rhs,ty,get,ct,field,need,continueLet,ck,Bind.bind,Except.bind,
      pure,Except.pure]; rfl
  · refine stopped soft (.read get ?_ (.inl ⟨_,rhs⟩) ty shape) ?_
    · intro q pt; cases pt; exact ⟨_,old,live⟩
    intro o next e
    have run := code_step e
    simp only [runCode,evalLet,ty,need,Bind.bind,Except.bind,rhs,get,ct] at run
    cases f : b.objectFields[j]? with
    | none => simp [f] at run
    | some w =>
      simp only [f,pure,Except.pure] at run
      apply shape; rw [rhs]
      exact ⟨b,w,ct,f,(continue_value small run).1⟩

theorem codeSpend {δ : Locals a} (stack : Stack m base fr σ) (w : Value a) (z : FVarId)
    (move : (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned)) :
    pay (codeRoots m fr ((⟨z,w,.moved⟩::γ) ++ σ) base).shares w =
      pay (codeRoots m fr ((⟨z,w,.own 0⟩::δ) ++ σ) base).shares v := by
  have eq : (codeRoots m fr (γ ++ σ) base).shares =
      pay (codeRoots m fr (δ ++ σ) base).shares v :=
    tokenShares (by rw [stack.owners,stack.owners]; exact move)
  have after : (codeRoots m fr ((⟨z,w,.own 0⟩::δ) ++ σ) base).shares =
      pay (codeRoots m fr (δ ++ σ) base).shares w :=
    tokenShares (by rw [stack.owners,stack.owners,ownTokens])
  rw [after]
  change pay (codeRoots m fr (γ ++ σ) base).shares w = _
  rw [eq]
  funext; unfold pay; omega

theorem exchangeField {ty}
    (soft : tier = true) (zx : x ≠ z) (zy : y ≠ z) (getVal : access .spend y Γ = some (u,Δ))
    (ref : u.isObjectField) (keep : access .read x Δ = some (ty,Θ))
    (tail : Body R m result (⟨z,t,.own 0⟩::Δ) k J) :
    Exchange R m result J Γ x l z t j (.oset x j (.fvar y) k) := by
  intro base fr σ stack cont rt sc γ w model eq res js val i c b get old ex obj lay field
  obtain ⟨v,δ,read,repr,post,same,_,move⟩ := access_sound model getVal
  have vr := (repr.widen (u := .tobject) (.inr ⟨rfl,ref⟩)).matches
  have align := eq.trans same.symm
  have new := post.own z val
  have al : (boundScope sc z w).env = env (⟨z,w,.own 0⟩::δ) := congrArg ((z,w) :: ·) align
  have lift {x : FVarId} {q} (ne : x ≠ z) (ok : sc.get x = .ok q) :
      (boundScope sc z w).get x = .ok q := by
    simp only [Scope.get,boundScope,List.lookup,beq_eq_false_iff_ne.mpr ne]
    exact ok
  have xv := lift zx get
  have yv := lift zy (operand read eq).lookup
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  let d := {b with objectFields := b.objectFields.setIfInBounds j v}
  let out := {rt with heap := rt.heap.setIfInBounds i {c with object := .ctor d}}
  apply readyWith
  intro pre p
  have paid : (codeRoots m fr (γ ++ σ) base).shares =
      pay (codeRoots m fr (δ ++ σ) base).shares v :=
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
  have perm : Maintained m rt.heap noSlots (codeRoots m fr (γ ++ σ) base).shares :=
    pre.heap.maintained
  obtain ⟨row,att⟩ := storeEdge perm (fun _ _ => rfl) (fun _ _ _ => rfl) old ex owner paid vr obj field
  refine advanceTo (dst := cut ((⟨z,w,.own 0⟩::δ) ++ σ))
    (next := ⟨.code (boundScope sc z w) k,fr,out⟩) soft ?_ (stack.align al) ?_
    (tail stack cont out _ _ new al res js.push)
  · intro o
    cases v with
    | scalar => contradiction
    | _ => simp [step,advance,runCode,Scope.arg,xv,yv,modifyCtor,Value.loc?,live_of old live,
        ex,obj,lt,need,ensure,Bind.bind,Except.bind,pure,Except.pure,out,d]
  · refine ⟨⟨_,_,_,_,takeField (j := j) old ex (w := w) (by rw [obj]; exact field),?_,.refl⟩,
      fun l mem => .inl (stack.backed new l mem),by simp [noSlots]⟩
    change WriteUse m rt.heap out.heap (expose i j) noSlots
      (pay (codeRoots m fr ((⟨z,w,.moved⟩::γ) ++ σ) base).shares w)
      (codeRoots m fr ((⟨z,w,.own 0⟩::δ) ++ σ) base).shares (boundScope sc z w) x
    rw [codeSpend stack w z move]
    apply writeUse xv old ex obj _ att
    refine closeExpose (i := i) (j := j) ▸ RowChange.store (o := expose i j) (v := v) (d := {c with object := .ctor d}) (i := i) (j := j)
      live (by simp [expose]) (by simp [HeapObject.fields,d,lt])
      row.layout (by simp [obj,d,HeapObject.fields])
      (by intro n ne; simp [obj,d,HeapObject.fields,Ne.symm ne])

/-- With exactly one object field, taking that field pays the whole
shallow delete. An erased function parameter supplies no such evidence. -/
theorem deleteOne (soft : tier = true) (zx : x ≠ z)
    (arity : l.numObjs = 1) (spentX : access .spend x Γ = some (u,Δ))
    (tail : Body R m result (⟨z,t,.own 0⟩::Δ) k J) :
    Exchange R m result J Γ x l z t 0 (.del x k) := by
  intro base fr σ stack cont rt sc γ w model eq res js val i c b get old ex obj lay field
  obtain ⟨v,δ,read,_,post,same,_,move⟩ := access_sound model spentX
  have e := (operand read eq).lookup
  rw [get] at e; cases e
  have new := post.own z val
  have al : (boundScope sc z w).env = env (⟨z,w,.own 0⟩::δ) :=
    congrArg ((z,w) :: ·) (eq.trans same.symm)
  have xv : (boundScope sc z w).get x = .ok (.object (.heap i)) := by
    simp only [Scope.get,boundScope,List.lookup,beq_eq_false_iff_ne.mpr zx]; exact get
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  let out := {rt with heap := rt.heap.setIfInBounds i {c with live := false,rc := 0}}
  apply readyWith
  intro pre p
  refine advanceTo (dst := cut ((⟨z,w,.own 0⟩::δ) ++ σ))
    (next := ⟨.code (boundScope sc z w) k,fr,out⟩) soft ?_ (stack.align al) ?_
    (tail stack cont out _ _ new al res js.push)
  · intro o
    simp [step,advance,runCode,xv,Value.loc?,live_of old live,ex,obj,need,ensure,
      Bind.bind,Except.bind,pure,Except.pure,out]
  · refine ⟨⟨_,_,_,_,takeField (j := 0) old ex (w := w) (by rw [obj]; exact field),?_,.refl⟩,
      fun l mem => .inl (stack.backed new l mem),by simp [noSlots]⟩
    refine ⟨(by intro h; rw [xv] at h; cases h),?_⟩
    intro v idx cell ev ptr loc
    rw [xv] at ev; cases ev; cases ptr; rw [old] at loc; cases loc
    refine ⟨codeSpend stack w z move,?_,?_⟩
    · funext q n; simp [noSlots,expose]; grind
    · intro j h
      have sz : c.object.fields.size = 1 := by rw [obj]; exact congrArg ConstructorLayout.numObjs lay |>.trans arity
      rw [sz] at h; simp [expose,show j = 0 by omega]

theorem deleteEmpty (soft : tier = true)
    (arity : l.numObjs = 0) (spentX : access .spend x Γ = some (u,Δ))
    (tail : Body R m result Δ k J) : Initializing R m result J Γ x l (.del x k) := by
  intro base fr σ stack cont rt sc γ model eq res js i c b get old ex obj lay
  obtain ⟨v,δ,read,_,post,same,_,move⟩ := access_sound model spentX
  have e := (operand read eq).lookup
  rw [get] at e; cases e
  have al := eq.trans same.symm
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  let out := {rt with heap := rt.heap.setIfInBounds i {c with live := false,rc := 0}}
  apply readyWith
  intro pre p
  refine advanceTo (dst := cut (δ ++ σ)) (next := ⟨.code sc k,fr,out⟩) soft ?_
    (stack.align al) ?_ (tail stack cont out _ _ post al res js)
  · intro o
    simp [step,advance,runCode,get,Value.loc?,live_of old live,ex,obj,need,ensure,
      Bind.bind,Except.bind,pure,Except.pure,out]
  · refine ⟨⟨_,_,_,_,.refl,?_,.refl⟩,
      fun l mem => .inl (stack.backed post l mem),by simp [noSlots]⟩
    refine ⟨(by intro h; rw [get] at h; cases h),?_⟩
    intro v idx cell ev ptr loc
    rw [get] at ev; cases ev; cases ptr; rw [old] at loc; cases loc
    refine ⟨?_,by funext q n; simp [noSlots],?_⟩
    · change (codeRoots m fr (γ ++ σ) base).shares =
        pay (codeRoots m fr (δ ++ σ) base).shares (.object (.heap i) : Value a)
      exact tokenShares (by rw [stack.owners,stack.owners]; exact move)
    · have sz : c.object.fields.size = 0 := by rw [obj]; exact congrArg ConstructorLayout.numObjs lay |>.trans arity
      simp [sz]

end Fir.LeanIR.Spec.RC
