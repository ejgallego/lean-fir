import Fir.LeanIR.Spec.OwnershipLoans

/-! Imports with a borrowed result. The value is an element of an array
argument, or the default argument of a read that has one. So the call is one
more read of a field segment, and its result is a loan with those arguments as
parents: it ends when one of them can no longer be read. -/
namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
  {hold : List Location} {base fund anchor : List Location} {γ σ : Locals a}
  {fr : List (Frame a)} {sc : Scope a} {rt : Runtime a} {t result : ImpureType}
  {k : Code} {Γ : Context} {J : Sites}

/-- Every pointer among evaluated arguments is a root of the scope. -/
theorem operandRoots {args : List Arg} {vs : List (Value a)}
    (act : args.mapM sc.arg = .ok vs) (reads : ∀ x, .fvar x ∈ args → ∃ v, Reads x v γ)
    (eq : sc.env = env γ) :
    ∀ v ∈ vs, ∀ i, pointsTo v i → i ∈ (locals γ base).owned ++ (locals γ base).borrowed := by
  induction args generalizing vs with
  | nil => cases act; intro v mem; cases mem
  | cons arg args ih =>
    rw [List.mapM_cons] at act
    obtain ⟨w,look,act⟩ := bind_ok act
    obtain ⟨ws,rest,act⟩ := bind_ok act
    cases act
    intro v mem i pt
    rcases List.mem_cons.mp mem with rfl | mem
    · cases arg with
      | type => contradiction
      | erased => cases look; contradiction
      | fvar y =>
        obtain ⟨u,rd⟩ := reads y List.mem_cons_self
        have l : sc.arg (.fvar y) = .ok u := (operand rd eq).lookup
        rw [l] at look; cases look
        exact rd.root pt
    · exact ih rest (fun _ h => reads _ (List.mem_cons_of_mem _ h)) v mem i pt

/-- A loan among the roots of a call is a loan of the caller or a pointer
of an argument. -/
theorem actualLoans (ps : List Param) (vs : List (Value a)) (r : Roots) :
    ∀ i ∈ (actuals ps vs r).borrowed, i ∈ r.borrowed ∨ ∃ v ∈ vs, pointsTo v i := by
  induction ps generalizing vs r with
  | nil => exact fun i mem => .inl mem
  | cons p ps ih =>
    cases vs with
    | nil => exact fun i mem => .inl mem
    | cons v vs =>
      intro i mem
      have step : actuals (p :: ps) (v :: vs) r = actuals ps vs (r.add v p.borrow) := rfl
      rw [step] at mem
      rcases ih vs _ i mem with old | ⟨w,inside,pt⟩
      · cases e : v.loc? <;> cases b : p.borrow <;> simp [Roots.add,e,b] at old
        · exact .inl old
        · exact .inl old
        · exact .inl old
        · rcases old with rfl | old
          · exact .inr ⟨v,List.mem_cons_self,e⟩
          · exact .inl old
      · exact .inr ⟨w,List.mem_cons_of_mem _ inside,pt⟩

/-- A cell on a path from owned roots is live. -/
theorem backedLive {rt : Runtime a} {r : Roots} {i : Location}
    (own : Ownership m rt r noSlots) (sub : ∀ i ∈ anchor, i ∈ r.owned)
    (path : Backed rt.heap {owned := anchor} i) : LiveAt rt.heap i := by
  induction path with
  | own mem => exact own.rootsLive _ (List.mem_append_left _ (sub _ mem))
  | permanent per =>
    obtain ⟨d,get,live,_⟩ := per
    exact ⟨d,get,live⟩
  | @field parent child slot cell value parentBack parentAt parentLive edge points ih =>
    obtain ⟨rank,graph⟩ := own.graph
    obtain ⟨d,get,live,_,_⟩ := graph parent cell slot value child parentAt parentLive edge rfl points
    exact ⟨d,get,live⟩

/-- The result of a borrowing import is backed by the shares that back its
arguments: it is an element of an argument array, or the default argument. -/
theorem hostLend {q : Request a} {caller : Roots} {oracle : ExternalOracle a}
    {out : Runtime a} {v : Value a}
    (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q)
    (mode : q.resultMode = .borrowed)
    (call : CallState m rt caller q noSlots)
    (sub : ∀ i ∈ anchor, i ∈ caller.owned) (back : Backing rt.heap anchor fund)
    (roots : ∀ x ∈ q.args, ∀ l, pointsTo x l → Backed rt.heap {owned := anchor} l)
    (run : external oracle q rt = .ok (out,v)) :
    Backing out.heap anchor (tokens v ++ fund) ∧ RootFrame rt.heap out.heap anchor ∧
      ∃ report, q.readLoan rt.heap v report := by
  let ptrs := q.args.toList.filterMap Value.loc?
  have wide : Backing rt.heap anchor (ptrs ++ fund) := by
    intro i mem
    rcases List.mem_append.mp mem with arg | old
    · obtain ⟨x,inside,pt⟩ := List.mem_filterMap.mp arg
      exact roots x (Array.mem_toList_iff.mp inside) i pt
    · exact back i old
  obtain ⟨keep,frame⟩ := Walk.hostBacking adm rule call sub wide run
  have run' := run
  unfold external at run'
  obtain ⟨_,_,run'⟩ := bind_ok run'
  unfold Spec.ask at run'
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte] at run'
  obtain ⟨reply,resp,run'⟩ := bind_ok run'
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    have post := adm.preserves rt caller q noSlots rule.valid call
      u h w report (Except.ok.inj resp)
    obtain ⟨val,ev,run'⟩ := bind_ok run'
    have same : val = u := by
      have ck := ev
      simp only [checkedValue,rule.value,Bool.false_eq_true,↓reduceIte] at ck
      obtain ⟨_,_,eq⟩ := bind_ok ck
      cases eq; rfl
    subst val
    have heapEq : out.heap = h ∧ v = u := by
      obtain ⟨_,_,run'⟩ := bind_ok run'
      split at run'
      · obtain ⟨_,_,run'⟩ := bind_ok run'
        obtain ⟨_,_,run'⟩ := bind_ok run'
        obtain ⟨_,_,run'⟩ := bind_ok run'
        cases run'; exact ⟨rfl,rfl⟩
      · obtain ⟨_,_,run'⟩ := bind_ok run'
        obtain ⟨_,_,run'⟩ := bind_ok run'
        cases run'; exact ⟨rfl,rfl⟩
    obtain ⟨heapEq,rfl⟩ := heapEq
    refine ⟨?_,frame,report,post.loan mode⟩
    intro i mem
    rcases List.mem_append.mp mem with now | prev
    · have pt : pointsTo v i := by
        cases e : v.loc? <;> simp [tokens,e] at now
        subst now; exact e
      obtain ⟨l,c,xs,idx,n,argAt,_,old,live,shape,_,_,alt⟩ := post.loan mode
      rcases alt with ⟨elem,_⟩ | ⟨_,_,deflt,_,_⟩
      · have parent : Backed rt.heap {owned := anchor} l :=
          roots _ (Array.mem_of_getElem? argAt) l rfl
        obtain ⟨d,new,obj,after⟩ := frame l old parent
        have alive : LiveAt h l := by
          have own : Ownership m {rt with heap := h, world := w}
              (caller.add v (q.resultMode == .borrowed)) noSlots := post.preserved
          refine backedLive (rt := {rt with heap := h, world := w}) own (fun j inside => ?_)
            (heapEq ▸ after)
          have keepOwned := sub j inside
          cases e : v.loc? <;> cases b : (q.resultMode == ResultMode.borrowed) <;>
            simp [Roots.add,e,keepOwned]
        obtain ⟨d',get',lv⟩ := alive
        rw [heapEq] at new
        rw [new] at get'; cases get'
        rw [heapEq]
        exact .field (heapEq ▸ after) new lv (by rw [obj,shape]; exact elem) pt
      · exact keep i (List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨v,Array.mem_toList_iff.mpr (Array.mem_of_getElem? deflt),pt⟩))
    · exact keep i (List.mem_append_right _ prev)

/-- The run of a borrowing read: the call, the host step and the binding of
the borrowed result. No share moves; the result is a loan of the body. -/
theorem lendAt (soft : tier = true) {f : Name} {decl : Decl} {attr : ExternAttrData}
    {d : LCNF.LetDecl .impure} {args : Array Arg} {vs : Array (Value a)}
    (rhs : d.value = .fap f args)
    (ty : ImpureType.ofExpr? d.type = some t)
    (found : m.program.findDecl? f = some decl) (kind : decl.value = .extern attr)
    (reg : (m.metaOf f).initClass = .regular) (ne : decl.params.isEmpty = false)
    (res : ImpureType.ofExpr? decl.type = some t)
    (unique : (decl.params.toList.map (·.fvarId)).Nodup) (leaf : isPanicCore f attr = false)
    (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .borrowed)
    (stack : Stack m base fr σ (held := hold)) (model : Models fund Γ γ) (eq : sc.env = env γ)
    (ops : Operands γ sc args vs)
    (pass : Passed (callSignature tier decl.params.toList) vs.toList [])
    (back : Backing rt.heap (locals γ (locals σ base).owned).owned fund)
    (tail : ∀ w (out : Runtime a), HasType w t →
      Backing out.heap (locals γ (locals σ base).owned).owned (tokens w ++ fund) →
      RootFrame rt.heap out.heap (locals γ (locals σ base).owned).owned →
      (∃ report, (⟨f,decl.params,t,vs,(m.metaOf f).publicIO,attr,.borrowed⟩ : Request a).readLoan
        rt.heap w report) →
      Ready R m base ⟨.code (boundScope sc d.fvarId w) k,fr,out⟩
        (cut ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ))) :
    Ready R m base ⟨.code sc (.let d k),fr,rt⟩ (cut (γ ++ σ)) := by
  let lexical := locals (γ ++ σ) base
  have saved : ∀ r, savedRoots m (Frame.bind sc d.fvarId t k :: fr) r = {r with owned := hold ++ r.owned} :=
    stack.saved
  have act : args.toList.mapM sc.arg = .ok vs.toList := by
    have h := ops.1
    rw [Array.mapM_eq_mapM_toList] at h
    cases e : args.toList.mapM sc.arg with
    | error => rw [e] at h; contradiction
    | ok vals => rw [e] at h; cases h; rfl
  have argRoots : ∀ v ∈ vs.toList, ∀ i, pointsTo v i →
      i ∈ (locals γ (locals σ base).owned).owned ++ (locals γ (locals σ base).owned).borrowed :=
    operandRoots act (by simpa using ops.2) eq
  have perm := (pass.edge lexical).2
  obtain ⟨own,lend⟩ := heldArgs decl.params.toList vs.toList lexical hold
  -- the returned loan is bound
  have bound : ∀ w (out : Runtime a), HasType w t →
      Backing out.heap (locals γ (locals σ base).owned).owned (tokens w ++ fund) →
      RootFrame rt.heap out.heap (locals γ (locals σ base).owned).owned →
      (∃ report, (⟨f,decl.params,t,vs,(m.metaOf f).publicIO,attr,.borrowed⟩ : Request a).readLoan
        rt.heap w report) →
      Ready R m base ⟨.ret w .borrowed,Frame.bind sc d.fvarId t k :: fr,out⟩ (cut (γ ++ σ)) := by
    intro w out val backing frame read
    have ck : checkedValue w t = .ok w := val
    have borrowedMode : (ResultMode.borrowed == ResultMode.borrowed) = true := by decide
    have align : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.loan⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    apply ready
    intro _ p
    refine ⟨cut ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ),.control (.resume ck
      ⟨stack.align align,?_,?_⟩),?_⟩
    · simp only [atCut,State.roots,saved,stack.saved,List.cons_append]
      cases h : w.loc? <;> simp [locals,Roots.add,h,borrowedMode]
    · simp only [atCut,State.roots,saved,stack.saved,List.cons_append]
      intro i mem
      left
      cases h : w.loc? <;> simp [locals,Roots.add,h,borrowedMode] at mem ⊢ <;> exact mem
    · intro o _ next e
      simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at e
      subst next; exact tail w out val backing frame read
  -- the host answers
  have called : Ready R m base ⟨.call f vs,Frame.bind sc d.fvarId t k :: fr,rt⟩ (cut (γ ++ σ)) := by
    rcases (pass.edge lexical).1 with inputs | ⟨soft,bad⟩
    case inr =>
      apply readyWith
      intro _ _
      exact stopped soft (.argument found bad) (closed := .mismatch found bad) fun o next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h
    let q : Request a := ⟨f,decl.params,t,vs,(m.metaOf f).publicIO,attr,.borrowed⟩
    have len : decl.params.size = vs.size := by simpa using inputs.length
    have host : HostRule m q :=
      ⟨reg,by simpa [q,Array.isEmpty,len] using ne,
        ⟨rfl,decl,found,kind,rfl,res,rfl,mode,_,inputs.bind,inputs.dispatch unique⟩,leaf,value⟩
    apply readyWith
    intro pre p
    have roots : ∀ x ∈ vs, ∀ l, pointsTo x l →
        Backed rt.heap {owned := (locals γ (locals σ base).owned).owned} l := by
      intro x inside l pt
      rcases List.mem_append.mp (argRoots x (Array.mem_toList_iff.mpr inside) l pt) with mine | loan
      · exact .own mine
      · exact back l (loans model _ loan)
    have whole : (locals (γ ++ σ) base).owned = (locals γ (locals σ base).owned).owned :=
      (splitRoots γ σ base).1
    have sponsor : ∀ i, Backed rt.heap {owned := (locals γ (locals σ base).owned).owned} i →
        Backed rt.heap (locals (γ ++ σ) base) i := fun _ => widen fun _ h => by rw [whole]; exact h
    have pending : Stack m base (Frame.bind sc d.fvarId t k :: fr) (γ ++ σ)
        (locals (γ ++ σ) base).borrowed hold := ⟨stack.align (k := k) eq,stack.saved,fun _ h => h⟩
    have backed : CallerBacked rt.heap noSlots
        (codeRoots m (Frame.bind sc d.fvarId t k :: fr) (γ ++ σ) base) q := by
      refine pending.callerBacked fun i mem => sponsor i ?_
      rcases actualLoans _ _ _ i mem with old | ⟨x,inside,pt⟩
      · rw [(splitRoots γ σ base).2] at old
        exact (List.mem_append.mp old).elim (fun loan => back i (loans model i loan))
          fun loan => .own (frameKept _ _ i (stack.loans i loan))
      · exact roots x (Array.mem_toList_iff.mp inside) i pt
    refine hosted host (by simp [soft]) backed ?_
    rw [codeRoots,saved] at backed
    intro o adm next e
    change step m p o ⟨.call q.name q.args,Frame.bind sc d.fvarId t k :: fr,rt⟩ = _ at e
    rw [step,host.advance_eq] at e
    cases reply : external o q rt with
    | error fault => rw [reply] at e; cases fault <;> contradiction
    | ok pair =>
      obtain ⟨out,v⟩ := pair
      rw [reply] at e; cases e
      have init : Ownership m rt (requestRoots
          {lexical with owned := hold ++ lexical.owned} q) noSlots := by
        have initial := pre.heap
        simp only [State.roots,saved,Roots.arguments,found] at initial
        exact initial
      have sub : ∀ i ∈ (locals γ (locals σ base).owned).owned, i ∈ hold ++ lexical.owned := by
        intro i mem
        refine List.mem_append_right _ ?_
        show i ∈ (locals (γ ++ σ) base).owned
        rw [(splitRoots γ σ base).1]; exact mem
      obtain ⟨backing,frame,read⟩ := hostLend adm host rfl ⟨init,fun _ _ _ => rfl,backed⟩ sub back roots reply
      exact bound v out (host_type host reply) backing frame read
  -- the call
  apply ready
  refine ⟨keptProducer_call rhs found ne ops.1 pass,?_⟩
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.send rhs ty (extendArgs ops σ)
    ⟨stack.align (k := k) eq,?_,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved,actual_roots found,codeRoots,stack.saved]
    exact own.trans (List.Perm.append_left hold perm)
  · simp only [atCut,State.roots,saved,actual_roots found,codeRoots,stack.saved]
    intro i mem
    rw [lend] at mem
    rcases actualLoans _ _ _ i mem with old | ⟨v,inside,pt⟩
    · exact .inl old
    · rcases List.mem_append.mp (argRoots v inside i pt) with mine | loan
      · refine .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr ?_)),fun _ => rfl⟩
        show i ∈ (locals (γ ++ σ) base).owned
        rw [(splitRoots γ σ base).1]; exact mine
      · left
        show i ∈ (locals (γ ++ σ) base).borrowed
        rw [(splitRoots γ σ base).2]
        exact List.mem_append_left _ loan
  · intro o _ next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next; exact called

/-- Each argument of a call has the value that its variable had. -/
theorem argAt {args : Array Arg} {vs : Array (Value a)} {i : Nat} {v : Value a}
    (act : args.mapM sc.arg = .ok vs) (at_ : vs[i]? = some v) :
    ∃ x, args[i]? = some x ∧ sc.arg x = .ok v := by
  rw [Array.mapM_eq_mapM_toList] at act
  cases run : args.toList.mapM sc.arg with
  | error => rw [run] at act; contradiction
  | ok vals =>
    rw [run] at act; cases act
    replace at_ : vals[i]? = some v := by simpa using at_
    rw [← Array.getElem?_toList]
    generalize args.toList = xs at run
    induction xs generalizing vals i with
    | nil => cases run; simp at at_
    | cons x xs ih =>
      rw [List.mapM_cons] at run
      obtain ⟨w,look,run⟩ := bind_ok run
      obtain ⟨ws,rest,run⟩ := bind_ok run
      cases run
      cases i with
      | zero => simp at at_; subst at_; exact ⟨x,rfl,look⟩
      | succ i => simpa using ih _ (by simpa using at_) rest

/-- The record of a borrowing read. The array is the parent. The reporting
read may return its default argument, which is then a parent as well. -/
def lentFrom (f : Name) (args : Array Arg) (z : FVarId) : Facts :=
  if f == `Array.get!InternalBorrowed then
    match (args[2]? : Option Arg), (args[1]? : Option Arg) with
    | some (.fvar x), some (.fvar y) => [⟨x,.element (some y),z⟩]
    | some (.fvar x), _ => [⟨x,.element none,z⟩]
    | _, _ => []
  else match (args[1]? : Option Arg) with
    | some (.fvar x) => [⟨x,.element none,z⟩]
    | _ => []

def LoanState.lend (ls : LoanState) (Γ : Context) (f : Name) (args : Array Arg) (z : FVarId) :
    LoanState :=
  ⟨ls.depth+1,lentFrom f args z ++ prune (ls.keep Γ).facts z⟩

def unshadowed (args : Array Arg) (z : FVarId) : Bool :=
  args.toList.all fun | .fvar y => y != z | _ => true

/-- The loan clause of the host gives the record. -/
theorem lentKnown {q : Request a} {args : Array Arg} {z : FVarId} {w : Value a} {report : Option String}
    (act : args.mapM sc.arg = .ok q.args) (fresh : unshadowed args z = true)
    (frame : RootFrame h g anchor)
    (roots : ∀ x ∈ q.args, ∀ l, pointsTo x l → Backed h {owned := anchor} l)
    (read : q.readLoan h w report) : Known g (boundScope sc z w) (lentFrom q.name args z) := by
  have ne : ∀ {i : Nat} {y : FVarId}, args[i]? = some (LCNF.Arg.fvar y : Arg) → y ≠ z := by
    intro i y hit
    have := List.all_eq_true.mp fresh _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit))
    simpa using this
  obtain ⟨l,c,xs,idx,n,argAt',_,old,_,shape,_,_,alt⟩ := read
  obtain ⟨arr,arrAt,arrGet⟩ := argAt act argAt'
  obtain ⟨x,rfl⟩ : ∃ x, arr = LCNF.Arg.fvar x := by
    cases arr with
    | fvar x => exact ⟨x,rfl⟩
    | erased => cases arrGet
    | type => contradiction
  obtain ⟨d,new,obj,_⟩ := frame l old (roots _ (Array.mem_of_getElem? argAt') l rfl)
  have name : (boundScope sc z w).get z = .ok w := by simp [boundScope,Scope.get,need]
  have element : ∀ o : Option FVarId, xs[n]? = some w → (Origin.element o).Holds g sc x w :=
    fun o elem => .inr (.inr ⟨l,d,n,arrGet,new,by rw [obj,shape]; exact elem⟩)
  unfold lentFrom
  by_cases bang : (q.name == `Array.get!InternalBorrowed) = true
  · simp only [bang,↓reduceIte] at arrAt alt ⊢
    rw [arrAt]
    rcases alt with ⟨elem,_⟩ | ⟨_,_,dflt,_⟩
    · split
      next y _ hit =>
        intro f mem
        cases List.mem_singleton.mp mem
        rename_i arrEq
        cases arrEq
        exact ⟨w,name,(element _ elem).push (ne arrAt) (by simpa [Origin.fallback] using ne hit)⟩
      next arrEq _ =>
        intro f mem
        cases List.mem_singleton.mp mem
        cases arrEq
        exact ⟨w,name,(element _ elem).push (ne arrAt) rfl⟩
      next => intro f mem; cases mem
    · obtain ⟨u,uAt,uGet⟩ := argAt act dflt
      rw [uAt]
      cases u with
      | type => contradiction
      | erased =>
        intro f mem
        cases List.mem_singleton.mp mem
        cases uGet
        exact ⟨_,name,.inl rfl⟩
      | fvar y =>
        intro f mem
        cases List.mem_singleton.mp mem
        exact ⟨w,name,Origin.Holds.push (o := .element (some y)) (.inr (.inl ⟨y,rfl,uGet⟩))
          (ne arrAt) (by simpa [Origin.fallback] using ne uAt)⟩
  · simp only [bang,Bool.false_eq_true,↓reduceIte] at arrAt alt ⊢
    rw [arrAt]
    rcases alt with ⟨elem,_⟩ | ⟨no,_⟩
    · intro f mem
      cases List.mem_singleton.mp mem
      exact ⟨w,name,(element _ elem).push (ne arrAt) rfl⟩
    · contradiction

/-- A borrowing read in a field segment. The arguments pay nothing, and the
result is a loan with the array and the default as parents. The older loans
whose parents are held go on. -/
theorem lend {f : Name} {decl : Decl} {attr : ExternAttrData} {args : Array Arg}
    {e : LCNF.LetDecl .impure} {ls : LoanState} (soft : tier = true)
    (rhs : e.value = .fap f args) (ty : ImpureType.ofExpr? e.type = some t)
    (found : m.program.findDecl? f = some decl) (kind : decl.value = .extern attr)
    (reg : (m.metaOf f).initClass = .regular) (ne : decl.params.isEmpty = false)
    (res : ImpureType.ofExpr? decl.type = some t)
    (unique : (decl.params.toList.map (·.fvarId)).Nodup) (leaf : isPanicCore f attr = false)
    (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .borrowed)
    (pass : arguments Γ (callSignature tier decl.params.toList) args.toList = some Γ)
    (fresh : unshadowed args e.fvarId = true)
    (tail : Segment R m result J (⟨e.fvarId,t,.loan⟩ :: Γ) k (ls.lend Γ f args e.fvarId)) :
    Segment R m result J Γ (.let e k) ls := by
  intro base fr σ hold stack cont rt sc γ fund model eq out js back stable known
  obtain ⟨vs,δ,used,ops,passed,post,same,move⟩ := arguments_sound model eq pass
  have same' := eq_of_model model post same
  subst δ
  have none : used = [] := by
    have := move.length_eq
    simp at this; exact this
  subst used
  have backed : ∀ x ∈ vs, ∀ l, pointsTo x l →
      Backed rt.heap {owned := (locals γ (locals σ base).owned).owned} l := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases run : args.toList.mapM sc.arg with
    | error => rw [run] at act; contradiction
    | ok vals =>
      rw [run] at act; cases act
      intro x mem l pt
      rcases List.mem_append.mp (operandRoots (base := (locals σ base).owned) run
        (by simpa using ops.2) eq x (by simpa using mem) l pt) with mine | loan
      · exact .own mine
      · exact back l (loans model _ loan)
  apply lendAt soft rhs ty found kind reg ne res unique leaf value mode stack model eq ops passed back
  intro w heap val backing frame ⟨_,read⟩
  apply tail stack cont heap (boundScope sc e.fvarId w) _ (tokens w ++ fund)
    (.cons val ?_ (extendFund model _)) (congrArg ((e.fvarId,w) :: ·) eq) out js.push
  · have same : (locals (⟨e.fvarId,w,.loan⟩::γ) (locals σ base).owned).owned =
        (locals γ (locals σ base).owned).owned := by cases h : w.loc? <;> simp [locals,h]
    rw [same]; exact backing
  · exact stable
  · intro f mem
    rcases List.mem_append.mp mem with new | old
    · exact lentKnown ops.1 fresh frame backed read f new
    · exact (known.keep model eq back rfl frame).push _ _ f old
  · intro _ j pt; simp [tokens,show w.loc? = some j from pt]

end Fir.LeanIR.Spec.RC.Fields
