module

public import Fir.LeanIR.Spec.Ownership.Read

/-! Imports with a borrowed result. The value is an element of an array argument, or the default argument of a read that
has one. So its loan has those arguments as parents. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax}
  {base : List Location} {γ σ : Locals a} {F G : Cells a} {Φ : Facts}
  {fr : List (Frame a)} {sc : Scope a} {rt : Runtime a} {t result : ImpureType}
  {k : Code} {Γ : Context} {J : Sites}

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

/-- An argument with a location is a name that the body can read. -/
theorem argRead {args : Array Arg} {vs : Array (Value a)} {i : Nat} {v : Value a} {l : Location}
    (ops : Operands γ sc args vs) (names : sc.env = env γ) (at_ : vs[i]? = some v) (pt : pointsTo v l) :
    ∃ x, args[i]? = some (.fvar x : Arg) ∧ Reads x v γ := by
  obtain ⟨x,arg,get⟩ := argAt ops.1 at_
  cases x with
  | type => contradiction
  | erased => cases get; contradiction
  | fvar x =>
    obtain ⟨u,read⟩ := ops.2 x (Array.mem_of_getElem? arg)
    have same : sc.arg (.fvar x) = .ok u := (operand read names).lookup
    rw [same] at get; cases get
    exact ⟨x,arg,read⟩

/-- The loan clause holds for the result of an import that ran. -/
theorem hostLoan {q : Request a} {caller : Roots} {oracle : ExternalOracle a} {out : Runtime a} {o : OpenSlots}
    {v : Value a} (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q) (mode : q.resultMode = .borrowed)
    (call : CallState m rt caller q o) (run : external oracle q rt = .ok (out,v)) :
    ∃ report, q.readLoan rt.heap v report := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨reply,resp,run⟩ := bind_ok run
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    have post := adm.preserves rt caller q o rule.valid call u h w report (Except.ok.inj resp)
    obtain ⟨val,ev,run⟩ := bind_ok run
    have same : val = u := by
      have ck := ev
      simp only [checkedValue,rule.value,Bool.false_eq_true,↓reduceIte] at ck
      obtain ⟨_,_,eq⟩ := bind_ok ck
      cases eq; rfl
    subst val
    obtain ⟨_,_,run⟩ := bind_ok run
    refine ⟨report,?_⟩
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact post.loan mode
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact post.loan mode

/-- The array is the parent. The reporting read may return its default argument, which is then a parent as well. -/
def lentFrom (f : Name) (args : Array Arg) (z : FVarId) : Facts :=
  List.filter (fun f => !f.origin.needs.contains z) <| if f == `Array.get!InternalBorrowed then
    match (args[2]? : Option Arg), (args[1]? : Option Arg) with
    | some (.fvar x), some (.fvar y) => [⟨z,.element x (some y)⟩]
    | some (.fvar x), _ => [⟨z,.element x none⟩]
    | _, _ => []
  else match (args[1]? : Option Arg) with
    | some (.fvar x) => [⟨z,.element x none⟩]
    | _ => []

/-- A borrowing read. The result is a loan, and the cell of the array is kept from here on. -/
theorem lend {f : Name} {decl : Decl} {attr : ExternAttrData} {args : Array Arg}
    {e : LCNF.LetDecl .impure} (soft : tier = true)
    (rhs : e.value = .fap f args) (ty : ImpureType.ofExpr? e.type = some t)
    (found : m.program.findDecl? f = some decl) (kind : decl.value = .extern attr)
    (reg : (m.metaOf f).initClass = .regular) (ne : decl.params.isEmpty = false)
    (res : ImpureType.ofExpr? decl.type = some t)
    (unique : (decl.params.toList.map (·.fvarId)).Nodup) (leaf : isPanicCore f attr = false)
    (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .borrowed)
    (pass : arguments Γ (callSignature tier decl.params.toList) args.toList = some Γ)
    (kept : held Γ decl.params.toList args.toList) (ok : steady Φ Γ)
    (tail : Body R m result (⟨e.fvarId,t,.loan⟩ :: Γ) k J (lentFrom f args e.fvarId ++ prune (survive Γ Φ) e.fvarId)) :
    Body R m result Γ (.let e k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  refine sendTo false rhs ty found ne nofun pass kept ok stack here fun δ vs G next saved ops same framed good lent => ?_
  have eq := eq_of_model here.model next.model same
  subst δ
  have inputs : Inputs decl.params.toList vs.toList := by
    rcases good with ok | ⟨_,⟨d,k,find,_,body⟩,_⟩
    · exact ok
    · cases found.symm.trans find; rw [kind] at body; contradiction
  let q : Request a := ⟨f,decl.params,t,vs,(m.metaOf f).publicIO,attr,.borrowed⟩
  have len : decl.params.size = vs.size := by simpa using inputs.length
  have host : HostRule m q :=
    ⟨reg,by simpa [q,Array.isEmpty,len] using ne,
      ⟨rfl,decl,found,kind,rfl,res,rfl,mode,_,inputs.bind,inputs.dispatch unique⟩,leaf,value⟩
  left
  apply readyWith
  intro pre p
  have initial : Ownership m rt (requestRoots (codeRoots m (.bind sc e.fvarId t k :: fr) (γ ++ σ) base) q) (holes (γ ++ σ)) := by
    have h := pre.heap
    simp only [State.roots,Roots.arguments,found] at h
    exact h
  have live : ∀ i ∈ (locals (γ ++ σ) base).owned, LiveAt rt.heap i := fun i mem => initial.rootsLive i
    (List.mem_append_left _ (requestRoots_owned _ q i (by
      rw [codeRoots,saved.saved]; exact List.mem_append_right _ mem)))
  have back := saved.callerBacked (q := q) fun i mem =>
    ((lent i mem).caller initial.maintained next.kept live fun _ h => h).1
  refine hosted host (by simp [soft]) saved.reserved pre back ?_
  intro o adm s run
  change step m p o ⟨.call q.name q.args,_,rt⟩ = _ at run
  rw [step,host.advance_eq] at run
  cases reply : external o q rt with
  | error fault => rw [reply] at run; cases fault <;> contradiction
  | ok pair =>
  obtain ⟨out,w⟩ := pair
  rw [reply] at run; cases run
  have state : CallState m rt (codeRoots m (.bind sc e.fvarId t k :: fr) (γ ++ σ) base) q (holes (γ ++ σ)) :=
    ⟨initial,host.closed saved.reserved pre,back⟩
  obtain ⟨report,l,c,xs,idx,n,arrAt,_,old,_,shape,_,_,alt⟩ := hostLoan adm host rfl state reply
  let cell : Cell a := ⟨l,xs,false⟩
  have up {i} (path : Anchored G (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i) :
      Anchored (cell :: G) (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i :=
    path.mono (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h
  have rooted {x v i} (read : Reads x v γ) (pt : pointsTo v i) :
      Anchored (cell :: G) (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i := by
    rcases List.mem_append.mp ((extend read σ).root (base := base) pt) with own | loan
    · exact .own own
    · exact up (next.loans i loan)
  obtain ⟨x,arg,read⟩ := argRead ops here.names arrAt rfl
  have shut := stack.closedRead framed (extend read σ) rfl
  have keep : Kept out.heap (cell :: G) := hostKept adm host state
    (by rw [codeRoots,saved.saved]; exact fun _ h => List.mem_append_right _ h)
    (fun c mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rooted read rfl
      · exact up (saved.cells c mem))
    (fun c' mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨c,old,by rw [shape]; rfl,nofun⟩
      · exact next.kept c' mem)
    live reply
  have val : HasType w t := host_type host reply
  have ck : checkedValue w t = .ok w := val
  have mode' : (ResultMode.borrowed == ResultMode.borrowed) = true := rfl
  have align : (boundScope sc e.fvarId w).env = env (⟨e.fvarId,w,.loan⟩ :: γ) := congrArg ((e.fvarId,w) :: ·) here.names
  have path : ∀ i, pointsTo w i → Anchored (cell :: G) (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i := by
    intro i pt
    rcases alt with ⟨elem,_⟩ | ⟨_,_,dflt,_⟩
    · exact .field List.mem_cons_self (rooted read rfl) elem (shut n) pt
    · obtain ⟨y,_,from_⟩ := argRead ops here.names dflt pt
      exact rooted from_ pt
  have facts : (lentFrom f args e.fvarId).Hold (cell :: G) (Anchored F (locals σ base).owned (holes σ))
      ((e.fvarId,w) :: sc.env) := by
    intro g mem
    obtain ⟨mem,fresh⟩ := List.mem_filter.mp mem
    have get : sc.env.lookup x = some (.object (.heap l)) := need_ok (operand read here.names).lookup
    suffices ∃ o, g = ⟨e.fvarId,o⟩ ∧ o.Holds (cell :: G) (Anchored F (locals σ base).owned (holes σ)) sc.env w by
      obtain ⟨o,rfl,holds⟩ := this
      refine ⟨w,by simp,holds.env fun p need u look => (lookup_ne fun eq => ?_).trans look⟩
      subst eq; simp at fresh; exact fresh need
    by_cases bang : (f == `Array.get!InternalBorrowed) = true
    · have arg : args[2]? = some (.fvar x) := by simpa [q,bang] using arg
      rw [ite_eq_left bang,arg] at mem
      rcases alt with ⟨elem,_⟩ | ⟨_,_,dflt,_⟩
      · split at mem
        next eq _ => cases eq; cases List.mem_singleton.mp mem; exact ⟨_,rfl,.inr (.inr ⟨cell,List.mem_cons_self,n,get,elem⟩)⟩
        next eq _ => cases eq; cases List.mem_singleton.mp mem; exact ⟨_,rfl,.inr (.inr ⟨cell,List.mem_cons_self,n,get,elem⟩)⟩
        next => contradiction
      · obtain ⟨u,uAt,uGet⟩ := argAt ops.1 dflt
        rw [uAt] at mem
        cases u with
        | type => contradiction
        | erased => cases uGet; cases List.mem_singleton.mp mem; exact ⟨_,rfl,.inl rfl⟩
        | fvar y => cases List.mem_singleton.mp mem; exact ⟨_,rfl,.inr (.inl ⟨y,rfl,need_ok uGet⟩)⟩
    · have arg : args[1]? = some (.fvar x) := by simpa [q,bang] using arg
      rw [ite_eq_right bang,arg] at mem
      rcases alt with ⟨elem,_⟩ | ⟨no,_⟩
      · cases List.mem_singleton.mp mem
        exact ⟨_,rfl,.inr (.inr ⟨cell,List.mem_cons_self,n,get,elem⟩)⟩
      · contradiction
  have same : (locals ((⟨e.fvarId,w,.loan⟩ :: γ) ++ σ) base).owned = (locals (γ ++ σ) base).owned := by
    cases h : w.loc? <;> simp [locals,h]
  apply ready
  intro _ p
  refine ⟨cut ((⟨e.fvarId,w,.loan⟩ :: γ) ++ σ),.control (.resume ck ⟨stack.align align,?_,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,stack.saved,List.cons_append]
    cases h : w.loc? <;> simp [locals,Roots.add,h,mode',q]
  · simp only [atCut,State.roots,saved.saved,stack.saved,List.cons_append]
    intro i mem
    left
    cases h : w.loc? <;> simp [locals,Roots.add,h,mode',q] at mem ⊢ <;> exact mem
  · intro o _ s run
    simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at run
    subst s
    refine tail stack cont out _ _ (cell :: G) ⟨.cons val trivial here.model,align,next.res,next.joins.push,
      fun c mem => List.mem_cons_of_mem _ (next.more c mem),keep,fun f mem => ?_,fun i mem => ?_⟩
    · rcases List.mem_append.mp mem with new | old
      · exact facts f new
      · exact (next.facts.push _ _).cells (fun _ h => List.mem_cons_of_mem _ h) f old
    · rw [same,show holes ((⟨e.fvarId,w,.loan⟩ :: γ) ++ σ) = holes (γ ++ σ) from rfl]
      cases h : w.loc? with
      | none => exact up (next.loans i (by simpa [locals,h] using mem))
      | some z =>
        have mem : i = z ∨ i ∈ (locals (γ ++ σ) base).borrowed := by simpa [locals,h] using mem
        rcases mem with rfl | mem
        · exact path _ h
        · exact up (next.loans i mem)

end Fir.LeanIR.Spec.RC
