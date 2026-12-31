module

public import Fir.LeanIR.Spec.Proofs.Liveness
import Fir.LeanIR.CoreBodies

/-! Ownership rules for the data instructions of the vertical slice. The
rules mention only the incoming heap, operands and lexical destinations.
Reference transfers are permutations of tokens, including duplicates. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {base : List Location} {m : Module} {rt : Runtime a} {o : OpenSlots}
  {r s : Roots} {v : Value a} {sc : Scope a} {γ δ : Locals a}
  {fr : List (Frame a)} {body : Code} {policy : ExclusivityPolicy a}
  {oracle : ExternalOracle a}

def tokens (v : Value a) (n := 1) := List.replicate n v.loc? |>.filterMap id

theorem tokenShares {n : Nat} (move : s.owned.Perm (tokens v n ++ r.owned)) :
    s.shares = pay r.shares v n := by
  funext i
  unfold Roots.shares
  rw [move.count_eq i,List.count_append]
  cases e : v.loc? with
  | none => simp [tokens,e,pay]
  | some j =>
    by_cases eq : j = i
    · subst j; simp [tokens,e,pay,Nat.add_comm]
    · simp [tokens,e,pay,eq,List.count_eq_zero,Ne.symm eq]

theorem fieldShares {fields : List (Value a)}
    (move : r.owned.Perm (fields.filterMap Value.loc? ++ s.owned)) :
    r.shares = give s.shares fields := by
  funext i
  unfold Roots.shares
  rw [move.count_eq i,List.count_append,Nat.add_comm]
  unfold give hits
  congr 1
  clear move
  induction fields with
  | nil => rfl
  | cons v xs ih =>
    cases e : v.loc? <;> simp [List.countP_cons,e,List.count_cons,ih]

def boundScope (sc : Scope a) (x : FVarId) (v : Value a) : Scope a :=
  {sc with env := (x,v)::sc.env}

def freshValue (h : Heap a) : Value a := .object (.heap h.size)

def ctorObject (info : LCNF.CtorInfo) (vs : Array (Value a)) : HeapObject a :=
  .ctor ⟨info.cidx,vs,Array.replicate info.usize none,Array.replicate info.ssize none⟩

abbrev codeRoots (m : Module) (fr : List (Frame a)) (γ : Locals a) (base : List Location := []) : Roots :=
  savedRoots m fr (locals γ base)

structure Destination (m : Module) (base : List Location) (h : Heap a)
    (sc : Scope a) (fr : List (Frame a)) (δ : Locals a) : Prop where
  aligned : ∀ k, Aligned δ (.code sc k) fr
  sponsors : ∀ i ∈ (codeRoots m fr δ base).borrowed, Backed h (codeRoots m fr δ base) i

/-- Known-size decrements must match the concrete payload. The fast
unchecked form needs a pointer. The checked form also accepts immediates. -/
def ReleaseForm (h : Heap a) (v : Value a) (check : Bool) : Option Nat → Prop
  | none => check || v.loc?.isSome
  | some n => ∃ l c obj, v.loc? = some l ∧ h[l]? = some c ∧ c.live ∧
      c.object = .ctor obj ∧ n = obj.objectFields.size

theorem ReleaseForm.run {h : Heap a} {check n}
    (form : ReleaseForm h v check n) : release h v check n = release h v := by
  cases n with
  | none =>
    cases check
    · simp [ReleaseForm] at form
      simp [release,ensure,form,bind,Except.bind]
    · rfl
  | some n =>
    obtain ⟨l,c,obj,ptr,e,lc,kind,rfl⟩ := form
    simp [release,ptr,need,live_of e lc,kind,ensure,bind,Except.bind]

theorem arg_count {vs : Array (Value a)} {xs : Array Arg}
    (read : Operands γ sc xs vs) : vs.size = xs.size := by
  have eq := read.1
  rw [Array.mapM_eq_mapM_toList] at eq
  have same {args : List Arg} {ys : List (Value a)}
      (act : args.mapM sc.arg = .ok ys) : ys.length = args.length := by
    induction args generalizing ys with
    | nil => cases act; rfl
    | cons x xs ih =>
      rw [List.mapM_cons] at act
      obtain ⟨_,_,act⟩ := bind_ok act
      obtain ⟨_,rest,act⟩ := bind_ok act
      cases act; exact congrArg Nat.succ (ih rest)
  cases e : xs.toList.mapM sc.arg with
  | error => rw [e] at eq; contradiction
  | ok ys => rw [e] at eq; cases eq; simpa using same e

theorem fresh_layout {info : LCNF.CtorInfo} {vs : Array (Value a)}
    (ref : info.isRef) (fits : layoutFits a .leanC info) (size : vs.size = info.size)
    (fields : ∀ v ∈ vs, v.matchesType .tobject) : ObjectWF m (ctorObject info vs) := by
  simp [layoutFits,ref] at fits
  simp [Fir.LeanIR.CoreBodies.ctorInfo_isRef] at ref
  simp only [ObjectWF,ctorObject,Constructor.layout,Array.size_replicate,size]
  exact ⟨fits.1.1,fits.1.2,fits.2,by omega,fields⟩

/-- Constant and boxing operations read no heap fields. The heap effect is
either an immediate result or a fresh cell with no outgoing references. -/
inductive Leaf (h : Heap a) (sc : Scope a) (γ : Locals a) :
    LCNF.LetValue .impure → Heap a → Value a → Prop where
  | lit {l g v} : literal h l = .ok (g,v) → Leaf h sc γ (.lit l) g v
  | erased : Leaf h sc γ .erased h .erased
  | enum {i : LCNF.CtorInfo} {xs : Array Arg} {v} :
      i.isRef = false → layoutFits a .leanC i → xs.size = i.size →
      tag i.cidx = .ok v → Leaf h sc γ (.ctor i xs) h v
  | box {e x} {s : ScalarValue a} {g v} :
      Operand γ sc x (.scalar s) → ImpureType.ofExpr? e = some (.scalar s.type) →
      (if s.type.boxIsTagged a then (do pure (h, ← tag s.bits))
       else pure (alloc h (.boxed s)) : Exec _) = .ok (g,v) →
      Leaf h sc γ (.box e x) g v

inductive LeafEffect (m : Module) (h : Heap a) : Heap a → Value a → Prop where
  | immediate {v : Value a} : v.loc? = none → LeafEffect m h h v
  | fresh {obj} : ObjectWF m obj → obj.fields = #[] →
      LeafEffect m h (h.push {object := obj}) (freshValue h)

theorem Leaf.run {d : LCNF.LetDecl .impure} {g t k}
    (rule : Leaf rt.heap sc γ d.value g v) (ty : ImpureType.ofExpr? d.type = some t)
    (val : checkedValue v t = .ok v) :
    runCode m policy ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
      .ok ⟨.code (boundScope sc d.fvarId v) k,fr,{rt with heap := g}⟩ := by
  generalize rhs : d.value = r at rule
  cases rule with
  | lit ev =>
    simp [runCode,evalLet,rhs,ty,ev,need,bind,Except.bind,continueLet,val]; rfl
  | erased =>
    simp [runCode,evalLet,rhs,ty,need,bind,Except.bind,
          continueLet,pure,Except.pure,val]; rfl
  | enum ref fits size ev =>
    simp [runCode,evalLet,rhs,ty,ref,fits,size,ev,need,ensure,bind,Except.bind,
          continueLet,pure,Except.pure,val]; rfl
  | @box e x s g v op repr ev =>
    have be : (ImpureType.scalar s.type == ImpureType.scalar s.type) = true := by cases s <;> rfl
    cases b : s.type.boxIsTagged a <;> simp [b,bind,Except.bind,pure,Except.pure] at ev
    · cases ev
      simp [runCode,evalLet,rhs,ty,op.lookup,repr,be,b,alloc,need,ensure,bind,Except.bind,
          continueLet,pure,Except.pure,val]; rfl
    · cases et : tag (a := a) s.bits with
      | error => rw [et] at ev; contradiction
      | ok w =>
        rw [et] at ev; cases ev
        simp [runCode,evalLet,rhs,ty,op.lookup,repr,be,b,et,need,ensure,bind,Except.bind,
          continueLet,pure,Except.pure,val]; rfl

inductive DataRule (m : Module) (base : List Location) (rt : Runtime a) (fr : List (Frame a))
    (sc : Scope a) (γ δ : Locals a) : Code → Prop where
  | leaf {d : LCNF.LetDecl .impure} {k g v t : _} :
      Leaf rt.heap sc γ d.value g v → ImpureType.ofExpr? d.type = some t →
      checkedValue v t = .ok v → LeafEffect m rt.heap g v →
      Destination m base g (boundScope sc d.fvarId v) fr δ →
      (codeRoots m fr δ base).owned.Perm (tokens v ++ (codeRoots m fr γ base).owned) →
      DataRule m base rt fr sc γ δ (.let d k)
  | inc {x n k v : _} {check : Bool} : Operand γ sc x v → v.matchesType .tobject → 0 < n →
      (check || v.loc?.isSome) → Destination m base rt.heap sc fr δ →
      (codeRoots m fr δ base).owned.Perm (tokens v n ++ (codeRoots m fr γ base).owned) →
      DataRule m base rt fr sc γ δ (.inc x n check false k)
  | dec {x k v check count : _} : Operand γ sc x v → v.matchesType .tobject →
      ReleaseForm rt.heap v check count → ReferenceFields rt.heap →
      Destination m base rt.heap sc fr δ →
      (codeRoots m fr γ base).owned.Perm (tokens v ++ (codeRoots m fr δ base).owned) →
      DataRule m base rt fr sc γ δ (.dec x 1 check false count k)
  | ctor {d : LCNF.LetDecl .impure} {k info args vs : _} :
      d.value = .ctor info args → ImpureType.ofExpr? d.type = some .object →
      info.isRef → layoutFits a .leanC info → args.size = info.size →
      Operands γ sc args vs → (∀ v ∈ vs, v.matchesType .tobject) →
      Destination m base (rt.heap.push {object := ctorObject info vs})
        (boundScope sc d.fvarId (freshValue rt.heap)) fr δ →
      (frame : Roots) →
      (codeRoots m fr γ base).owned.Perm (vs.toList.filterMap Value.loc? ++ frame.owned) →
      (codeRoots m fr δ base).owned.Perm (tokens (freshValue rt.heap) ++ frame.owned) →
      DataRule m base rt fr sc γ δ (.let d k)
  /-- A partial application. The captures move into the new closure; their
  binding to the first parameters is the test the machine runs. -/
  | pap {d : LCNF.LetDecl .impure} {k f args vs decl env t : _} :
      d.value = .pap f args → ImpureType.ofExpr? d.type = some t →
      checkedValue (freshValue rt.heap) t = .ok (freshValue rt.heap) →
      m.program.findDecl? f = some decl → boxedABI decl = true →
      (m.metaOf f).boxedABI = true → args.size < decl.params.size →
      Operands γ sc args vs →
      bindParams [] (decl.params.extract 0 args.size) vs = .ok env →
      Destination m base (rt.heap.push {object := .closure f decl.params.size vs})
        (boundScope sc d.fvarId (freshValue rt.heap)) fr δ →
      (frame : Roots) →
      (codeRoots m fr γ base).owned.Perm (vs.toList.filterMap Value.loc? ++ frame.owned) →
      (codeRoots m fr δ base).owned.Perm (tokens (freshValue rt.heap) ++ frame.owned) →
      DataRule m base rt fr sc γ δ (.let d k)
  | project {d : LCNF.LetDecl .impure} {k x idx i c obj v t : _} :
      d.value = .oproj idx x → ImpureType.ofExpr? d.type = some t →
      Operand γ sc x (.object (.heap i)) → rt.heap[i]? = some c → c.object = .ctor obj →
      obj.objectFields[idx]? = some v → checkedValue v t = .ok v →
      Aligned δ (.code (boundScope sc d.fvarId v) k) fr →
      (codeRoots m fr δ base).owned.Perm (codeRoots m fr γ base).owned →
      (∀ l ∈ (codeRoots m fr δ base).borrowed,
        l ∈ (codeRoots m fr γ base).borrowed ∨ pointsTo v l) →
      DataRule m base rt fr sc γ δ (.let d k)

private theorem retain_progress {n : Nat} {x : FVarId} {check : Bool}
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ o base)
    (op : Operand γ sc x v) (obj : v.matchesType .tobject) (pos : 0 < n)
    (guarded : check || v.loc?.isSome) : ∃ k, retains rt.heap v n check = .ok k := by
  cases v with
  | scalar => contradiction
  | erased =>
    simp [Value.loc?] at guarded
    simp [retains,ensure,pos,guarded]; exact ⟨_,rfl⟩
  | object ref =>
    cases ref with
    | tagged =>
      simp [Value.loc?] at guarded
      simp [retains,ensure,pos,guarded]; exact ⟨_,rfl⟩
    | heap l =>
      obtain ⟨c,cell,lc⟩ := ok.live op.live (i := l) rfl
      simp [retains,ensure,pos,live_of cell lc,bind,Except.bind]; exact ⟨_,rfl⟩

private theorem codeStep {out : State a}
    (run : runCode m policy ⟨.code sc body,fr,rt⟩ sc body = .ok out) :
    advance m policy oracle ⟨.code sc body,fr,rt⟩ = .ok (.inr out) := by
  simp only [advance,run]; rfl

theorem DataRule.progress (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ noSlots base) (rule : DataRule m base rt fr sc γ δ body) :
    Progress m base policy oracle ⟨.code sc body,fr,rt⟩ γ δ noSlots noSlots := by
  cases rule with
  | @leaf d k g v t rhs ty val effect dest move =>
    have produce : Produce m rt.heap g noSlots (codeRoots m fr γ base).shares
        (codeRoots m fr δ base).shares := by
      cases effect with
      | immediate imm =>
        refine ⟨fun _ i => .inl ?_,fun obj eq => ?_⟩
        · simpa [tokens,imm,Roots.shares] using (move.count_eq i).symm
        · have := congrArg Array.size eq; simp at this
      | fresh layout empty =>
        refine ⟨fun eq => ?_,fun obj eq => ?_⟩
        · have := congrArg Array.size eq; simp at this
        · have := congrArg (fun xs => xs[rt.heap.size]?) eq
          simp at this; subst obj
          exact ⟨layout,fun _ => rfl,(codeRoots m fr γ base).shares,
            by simp [empty],tokenShares move⟩
    have growth : Grows rt.heap g := by
      cases effect
      · exact .inl rfl
      · exact .inr ⟨_,rfl⟩
    have post := growth.preserves ok.heap.maintained produce
    exact progress_more wf adm ok (codeStep (rhs.run ty val)) (dest.aligned k)
      ⟨rfl,produce⟩ (post.rights fun i mem => (dest.sponsors i mem).live (.refl _) post)
  | @inc x n k v check op obj pos guard dest move =>
    obtain ⟨h,act⟩ := retain_progress ok op obj pos guard
    have post : Maintained m h noSlots (codeRoots m fr δ base).shares := by
      rw [tokenShares move]; exact ok.heap.maintained.retain act
    have rights := post.rights fun i mem => (dest.sponsors i mem).live (Subgraph.retain_run act) post
    let out : State a := ⟨.code sc k,fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (codeStep ?_) (dest.aligned k)
      ?_ rights
    · simp only [runCode,op.lookup,bind,Except.bind,act]; rfl
    · refine ⟨rfl,?_⟩
      intro u eq
      rw [op.lookup] at eq; cases eq; exact tokenShares move
  | @dec x k v check count op repr form refs dest move =>
    have paid : Maintained m rt.heap noSlots (pay (codeRoots m fr δ base).shares v) := by
      rw [← tokenShares move]; exact ok.heap.maintained
    have keep : Reserved noSlots (codeRoots m fr δ base).shares := by simp [Reserved,noSlots,Closed]
    obtain ⟨h,act⟩ := paid.release_progress keep refs repr
    have post : Maintained m h noSlots (codeRoots m fr δ base).shares := paid.release keep act
    have rights := post.rights fun i mem => (dest.sponsors i mem).live (Subgraph.release_run act) post
    let out : State a := ⟨.code sc k,fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (codeStep ?_) (dest.aligned k)
      ?_ rights
    · simp only [runCode,op.lookup,ensure,bind,Except.bind,form.run,act]; rfl
    · refine ⟨rfl,keep,?_⟩
      intro u eq
      rw [op.lookup] at eq; cases eq; exact tokenShares move
  | @ctor d k info args vs rhs ty ref fits size read fields dest frame used created =>
    let obj := ctorObject info vs
    let h := rt.heap.push {object := obj}
    have post : Maintained m h noSlots (codeRoots m fr δ base).shares := by
      rw [tokenShares created]
      refine Maintained.alloc (r := frame.shares) ?_
        (fresh_layout ref fits ((arg_count read).trans size) fields) (fun _ => rfl)
      rw [show obj.fields.toList = vs.toList from rfl,← fieldShares used]
      exact ok.heap.maintained
    have rights := post.rights fun i mem => (dest.sponsors i mem).live (.refl _) post
    let out : State a := ⟨.code (boundScope sc d.fvarId (freshValue rt.heap)) k,
      fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (codeStep ?_) (dest.aligned k)
      ?_ rights
    · simp [runCode,evalLet,rhs,ty,ref,fits,size,read.1,need,ensure,bind,Except.bind]; rfl
    · refine ⟨rfl,fun eq => ?_,fun obj' eq => ?_⟩
      · have e : rt.heap.push {object := obj} = rt.heap := eq
        have := congrArg Array.size e
        simp at this
      · have e : rt.heap.push {object := obj} = rt.heap.push {object := obj'} := eq
        have := congrArg (fun xs => xs[rt.heap.size]?) e
        simp at this
        subst obj'
        exact ⟨fresh_layout ref fits ((arg_count read).trans size) fields,fun _ => rfl,frame.shares,
          fieldShares used,tokenShares created⟩
  | @pap d k f args vs decl env t rhs ty val find abi flag under read bound dest frame used
      created =>
    let obj : HeapObject a := .closure f decl.params.size vs
    let h := rt.heap.push {object := obj}
    have size := arg_count read
    have owf : ObjectWF m obj :=
      ⟨decl,find,abi,flag,rfl,size ▸ under,env,size ▸ bound⟩
    have post : Maintained m h noSlots (codeRoots m fr δ base).shares := by
      rw [tokenShares created]
      refine Maintained.alloc (r := frame.shares) ?_ owf (fun _ => rfl)
      rw [show obj.fields.toList = vs.toList from rfl,← fieldShares used]
      exact ok.heap.maintained
    have rights := post.rights fun i mem => (dest.sponsors i mem).live (.refl _) post
    let out : State a := ⟨.code (boundScope sc d.fvarId (freshValue rt.heap)) k,
      fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (codeStep ?_) (dest.aligned k)
      ?_ rights
    · simp [runCode,evalLet,rhs,ty,find,abi,flag,under,read.1,bound,need,ensure,bind,
        Except.bind,pure,Except.pure,alloc,continueLet]
      rw [show (Value.object (.heap rt.heap.size) : Value a) = freshValue rt.heap from rfl,val]
      rfl
    · refine ⟨rfl,fun eq => ?_,fun obj' eq => ?_⟩
      · have e : rt.heap.push {object := obj} = rt.heap := eq
        have := congrArg Array.size e
        simp at this
      · have e : rt.heap.push {object := obj} = rt.heap.push {object := obj'} := eq
        have := congrArg (fun xs => xs[rt.heap.size]?) e
        simp at this
        subst obj'
        exact ⟨owf,fun _ => rfl,frame.shares,fieldShares used,tokenShares created⟩
  | @project d k x idx i c obj v t rhs ty op old shape field checked align move loans =>
    have lc : c.live := by
      obtain ⟨_,e,live⟩ := ok.live op.live (i := i) rfl
      rw [old] at e; cases e; exact live
    have get : ctorAt rt.heap (.object (.heap i)) = .ok obj := by
      simp [ctorAt,Value.loc?,need,bind,Except.bind,live_of old lc,shape]; rfl
    let out : State a := ⟨.code (boundScope sc d.fvarId v) k,fr,rt⟩
    refine progress_more (next := out) (p := noSlots) wf adm ok (codeStep ?_) align ?_ ?_
    · simp [runCode,evalLet,rhs,ty,op.lookup,get,field,checked,continueLet,need,bind,Except.bind,pure,Except.pure]; rfl
    · refine ⟨rfl,fun _ l => .inl (move.count_eq l).symm,fun obj' eq => ?_⟩
      have e : rt.heap = rt.heap.push {object := obj'} := eq
      have := congrArg Array.size e; simp at this
    · refine ⟨fun l mem => ?_,by simp [noSlots]⟩
      rcases loans l mem with prior | ptr
      · rcases ok.heap.permissions.borrow l prior with owned | rest
        · exact .inl (move.mem_iff.mpr owned)
        · exact .inr rest
      · exact .inr (.inl ⟨i,c,idx,v,old,lc,by rw [shape]; exact field,rfl,ptr⟩)

end Fir.LeanIR.Spec
