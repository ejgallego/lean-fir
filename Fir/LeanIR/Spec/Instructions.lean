import Fir.LeanIR.Spec.Liveness

/-! Ownership rules for the data instructions of the vertical slice. The
rules mention only the incoming heap, operands and lexical destinations.
Reference transfers are permutations of tokens, including duplicates. -/
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {rt : Runtime a} {o : OpenSlots}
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

abbrev codeRoots (m : Module) (fr : List (Frame a)) (γ : Locals a) : Roots :=
  savedRoots m fr (locals γ)

structure Destination (m : Module) (h : Heap a) (sc : Scope a) (fr : List (Frame a)) (δ : Locals a) : Prop where
  aligned : ∀ k, Aligned δ (.code sc k) fr
  sponsors : ∀ i ∈ (codeRoots m fr δ).borrowed, Backed h (codeRoots m fr δ) i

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

private theorem arg_count {vs : Array (Value a)} {xs : Array Arg}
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

private theorem fresh_layout {info : LCNF.CtorInfo} {vs : Array (Value a)}
    (ref : info.isRef) (fits : layoutFits a .leanC info) (size : vs.size = info.size)
    (fields : ∀ v ∈ vs, v.matchesType .tobject) : ObjectWF m (ctorObject info vs) := by
  simp [layoutFits,ref] at fits
  simp [LCNF.CtorInfo.isRef] at ref
  simp only [ObjectWF,ctorObject,Constructor.layout,Array.size_replicate,size]
  exact ⟨fits.1.1,fits.1.2,fits.2,by omega,fields⟩

inductive DataRule (m : Module) (rt : Runtime a) (fr : List (Frame a))
    (sc : Scope a) (γ δ : Locals a) : Code → Prop where
  | inc {x n k v : _} {check : Bool} : Operand γ sc x v → v.matchesType .tobject → 0 < n →
      (check || v.loc?.isSome) → Destination m rt.heap sc fr δ →
      (codeRoots m fr δ).owned.Perm (tokens v n ++ (codeRoots m fr γ).owned) →
      DataRule m rt fr sc γ δ (.inc x n check false k)
  | dec {x k v check count : _} : Operand γ sc x v → v.matchesType .tobject →
      ReleaseForm rt.heap v check count → ReferenceFields rt.heap →
      Destination m rt.heap sc fr δ →
      (codeRoots m fr γ).owned.Perm (tokens v ++ (codeRoots m fr δ).owned) →
      DataRule m rt fr sc γ δ (.dec x 1 check false count k)
  | ctor {d : LCNF.LetDecl .impure} {k info args vs : _} :
      d.value = .ctor info args → ImpureType.ofExpr? d.type = some .object →
      info.isRef → layoutFits a .leanC info → args.size = info.size →
      Operands γ sc args vs → (∀ v ∈ vs, v.matchesType .tobject) →
      Destination m (rt.heap.push {object := ctorObject info vs}) (boundScope sc d.fvarId (freshValue rt.heap)) fr δ →
      (frame : Roots) →
      (codeRoots m fr γ).owned.Perm (vs.toList.filterMap Value.loc? ++ frame.owned) →
      (codeRoots m fr δ).owned.Perm (tokens (freshValue rt.heap) ++ frame.owned) →
      DataRule m rt fr sc γ δ (.let d k)
  | project {d : LCNF.LetDecl .impure} {k x idx i c obj v t : _} :
      d.value = .oproj idx x → ImpureType.ofExpr? d.type = some t →
      Operand γ sc x (.object (.heap i)) → rt.heap[i]? = some c → c.object = .ctor obj →
      obj.objectFields[idx]? = some v → checkedValue v t = .ok v →
      Aligned δ (.code (boundScope sc d.fvarId v) k) fr →
      (codeRoots m fr δ).owned.Perm (codeRoots m fr γ).owned →
      (∀ l ∈ (codeRoots m fr δ).borrowed,
        l ∈ (codeRoots m fr γ).borrowed ∨ pointsTo v l) →
      DataRule m rt fr sc γ δ (.let d k)

private theorem retain_progress {n : Nat} {x : FVarId} {check : Bool}
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ o)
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
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ noSlots) (rule : DataRule m rt fr sc γ δ body) :
    Progress m policy oracle ⟨.code sc body,fr,rt⟩ γ δ noSlots noSlots := by
  cases rule with
  | @inc x n k v check op obj pos guard dest move =>
    obtain ⟨h,act⟩ := retain_progress ok op obj pos guard
    have post : Maintained m h noSlots (codeRoots m fr δ).shares := by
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
    have paid : Maintained m rt.heap noSlots (pay (codeRoots m fr δ).shares v) := by
      rw [← tokenShares move]; exact ok.heap.maintained
    have keep : Reserved noSlots (codeRoots m fr δ).shares := by simp [Reserved,noSlots,Closed]
    obtain ⟨h,act⟩ := paid.release_progress keep refs repr
    have post : Maintained m h noSlots (codeRoots m fr δ).shares := paid.release keep act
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
    have post : Maintained m h noSlots (codeRoots m fr δ).shares := by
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
