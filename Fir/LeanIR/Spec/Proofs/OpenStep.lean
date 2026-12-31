module

public import Fir.LeanIR.Spec.Proofs.Instructions
public import Fir.LeanIR.Spec.Proofs.OpenCells

/-!
# Steps with open objects

An object with open slots belongs to a frame below the running body. It has one owner and no loan. A step of the body
keeps this: the exact counts give that no field refers to the object, as long as its owner stays.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {h k : Heap a} {o : OpenSlots} {r s : Roots}
variable {rt : Runtime a} {fr : List (Frame a)} {sc : Scope a} {γ δ : Locals a} {base : List Location} {body : Code}
  {policy : ExclusivityPolicy a} {oracle : ExternalOracle a}

private theorem runStep {out : State a}
    (run : runCode m policy ⟨.code sc body,fr,rt⟩ sc body = .ok out) :
    advance m policy oracle ⟨.code sc body,fr,rt⟩ = .ok (.inr out) := by
  simp only [advance,run]; rfl

/-- **A data step under any open slots of the frames below.** -/
theorem DataRule.progressFramed (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ o base) (rule : DataRule m base rt fr sc γ δ body)
    (framed : Framed rt.heap o (codeRoots m fr δ base)) :
    Progress m base policy oracle ⟨.code sc body,fr,rt⟩ γ δ o o := by
  have before := ok.heap.maintained
  have pre : Permissions rt.heap o (codeRoots m fr γ base) := ok.heap.permissions
  have inside {i j} (opened : o i j) : i < rt.heap.size := by
    obtain ⟨c,e,_⟩ := before.account.liveAt (i := i)
      (Nat.add_pos_left (by
        change 0 < List.count i (codeRoots m fr γ base).owned
        have := (pre.openSlot i j opened).1; omega) _)
    exact (Array.getElem?_eq_some_iff.mp e).choose
  have beyond : Closed o rt.heap.size := fun j =>
    Bool.eq_false_iff.mpr fun opened => Nat.lt_irrefl _ (inside opened)
  have old {i j} {c : HeapCell a} (opened : o i j) : (rt.heap.push c)[i]? = rt.heap[i]? := by
    rw [Array.getElem?_push_lt (inside opened),Array.getElem?_eq_getElem (inside opened)]
  cases rule with
  | @leaf d k g v t rhs ty val effect dest move =>
    have produce : Produce m rt.heap g o (codeRoots m fr γ base).shares (codeRoots m fr δ base).shares := by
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
          exact ⟨layout,beyond,(codeRoots m fr γ base).shares,by simp [empty],tokenShares move⟩
    have growth : Grows rt.heap g := by
      cases effect
      · exact .inl rfl
      · exact .inr ⟨_,rfl⟩
    have post := growth.preserves before produce
    have steady : Steady rt.heap g := by
      cases effect
      · exact .refl _
      · exact .push _ _
    refine progress_more wf adm ok (runStep (rhs.run ty val)) (dest.aligned k) ⟨rfl,produce⟩
      (post.rightsKept before pre (fun i mem => (framed.loans i mem).survives steady post)
        (fun i j opened => ?_) framed.owned framed.away)
    cases effect
    · rfl
    · exact old opened
  | @inc x n k v check op obj pos guard dest move =>
    have at_ : ∃ h, retains rt.heap v n check = .ok h := by
      cases v with
      | scalar => contradiction
      | erased => simp [Value.loc?] at guard; simp [retains,ensure,pos,guard]; exact ⟨_,rfl⟩
      | object ref =>
        cases ref with
        | tagged => simp [Value.loc?] at guard; simp [retains,ensure,pos,guard]; exact ⟨_,rfl⟩
        | heap l =>
          obtain ⟨c,cell,lc⟩ := ok.live op.live (i := l) rfl
          simp [retains,ensure,pos,live_of cell lc,bind,Except.bind]; exact ⟨_,rfl⟩
    obtain ⟨h,act⟩ := at_
    have post : Maintained m h o (codeRoots m fr δ base).shares := by
      rw [tokenShares move]; exact before.retain act
    have apart i j (opened : o i j) : v.loc? ≠ some i := by
      intro eq
      have count := move.count_eq i
      rw [framed.owned i j opened,List.count_append,(pre.openSlot i j opened).1] at count
      simp [tokens,eq] at count
      omega
    have rights := post.rightsKept before pre
      (fun i mem => (framed.loans i mem).survives (retained_cell act).1 post)
      (fun i j opened => (retained_cell act).2 i (apart i j opened)) framed.owned framed.away
    let out : State a := ⟨.code sc k,fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (runStep ?_) (dest.aligned k) ?_ rights
    · simp only [runCode,op.lookup,bind,Except.bind,act]; rfl
    · refine ⟨rfl,?_⟩
      intro u eq
      rw [op.lookup] at eq; cases eq; exact tokenShares move
  | @dec x k v check count op repr form refs dest move =>
    have paid : Maintained m rt.heap o (pay (codeRoots m fr δ base).shares v) := by
      rw [← tokenShares move]; exact before
    have keep : Reserved o (codeRoots m fr δ base).shares := by
      intro i ne
      obtain ⟨j,opened⟩ := Classical.not_forall.mp ne
      have := framed.owned i j (by simpa using opened)
      change 0 < List.count i _; omega
    obtain ⟨h,act⟩ := paid.release_progress keep refs repr
    have post : Maintained m h o (codeRoots m fr δ base).shares := paid.release keep act
    have rights := post.rightsOpen (pre.cells.release act)
      (fun i mem => (framed.loans i mem).survives (.release_run act) post)
      framed.owned framed.away
    let out : State a := ⟨.code sc k,fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (runStep ?_) (dest.aligned k) ?_ rights
    · simp only [runCode,op.lookup,ensure,bind,Except.bind,form.run,act]; rfl
    · refine ⟨rfl,keep,?_⟩
      intro u eq
      rw [op.lookup] at eq; cases eq; exact tokenShares move
  | @ctor d k info args vs rhs ty ref fits size read fields dest frame used created =>
    let obj := ctorObject info vs
    let h := rt.heap.push {object := obj}
    have post : Maintained m h o (codeRoots m fr δ base).shares := by
      rw [tokenShares created]
      refine Maintained.alloc (r := frame.shares) ?_
        (fresh_layout ref fits ((arg_count read).trans size) fields) beyond
      rw [show obj.fields.toList = vs.toList from rfl,← fieldShares used]
      exact before
    have rights := post.rightsKept before pre
      (fun i mem => (framed.loans i mem).survives (.push _ _) post) (fun _ _ opened => old opened)
      framed.owned framed.away
    let out : State a := ⟨.code (boundScope sc d.fvarId (freshValue rt.heap)) k,
      fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (runStep ?_) (dest.aligned k)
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
        exact ⟨fresh_layout ref fits ((arg_count read).trans size) fields,beyond,frame.shares,
          fieldShares used,tokenShares created⟩
  | @pap d k f args vs decl env t rhs ty val find abi flag under read bound dest frame used
      created =>
    let obj : HeapObject a := .closure f decl.params.size vs
    let h := rt.heap.push {object := obj}
    have size := arg_count read
    have owf : ObjectWF m obj :=
      ⟨decl,find,abi,flag,rfl,size ▸ under,env,size ▸ bound⟩
    have post : Maintained m h o (codeRoots m fr δ base).shares := by
      rw [tokenShares created]
      refine Maintained.alloc (r := frame.shares) ?_ owf beyond
      rw [show obj.fields.toList = vs.toList from rfl,← fieldShares used]
      exact before
    have rights := post.rightsKept before pre
      (fun i mem => (framed.loans i mem).survives (.push _ _) post) (fun _ _ opened => old opened)
      framed.owned framed.away
    let out : State a := ⟨.code (boundScope sc d.fvarId (freshValue rt.heap)) k,
      fr,{rt with heap := h}⟩
    refine progress_more (next := out) wf adm ok (runStep ?_) (dest.aligned k)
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
        exact ⟨owf,beyond,frame.shares,fieldShares used,tokenShares created⟩
  | @project d k x idx i c obj v t rhs ty op at_ shape field checked align move loans =>
    have lc : c.live := by
      obtain ⟨_,e,live⟩ := ok.live op.live (i := i) rfl
      rw [at_] at e; cases e; exact live
    have get : ctorAt rt.heap (.object (.heap i)) = .ok obj := by
      simp [ctorAt,Value.loc?,need,bind,Except.bind,live_of at_ lc,shape]; rfl
    have post : Maintained m rt.heap o (codeRoots m fr δ base).shares := by
      rw [show (codeRoots m fr δ base).shares = (codeRoots m fr γ base).shares from
        funext fun l => move.count_eq l]
      exact before
    let out : State a := ⟨.code (boundScope sc d.fvarId v) k,fr,rt⟩
    refine progress_more (next := out) (p := o) wf adm ok (runStep ?_) align ?_
      (post.rightsKept before pre (fun i mem => (framed.loans i mem).survives (.refl _) post) (fun _ _ _ => rfl)
        framed.owned framed.away)
    · simp [runCode,evalLet,rhs,ty,op.lookup,get,field,checked,continueLet,need,bind,Except.bind,pure,Except.pure]; rfl
    · refine ⟨rfl,fun _ l => .inl (move.count_eq l).symm,fun obj' eq => ?_⟩
      have e : rt.heap = rt.heap.push {object := obj'} := eq
      have := congrArg Array.size e; simp at this

/-- A projection leaves the heap alone. The new loan must not name an open object. -/
theorem DataRule.progressProject (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    {d : LCNF.LetDecl .impure} {k : Code} {idx : Nat} {x : FVarId} (proj : d.value = .oproj idx x)
    (source : ∀ i, Operand γ sc x (.object (.heap i)) → Closed o i)
    (ok : Owned m ⟨.code sc (.let d k),fr,rt⟩ γ o base) (rule : DataRule m base rt fr sc γ δ (.let d k))
    (away : ∀ i ∈ (codeRoots m fr δ base).borrowed, Closed o i) :
    Progress m base policy oracle ⟨.code sc (.let d k),fr,rt⟩ γ δ o o := by
  have pre : Permissions rt.heap o (codeRoots m fr γ base) := ok.heap.permissions
  cases rule with
  | leaf rhs => rw [proj] at rhs; cases rhs
  | ctor rhs => rw [proj] at rhs; cases rhs
  | pap rhs => rw [proj] at rhs; cases rhs
  | @project _ _ x' idx' i c obj v t rhs ty op at_ shape field checked align move loans =>
    have lc : c.live := by
      obtain ⟨_,e,live⟩ := ok.live op.live (i := i) rfl
      rw [at_] at e; cases e; exact live
    have get : ctorAt rt.heap (.object (.heap i)) = .ok obj := by
      simp [ctorAt,Value.loc?,need,bind,Except.bind,live_of at_ lc,shape]; rfl
    obtain ⟨rfl,rfl⟩ : idx' = idx ∧ x' = x := by
      have same := proj.symm.trans rhs
      simp only [LCNF.LetValue.oproj.injEq] at same
      exact ⟨same.1.symm,same.2.symm⟩
    have shut := source i op
    let out : State a := ⟨.code (boundScope sc d.fvarId v) k,fr,rt⟩
    refine progress_more (next := out) (p := o) wf adm ok (runStep ?_) align ?_ ?_
    · simp [runCode,evalLet,rhs,ty,op.lookup,get,field,checked,continueLet,need,bind,Except.bind,pure,Except.pure]; rfl
    · refine ⟨rfl,fun _ l => .inl (move.count_eq l).symm,fun obj' eq => ?_⟩
      have e : rt.heap = rt.heap.push {object := obj'} := eq
      have := congrArg Array.size e; simp at this
    · refine ⟨fun l mem => ?_,fun l j opened => ?_⟩
      · rcases loans l mem with prior | ptr
        · rcases pre.borrow l prior with owned | rest
          · exact .inl (move.mem_iff.mpr owned)
          · exact .inr rest
        · exact .inr (.inl ⟨i,c,idx',v,at_,lc,by rw [shape]; exact field,shut idx',ptr⟩)
      · obtain ⟨one,zero,_,cell⟩ := pre.openSlot l j opened
        refine ⟨(move.count_eq l).trans one,zero,fun mem => ?_,cell⟩
        have := away l mem j
        simp [this] at opened

end Fir.LeanIR.Spec
