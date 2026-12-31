module

public import Fir.LeanIR.Spec.Ownership.Constants

/-! Writes to the scalar area leave heap edges and all share counts
alone. Only an exclusive receiver witnessed by the producer may be used. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}
  {F G : Cells a} {Φ : Facts}
  {Γ Δ : Context} {result t : ImpureType} {k body : Code} {x y : FVarId}
  {rt : Runtime a} {sc : Scope a} {fr : List (Frame a)} {v : Value a}
  {h : Heap a} {i : Nat} {c : HeapCell a} {b d : Constructor a} {l : ConstructorLayout}
  {p : ExclusivityPolicy a} {r s : Shares} {o q : OpenSlots}

theorem writeUse (get : sc.get x = .ok (.object (.heap i)))
    (old : h[i]? = some c) (ex : c.exclusive) (obj : c.object = .ctor b)
    (chg : RowChange m i c {c with object := .ctor d} o q r s)
    (att : Attaches h o q i (.ctor d)) :
    WriteUse m h (h.setIfInBounds i {c with object := .ctor d}) o q r s sc x := by
  intro v f ev run j a before after ptr cell _ shape act
  rw [get] at ev; cases ev
  cases ptr; rw [old] at cell; cases cell
  rw [obj] at shape; cases shape
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  simp [modifyCtor,need,Value.loc?,live_of old live,ex,obj,act,ensure,
    Bind.bind,Except.bind,pure,Except.pure] at run
  have same := congrArg (fun cells : Heap _ => cells[i]?) run
  simp [(Array.getElem?_eq_some_iff.mp old).choose] at same
  subst after; exact ⟨chg,att⟩

theorem scalarUse (pre : Maintained m h o r) (get : sc.get x = .ok (.object (.heap i)))
    (old : h[i]? = some c) (ex : c.exclusive) (obj : c.object = .ctor b)
    (fields : d.objectFields = b.objectFields) (layout : d.layout = b.layout)
    (tag : d.tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) :
    WriteUse m h (h.setIfInBounds i {c with object := .ctor d}) o o r r sc x := by
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have wf := (pre.account.atCell old live).1
  rw [obj] at wf
  refine writeUse get old ex obj ⟨fun _ _ => rfl,?_,?_⟩ ?_
  · exact ⟨tag,layout ▸ wf.2.1,layout ▸ wf.2.2.1,layout ▸ wf.2.2.2.1,fields ▸ wf.2.2.2.2⟩
  · intro j; simp [outgoing,obj,HeapObject.fields,fields]
  · obtain ⟨rank,edges⟩ := pre.forest
    refine ⟨rank,edges,fun j w l e closed pt => (edges i c j w l old live ?_ closed pt).1⟩
    simpa [obj,HeapObject.fields,fields] using e

theorem writeBytes {slot off : Nat} {v : ScalarValue a}
    (valid : b.width slot off v.type = .ok (v.type.byteWidth a)) :
    ∃ d, b.write slot off v = .ok d ∧ d.objectFields = b.objectFields ∧
      d.layout = b.layout ∧ d.tag = b.tag := by
  let put := fun i (bs : Array (Option UInt8)) =>
    (pure (ForInStep.yield (bs.setIfInBounds (off+i) (some (v.bits / 256^i).toUInt8))) : Exec _)
  have loop (is : List Nat) (bs : Array (Option UInt8)) :
      ∃ out, forIn is bs put = .ok out ∧ out.size = bs.size := by
    induction is generalizing bs with
    | nil => exact ⟨bs,rfl,rfl⟩
    | cons j js ih =>
      obtain ⟨out,e,sz⟩ := ih (bs.setIfInBounds (off+j) (some (v.bits / 256^j).toUInt8))
      exact ⟨out,by rw [List.forIn_cons]; exact e,by simpa using sz⟩
  unfold Constructor.write
  simp only [valid,Bind.bind,Except.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  obtain ⟨bs,e,sz⟩ := loop is b.scalarBytes
  erw [e]
  exact ⟨_,rfl,rfl,by simp [Constructor.layout,sz],rfl⟩

theorem getScalar {st : ScalarType} {base γ}
    (model : Models (a := a) base Γ γ) (eq : sc.env = env γ)
    (accessed : access .read y Γ = some (.scalar st,Δ)) :
    ∃ v : ScalarValue a, sc.get y = .ok (.scalar v) ∧ v.type = st := by
  obtain ⟨v,_,read,ty,_⟩ := access_sound model accessed
  have mt := ty.matches
  cases v with
  | object q => cases q <;> contradiction
  | erased => contradiction
  | scalar v =>
    refine ⟨v,(operand read eq).lookup,?_⟩
    cases v <;> cases st <;> first | rfl | contradiction

def Filled (a : WordSize) (Γ : Context) (x : FVarId) (l : ConstructorLayout) (body k : Code) : Prop :=
  ∀ {base} (sc : Scope a) γ, Models base Γ γ → sc.env = env γ →
    ∀ (rt : Runtime a) i (c : HeapCell a) (b : Constructor a),
      sc.get x = .ok (.object (.heap i)) → rt.heap[i]? = some c → c.exclusive →
      c.object = .ctor b → b.layout = l →
      ∃ d : Constructor a, d.objectFields = b.objectFields ∧ d.layout = b.layout ∧
        (d.tag = b.tag ∨ d.tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) ∧
        ∀ m p fr, runCode m p ⟨.code sc body,fr,rt⟩ sc body = .ok
          ⟨.code sc k,fr,{rt with heap := rt.heap.setIfInBounds i {c with object := .ctor d}}⟩

def ScalarStore (body : Code) (x : FVarId) : Prop :=
  (∃ i y k, body = .uset x i y k) ∨ (∃ i off y ty k, body = .sset x i off y ty k) ∨
    (∃ n k, body = .setTag x n k)

theorem fill (soft : tier = true) (store : ScalarStore body x) (rule : Filled a Γ x l body k)
    (tail : Initializing R m result J Γ x l k Φ) : Initializing R m result J Γ x l body Φ := by
  intro base fr σ F hold stack cont rt sc γ G here i c b get old ex shape lay
  have eq := here.names
  obtain ⟨d,fields,layout,tag,run⟩ := rule sc γ here.model eq rt i c b get old ex shape lay
  apply readyWith
  refine withCheck_iff.mpr ⟨?_,?_⟩
  · rcases store with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact True.intro
  intro pre p
  have bound : d.tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag := by
    rcases tag with same | ok
    · have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
      have wf := (pre.heap.coherent _ _ old live).1
      rw [shape] at wf; rw [same]; exact wf.1
    · exact ok
  let next : Runtime a := {rt with heap := rt.heap.setIfInBounds i {c with object := .ctor d}}
  refine advanceTo (dst := cut (γ ++ σ)) (next := ⟨.code sc k,fr,next⟩) soft ?_
    (stack.align eq) ?_ (tail stack cont next sc γ G (here.at (here.kept.move (.set old
      (by simp [shape,HeapObject.fields,fields]) fun _ => ⟨d,rfl⟩))) i {c with object := .ctor d} d get ?_ ex rfl (layout.trans lay))
  · intro o; simp only [step,advance,run]; rfl
  · refine ⟨⟨_,_,_,_,.refl,?_,.refl⟩,
      pre.heap.permissions.write old shape fields⟩
    have write := scalarUse pre.heap.maintained get old ex shape fields layout bound
    rcases store with ⟨_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact write
  · simp [next,(Array.getElem?_eq_some_iff.mp old).choose]

theorem fillTag {n} (valid : n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) :
    Filled a Γ x l (.setTag x n k) k := by
  intro base sc γ model eq rt i c b get old ex obj layout
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  refine ⟨{b with tag := n},rfl,rfl,.inr valid,?_⟩
  intro m p fr
  simp [runCode,get,valid,modifyCtor,Value.loc?,need,ensure,live_of old live,ex,obj,
    Bind.bind,Except.bind,pure,Except.pure]

theorem fillWord {slot} (ev : access .read y Γ = some (.scalar .usize,Δ))
    (valid : l.numObjs ≤ slot ∧ slot < l.numObjs + l.numUSizes) :
    Filled a Γ x l (.uset x slot y k) k := by
  intro base sc γ model eq rt i c b get old ex obj layout
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  obtain ⟨w,read,ty⟩ := getScalar model eq ev
  cases w <;> try contradiction
  rename_i val
  rw [← layout] at valid
  simp only [Constructor.layout] at valid
  refine ⟨{b with usizeFields := b.usizeFields.setIfInBounds (slot-b.objectFields.size) (some val)},
    rfl,by simp [Constructor.layout],.inl rfl,?_⟩
  intro m p fr
  simp [runCode,get,read,modifyCtor,Value.loc?,need,ensure,live_of old live,ex,obj,
    Constructor.usizeIndex,valid.1,valid.2,Bind.bind,Except.bind,pure,Except.pure]

theorem fillScalar {slot off st e}
    (ev : access .read y Γ = some (.scalar st,Δ)) (ty : ImpureType.ofExpr? e = some (.scalar st))
    (valid : st ≠ .usize ∧ slot = l.numObjs + l.numUSizes ∧ off + st.byteWidth a ≤ l.scalarBytes) :
    Filled a Γ x l (.sset x slot off y e k) k := by
  intro base sc γ model eq rt i c b get old ex obj layout
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  obtain ⟨w,read,rfl⟩ := getScalar model eq ev
  rw [← layout] at valid
  simp only [Constructor.layout] at valid
  have width : b.width slot off w.type = .ok (w.type.byteWidth a) := by
    have ne : (w.type != .usize) = true := by cases w <;> first | rfl | simp [ScalarValue.type] at valid
    simp [Constructor.width,ne,valid.2.1,valid.2.2,ensure,Bind.bind,Except.bind,pure,Except.pure]
  obtain ⟨d,act,fields,lay,tag⟩ := writeBytes width
  refine ⟨d,fields,lay,.inl tag,?_⟩
  intro m p fr
  have be : (ImpureType.scalar w.type == ImpureType.scalar w.type) = true := by cases w <;> rfl
  simp [runCode,get,read,ty,be,modifyCtor,Value.loc?,need,ensure,live_of old live,ex,obj,
    act,Bind.bind,Except.bind,pure,Except.pure]

theorem sharedAt {d : LCNF.LetDecl .impure} {base σ γ} {fund : List Location}
    (soft : tier = true) (rhs : d.value = .isShared x)
    (ty : ImpureType.ofExpr? d.type = some (.scalar .uint8))
    (stack : Stack m base fr σ F hold) (model : Models fund Γ γ)
    (eq : sc.env = env γ) {act : Action} (accessed : access act x Γ = some (t,Δ))
    (tail : ∀ fast : Bool, (fast → ∃ i c, sc.get x = .ok (.object (.heap i)) ∧
      rt.heap[i]? = some c ∧ c.exclusive) →
      Ready R m base ⟨.code (boundScope sc d.fvarId (shareFlag fast)) k,fr,rt⟩
        (cut ((⟨d.fvarId,shareFlag fast,.own 0⟩ :: γ) ++ σ))) :
    Ready R m base ⟨.code sc (.let d k),fr,rt⟩ (cut (γ ++ σ)) := by
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) (by rw [rhs]; trivial),?_⟩
  intro pre p
  cases loc : v.loc? with
  | none =>
    refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (.inr (.inr (.inr rhs)))) ty (by simp [rhs,ReadShape,loc])) ?_
    intro o next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,op.lookup,loc,need,Bind.bind,Except.bind] at run
  | some i =>
    obtain ⟨c,old,live⟩ := pre.live (extend read _) loc
    let w : Value a := .scalar (.uint8 (if p.choose c then 0 else 1))
    have act : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
        .ok ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩ := by
      simp [runCode,evalLet,rhs,ty,op.lookup,loc,need,live_of old live,Bind.bind,Except.bind,
        pure,Except.pure]; rfl
    have al : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    apply readOnly (γ := γ ++ σ) act (stack.align al) ⟨.refl _,fun _ mem => .inl mem⟩ (tail (p.choose c) ?_) soft pre
    intro choose
    refine ⟨i,c,?_,old,p.sound c choose⟩
    rw [op.lookup]
    cases v with
    | object q => cases q <;> first | contradiction | cases loc; rfl
    | _ => contradiction

theorem shared {d : LCNF.LetDecl .impure}
    (soft : tier = true) (rhs : d.value = .isShared x)
    (ty : ImpureType.ofExpr? d.type = some (.scalar .uint8))
    (accessed : access .read x Γ = some (t,Δ))
    (tail : Body R m result (bind Γ d (.scalar .uint8)) k J (prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  apply sharedAt soft rhs ty stack here.model here.names accessed
  intro fast _
  have val : HasType (a := a) (shareFlag fast) (.scalar .uint8) := rfl
  exact tail stack cont rt _ _ G (here.bind d.fvarId val here.kept)

end Fir.LeanIR.Spec.RC
