module

public import Fir.LeanIR.Spec.Proofs.Check
public import Fir.LeanIR.Spec.Proofs.External

/-! One-step preservation. The machine carries no liveness or open-slot
flags. Dynamic typing accounts for the shares consumed and produced by an
instruction. Such evidence comes from a last-use / alias analysis upstream.
The proof below inverts the actual machine step, including calls and returns. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {st next : State a} {h k : Heap a}
  {policy : ExclusivityPolicy a} {oracle : ExternalOracle a}
  {o p : OpenSlots} {r s : Shares}

/-- A binding may disappear or be introduced without a physical RC
operation only for a permanent or frozen cell. -/
def SameShares (h : Heap a) (r s : Shares) : Prop :=
  ∀ l, r l = s l ∨ ∃ c, h[l]? = some c ∧ c.live ∧ (c.persistent ∨ c.frozen)

theorem Maintained.relabel (ok : Maintained m h o r) (eq : SameShares h r s) :
    Maintained m h o s := by
  refine ⟨fun l => ?_,ok.forest⟩
  rcases eq l with e | ⟨c,e,hc,hp⟩
  · rw [← e]; exact ok.account l
  rw [e]; simp only [Paid,hc,↓reduceIte]
  obtain ⟨wf,rc⟩ := ok.account.atCell e hc
  refine ⟨wf,?_⟩
  rcases rc with a | b | d
  · exact .inl a
  · exact .inr (.inl b)
  · simp [d.1,d.2.1] at hp

/-- The slots that the heap has decide the counts and the order. -/
theorem Maintained.reserve (ok : Maintained m h o r)
    (same : ∀ i c j, h[i]? = some c → c.live → j < c.object.fields.size → p i j = o i j) : Maintained m h p r := by
  have out : ∀ i l, outgoing p i l h[i]? = outgoing o i l h[i]? := by
    intro i l
    cases e : h[i]? with
    | none => rfl
    | some c =>
      simp only [outgoing]
      split
      next live =>
        refine List.countP_congr fun j mem => ?_
        rw [same i c j e live (List.mem_range.mp mem)]
      · rfl
  have count : slotCount h p = slotCount h o := by
    funext l
    unfold slotCount
    simp only [out]
  refine ⟨fun l => count ▸ ok.account l,?_⟩
  obtain ⟨rank,edges⟩ := ok.forest
  exact ⟨rank,fun i c j v l old lc ev cl ptr => edges i c j v l old lc ev
    (same i c j old lc (Array.getElem?_eq_some_iff.mp ev).choose ▸ cl) ptr⟩

/-- Optional ghost moves at a cut. The original heap never changes. -/
inductive Ghost (h : Heap a) : OpenSlots → Shares → OpenSlots → Shares → Prop where
  | refl {o r : _} : Ghost h o r o r
  | rebind {o r s : _} : SameShares h r s → Ghost h o r o s
  | take {p r i c j v : _} : h[i]? = some c → c.exclusive → p i j → c.object.fields[j]? = some v →
      Ghost h (p.close i j) r p (pay r v)
  | put {o r i c j v : _} : h[i]? = some c → c.exclusive → o i j → c.object.fields[j]? = some v →
      Attaches h o (o.close i j) i c.object → Ghost h o (pay r v) (o.close i j) r
  /-- Slots that no constructor has are free to open and close. -/
  | reserve {o p r : _} : (∀ i j, p i j ≠ o i j → ObjectLayoutLimits.leanC.maxObjectFields ≤ j ∧
      ∃ (c : HeapCell a) (b : Constructor a), h[i]? = some c ∧ c.object = .ctor b) → Ghost h o r p r
  | trans {o r p s t u : _} : Ghost h o r p s → Ghost h p s t u → Ghost h o r t u

theorem Ghost.preserves (g : Ghost h o r p s) (ok : Maintained m h o r) :
    Maintained m h p s := by
  induction g with
  | refl => exact ok
  | rebind eq => exact ok.relabel eq
  | put old ex opened field att => exact ok.handBack old ex opened field att
  | reserve free =>
    refine ok.reserve fun i c j old lc lt => Classical.byContradiction fun ne => ?_
    obtain ⟨far,d,b,e,obj⟩ := free i j ne
    rw [old] at e; cases e
    have wf := (ok.account.atCell old lc).1
    rw [obj] at wf lt
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (Nat.le_trans wf.2.1 far))
  | trans _ _ ih ih' => exact ih' (ih ok)
  | @take p r i c j v old ex opened field =>
    have lc : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
    have reverse := RowChange.store (r := r) (d := c) lc opened field
      (ok.account.atCell old lc).1 rfl (fun _ _ => rfl)
    have row : RowChange m i c c (p.close i j) p r (pay r v) :=
      ⟨fun l n => (reverse.localOnly l n).symm,reverse.layout,fun l => (reverse.transfer l).symm⟩
    have eq : h.setIfInBounds i c = h := by
      apply Array.ext_getElem?
      intro k; rw [Array.getElem?_setIfInBounds]
      split
      next he => subst k; rw [old,ite_eq_left (Array.getElem?_eq_some_iff.mp old).choose]
      · rfl
    obtain ⟨rank,edges⟩ := ok.forest
    have att : Attaches h (p.close i j) p i c.object := by
      refine ⟨rank,edges,fun b w l e cl ptr => (edges i c b w l old lc e ?_ ptr).1⟩
      simp [OpenSlots.close,cl]
    have post : Maintained m (h.setIfInBounds i c) p (pay r v) := ok.row old ex row att
    rwa [eq] at post

/-- Resource requirements of a producing let. A fresh object takes exactly
the field shares and gives its single owner the new reference. -/
structure Produce (m : Module) (h k : Heap a) (o : OpenSlots) (r s : Shares) : Prop where
  unchanged : k = h → SameShares h r s
  fresh : ∀ obj, k = h.push {object := obj} → ObjectWF m obj ∧ Closed o h.size ∧
    ∃ frame, r = give frame obj.fields.toList ∧
      s = pay frame (.object (.heap h.size) : Value a)

def Grows (h k : Heap a) : Prop := k = h ∨ ∃ obj, k = h.push {object := obj}

theorem Grows.preserves (growth : Grows h k) (pre : Maintained m h o r)
    (inputs : Produce m h k o r s) : Maintained m k o s := by
  rcases growth with eq | ⟨obj,eq⟩
  · subst k; exact pre.relabel (inputs.unchanged rfl)
  · obtain ⟨wf,fresh,frame,hr,hs⟩ := inputs.fresh obj eq
    subst r; subst s; subst k
    exact pre.alloc wf fresh

theorem literal_grows {lit : LCNF.LitValue} {v : Value a}
    (e : literal h lit = .ok (k,v)) : Grows h k := by
  cases lit <;> simp only [literal,alloc] at e
  all_goals try cases e; first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  split at e
  · obtain ⟨_,_,e⟩ := bind_ok e; cases e; exact .inl rfl
  · cases e; exact .inr ⟨_,rfl⟩

theorem evalLet_grows {sc : Scope a} {d : LCNF.LetDecl .impure} {body : Code}
    (run : evalLet m policy st sc d body = .ok next) :
    Grows st.rt.heap next.rt.heap ∧ next.rt.globals = st.rt.globals := by
  unfold evalLet at run
  obtain ⟨t,_,run⟩ := bind_ok run
  dsimp only at run
  simp only [continueLet,pure_bind] at run
  split at run
  case h_4 =>
    obtain ⟨⟨_,_⟩,lit,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run; exact ⟨literal_grows lit,rfl⟩
  all_goals
    repeat' first | contradiction | obtain ⟨_,_,run⟩ := bind_ok run
                  | (cases run; first | exact ⟨.inl rfl,rfl⟩ | exact ⟨.inr ⟨_,rfl⟩,rfl⟩)
                  | split at run

/-- A write exchanges the shares of a single constructor row. The condition is local to the successful update of that
receiver and does not mention counts of incoming edges elsewhere. -/
def WriteUse (m : Module) (h k : Heap a) (o p : OpenSlots) (r s : Shares)
    (sc : Scope a) (x : FVarId) : Prop :=
  ∀ v f, sc.get x = .ok v → modifyCtor h v f = .ok k →
  ∀ i c b d, v.loc? = some i → h[i]? = some c → c.exclusive →
    c.object = .ctor b → f b = .ok d →
    RowChange m i c {c with object := .ctor d} o p r s ∧ Attaches h o p i (.ctor d)

def CodeUse (m : Module) (h k : Heap a) (o p : OpenSlots) (r s : Shares)
    (sc : Scope a) : Code → Prop
  | .let .. => p = o ∧ Produce m h k o r s
  | .inc x n _ persistent _ => p = o ∧
    if persistent then s = r else ∀ v, sc.get x = .ok v → s = pay r v n
  | .dec x _ _ persistent .. => p = o ∧
    if persistent then s = r else Reserved o s ∧ ∀ v, sc.get x = .ok v → r = pay s v
  | .del x _ =>
    (sc.get x = .ok .erased → p = o ∧ s = r) ∧
    ∀ v i c, sc.get x = .ok v → v.loc? = some i → h[i]? = some c →
      r = pay s (.object (.heap i) : Value a) ∧
      p = (fun l j => if l == i then false else o l j) ∧
      ∀ j < c.object.fields.size, o i j
  | .oset x .. | .uset x .. | .sset x .. | .setTag x .. => WriteUse m h k o p r s sc x
  | _ => p = o ∧ s = r

theorem runCode_preserves {sc : Scope a} {body : Code}
    (pre : Maintained m st.rt.heap o r) (gl : Globals st.rt)
    (legal : CodeUse m st.rt.heap next.rt.heap o p r s sc body)
    (run : runCode m policy st sc body = .ok next) :
    Maintained m next.rt.heap p s ∧ Globals next.rt := by
  unfold runCode at run
  cases body <;> simp only [CodeUse] at legal <;> dsimp only at run
  case «let» =>
    rw [legal.1]
    obtain ⟨growth,names⟩ := evalLet_grows run
    refine ⟨growth.preserves pre legal.2,gl.move names (fun i old => ?_)⟩
    rcases growth with eq | ⟨_,eq⟩
    · rw [eq]; exact old
    · rw [eq]; exact old.push
  case inc =>
    rw [legal.1]
    split at run
    next e => rw [ite_eq_left e] at legal; cases run; rw [legal.2]; exact ⟨pre,gl⟩
    next e =>
      obtain ⟨v,get,run⟩ := bind_ok run
      obtain ⟨_,inc,run⟩ := bind_ok run
      rw [ite_eq_right e] at legal
      cases run; rw [legal.2 v get]; exact ⟨pre.retain inc,gl.move rfl (Subgraph.retain_run inc).perm⟩
  case dec =>
    rw [legal.1]
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run
    next e => rw [ite_eq_left e] at legal; cases run; rw [legal.2]; exact ⟨pre,gl⟩
    next e =>
      obtain ⟨v,get,run⟩ := bind_ok run
      obtain ⟨_,dec,run⟩ := bind_ok run
      rw [ite_eq_right e] at legal
      cases run; rw [legal.2.2 v get] at pre
      exact ⟨pre.release legal.2.1 dec,gl.move rfl (Subgraph.release_run dec).perm⟩
  case del =>
    obtain ⟨v,get,run⟩ := bind_ok run
    split at run
    · obtain ⟨e,t⟩ := legal.1 get; cases run; rw [e,t]; exact ⟨pre,gl⟩
    · obtain ⟨i,loc,run⟩ := bind_ok run
      obtain ⟨c,cell,run⟩ := bind_ok run
      have old := (live_ok cell).1
      obtain ⟨eq,out,opened⟩ := legal.2 v i c get (need_ok loc) old
      split at run
      · obtain ⟨_,ex,run⟩ := bind_ok run
        cases run; rw [eq] at pre; rw [out]
        exact ⟨pre.delete old (ensure_ok ex) opened,gl.move rfl fun _ per =>
          per.setOther old (ensure_ok ex)⟩
      · contradiction
  all_goals try contradiction
  all_goals try
    obtain ⟨rfl,rfl⟩ := legal
    repeat' first | contradiction | obtain ⟨_,_,run⟩ := bind_ok run
                  | (cases run; exact ⟨pre,gl⟩) | split at run
  all_goals
    repeat' first
      | contradiction
      | (obtain ⟨v,get,run⟩ := bind_ok run
         obtain ⟨_,op,run⟩ := bind_ok run
         cases run
         obtain ⟨post,keep⟩ := pre.modifyCtor op (legal v _ get op)
         exact ⟨post,gl.move rfl keep⟩)
      | obtain ⟨_,_,run⟩ := bind_ok run
      | split at run

theorem Module.WF.mode {f : Name} {d : Decl} (hm : m.WF a)
    (e : m.program.findDecl? f = some d) : (m.metaOf f).resultMode = resultModeFor f := by
  unfold Program.findDecl? at e
  have valid := hm.metadata d (Array.mem_of_find?_eq_some e)
  have name := Array.find?_some e
  change (d.name == f) = true at name
  rw [beq_iff_eq] at name
  apply Classical.byContradiction; intro ne
  have bad : ((m.metaOf f).resultMode != resultModeFor f) = true := by
    generalize (m.metaOf f).resultMode = x at ne ⊢
    generalize resultModeFor f = y at ne ⊢
    cases x <;> cases y <;> first | contradiction | rfl
  simp [Module.validDecl,name,bad] at valid

theorem external_ask {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (typed : q.typed rt.heap = true) (live : q.argsLive rt.heap = true) :
    external oracle q rt = ask oracle q rt := by
  unfold external
  rw [typed,live]
  rfl

/-- Scalars have the same types in every heap. -/
theorem Request.typed_scalars {q : Request a} (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x)
    (h k : Heap a) : q.typed h = q.typed k := by
  have each : ∀ v ∈ q.args.toList, ∃ x, v = .scalar x := by simpa using scalars
  have types : ∀ (ts : List ArgType) (vs : List (Value a)), (∀ v ∈ vs, ∃ x, v = .scalar x) →
      ((ts.zip vs).all fun (t,v) => t.admits h v) = (ts.zip vs).all fun (t,v) => t.admits k v := by
    intro ts
    induction ts with
    | nil => intros; rfl
    | cons t ts ih =>
      intro vs all
      cases vs with
      | nil => rfl
      | cons v vs =>
        obtain ⟨x,rfl⟩ := all v (by simp)
        simp only [List.zip_cons_cons,List.all_cons,ih vs fun w mem => all w (by simp [mem])]
        cases t <;> first | rfl | (cases x <;> rfl)
  have range : inRange h q.args.toList = inRange k q.args.toList := by
    generalize q.args.toList = vs at each
    have pair : ∀ v ∈ vs, lengthOf h v = lengthOf k v ∧ indexOf h v = indexOf k v := by
      intro v mem
      obtain ⟨x,rfl⟩ := each v mem
      exact ⟨rfl,by cases x <;> rfl⟩
    unfold inRange
    split
    · rename_i _ xs i _
      rw [(pair xs (by simp)).1,(pair i (by simp)).2]
    · rename_i xs i _
      rw [(pair xs (by simp)).1,(pair i (by simp)).2]
    · rfl
  have character : decodes h q.args.toList = decodes k q.args.toList := by
    generalize q.args.toList = vs at each
    unfold decodes
    split
    · obtain ⟨_,bad⟩ := each _ (List.mem_cons_self ..)
      cases bad
    · rfl
  unfold Request.typed
  rw [range,character]
  cases argTypes a q.name with
  | none => rfl
  | some ts => simp only [types ts _ each]

/-- The host is asked only about a typed request. Any other outcome than an
undefined run shows that the request was one. -/
theorem external_untyped {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (bad : q.typed rt.heap = false) : external oracle q rt = .error .invalid := by
  simp [external,ensure,bad,Bind.bind,Except.bind]

theorem external_typed {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (run : external oracle q rt ≠ .error .invalid) : q.typed rt.heap = true := by
  cases typed : q.typed rt.heap with
  | true => rfl
  | false => exact (run (external_untyped typed)).elim

/-- The host is asked only about arguments that reach live objects and are paid for. -/
theorem external_dead {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (bad : q.argsLive rt.heap = false) : external oracle q rt = .error .invalid := by
  simp [external,ensure,bad,Bind.bind,Except.bind]

theorem external_live {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (run : external oracle q rt ≠ .error .invalid) : q.argsLive rt.heap = true := by
  cases live : q.argsLive rt.heap with
  | true => rfl
  | false => exact (run (external_dead live)).elim

theorem external_asked {oracle : ExternalOracle a} {q : Request a} {rt : Runtime a}
    (run : external oracle q rt ≠ .error .invalid) : external oracle q rt = ask oracle q rt :=
  external_ask (external_typed run) (external_live run)

/-- Recovery of the exact request from the executable dispatch. -/
def Dispatched (m : Module) (f : Name) (xs : Array (Value a)) (q : Request a) : Prop :=
  q.name = f ∧ ∃ d, m.program.findDecl? f = some d ∧ d.value = .extern q.attr ∧
    q.params = d.params ∧ ImpureType.ofExpr? d.type = some q.result ∧
    (m.metaOf f).publicIO = q.publicIO ∧ (m.metaOf f).resultMode = q.resultMode ∧
    ∃ env, bindParams [] d.params xs = .ok env ∧
      (d.params.mapM fun p => need (env.lookup p.fvarId)) = .ok q.args

theorem invoke_effect {f : Name} {xs : Array (Value a)}
    (run : invoke m oracle st f xs = .ok next) :
    next.rt = st.rt ∨ ∃ q v, Dispatched m f xs q ∧
      external oracle q st.rt = .ok (next.rt,v) ∧ next.control = .ret v q.resultMode := by
  unfold invoke at run
  obtain ⟨d,found,run⟩ := bind_ok run
  obtain ⟨env,bind,run⟩ := bind_ok run
  obtain ⟨t,ty,run⟩ := bind_ok run
  dsimp only at run
  cases eq : d.value <;> simp only [eq] at run
  all_goals
    repeat' first
      | contradiction
      | (cases run; exact .inl rfl)
      | (obtain ⟨args,canon,run⟩ := bind_ok run
         obtain ⟨⟨rt,v⟩,ext,run⟩ := bind_ok run
         cases run
         exact .inr ⟨_,v,⟨rfl,d,need_ok found,eq,rfl,need_ok ty,rfl,rfl,env,bind,canon⟩,ext,rfl⟩)
      | obtain ⟨_,_,run⟩ := bind_ok run
      | split at run

/-- The frame split and representation of the canonical arguments belong
to the caller. The leaf's result mode follows from the module checker. -/
def CallUse (m : Module) (st next : State a) (o : OpenSlots) (r s : Shares)
    (f : Name) (xs : Array (Value a)) : Prop :=
  (next.rt = st.rt → s = r) ∧
  ∀ q v, Dispatched m f xs q → next.control = .ret v q.resultMode →
    if isPanicCore f q.attr then ReportInputs q o r s else
    (∃ env, bindParams [] q.params q.args = .ok env) ∧
    (∀ l, Reachable st.rt.heap q.args l → Closed o l) ∧
    ∃ caller, r = (requestRoots caller q).shares ∧
      Permissions st.rt.heap o (requestRoots caller q) ∧ CallerBacked st.rt.heap o caller q ∧
      s = (caller.add v (resultModeFor f == .borrowed)).shares

theorem invoke_preserves {f : Name} {xs : Array (Value a)}
    (hm : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Maintained m st.rt.heap o r) (gl : Globals st.rt)
    (legal : CallUse m st next o r s f xs) (run : invoke m oracle st f xs = .ok next) :
    Maintained m next.rt.heap o s ∧ Globals next.rt := by
  rcases invoke_effect run with idle | ⟨q,v,dispatch,ext,ret⟩
  · rw [idle,legal.1 idle]; exact ⟨pre,gl⟩
  have args := legal.2 q v dispatch ret
  obtain ⟨rfl,d,found,attr,params,ty,io,mode,_⟩ := dispatch
  split at args
  next panic => exact report_preserves panic pre gl args ext
  next quiet =>
    obtain ⟨bound,closed,caller,rfl,rights,backed,rfl⟩ := args
    have wf : q.wellFormed m :=
      ⟨Bool.eq_false_iff.mpr quiet,d,found,attr,params,ty,io,mode,bound⟩
    have post := external_preserves adm wf ⟨pre.ownership rights gl,closed,backed⟩ ext
    rw [← hm.mode found,mode]
    exact ⟨post.maintained,post.global⟩

variable {rt out : Runtime a} {v : Value a} {name : Name}

theorem cache_preserves (pre : Maintained m rt.heap o r) (gl : Globals rt)
    (run : cache rt name v = .ok out) : Maintained m out.heap o r ∧ Globals out := by
  unfold cache at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨heap,act,run⟩ := bind_ok run
  cases run
  obtain ⟨ok,new⟩ := pre.persist act
  refine ⟨ok,fun p mem l ptr => ?_⟩
  rcases List.mem_cons.mp mem with eq | old
  · subst p; exact new l ptr
  · exact (Marked.persist_at act).1.perm l (gl _ old _ ptr)

def InitUse (kind : DeclInitClass) (v : Value a) (o : OpenSlots) (r s : Shares) : Prop :=
  match kind with
  | .ioInit | .initEffect | .moduleInit => r = pay s v ∧ Reserved o s
  | _ => s = r

theorem finish_preserves {kind : DeclInitClass}
    (pre : Maintained m rt.heap o r) (gl : Globals rt)
    (legal : InitUse kind v o r s) (run : finishInit m rt name kind v = .ok out) :
    Maintained m out.heap o s ∧ Globals out := by
  unfold finishInit at run
  cases kind <;> simp only [InitUse] at legal <;> dsimp only at run
  all_goals try contradiction
  all_goals try cases run; rw [legal]; exact ⟨pre,gl⟩
  all_goals
    obtain ⟨rfl,keep⟩ := legal
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run <;> try contradiction
    split at run <;> try contradiction
  all_goals
    repeat' first
      | contradiction
      | (obtain ⟨_,cacheRun,run⟩ := bind_ok run
         obtain ⟨_,dec,run⟩ := bind_ok run
         cases run
         obtain ⟨ok,gs⟩ := cache_preserves pre gl cacheRun
         exact ⟨ok.release keep dec,gs.move rfl (Subgraph.release_run dec).perm⟩)
      | (obtain ⟨_,dec,run⟩ := bind_ok run
         cases run
         exact ⟨pre.release keep dec,gl.move rfl (Subgraph.release_run dec).perm⟩)
      | obtain ⟨_,_,run⟩ := bind_ok run
      | split at run

/-- Live share transfers depend on the selected instruction. Even pending
arguments and saved frames belong to this accounting. No termination or
readiness premise is imposed on the next control. -/
def Transfer (m : Module) (st next : State a) (o p : OpenSlots) (r s : Shares) : Prop :=
  match st.control with
  | .code sc body => CodeUse m st.rt.heap next.rt.heap o p r s sc body
  | .initialize .. => p = o ∧ s = r
  | .call f xs => p = o ∧ CallUse m st next o r s f xs
  | .apply fn xs => p = o ∧ ∃ frame, r = pay (give frame xs.toList) fn ∧
      Reserved o frame ∧
      s = applicationShares frame st.frames next
  | .ret v _ => p = o ∧ match st.frames with
    | .init _ kind .. :: _ => InitUse kind v o r s
    | _ => s = r

theorem advance_preserves (hm : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Maintained m st.rt.heap o r) (gl : Globals st.rt)
    (legal : Transfer m st next o p r s)
    (run : advance m policy oracle st = .ok (.inr next)) :
    Maintained m next.rt.heap p s ∧ Globals next.rt := by
  cases ctrl : st.control <;> simp only [advance,ctrl] at run <;>
    simp only [Transfer,ctrl] at legal
  case code =>
    obtain ⟨_,act,run⟩ := bind_ok run
    cases run; exact runCode_preserves pre gl legal act
  case apply =>
    obtain ⟨rfl,frame,rfl,keep,rfl⟩ := legal
    obtain ⟨_,act,run⟩ := bind_ok run
    cases run; exact pre.applyClosure gl keep act
  case call =>
    obtain ⟨rfl,legal⟩ := legal
    obtain ⟨_,act,run⟩ := bind_ok run
    cases run; exact invoke_preserves hm adm pre gl legal act
  case «initialize» =>
    obtain ⟨rfl,rfl⟩ := legal
    obtain ⟨_,act,run⟩ := bind_ok run
    cases run
    unfold initNext at act
    split at act
    · dsimp only at act
      split at act <;> obtain ⟨_,_,act⟩ := bind_ok act
      all_goals try contradiction
      all_goals
        obtain ⟨_,_,act⟩ := bind_ok act
        obtain ⟨_,_,act⟩ := bind_ok act
        cases act; exact ⟨pre,gl⟩
    · cases act; exact ⟨pre,gl⟩
  case ret =>
    obtain ⟨rfl,legal⟩ := legal
    cases eq : st.frames with
    | nil =>
      rw [eq] at run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run
    | cons top rest =>
      cases top <;> simp only [eq] at run legal
      case bind =>
        obtain ⟨_,act,run⟩ := bind_ok run
        cases run; unfold continueLet at act
        obtain ⟨_,_,act⟩ := bind_ok act
        cases act; rw [legal]; exact ⟨pre,gl⟩
      case apply => cases run; rw [legal]; exact ⟨pre,gl⟩
      case cache =>
        obtain ⟨_,act,run⟩ := bind_ok run
        cases run; rw [legal]; exact cache_preserves pre gl act
      case init =>
        obtain ⟨_,act,run⟩ := bind_ok run
        cases run; exact finish_preserves pre gl legal act

/-- The dynamic ownership judgment has three parts. A reset or projection
may expose a field, the instruction consumes and produces local shares, and
a later last use may close a slot without a physical store. At the new cut
each remaining loan needs a sponsor and each open field a sole mutable
owner. No post-step RC equation, global invariant or graph is a premise. -/
structure StepUse (m : Module) (st next : State a) (o p : OpenSlots)
    (before after : Roots) : Prop where
  transfer : ∃ u v r s,
    Ghost st.rt.heap o (st.roots m before).shares u r ∧
    Transfer m st next u v r s ∧
    Ghost next.rt.heap v s p (next.roots m after).shares
  permissions : Permissions next.rt.heap p (next.roots m after)

/-- Source heap preservation at a nonterminal machine step. The selected
open-slot witness is preserved explicitly for composition. This is a
conditional preservation theorem. Constructing the live contexts and
their permission derivations from pipeline output is a separate problem. -/
theorem step_ownership {before after : Roots}
    (hm : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Ownership m st.rt (st.roots m before) o)
    (legal : StepUse m st next o p before after)
    (run : step m policy oracle st = .inr next) :
    Ownership m next.rt (next.roots m after) p := by
  have act : advance m policy oracle st = .ok (.inr next) := by
    unfold step at run
    split at run
    · cases run; assumption
    · cases run
    · cases run
  obtain ⟨_,_,_,_,enter,transfer,leave⟩ := legal.transfer
  obtain ⟨ok,gl⟩ := advance_preserves hm adm (enter.preserves pre.maintained)
    pre.global transfer act
  exact (leave.preserves ok).ownership legal.permissions gl

theorem step_preserves {before after : Roots}
    (hm : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Ownership m st.rt (st.roots m before) o)
    (legal : StepUse m st next o p before after)
    (run : step m policy oracle st = .inr next) :
    HeapWF m next.rt (next.roots m after) :=
  ⟨p,step_ownership hm adm pre legal run⟩

end Fir.LeanIR.Spec
