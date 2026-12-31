module

public import Fir.LeanIR.Spec.Ownership.Join

/-! Heap observations do not change reference counts. Successful scalar
reads add a non-reference register. An object projection initially borrows
a specific closed field. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}
  {F G : Cells a} {Φ : Facts}
  {Γ Δ : Context} {result t u : ImpureType} {x : FVarId} {k : Code}
  {rt : Runtime a} {sc : Scope a} {fr : List (Frame a)} {v w : Value a}
  {d : LCNF.LetDecl .impure} {i : Nat} {p : ExclusivityPolicy a}
  {st : State a} {base : List Location} {γ σ : Locals a}

def ScalarRead (d : LCNF.LetDecl .impure) (x : FVarId) :=
  (∃ i, d.value = .uproj i x) ∨ (∃ i off, d.value = .sproj i off x) ∨ d.value = .unbox x

theorem ScalarRead.direct (rhs : ScalarRead d x) : NonCall d.value := by
  rcases rhs with ⟨_,eq⟩ | ⟨_,_,eq⟩ | eq <;> rw [eq] <;> trivial

theorem continue_value {v : Value a} {out : State a} (small : t ≠ .erased ∧ t ≠ .void)
    (run : continueLet st sc x t k v = .ok out) :
    HasType v t ∧ out = {st with control := .code (boundScope sc x v) k} := by
  unfold continueLet at run
  obtain ⟨w,ev,run⟩ := bind_ok run
  have same : w = v := by
    unfold checkedValue at ev
    split at ev
    · rename_i h; cases t <;> first | contradiction | simp at small
    · obtain ⟨_,_,ev⟩ := bind_ok ev; cases ev; rfl
  subst w
  cases run; exact ⟨ev,rfl⟩

theorem scalar_inv {stp : ScalarType}
    (rhs : ScalarRead d x) (ty : ImpureType.ofExpr? d.type = some (.scalar stp))
    (get : sc.get x = .ok v)
    (run : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) = .ok st) :
    ReadShape rt.heap v (.scalar stp) d.value ∧ ∃ w, HasType w (.scalar stp) ∧
      st = ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩ := by
  rcases rhs with ⟨i,rhs⟩ | ⟨i,off,rhs⟩ | rhs <;>
    simp only [runCode,evalLet,ty,need,Bind.bind,Except.bind,rhs,get] at run
  · cases e : ctorAt rt.heap v with
    | error => rw [e] at run; contradiction
    | ok obj =>
      simp only [e] at run
      cases f : obj.usizeIndex i with
      | error => rw [f] at run; contradiction
      | ok j =>
        cases g : obj.usizeFields[j]? with
        | none => simp [f,g] at run
        | some val =>
          cases val with
          | none => simp [f,g] at run
          | some w =>
            simp only [f,g,pure,Except.pure] at run
            obtain ⟨ok,eq⟩ := continue_value (by simp) run
            rw [rhs]
            exact ⟨⟨obj,j,w,e,f,g,ok⟩,_,ok,eq⟩
  · cases e : ctorAt rt.heap v with
    | error => rw [e] at run; contradiction
    | ok obj =>
      simp only [e] at run
      cases f : obj.read i off stp with
      | error => rw [f] at run; contradiction
      | ok w =>
        simp only [f,pure,Except.pure] at run
        obtain ⟨ok,eq⟩ := continue_value (by simp) run
        rw [rhs]
        exact ⟨⟨obj,stp,w,e,rfl,f,ok⟩,_,ok,eq⟩
  · cases e : unbox rt.heap v stp with
    | error => rw [e] at run; contradiction
    | ok w =>
      simp only [e,pure,Except.pure] at run
      obtain ⟨ok,eq⟩ := continue_value (by simp) run
      rw [rhs]
      exact ⟨⟨stp,w,rfl,e,ok⟩,_,ok,eq⟩

theorem scalar_run {stp : ScalarType}
    (rhs : ScalarRead d x) (ty : ImpureType.ofExpr? d.type = some (.scalar stp))
    (get : sc.get x = .ok v) (ok : ReadShape rt.heap v (.scalar stp) d.value) :
    ∃ w, HasType w (.scalar stp) ∧
      runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
        .ok ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩ := by
  rcases rhs with ⟨i,rhs⟩ | ⟨i,off,rhs⟩ | rhs <;> rw [rhs] at ok
  · obtain ⟨obj,j,w,e,f,g,ck⟩ := ok
    refine ⟨_,ck,?_⟩
    simp [runCode,evalLet,ty,need,rhs,get,e,f,g,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure]; rfl
  · obtain ⟨obj,s,w,e,eq,f,ck⟩ := ok
    cases eq
    refine ⟨_,ck,?_⟩
    simp [runCode,evalLet,ty,need,rhs,get,e,f,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure]; rfl
  · obtain ⟨s,w,eq,e,ck⟩ := ok
    cases eq
    refine ⟨_,ck,?_⟩
    simp [runCode,evalLet,ty,need,rhs,get,e,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure]; rfl

theorem readOnly {ω : OpenSlots} {δ : Locals a} {scope : Scope a}
    (run : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) = .ok ⟨.code scope k,fr,rt⟩)
    (al : Aligned δ (.code scope k) fr)
    (move : Move ω (codeRoots m fr γ base) (codeRoots m fr δ base))
    (tail : Ready R m base ⟨.code scope k,fr,rt⟩ ⟨δ,ω⟩) (soft : tier = true)
    (pre : Owned m ⟨.code sc (.let d k),fr,rt⟩ γ ω base) :
    ∃ dst, Permitted tier m base p ⟨.code sc (.let d k),fr,rt⟩ ⟨γ,ω⟩ dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o → ∀ next,
        step m p o ⟨.code sc (.let d k),fr,rt⟩ = .inr next → Ready R m base next dst := by
  have act (o) : step m p o ⟨.code sc (.let d k),fr,rt⟩ =
      .inr ⟨.code scope k,fr,rt⟩ := by simp only [step,advance,run]; rfl
  refine ⟨⟨δ,ω⟩,.inr ⟨soft,.of_code nofun,fun o _ _ => ⟨?_,fun _ h => by rw [act] at h; contradiction⟩⟩,?_⟩
  · intro next eq; rw [act] at eq; cases eq
    refine ⟨al,⟨_,_,_,_,.refl,⟨rfl,fun _ i => .inl (congrFun move.shares i).symm,?_⟩,.refl⟩,
      move.rights pre.heap⟩
    intro obj eq
    have h : rt.heap = rt.heap.push {object := obj} := eq
    have := congrArg Array.size h; simp at this
  · intro o _ next eq; rw [act] at eq; cases eq; exact tail

theorem scalar {stp : ScalarType}
    (soft : tier = true) (rhs : ScalarRead d x) (ty : ImpureType.ofExpr? d.type = some (.scalar stp))
    (accessed : access .read x Γ = some (u,Δ))
    (tail : Body R m result (bind Γ d (.scalar stp)) k J (prune Φ d.fvarId)) : Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model; have eq := here.names
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) rhs.direct,?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) d.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) rhs ty op.lookup ok
    have align : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    apply readOnly run (stack.align align) _ (tail stack cont _ _ _ G (here.bind d.fvarId val here.kept)) soft pre
    refine ⟨?_,fun i mem => .inl ?_⟩
    · refine stack.same ?_
      rw [ownTokens]
      simp [tokens,val.noLoc rfl]
    · rw [stack.lenders] at mem ⊢
      simpa [locals,val.noLoc rfl] using mem
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (rhs.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next e => ok (scalar_inv rhs ty op.lookup (code_step e)).1

/-- A cell that a name points to may join the kept cells. -/
theorem Here.built {l : Location} {c : HeapCell a} {b : Constructor a} (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (old : rt.heap[l]? = some c) (obj : c.object = .ctor b) (look : sc.env.lookup x = some (.object (.heap l)))
    {n : Option Nat} (size : ∀ i ∈ n, c.object.fields.size = i) :
    Here J result (⟨x,.built x n⟩ :: Φ) F base σ rt.heap sc Γ γ (⟨l,c.object.fields,true⟩ :: G) := by
  refine {here with more := fun c mem => List.mem_cons_of_mem _ (here.more c mem), kept := ?_, facts := ?_, loans := ?_}
  · intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨c,old,rfl,fun _ => ⟨b,obj⟩⟩
    · exact here.kept q mem
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,look,_,List.mem_cons_self,look,rfl,rfl,size⟩
    · exact here.facts.cells (fun _ h => List.mem_cons_of_mem _ h) f mem
  · exact fun i mem => (here.loans i mem).mono (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h

/-- A read of the scalar area says that the object is a constructor. -/
theorem scalarBuilt {stp : ScalarType}
    (soft : tier = true) (rhs : (∃ i, d.value = .uproj i x) ∨ (∃ i off, d.value = .sproj i off x))
    (ty : ImpureType.ofExpr? d.type = some (.scalar stp)) (new : x ≠ d.fvarId) (accessed : access .read x Γ = some (u,Δ))
    (tail : Body R m result (bind Γ d (.scalar stp)) k J (⟨x,.built x none⟩ :: prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have view : ScalarRead d x := rhs.imp_right .inl
  have model := here.model; have eq := here.names
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) view.direct,?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) d.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) view ty op.lookup ok
    have align : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    obtain ⟨b,ct⟩ : ∃ b, ctorAt rt.heap v = .ok b := by
      rcases rhs with ⟨_,e⟩ | ⟨_,_,e⟩ <;> rw [e] at ok
      · obtain ⟨b,_,_,e,_⟩ := ok; exact ⟨b,e⟩
      · obtain ⟨b,_,_,e,_⟩ := ok; exact ⟨b,e⟩
    obtain ⟨l,c,rfl,old,obj⟩ : ∃ l c, v = .object (.heap l) ∧ rt.heap[l]? = some c ∧ c.object = .ctor b := by
      unfold ctorAt at ct
      obtain ⟨l,e,ct⟩ := bind_ok ct
      obtain ⟨c,e',ct⟩ := bind_ok ct
      have : v = .object (.heap l) := by
        cases v with
        | object q => cases q <;> first | contradiction | (cases e; rfl)
        | _ => contradiction
      refine ⟨l,c,this,?_,?_⟩
      · unfold live at e'
        obtain ⟨c',e',rest⟩ := bind_ok e'
        obtain ⟨_,_,rest⟩ := bind_ok rest
        cases rest
        exact need_ok e'
      · cases o : c.object <;> simp [o,pure,Except.pure] at ct
        rw [ct]
    have there := (here.bind (n := 0) d.fvarId val here.kept).built (x := x) old obj ((lookup_ne new).trans (need_ok op.lookup)) (n := none) nofun
    apply readOnly run (stack.align align) _ (tail stack cont _ _ _ _ there) soft pre
    refine ⟨?_,fun i mem => .inl ?_⟩
    · refine stack.same ?_
      rw [ownTokens]
      simp [tokens,val.noLoc rfl]
    · rw [stack.lenders] at mem ⊢
      simpa [locals,val.noLoc rfl] using mem
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (view.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next e => ok (scalar_inv view ty op.lookup (code_step e)).1

/-- Extend the current cut with a loan, together with the checked
constructor and the precise index and value of its field. -/
theorem projectAt (soft : tier = true) (rhs : d.value = .oproj i x)
    (ty : ImpureType.ofExpr? d.type = some t) (small : t ≠ .erased ∧ t ≠ .void)
    (stack : Stack m base fr σ F hold) (eq : sc.env = env γ) (read : Reads x v γ)
    (tail : ∀ w, HasType w t →
      (∃ l c, pointsTo v l ∧ rt.heap[l]? = some c ∧ c.live ∧ c.object.fields[i]? = some w ∧
        (∃ b, c.object = .ctor b) ∧ Closed (holes (γ ++ σ)) l) →
      Ready R m base ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩
      (cut ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ))) :
    Ready R m base ⟨.code sc (.let d k),fr,rt⟩ (cut (γ ++ σ)) := by
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty small (by rw [rhs]; trivial),?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v t d.value
  · rw [rhs] at ok
    obtain ⟨obj,w,ctor,field,ck⟩ := ok
    have run : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
        .ok ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩ := by
      simp [runCode,evalLet,ty,need,rhs,op.lookup,ctor,field,continueLet,ck,Bind.bind,Except.bind,
            pure,Except.pure]; rfl
    have align : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.loan⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    unfold ctorAt at ctor
    obtain ⟨l,ptr,mid⟩ := bind_ok ctor
    obtain ⟨cell,live,rest⟩ := bind_ok mid
    have loc := need_ok ptr
    have val : v = .object (.heap l) := by
      cases v with
      | object q => cases q <;> first | contradiction | cases loc; rfl
      | _ => contradiction
    subst v
    have shape : cell.object = .ctor obj := by
      split at rest <;> first | contradiction | cases rest; assumption
    have sealed {i j} (opened : holes (γ ++ σ) i j) : l ≠ i := fun same =>
      stack.apart pre.heap.permissions (extend read σ) opened (by rw [← same]; rfl)
    have shut : Closed (holes (γ ++ σ)) l := fun j => Bool.eq_false_iff.mpr fun opened => sealed opened rfl
    refine ⟨cut ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ),.inl (.framedProject rhs
      (fun q source => by
        have same := source.lookup.symm.trans op.lookup
        simp only [Except.ok.injEq,Value.object.injEq,ObjectRef.heap.injEq] at same
        rw [same]; exact shut)
      (.project rhs ty ⟨op.lookup,extend read _⟩ (live_ok live).1 shape field ck
        (stack.align align) ?_ ?_) ?_),?_⟩
    · simp only [codeRoots,stack.saved,List.cons_append]
      cases h : w.loc? <;> simp [locals,h]
    · simp only [codeRoots,stack.saved,List.cons_append]
      intro l mem
      cases h : w.loc? <;> simp [locals,h] at mem
      · exact .inl mem
      · rcases mem with rfl | mem
        · exact .inr h
        · exact .inl mem
    · intro q mem j
      refine Bool.eq_false_iff.mpr fun opened => ?_
      obtain ⟨_,none,free,_⟩ := pre.heap.permissions.openSlot q j opened
      by_cases pt : w.loc? = some q
      · have := edge_count (live_ok live).1 (live_ok live).2 (by rw [shape]; exact field) (shut i) pt
        exact Nat.lt_irrefl 0 (none ▸ this)
      · refine free ?_
        change q ∈ (codeRoots m fr (γ ++ σ) base).borrowed
        rw [stack.lenders] at mem ⊢
        cases h : w.loc? with
        | none => simpa [locals,h] using mem
        | some z =>
          have ne : q ≠ z := fun e => pt (by rw [h,e])
          simpa [locals,h,ne] using mem
    · intro o _ next e
      have stepEq := code_step e
      rw [run] at stepEq; cases stepEq
      exact tail w ck ⟨l,cell,rfl,(live_ok live).1,(live_ok live).2,by rw [shape]; exact field,⟨_,shape⟩,shut⟩
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inl ⟨_,rhs⟩) ty ok) ?_
    intro o next e
    have run := code_step e
    simp only [runCode,evalLet,ty,need,Bind.bind,Except.bind,rhs,op.lookup] at run
    cases h : ctorAt rt.heap v with
    | error => rw [h] at run; contradiction
    | ok obj =>
      simp only [h] at run
      cases f : obj.objectFields[i]? with
      | none => simp [f] at run
      | some w =>
        simp only [f,pure,Except.pure] at run
        apply ok; rw [rhs]
        exact ⟨obj,w,h,f,(continue_value small run).1⟩

/-- The new name holds a field of `x`. -/
def slotFact (d : LCNF.LetDecl .impure) (x : FVarId) (i : Nat) : Facts :=
  if d.fvarId == x then [] else [⟨d.fvarId,.slot x i⟩]

/-- A projection lends the field. The cell is kept from here on. -/
theorem project (soft : tier = true) (rhs : d.value = .oproj i x)
    (ty : ImpureType.ofExpr? d.type = some t) (small : t ≠ .erased ∧ t ≠ .void)
    (accessed : access .read x Γ = some (u,Δ))
    (tail : Body R m result (⟨d.fvarId,t,.loan⟩ :: Γ) k J (slotFact d x i ++ prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,_,read,_⟩ := access_sound here.model accessed
  have op := operand read here.names
  apply projectAt soft rhs ty small stack here.names read
  intro w val ⟨l,c,ptr,old,live,field,⟨b,shape⟩,shut⟩
  have value : v = .object (.heap l) := by
    cases v with
    | object q => cases q <;> first | contradiction | cases ptr; rfl
    | _ => contradiction
  subst value
  let cell : Cell a := ⟨l,c.object.fields,true⟩
  refine tail stack cont rt _ _ (cell :: G) ⟨.cons val trivial here.model,congrArg ((d.fvarId,w) :: ·) here.names,here.res,
    here.joins.push,fun c mem => List.mem_cons_of_mem _ (here.more c mem),?_,?_,?_⟩
  · intro c' mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨c,old,rfl,fun _ => ⟨b,shape⟩⟩
    · exact here.kept c' mem
  · intro f mem
    rcases List.mem_append.mp mem with new | mem
    · unfold slotFact at new
      split at new
      · contradiction
      next ne =>
        obtain rfl := List.mem_singleton.mp new
        have other : x ≠ d.fvarId := fun e => ne (by simp [e])
        exact ⟨w,by simp [boundScope],cell,List.mem_cons_self,(lookup_ne other).trans (need_ok op.lookup),rfl,field⟩
    · exact (here.facts.push _ _).cells (fun _ h => List.mem_cons_of_mem _ h) f mem
  · have same : (locals ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ) base).owned = (locals (γ ++ σ) base).owned := by
      cases e : w.loc? <;> simp [locals,e]
    have still : holes ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ) = holes (γ ++ σ) := rfl
    rw [same,still]
    have old {i} (path : Anchored G (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i) :
        Anchored (cell :: G) (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i :=
      path.mono (fun _ h => List.mem_cons_of_mem _ h) fun _ h => h
    have parent : Anchored (cell :: G) (locals (γ ++ σ) base).owned (holes (γ ++ σ)) l := by
      rcases List.mem_append.mp ((extend read σ).root (base := base) (i := l) rfl) with own | loan
      · exact .own own
      · exact old (here.loans l loan)
    intro i mem
    cases e : w.loc? with
    | none => exact old (here.loans i (by simpa [locals,e] using mem))
    | some z =>
      have mem : i = z ∨ i ∈ (locals (γ ++ σ) base).borrowed := by simpa [locals,e] using mem
      rcases mem with rfl | mem
      · exact .field List.mem_cons_self parent field (shut _) e
      · exact old (here.loans i mem)

end Fir.LeanIR.Spec.RC
