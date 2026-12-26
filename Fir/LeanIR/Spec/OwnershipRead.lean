import Fir.LeanIR.Spec.OwnershipJoin

/-! Heap observations do not change reference counts. Successful scalar
reads add a non-reference register. An object projection initially borrows
a specific closed field. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites} {hold : List Location}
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

theorem readOnly {δ : Locals a} {scope : Scope a}
    (run : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) = .ok ⟨.code scope k,fr,rt⟩)
    (al : Aligned δ (.code scope k) fr)
    (move : Move noSlots (codeRoots m fr γ base) (codeRoots m fr δ base))
    (tail : Ready R m base ⟨.code scope k,fr,rt⟩ (cut δ)) (soft : tier = true)
    (pre : Owned m ⟨.code sc (.let d k),fr,rt⟩ γ noSlots base) :
    ∃ dst, Permitted tier m base p ⟨.code sc (.let d k),fr,rt⟩ (cut γ) dst ∧
      ∀ o : ExternalOracle a, ExternalOracle.Admissible m o → ∀ next,
        step m p o ⟨.code sc (.let d k),fr,rt⟩ = .inr next → Ready R m base next dst := by
  have act (o) : step m p o ⟨.code sc (.let d k),fr,rt⟩ =
      .inr ⟨.code scope k,fr,rt⟩ := by simp only [step,advance,run]; rfl
  refine ⟨cut δ,.inr ⟨soft,.of_code nofun,fun o _ _ => ⟨?_,fun _ h => by rw [act] at h; contradiction⟩⟩,?_⟩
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
    (tail : Body R m result (bind Γ d (.scalar stp)) k J) : Body R m result Γ (.let d k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨v,_,read,_⟩ := access_sound model accessed
  have op := operand read eq
  apply readyWith
  refine ⟨keptProducer_of_type ty (by simp) rhs.direct,?_⟩
  intro pre p
  by_cases ok : ReadShape rt.heap v (.scalar stp) d.value
  · obtain ⟨w,val,run⟩ := scalar_run (m := m) (p := p) (fr := fr) (k := k) rhs ty op.lookup ok
    have align : (boundScope sc d.fvarId w).env = env (⟨d.fvarId,w,.own 0⟩ :: γ) :=
      congrArg ((d.fvarId,w) :: ·) eq
    have post := model.own d.fvarId val
    apply readOnly run (stack.align align) _ (tail stack cont _ _ _ post align res js.push) soft pre
    refine ⟨?_,fun i mem => .inr ⟨stack.backed post i mem,fun _ => rfl⟩⟩
    refine stack.same ?_
    rw [ownTokens]
    simp [tokens,val.noLoc rfl]
  · refine stopped soft (.read op.lookup (fun _ pt => pre.live (extend read _) pt)
      (.inr (rhs.imp_right fun h => h.imp_right Or.inl)) ty ok) ?_
    exact fun o next e => ok (scalar_inv rhs ty op.lookup (code_step e)).1

/-- Extend the current cut with a loan, together with the checked
constructor and the precise index and value of its field. -/
theorem projectAt {fund} (soft : tier = true) (rhs : d.value = .oproj i x)
    (ty : ImpureType.ofExpr? d.type = some t) (small : t ≠ .erased ∧ t ≠ .void)
    (stack : Stack m base fr σ fund hold) (eq : sc.env = env γ) (read : Reads x v γ)
    (tail : ∀ w, HasType w t →
      (∃ l c, pointsTo v l ∧ rt.heap[l]? = some c ∧ c.live ∧ c.object.fields[i]? = some w ∧ ∃ b, c.object = .ctor b) →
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
    refine ⟨cut ((⟨d.fvarId,w,.loan⟩ :: γ) ++ σ),.inl (.data
      (.project rhs ty ⟨op.lookup,extend read _⟩ (live_ok live).1 shape field ck
        (stack.align align) ?_ ?_)),?_⟩
    · simp only [codeRoots,stack.saved,List.cons_append]
      cases h : w.loc? <;> simp [locals,h]
    · simp only [codeRoots,stack.saved,List.cons_append]
      intro l mem
      cases h : w.loc? <;> simp [locals,h] at mem
      · exact .inl mem
      · rcases mem with rfl | mem
        · exact .inr h
        · exact .inl mem
    · intro o _ next e
      have stepEq := code_step e
      rw [run] at stepEq; cases stepEq
      exact tail w ck ⟨l,cell,rfl,(live_ok live).1,(live_ok live).2,by rw [shape]; exact field,_,shape⟩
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

end Fir.LeanIR.Spec.RC
