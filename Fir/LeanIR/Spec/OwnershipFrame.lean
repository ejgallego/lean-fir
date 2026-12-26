import Fir.LeanIR.Spec.OwnershipSlots
import Fir.LeanIR.Spec.OwnershipCall
import Fir.LeanIR.Spec.OwnershipUpdate
import Fir.LeanIR.Spec.OwnershipWalk

/-! Call frames keep caller reservations outside the callee. These helpers
make the non-alias condition explicit and compose nested reservation masks. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {hold : List Location}
  {base : List Location} {fr : List (Frame a)} {σ : Locals a}

def ReturnsAt (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ v rt, HasType v t → Ready R m base ⟨.ret v,fr,rt⟩ ⟨σ,o⟩

def BodyAt (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType)
    (Γ : Context) (k : Code) (J : Sites) (o : OpenSlots) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → ReturnsAt R m base fr σ result o →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,o⟩

def ReceivesAt (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (ps : Array Param) (t : ImpureType)
    (o : OpenSlots) : Prop :=
  ∀ v rt, (if ps.isEmpty then ∀ i, pointsTo v i → Permanent rt.heap i else HasType v t) →
    Ready R m base ⟨.ret v,fr,rt⟩ ⟨σ,o⟩

def CallableAt (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param)
    (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → ReceivesAt R m base fr σ ps t o →
    ∀ (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed,
        i ∈ (locals σ base).owned) →
      Soon R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩

def EntersAt (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param)
    (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → ReceivesAt R m base fr σ ps t o →
    ∀ (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed,
        i ∈ (locals σ base).owned) →
      Ready R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩

private theorem extraLoansAt (ps : List Param) (vs : List (Value a)) (r : Roots)
    (extra : List Location) :
    actuals ps vs {r with borrowed := r.borrowed ++ extra} =
      {actuals ps vs r with borrowed := (actuals ps vs r).borrowed ++ extra} := by
  unfold actuals
  generalize ps.zip vs = xs
  induction xs generalizing r with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons]
    have h : Roots.add {r with borrowed := r.borrowed ++ extra} p.2 p.1.borrow =
        {r.add p.2 p.1.borrow with borrowed := (r.add p.2 p.1.borrow).borrowed ++ extra} := by
      cases e : p.2.loc? <;> cases b : p.1.borrow <;> simp [Roots.add,e]
    rw [h,ih]

private theorem inputsNonemptyAt {xs : Array (Value a)} {ps : Array Param}
    (ne : ps.isEmpty = false) (ok : Inputs ps.toList xs.toList) : xs.isEmpty = false := by
  have len : ps.size = xs.size := by simpa using ok.length
  simpa [Array.isEmpty,len] using ne

theorem regularAt (o : OpenSlots) (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : BodyAt R m t (parameters d.params.toList) k [] o) : EntersAt R m f d.params t o := by
  intro base fr σ hold stack cont xs rt ok back
  have roots : actuals d.params.toList xs.toList (locals σ base) =
      {actuals d.params.toList xs.toList {owned := (locals σ base).owned} with
        borrowed := (actuals d.params.toList xs.toList {owned := (locals σ base).owned}).borrowed ++
          (locals σ base).borrowed} :=
    extraLoansAt _ _ {owned := (locals σ base).owned} (locals σ base).borrowed
  rw [roots] at back
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := (locals σ base).owned) .nil
    (fun i mem => back i (List.mem_append_left _ mem))
  let sc : Scope a := {env := (pairs d.params.toList xs.toList).reverse,result := some t}
  have align : sc.env = env γ := by simpa [env,sc] using eq.symm
  have size := inputsNonemptyAt ne ok
  apply ready
  intro _ p
  refine ⟨⟨γ ++ σ,o⟩,.control (.enter ⟨found,reg,size,ty,ok.bind⟩ body
    ⟨stack.align align,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    have h := splitRoots γ σ base
    rw [localsEq] at h
    obtain ⟨own,loan⟩ := heldArgs d.params.toList xs.toList (locals σ base) hold
    rw [roots] at own loan
    exact ⟨by rw [h.1]; exact own.symm,
      fun i mem => .inl (by rw [loan]; rw [h.2] at mem; exact mem)⟩
  · intro oracle _ next e
    simp [step,advance,invoke,found,ok.bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next
    exact proof stack (fun v out h => cont v out (by simpa [ne] using h)) rt sc γ model align rfl .nil

theorem callableAt (enters : EntersAt R m f ps t o) : CallableAt R m f ps t o := by
  intro base fr σ hold stack cont xs rt inputs back
  exact .inl (enters stack cont xs rt inputs back)

theorem returnAt (o : OpenSlots) (get : access .spend x Γ = some (t,Δ))
    (fit : edgeFits tier t result) (done : spent Δ) :
    BodyAt R m result Γ (.return x) J o := by
  intro base fr σ hold stack cont rt sc γ model eq res captured
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_sound model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    refine ⟨returnFixed_of_check res op.lookup (.inr bad),?_⟩
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun oracle next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  refine ⟨returnFixed_of_check res op.lookup (.inl val),?_⟩
  intro _ p
  refine ⟨⟨σ,o⟩,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    rw [post.allSpent done] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
      refine (heldAdd (locals σ base) v false hold).1.trans (List.Perm.append_left hold ?_)
      change ((locals σ base).add v false).owned.Perm _
      cases e : v.loc? <;> simpa [Roots.add,tokens,e] using move.symm
    · intro i mem
      left
      have mode : (ResultMode.owned == ResultMode.borrowed) = false := by decide
      rw [mode] at mem
      have mem' : i ∈ (locals σ base).borrowed := by
        cases e : v.loc? <;> simp [Roots.add,e] at mem ⊢
        all_goals assumption
      rw [(splitRoots γ σ base).2]
      exact List.mem_append_right _ mem'
  · intro oracle _ next e
    simp [step,advance,runCode,op.lookup,res,check,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next
    exact cont _ _ val

end Fir.LeanIR.Spec.RC

namespace Fir.LeanIR.Spec.RC.Fields
open Lean Lean.Compiler
variable {a : WordSize} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {m : Module} {hold : List Location}
  {result : ImpureType} {J : Sites} {Γ : Context} {x y : FVarId} {k : Code}
  {h : Heap a} {i j l : Nat} {js : List Nat} {fast : Bool}

def unionSlots (o p : OpenSlots) : OpenSlots := fun i j => o i j || p i j

theorem NoOpenReceiver.union {o p : OpenSlots} {xs : Array (Value a)}
    (left : NoOpenReceiver h o xs) (right : NoOpenReceiver h p xs) :
    NoOpenReceiver h (unionSlots o p) xs := by
  intro i opened l reachable
  obtain ⟨j,slot⟩ := opened
  simp [unionSlots] at slot
  rcases slot with slot | slot
  · exact left i ⟨j,slot⟩ l reachable
  · exact right i ⟨j,slot⟩ l reachable

/-- A single update mask has no receiver reachable from the call arguments
when they do not alias the receiver and the receiver has no closed incoming
edges. Open payloads are deliberately excluded from the incoming-edge count. -/
theorem noOpenReceiver_mask (distinct : ∀ v ∈ xs, v.loc? ≠ some i)
    (noIncoming : slotCount h (mask i js) i = 0) :
    NoOpenReceiver h (mask i js) xs := by
  intro receiver opened target path
  obtain ⟨j,slot⟩ := opened
  simp only [mask, Bool.and_eq_true, beq_iff_eq] at slot
  obtain ⟨same,_⟩ := slot
  subst receiver
  have noTarget : ∀ target, Reachable h xs target → target ≠ i := by
    intro target path
    induction path with
    | @root value loc present points =>
      intro same
      subst loc
      exact distinct value present points
    | @field source cell value target path old live field points ih =>
      intro same
      subst target
      have sourceNotReceiver : source ≠ i := ih
      obtain ⟨slot,fieldAt⟩ := Array.mem_iff_getElem?.mp field
      have closed : mask i js source slot = false := by
        simp [mask, beq_eq_false_iff_ne.mpr sourceNotReceiver]
      have incoming := edge_count (o := mask i js) old live fieldAt closed points
      omega
  exact noTarget target path

private theorem actuals_borrowed_mono {l : Location} {r : Roots}
    (ps : List Param) (vs : List (Value a)) (mem : l ∈ r.borrowed) :
    l ∈ (actuals ps vs r).borrowed := by
  induction ps generalizing vs r with
  | nil => cases vs <;> simpa [actuals] using mem
  | cons p ps ih =>
    cases vs with
    | nil => simpa [actuals] using mem
    | cons v vs =>
      change l ∈ (actuals ps vs (r.add v p.borrow)).borrowed
      have keep : l ∈ (r.add v p.borrow).borrowed := by
        cases e : v.loc? <;> cases p.borrow <;> simp_all [Roots.add]
      exact ih vs keep

private theorem actuals_borrowed_indep (ps : List Param) (vs : List (Value a))
    (r s : Roots) (eq : r.borrowed = s.borrowed) :
    (actuals ps vs r).borrowed = (actuals ps vs s).borrowed := by
  induction ps generalizing vs r s with
  | nil => cases vs <;> simp [actuals,eq]
  | cons p ps ih =>
    cases vs with
    | nil => simp [actuals,eq]
    | cons v vs =>
      change (actuals ps vs (r.add v p.borrow)).borrowed =
        (actuals ps vs (s.add v p.borrow)).borrowed
      apply ih
      cases e : v.loc? <;> cases p.borrow <;> simp [Roots.add,e,eq]

private theorem actuals_borrowed_eq (ps : List Param) (vs : List (Value a)) (r : Roots) :
    (actuals ps vs r).borrowed = (actuals ps vs ({} : Roots)).borrowed ++ r.borrowed := by
  have same := actuals_borrowed_indep ps vs r {owned := [], borrowed := r.borrowed} rfl
  rw [same]
  have extra := congrArg Roots.borrowed (extraLoansAt ps vs ({} : Roots) r.borrowed)
  simpa using extra

private theorem actuals_all_borrowed {l : Location} {r : Roots}
    (all : ps.all (·.borrow)) (inputs : Inputs ps vs) :
    ∀ v ∈ vs, pointsTo v l → l ∈ (actuals ps vs r).borrowed := by
  induction inputs generalizing r with
  | nil => intro w mem point; simp at mem
  | @cons p v t ps vs ty val tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    intro w mem point
    rcases List.mem_cons.mp mem with head | rest
    · subst w
      have added : l ∈ (r.add v true).borrowed := by
        cases e : v.loc? with
        | none => simp [pointsTo,e] at point
        | some q =>
          have same : q = l := by simpa [pointsTo,e] using point
          subst q
          simp [Roots.add,e]
      have borrowed := actuals_borrowed_mono ps vs added
      simpa [actuals,all.1] using borrowed
    · change l ∈ (actuals ps vs (r.add v p.borrow)).borrowed
      rw [all.1]
      exact ih all.2 w rest point

/-- The call step keeps an inherited field mask active while the callee runs.
Its return continuation is proved at the same mask, so the pending store is
still accounted for when execution resumes in the caller. -/
theorem sendAt {survivors : Context} {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (soft : tier = true) (hasSlots : fast → js ≠ [])
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : ∀ i, Walk.FramedInvokeAt R m f d t true (mask i js))
    (_ne : d.params.isEmpty = false) (all : d.params.toList.all (·.borrow))
    (fit : edgeFits tier t u)
    (pass : arguments Γ (callSignature tier d.params.toList) args.toList = some Δ)
    (protect : (if js == [] then some Δ else (access .spend x Δ).map Prod.snd) = some survivors)
    (kept : held survivors d.params.toList args.toList)
    (nx : decl.fvarId ≠ x) (ny : decl.fvarId ≠ y)
    (tail : Update R m result J (bind Δ decl (boundType t u)) x y fast js k) :
    Update R m result J Γ x y fast js (.let decl k) := by
  intro base fr σ hold stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨vs,δ,ls,ops,paid,post,same,move⟩ := arguments_sound model eq pass
  have align := eq.trans same.symm
  let r := locals (δ ++ σ) base
  have saved := suspend (decl := decl) (t := u) (k := k) stack post align
  obtain ⟨inputs,perm⟩ := paid.edge r
  have full : (actuals d.params.toList vs.toList r).owned.Perm
      (locals γ (locals σ base).owned).owned := by
    unfold r at perm ⊢
    rw [(splitRoots δ σ base).1] at perm
    exact perm.trans move.symm
  apply soon
  refine ⟨keptProducer_call rhs found _ne ops.1 paid,?_⟩
  intro pre p
  have one (ne : js ≠ []) : (codeRoots m fr (δ ++ σ) base).owned.count i ≤ 1 := by
    obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil js ne
    have count : (codeRoots m fr (γ ++ σ) base).owned.count i = 1 :=
      (pre.heap.permissions.openSlot i n (by simp [mask,mem])).1
    rw [stack.owners,List.count_append,← full.count_eq,perm.count_eq,List.count_append] at count
    rw [stack.owners,List.count_append,← (splitRoots δ σ base).1]; unfold r at count; omega
  obtain ⟨safe,ε,heldModel,al,sponsors⟩ :=
    isolate stack post align (fun h => token (ok h)) protect one
  have loan : ∀ l ∈ r.borrowed, Closed (mask i js) l := by
    intro l mem
    unfold r at mem
    rw [(splitRoots δ σ base).2] at mem
    exact (sponsors l (heldModel.kept l ((List.mem_append.mp mem).elim (post.loans l) (stack.loans l)))).2
  have back : ∀ l ∈ (actuals d.params.toList vs.toList r).borrowed,
      l ∈ r.owned ∧ Closed (mask i js) l := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases ev : args.toList.mapM sc.arg with
    | error => rw [ev] at act; contradiction
    | ok vals =>
      rw [ev] at act; cases act
      rw [List.toList_toArray]
      intro l mem
      rcases held_spec heldModel al ev kept r l mem with old | own
      · exact ⟨saved.loans _ old,loan _ old⟩
      · unfold r; rw [(splitRoots δ σ base).1]; exact sponsors l own
  refine ⟨⟨δ ++ σ,mask i js⟩,.control (.send rhs ty (extendArgs ops σ)
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found]
    obtain ⟨own,lend⟩ := heldArgs d.params.toList vs.toList r hold
    refine ⟨?_,fun l mem => ?_⟩
    · rw [stack.owners]; exact own.trans (full.append_left hold)
    · have b := back l (by rw [← lend]; exact mem)
      exact .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr
        (List.mem_append_right _ b.1))),b.2⟩
  · intro oracle _ next ev
    have run := code_step ev
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨soft',bad⟩
    · have separated : NoOpenReceiver rt.heap (mask i js) vs := by
        by_cases nil : js = []
        · subst js
          intro receiver opened _ path
          rcases opened with ⟨slot,opened⟩
          simp [mask] at opened
        · apply noOpenReceiver_mask
          · intro v mem pt
            have source := actuals_all_borrowed (r := r) all good v (by simpa using mem) pt
            have openReceiver : ¬ Closed (mask i js) i := by
              obtain ⟨n,slot⟩ := List.exists_mem_of_ne_nil js nil
              intro closed
              have no := closed n
              simp [mask,slot] at no
            exact openReceiver (back i source).2
          · obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil js nil
            exact (pre.heap.permissions.openSlot i n (by simp [mask,mem])).2.1
      let framedCont : Walk.KeepsAt R m base (.bind sc decl.fvarId u k :: fr)
          (δ ++ σ) r.owned r.owned t (mask i js) := by
        intro _ v out val _ _
        exact resume (i := i) (rt := out) stack cont post align res captured token flag ok
          hasSlots fit nx ny tail (by simpa [_ne] using val)
      have root : ∀ l ∈ r.owned, l ∈ (locals (δ ++ σ) base).owned := by
        intro l mem; exact mem
      have backRoots : Backing rt.heap r.owned r.owned := by
        intro l mem; exact .own mem
      have sameHeap : RootFrame rt.heap rt.heap r.owned := RootFrame.refl _ _
      exact call i saved framedCont root vs rt good separated backRoots rt.heap sameHeap
        (fun _ l mem => by
          have source : l ∈ (actuals d.params.toList vs.toList r).borrowed := by
            rw [actuals_borrowed_eq]; exact List.mem_append_left _ mem
          exact (back l source).1)
    · left
      apply readyWith
      intro _ _
      refine stopped soft (.argument found bad) (closed := .mismatch found bad) fun oracle next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

end Fir.LeanIR.Spec.RC.Fields
