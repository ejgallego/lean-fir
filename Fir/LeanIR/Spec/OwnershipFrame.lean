import Fir.LeanIR.Spec.OwnershipSlots
import Fir.LeanIR.Spec.OwnershipCall
import Fir.LeanIR.Spec.OwnershipUpdate

/-! Call frames keep caller reservations outside the callee. These helpers
make the non-alias condition explicit and compose nested reservation masks. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier : Bool} {R : Assumptions a tier}
  {base : List Location} {fr : List (Frame a)} {σ : Locals a}

def ReturnsAt (R : Assumptions a tier) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ v rt, HasType v t → Ready R m base ⟨.ret v,fr,rt⟩ ⟨σ,o⟩

def BodyAt (R : Assumptions a tier) (m : Module) (result : ImpureType)
    (Γ : Context) (k : Code) (J : Sites) (o : OpenSlots) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → ReturnsAt R m base fr σ result o →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a),
      Models (locals σ base).owned Γ γ → sc.env = env γ → sc.result = some result →
      Captured J sc.joins sc.env → Ready R m base ⟨.code sc k,fr,rt⟩ ⟨γ ++ σ,o⟩

def ReceivesAt (R : Assumptions a tier) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (ps : Array Param) (t : ImpureType)
    (o : OpenSlots) : Prop :=
  ∀ v rt, (if ps.isEmpty then ∀ i, pointsTo v i → Permanent rt.heap i else HasType v t) →
    Ready R m base ⟨.ret v,fr,rt⟩ ⟨σ,o⟩

def CallableAt (R : Assumptions a tier) (m : Module) (f : Name) (ps : Array Param)
    (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → ReceivesAt R m base fr σ ps t o →
    ∀ (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed,
        i ∈ (locals σ base).owned) →
      Soon R m base ⟨.call f xs,fr,rt⟩ ⟨σ,o⟩

def EntersAt (R : Assumptions a tier) (m : Module) (f : Name) (ps : Array Param)
    (t : ImpureType) (o : OpenSlots) : Prop :=
  ∀ {base fr σ}, Stack m base fr σ → ReceivesAt R m base fr σ ps t o →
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
  intro base fr σ stack cont xs rt ok back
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
  · simp only [atCut,State.roots,stack.saved,actual_roots found,roots]
    have h := splitRoots γ σ base
    rw [localsEq] at h
    exact ⟨by rw [h.1]; exact .refl _,fun i mem => .inl (h.2 ▸ mem)⟩
  · intro oracle _ next e
    simp [step,advance,invoke,found,ok.bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next
    exact proof stack (fun v out h => cont v out (by simpa [ne] using h)) rt sc γ model align rfl .nil

theorem callableAt (enters : EntersAt R m f ps t o) : CallableAt R m f ps t o := by
  intro base fr σ stack cont xs rt inputs back
  exact .inl (enters stack cont xs rt inputs back)

theorem returnAt (o : OpenSlots) (get : access .spend x Γ = some (t,Δ))
    (fit : edgeFits tier t result) (done : spent Δ) :
    BodyAt R m result Γ (.return x) J o := by
  intro base fr σ stack cont rt sc γ model eq res captured
  obtain ⟨v,δ,read,ty,post,_,_,move⟩ := access_sound model get
  have op := operand read eq
  obtain val | ⟨soft,kind,orig,bad⟩ := edge_type ty fit
  case inr =>
    apply readyWith
    intro pre p
    exact stopped soft (.result op.lookup (fun _ pt => pre.live (extend read _) pt) res kind orig bad)
      fun oracle next h => by
        simp [step,advance,runCode,op.lookup,res,bad,Bind.bind,Except.bind] at h
  have check : checkedValue v result = .ok v := val
  apply ready
  intro _ p
  refine ⟨⟨σ,o⟩,.control (.result (v := v) (w := v) ⟨op.lookup,extend read _⟩
    (by rw [res]; exact check) ⟨stack.aligned,?_⟩),?_⟩
  · change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ (locals σ base).owned).owned) at move
    rw [post.allSpent done] at move
    simp only [atCut,State.roots,codeRoots,stack.saved]
    constructor
    · rw [(splitRoots γ σ base).1]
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
variable {a : WordSize} {tier : Bool} {R : Assumptions a tier} {m : Module}
  {result : ImpureType} {J : Sites} {Γ : Context} {x y : FVarId} {k : Code}
  {h : Heap a} {i j l : Nat} {js : List Nat} {fast : Bool}

def NoOpenReceiver (h : Heap a) (o : OpenSlots) (xs : Array (Value a)) : Prop :=
  ∀ i, (∃ j, o i j) → ∀ l, Reachable h xs l → l ≠ i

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

/-- The call step keeps an inherited field mask active while the callee runs.
Its return continuation is proved at the same mask, so the pending store is
still accounted for when execution resumes in the caller. -/
theorem sendAt {survivors : Context} {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (soft : tier = true) (hasSlots : fast → js ≠ [])
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : ∀ i, EntersAt R m f d.params t (mask i js)) (ne : d.params.isEmpty = false)
    (fit : edgeFits tier t u)
    (pass : arguments Γ (callSignature tier d.params.toList) args.toList = some Δ)
    (protect : (if js == [] then some Δ else (access .spend x Δ).map Prod.snd) = some survivors)
    (kept : held survivors d.params.toList args.toList)
    (nx : decl.fvarId ≠ x) (ny : decl.fvarId ≠ y)
    (tail : Update R m result J (bind Δ decl (boundType t u)) x y fast js k) :
    Update R m result J Γ x y fast js (.let decl k) := by
  intro base fr σ stack cont rt sc γ model eq res captured i token flag ok unique
  obtain ⟨vs,δ,ls,ops,paid,post,same,move⟩ := arguments_sound model eq pass
  have align := eq.trans same.symm
  let r := locals (δ ++ σ) base
  have saved := suspend (decl := decl) (t := u) (k := k) stack post align
  obtain ⟨inputs,perm⟩ := paid.edge r
  have full : (actuals d.params.toList vs.toList r).owned.Perm
      (codeRoots m fr (γ ++ σ) base).owned := by
    rw [stack.owners]; unfold r at perm ⊢
    rw [(splitRoots δ σ base).1] at perm
    exact perm.trans move.symm
  apply ready
  intro pre p
  have one (ne : js ≠ []) : (codeRoots m fr (δ ++ σ) base).owned.count i ≤ 1 := by
    obtain ⟨n,mem⟩ := List.exists_mem_of_ne_nil js ne
    have count : (codeRoots m fr (γ ++ σ) base).owned.count i = 1 :=
      (pre.heap.permissions.openSlot i n (by simp [mask,mem])).1
    rw [← full.count_eq,perm.count_eq,List.count_append] at count
    rw [codeRoots,stack.saved]; unfold r at count; omega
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
      · have h := sponsors l own
        rw [codeRoots,stack.saved] at h
        exact h
  refine ⟨⟨δ ++ σ,mask i js⟩,.control (.send rhs ty (extendArgs ops σ)
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found]
    exact ⟨full,fun l mem => .inr ⟨perm.mem_iff.mpr
      (List.mem_append_right _ (back l mem).1),(back l mem).2⟩⟩
  · intro oracle _ next ev
    have run := code_step ev
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨soft',bad⟩
    · exact call i saved (fun v out val => resume (i := i) (rt := out) stack cont post align res captured token flag ok
        hasSlots fit nx ny tail (by simpa [ne] using val)) vs rt good (fun l mem => (back l mem).1)
    · apply readyWith
      intro _ _
      exact stopped soft (.argument found bad) fun oracle next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

end Fir.LeanIR.Spec.RC.Fields
