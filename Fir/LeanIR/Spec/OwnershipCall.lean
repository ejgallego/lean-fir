import Fir.LeanIR.Spec.OwnershipData

/-! Checked calls. A callee can rely on its signature and on borrowed
arguments still being held in the suspended caller. Host results are
universally quantified, including non-returning refusal and panic. -/
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {γ σ : Locals a} {hold : List Location}
  {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a} {t u result : ImpureType}
  {k : Code} {f : Name} {d : Decl} {ps : Array Param}
  {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}

/-- A cache hit comes from the input globals. Permanence is guaranteed
by ownership, while its erased representation is checked on resumption. -/
def Receives (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ v (rt : Runtime a),
    (if ps.isEmpty then ∀ i, pointsTo v i → Permanent rt.heap i else HasType v t) →
    Ready R m base ⟨.ret v,fr,rt⟩ (cut σ)

/-- The arguments that a call may pass. They have the declared types, or the
callee has a body and the machine binds them: an immediate value may stand at
an erased parameter. An import gets its arguments themselves, so that every
request of a run is one whose arguments the caller holds. -/
def Admits (tier : Bool) (m : Module) (f : Name) (ps : Array Param) (xs : Array (Value a)) :
    Prop :=
  Inputs ps.toList xs.toList ∨
    tier = true ∧ (∃ d k, m.program.findDecl? f = some d ∧ d.params = ps ∧ d.value = .code k) ∧
      ∃ ws, Binds ps.toList xs.toList ws

def Callable {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Receives R m base fr σ ps t →
    ∀ (xs : Array (Value a)) rt, Admits tier m f ps xs →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, i ∈ (locals σ base).owned) →
      Soon R m base ⟨.call f xs,fr,rt⟩ (cut σ)

/-- A checked declaration really takes its first step. -/
def Enters {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Receives R m base fr σ ps t →
    ∀ (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, i ∈ (locals σ base).owned) →
      Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ)

/-- Entry of a closure target: as `Enters`, for arguments that bind. The
callee receives the canonical values of the binding. There is no premise on
loans, because the parameters of a closure target are owned. -/
def EntersBoxed {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ {base fr σ hold}, Stack m base fr σ (held := hold) → Receives R m base fr σ ps t →
    ∀ (xs : Array (Value a)) rt env, bindParams [] ps xs = .ok env →
      Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ)

theorem actual_roots {xs : Array (Value a)} {r : Roots}
    (found : m.program.findDecl? f = some d) :
    r.arguments m f xs = actuals d.params.toList xs.toList r := by
  simp only [Roots.arguments,found,actuals,← Array.foldl_toList,Array.toList_zip]

private theorem nonempty {xs : Array (Value a)} (ne : ps.isEmpty = false)
    (ok : Inputs ps.toList xs.toList) : xs.isEmpty = false := by
  have len : ps.size = xs.size := by simpa using ok.length
  simpa [Array.isEmpty,len] using ne

private theorem extra_loans (ps : List Param) (vs : List (Value a)) (r : Roots)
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

/-- A checked body is entered by every binding of its parameters. The body
runs on the canonical values, which hold the references of the arguments. -/
theorem regularBound (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t (parameters d.params.toList) k)
    (stack : Stack m base fr σ (held := hold)) (cont : Receives R m base fr σ d.params t)
    (xs : Array (Value a)) (rt : Runtime a) {bound : Env a}
    (bind : bindParams [] d.params xs = .ok bound)
    (back : ∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed,
      i ∈ (locals σ base).owned) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  obtain ⟨ws,ok,same,envEq⟩ := bindParams_bound bind
  rw [List.append_nil] at envEq
  subst envEq
  have roots : actuals d.params.toList xs.toList (locals σ base) =
      {actuals d.params.toList xs.toList {owned := (locals σ base).owned} with
        borrowed := (actuals d.params.toList xs.toList {owned := (locals σ base).owned}).borrowed ++
          (locals σ base).borrowed} :=
    extra_loans _ _ {owned := (locals σ base).owned} (locals σ base).borrowed
  rw [roots] at back
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := (locals σ base).owned) .nil
    (fun i mem => back i (List.mem_append_left _ (by
      rw [← same.actuals]; exact mem)))
  rw [same.actuals] at localsEq
  let sc : Scope a := {env := (pairs d.params.toList ws).reverse,result := some t}
  have align : sc.env = env γ := by simpa [env,sc] using eq.symm
  have size : xs.isEmpty = false := by
    have len : d.params.size = xs.size := (bindParams_typed bind).1
    simpa [Array.isEmpty,len] using ne
  apply ready
  intro _ p
  refine ⟨cut (γ ++ σ),.control (.enter ⟨found,reg,size,ty,bind⟩ body
    ⟨stack.align align,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    have h := splitRoots γ σ base
    rw [localsEq] at h
    obtain ⟨own,loan⟩ := heldArgs d.params.toList xs.toList (locals σ base) hold
    rw [roots] at own loan
    exact ⟨by rw [h.1]; exact own.symm,
      fun i mem => .inl (by rw [loan]; rw [h.2] at mem; exact mem)⟩
  · intro o _ next e
    simp [step,advance,invoke,found,bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next; exact proof stack (fun v r h => cont v r (by simpa [ne] using h)) rt sc γ model align rfl .nil

theorem regular (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t (parameters d.params.toList) k) : Enters R m f d.params t :=
  fun stack cont xs rt ok back =>
    regularBound found reg ne ty body proof stack cont xs rt ok.bind back

/-- A closure target with a checked body: its parameters are owned, so the
loans of the caller are the only ones and the stack backs them. -/
theorem regularBoxed (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (owned : ∀ p ∈ d.params.toList, p.borrow = false)
    (proof : Body R m t (parameters d.params.toList) k) : EntersBoxed R m f d.params t :=
  fun stack cont xs rt _ bind =>
    regularBound found reg ne ty body proof stack cont xs rt bind (by
      rw [actuals_owned _ _ _ owned]; exact stack.loans)

theorem host_type {q : Request a} {o : ExternalOracle a} {rt out : Runtime a}
    {v : Value a} (rule : HostRule m q) (run : external o q rt = .ok (out,v)) :
    HasType v q.result := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨reply,_,run⟩ := bind_ok run
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    obtain ⟨val,ev,run⟩ := bind_ok run
    have same : val = u := by
      have ck := ev
      simp only [checkedValue,rule.value,Bool.false_eq_true,↓reduceIte] at ck
      obtain ⟨_,_,eq⟩ := bind_ok ck
      cases eq; rfl
    subst val
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact ev
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact ev

theorem foreign {attr : ExternAttrData} (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (kind : d.value = .extern attr)
    (unique : (d.params.toList.map (·.fvarId)).Nodup)
    (leaf : isPanicCore f attr = false) (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .owned)
    (free : (tier || unconditioned a f (m.metaOf f).publicIO) = true) : Enters R m f d.params t := by
  intro base fr σ hold stack cont xs rt ok _
  let q : Request a := ⟨f,d.params,t,xs,(m.metaOf f).publicIO,attr,.owned⟩
  have host : HostRule m q :=
    ⟨reg,nonempty ne ok,⟨rfl,d,found,kind,rfl,ty,rfl,mode,_,ok.bind,ok.dispatch unique⟩,leaf,value⟩
  apply readyWith
  intro _ p
  refine hosted host free ?_
  intro o _ next e
  change step m p o ⟨.call q.name q.args,fr,rt⟩ = _ at e
  rw [step,host.advance_eq] at e
  cases reply : external o q rt with
  | error fault => rw [reply] at e; cases fault <;> contradiction
  | ok pair =>
    obtain ⟨out,v⟩ := pair
    rw [reply] at e
    cases e; exact cont v out (by simpa [ne] using host_type host reply)

/-- The callee never relies on a moved argument to sponsor a loan. -/
def held (Γ : Context) (ps : List Param) (xs : List Arg) : Bool :=
  (ps.zip xs).all fun (p,x) => !p.borrow ||
    match x with
    | .erased => true
    | .fvar y => (access .read y Γ).isSome

theorem held_spec {ps : List Param} {xs : List Arg} {vs : List (Value a)}
    (model : Models base Γ γ) (align : sc.env = env γ)
    (act : xs.mapM sc.arg = .ok vs) (h : held Γ ps xs) (r : Roots) :
    ∀ i ∈ (actuals ps vs r).borrowed,
      i ∈ r.borrowed ∨ i ∈ (locals γ base).owned := by
  induction ps generalizing r xs vs with
  | nil => exact fun i mem => .inl mem
  | cons p ps ih =>
    cases xs with
    | nil => cases act; exact fun i mem => .inl mem
    | cons x xs =>
      rw [List.mapM_cons] at act
      obtain ⟨v,get,act⟩ := bind_ok act
      obtain ⟨vs,rest,act⟩ := bind_ok act
      cases act
      simp only [held,List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at h
      intro i mem
      rcases ih rest h.2 (r.add v p.borrow) i mem with prev | own
      · cases b : p.borrow <;> cases e : v.loc? <;>
          simp [Roots.add,e,b] at prev <;> try exact .inl prev
        rcases prev with rfl | prev
        · cases x with
          | type => contradiction
          | erased => cases get; contradiction
          | fvar y =>
            have someAccess : (access .read y Γ).isSome := by simpa [b] using h.1
            obtain ⟨⟨t,Δ⟩,use⟩ := Option.isSome_iff_exists.mp someAccess
            obtain ⟨w,_,read,_⟩ := access_sound model use
            have same : sc.arg (.fvar y) = .ok w := (operand read align).lookup
            rw [same] at get; cases get
            right
            exact (List.mem_append.mp (read.root (base := base) e)).elim id
              (fun loan => model.kept _ (model.loans _ loan))
        · exact .inl prev
      · exact .inr own

theorem suspend {decl : LCNF.LetDecl .impure} (stack : Stack m base fr σ (held := hold))
    (model : Models (locals σ base).owned Γ γ) (align : sc.env = env γ) :
    Stack m base (.bind sc decl.fvarId t k :: fr) (γ ++ σ) (held := hold) := by
  exact ⟨stack.align (k := k) align,stack.saved,stack.lexical model⟩

def boundType (t u : ImpureType) := if fits t u then t else u

theorem resume {decl : LCNF.LetDecl .impure} (stack : Stack m base fr σ (held := hold))
    (cont : Returns R m base fr σ result)
    (model : Models (locals σ base).owned Γ γ) (align : sc.env = env γ) (res : sc.result = some result) (js : Captured J sc.joins sc.env)
    (fit : edgeFits tier t u) (tail : Body R m result (bind Γ decl (boundType t u)) k J) :
    Returns R m base (.bind sc decl.fvarId u k :: fr) (γ ++ σ) t := by
  intro v rt val
  obtain ck | ⟨soft,_,_,bad⟩ := edge_type val fit
  case inr =>
    apply readyWith
    intro _ _
    exact stopped soft (.bind bad) fun o next h => by
      simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at h
  have repr : HasType v (boundType t u) := by unfold boundType; split <;> assumption
  have post := model.own decl.fvarId repr
  have eq : (boundScope sc decl.fvarId v).env = env (⟨decl.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((decl.fvarId,v) :: ·) align
  unfold HasType at ck
  apply ready
  intro _ p
  refine ⟨cut ((⟨decl.fvarId,v,.own 0⟩ :: γ) ++ σ),.control (.resume ck
    ⟨stack.align eq,?_,?_⟩),?_⟩
  · change (codeRoots m fr ((⟨decl.fvarId,v,.own 0⟩ :: γ) ++ σ) base).owned.Perm
      ((codeRoots m fr (γ ++ σ) base).add v false).owned
    refine (stack.bound _ v _).trans ?_
    cases e : v.loc? <;> simp [tokens,e,Roots.add]
  · exact fun i mem => .inr ⟨stack.backed post i mem,fun _ => rfl⟩
  · intro o _ next e
    simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact tail stack cont _ _ _ post eq res js.push

/-- A call. With `loose` the arguments at erased parameters are spent as
object words: the callee has a body, and in Tier 1 a heap reference there stops
the machine by the guard. -/
theorem sendWith (loose : Bool) {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : Callable R m f d.params t) (ne : d.params.isEmpty = false) (fit : edgeFits tier t u)
    (allowed : loose = true → lax = true ∧ tier = true ∧ ∃ k, d.value = .code k)
    (argsOk : arguments Γ (signatureFor loose tier d.params.toList) args.toList = some Δ)
    (kept : held Δ d.params.toList args.toList)
    (tail : Body R m result (bind Δ decl (boundType t u)) k J) : Body R m result Γ (.let decl k) J := by
  intro base fr σ hold stack cont rt sc γ model eq res js
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model eq argsOk
  have align := eq.trans same.symm
  have saved := suspend (decl := decl) (t := u) (k := k) stack post align
  have back : ∀ i ∈ (actuals d.params.toList vs.toList (locals (δ ++ σ) base)).borrowed,
      i ∈ (locals (δ ++ σ) base).owned := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases e : args.toList.mapM sc.arg with
    | error => rw [e] at act; contradiction
    | ok vals =>
      rw [e] at act; cases act
      rw [List.toList_toArray]
      intro i mem
      rcases held_spec post align e kept (locals (δ ++ σ) base) i mem with loan | own
      · exact saved.loans i loan
      · rw [(splitRoots δ σ base).1]; exact own
  obtain ⟨inputs,perm⟩ : (Admits tier m f d.params vs ∨
      tier = true ∧ Mismatch d.params.toList vs.toList) ∧
      (actuals d.params.toList vs.toList (locals (δ ++ σ) base)).owned.Perm
        (ls ++ (locals (δ ++ σ) base).owned) := by
    cases loose with
    | false =>
      obtain ⟨inputs,perm⟩ := pass.edge (locals (δ ++ σ) base)
      exact ⟨inputs.imp .inl id,perm⟩
    | true =>
      obtain ⟨_,soft,k,body⟩ := allowed rfl
      obtain ⟨inputs,perm⟩ := Passed.binds pass (locals (δ ++ σ) base)
      exact ⟨inputs.imp (fun ok => .inr ⟨soft,⟨d,k,found,rfl,body⟩,ok⟩) fun bad => ⟨soft,bad⟩,perm⟩
  apply soon
  refine ⟨keptProducer_lax rhs found ne ops.1 (fun on => (allowed on).1) pass,?_⟩
  intro _ p
  refine ⟨cut (δ ++ σ),.control (.send rhs ty (extendArgs ops σ)
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found]
    obtain ⟨own,loan⟩ := heldArgs d.params.toList vs.toList (locals (δ ++ σ) base) hold
    refine ⟨?_,fun i mem => .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr
      (List.mem_append_right _ (back i (by rw [← loan]; exact mem))))),fun _ => rfl⟩⟩
    rw [stack.owners]
    rw [(splitRoots δ σ base).1] at perm
    exact own.trans ((perm.trans move.symm).append_left hold)
  · intro o _ next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨soft,bad⟩
    · exact call saved (fun v out val => resume stack cont post align res js fit tail v out
        (by simpa [ne] using val)) vs rt good back
    · left
      apply readyWith
      intro _ _
      refine stopped soft (.argument found bad) (closed := .mismatch found bad) fun o next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

theorem send {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : Callable R m f d.params t) (ne : d.params.isEmpty = false) (fit : edgeFits tier t u)
    (argsOk : arguments Γ (callSignature tier d.params.toList) args.toList = some Δ)
    (kept : held Δ d.params.toList args.toList)
    (tail : Body R m result (bind Δ decl (boundType t u)) k J) : Body R m result Γ (.let decl k) J :=
  sendWith false rhs ty found call ne fit nofun argsOk kept tail

/-- A call of a declaration with a body takes the same step for two argument
arrays that bind to the same environment. So what is ready for the canonical
arguments is ready for the ones that are passed. -/
theorem Ready.uncanonical (soft : tier = true) {xs ws : Array (Value a)} {rt : Runtime a} {c : Cut a}
    (found : m.program.findDecl? f = some d) (body : d.value = .code k)
    (left : Binds d.params.toList xs.toList ws.toList)
    (right : Inputs d.params.toList ws.toList) (same : Canons xs.toList ws.toList)
    (h : Ready R m base ⟨.call f ws,fr,rt⟩ c) : Ready R m base ⟨.call f xs,fr,rt⟩ c := by
  have empty : xs.isEmpty = ws.isEmpty := by
    have l := left.length
    have r := right.length
    simp only [Array.length_toList] at l r
    simp [Array.isEmpty,← l,← r]
  have act (p : ExclusivityPolicy a) (o : ExternalOracle a) :
      step m p o ⟨.call f xs,fr,rt⟩ = step m p o ⟨.call f ws,fr,rt⟩ := by
    simp only [step,advance,invoke,found,need,left.bindAt [],right.bindAt [],body,empty,
      Bind.bind,Except.bind]
  have roots (r : Roots) : State.roots ⟨.call f xs,fr,rt⟩ m r = State.roots ⟨.call f ws,fr,rt⟩ m r := by
    simp only [State.roots,actual_roots found]
    exact (same.actuals _ _).symm
  have use {o : ExternalOracle a} {p : ExclusivityPolicy a} {next : State a} {dst : Cut a}
      (paid : StepUse m ⟨.call f ws,fr,rt⟩ next c.slots dst.slots (locals c.vars base)
        (locals dst.vars base)) :
      StepUse m ⟨.call f xs,fr,rt⟩ next c.slots dst.slots (locals c.vars base)
        (locals dst.vars base) := by
    obtain ⟨⟨u,v,r,s,enter,⟨eq,idle,_⟩,leave⟩,rights⟩ := paid
    refine ⟨⟨u,v,r,s,by rw [roots]; exact enter,⟨eq,idle,?_⟩,leave⟩,rights⟩
    intro q _ dispatch
    obtain ⟨_,_,find,ext,_⟩ := dispatch
    cases found.symm.trans find
    rw [body] at ext; cases ext
  apply soonWith
  intro pre p
  have pre' : Owned m ⟨.call f ws,fr,rt⟩ c.vars c.slots base :=
    ⟨pre.aligned,by have := pre.heap; rw [roots] at this; exact this⟩
  obtain ⟨dst,rule,next⟩ := ready_step h pre' p
  refine ⟨dst,.inr ⟨soft,?_,?_⟩,fun o adm next' e => next o adm next' (by rw [← act]; exact e)⟩
  · intro q at_ host
    cases at_
    obtain ⟨_,_,find,ext,_⟩ := host.dispatch
    cases found.symm.trans find
    rw [body] at ext; cases ext
  · intro o adm wf
    rw [act]
    rcases rule with plain | ⟨_,_,softly⟩
    · have run := plain.progress (policy := p) wf adm pre'
      refine ⟨fun t e => ?_,fun tr bad => (run.safe tr bad).elim⟩
      cases run with
      | done stop => rw [stop] at e; contradiction
      | more go paid post => rw [go] at e; cases e; exact ⟨post.aligned,use (o := o) (p := p) paid⟩
    · obtain ⟨go,wrong⟩ := softly o adm wf
      refine ⟨fun t e => ⟨(go t e).1,use (o := o) (p := p) (go t e).2⟩,fun tr bad => ?_⟩
      cases wrong tr bad with
      | argument find mismatch =>
        cases found.symm.trans find
        have stop := mismatch.bindAt []
        rw [right.bindAt []] at stop; cases stop
      | domain q host typed =>
        obtain ⟨_,_,find,ext,_⟩ := host.dispatch
        cases found.symm.trans find
        rw [body] at ext; cases ext

/-- A declaration that is entered with values of its types is entered with
every argument array that a call admits. -/
theorem Enters.admits (enter : Enters R m f ps t) (stack : Stack m base fr σ (held := hold))
    (cont : Receives R m base fr σ ps t) (xs : Array (Value a)) (rt : Runtime a)
    (ok : Admits tier m f ps xs)
    (back : ∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, i ∈ (locals σ base).owned) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  rcases ok with ok | ⟨soft,⟨d,k,found,rfl,body⟩,ws,bind⟩
  · exact enter stack cont xs rt ok back
  obtain ⟨good,same⟩ := bind.canonical
  refine Ready.uncanonical (ws := ws.toArray) soft found body bind good same
    (enter stack cont ws.toArray rt good ?_)
  rw [same.actuals]; exact back

/-! Recursion. Pending is the greatest set of calls to declarations in P
whose continuations are ready assuming Pending. A call is a guarded use:
invoking the callee is itself a step. -/
def Calls (P : Name → Decl → ImpureType → Prop) (m : Module)
    (R : Assumptions a tier clo lax) (base : List Location) (s : State a) (c : Cut a) : Prop :=
  ∃ (f : Name) (d : Decl) (t : ImpureType) (xs : Array (Value a)) (fr : List (Frame a)) (rt : Runtime a) (σ : Locals a)
    (hold : List Location),
    P f d t ∧ s = ⟨.call f xs,fr,rt⟩ ∧ c = cut σ ∧
    Stack m base fr σ (held := hold) ∧ Receives R m base fr σ d.params t ∧ Admits tier m f d.params xs ∧
    ∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed, i ∈ (locals σ base).owned

def Pending {a : WordSize} {tier clo lax : Bool} (P : Name → Decl → ImpureType → Prop) (m : Module)
    : Assumptions a tier clo lax := ⟨fun base s c =>
  ∃ Y : Assumptions a tier clo lax,
    (∀ b s c, Y b s c → Calls P m Y b s c) ∧ Y base s c⟩

variable {P : Name → Decl → ImpureType → Prop}

theorem Calls.mono {S : Assumptions a tier clo lax} {s : State a} {c : Cut a}
    (sub : ∀ b s c, R b s c → S b s c) (h : Calls P m R base s c) : Calls P m S base s c := by
  obtain ⟨f,d,t,xs,fr,rt,σ,hold,p,e,e',stack,cont,rest⟩ := h
  exact ⟨f,d,t,xs,fr,rt,σ,hold,p,e,e',stack,fun v rt ty => (cont v rt ty).mono sub,rest⟩

theorem Pending.open {s : State a} {c : Cut a} (h : Pending (tier := tier) (clo := clo) (lax := lax) P m base s c) :
    Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m) base s c := by
  obtain ⟨Y,closed,here⟩ := h
  exact (closed _ _ _ here).mono fun _ _ _ y => ⟨Y,closed,y⟩

theorem Pending.close {s : State a} {c : Cut a} (h : Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m) base s c) :
    Pending (tier := tier) (clo := clo) (lax := lax) P m base s c :=
  ⟨⟨Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m)⟩,fun _ _ _ h => h.mono fun _ _ _ => Pending.open,h⟩

/-- Every declaration may be called from the bodies while they are checked. -/
theorem assumed (p : P f d t) : Callable (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m f d.params t := by
  intro base fr σ hold stack cont xs rt inputs back
  exact .inr (Pending.close ⟨f,d,t,xs,fr,rt,σ,hold,p,rfl,rfl,stack,cont,inputs,back⟩)

theorem pending_rules (bodies : ∀ f d t, P f d t → Enters (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m f d.params t) :
    Rules tier m (Ready (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m base) base := by
  apply collapse
  intro s c h
  obtain ⟨f,d,t,xs,fr,rt,σ,hold,p,rfl,rfl,stack,cont,inputs,back⟩ := Pending.open h
  exact Enters.admits (bodies f d t p) stack cont xs rt inputs back

end Fir.LeanIR.Spec.RC
