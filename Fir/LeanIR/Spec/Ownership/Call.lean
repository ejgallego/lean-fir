module

public import Fir.LeanIR.Spec.Ownership.Data

/-! Checked calls. A callee can rely on its signature and on borrowed
arguments still being held in the suspended caller. Host results are
universally quantified, including non-returning refusal and panic. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {γ σ : Locals a} {hold : List Location}
  {fr : List (Frame a)} {Γ Δ : Context} {sc : Scope a} {t u result : ImpureType}
  {k : Code} {f : Name} {d : Decl} {ps : Array Param}
  {Φ : Facts} {F G : Cells a} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}

/-- A cache hit comes from the input globals. Permanence is guaranteed
by ownership, while its erased representation is checked on resumption. -/
def Receives (R : Assumptions a tier clo lax) (m : Module) (base : List Location)
    (fr : List (Frame a)) (σ : Locals a) (ps : Array Param) (t : ImpureType)
    (F : Cells a) : Prop :=
  ∀ v (rt : Runtime a), Kept rt.heap F →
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
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Receives R m base fr σ ps t F →
    ∀ (xs : Array (Value a)) rt, Admits tier m f ps xs →
      Kept rt.heap F →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, Anchored F (locals σ base).owned (holes σ) i) →
      Soon R m base ⟨.call f xs,fr,rt⟩ (cut σ)

/-- A checked declaration really takes its first step. -/
def Enters {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Receives R m base fr σ ps t F →
    ∀ (xs : Array (Value a)) rt, Inputs ps.toList xs.toList →
      Kept rt.heap F →
      (∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, Anchored F (locals σ base).owned (holes σ) i) →
      Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ)

/-- Entry of a closure target: as `Enters`, for arguments that bind. The
callee receives the canonical values of the binding. There is no premise on
loans, because the parameters of a closure target are owned. -/
def EntersBoxed {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) (f : Name) (ps : Array Param) (t : ImpureType) : Prop :=
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Receives R m base fr σ ps t F →
    ∀ (xs : Array (Value a)) rt env, bindParams [] ps xs = .ok env → Kept rt.heap F →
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
    (proof : Body R m t (parameters d.params.toList) k [] (paramFacts d.params.toList))
    (stack : Stack m base fr σ F hold) (cont : Receives R m base fr σ d.params t F)
    (xs : Array (Value a)) (rt : Runtime a) {bound : Env a}
    (bind : bindParams [] d.params xs = .ok bound)
    (kept : Kept rt.heap F)
    (back : ∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed,
      Anchored F (locals σ base).owned (holes σ) i) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  obtain ⟨ws,ok,same,envEq⟩ := bindParams_bound bind
  rw [List.append_nil] at envEq
  subst envEq
  obtain ⟨γ,model,eq,localsEq⟩ := ok.enter (Γ := []) (base := (locals σ base).owned) .nil
  have facts := ok.facts (fs := []) (F := F) (low := Anchored F (locals σ base).owned (holes σ)) (E := [])
    (fun _ mem => nomatch mem) (r := locals σ base) (by rw [same.actuals]; exact back)
  have h : locals (γ ++ σ) base = actuals d.params.toList xs.toList (locals σ base) := by
    have split := splitRoots γ σ base
    rw [localsEq,same.actuals] at split
    have extra : actuals d.params.toList xs.toList (locals σ base) = _ :=
      extra_loans _ _ {owned := (locals σ base).owned} (locals σ base).borrowed
    rw [extra]
    cases e : locals (γ ++ σ) base
    rw [e] at split
    simp only [Roots.mk.injEq]
    exact split
  let sc : Scope a := {env := (pairs d.params.toList ws).reverse,result := some t}
  have align : sc.env = env γ := by simpa [env,sc] using eq.symm
  have size : xs.isEmpty = false := by
    have len : d.params.size = xs.size := (bindParams_typed bind).1
    simpa [Array.isEmpty,len] using ne
  apply ready
  intro _ p
  have solid := model.holeless (parameters_solid d.params.toList (Γ := []) rfl)
  refine ⟨cut (γ ++ σ),controlStep (γ := []) solid (.enter ⟨found,reg,size,ty,bind⟩ body
    ⟨stack.align align,?_⟩),?_⟩
  · simp only [atCut,State.roots,stack.saved,actual_roots found]
    obtain ⟨own,loan⟩ := heldArgs d.params.toList xs.toList (locals σ base) hold
    exact ⟨by rw [h]; exact own.symm,fun i mem => .inl (by rw [List.nil_append,loan]; rw [h] at mem; exact mem)⟩
  · intro o _ next e
    simp [step,advance,invoke,found,bind,ty,reg,size,need,ensure,body,Bind.bind,
      Except.bind,pure,Except.pure] at e
    subst next
    refine proof stack (fun v r h kept => cont v r kept (by simpa [ne] using h)) rt sc γ F
      ⟨model,align,rfl,.nil,fun _ h => h,kept,by simpa [sc] using facts,fun i mem => ?_⟩
    rw [h] at mem
    have none : holes γ = holes ([] : Locals a) := solid
    rw [holes_under none]
    exact (back i mem).mono (fun _ h => h) (ownedBelow γ σ base)

theorem regular (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (proof : Body R m t (parameters d.params.toList) k [] (paramFacts d.params.toList)) : Enters R m f d.params t :=
  fun stack cont xs rt ok kept back =>
    regularBound found reg ne ty body proof stack cont xs rt ok.bind kept back

/-- A closure target with a checked body: its parameters are owned, so the
loans of the caller are the only ones and the stack backs them. -/
theorem regularBoxed (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (body : d.value = .code k)
    (owned : ∀ p ∈ d.params.toList, p.borrow = false)
    (proof : Body R m t (parameters d.params.toList) k [] (paramFacts d.params.toList)) : EntersBoxed R m f d.params t :=
  fun stack cont xs rt _ bind kept =>
    regularBound found reg ne ty body proof stack cont xs rt bind kept (by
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

theorem requestRoots_owned (caller : Roots) (q : Request a) :
    ∀ i ∈ caller.owned, i ∈ (requestRoots caller q).owned := by
  intro i mem
  unfold requestRoots
  rw [← Array.foldl_toList, Array.toList_zip]
  generalize q.params.toList.zip q.args.toList = xs
  induction xs generalizing caller with
  | nil => exact mem
  | cons pair xs ih =>
    rcases pair with ⟨p,v⟩
    simp only [List.foldl_cons]
    have after : i ∈ (caller.add v p.borrow).owned := by
      cases loc : v.loc? with
      | none => simpa [Roots.add,loc] using mem
      | some l =>
        cases borrow : p.borrow with
        | true => simpa [Roots.add,loc,borrow] using mem
        | false =>
          simp [Roots.add,loc]
          exact Or.inr mem
    exact ih (caller.add v p.borrow) after

/-- An import keeps the cells of its caller. -/
theorem hostKept {q : Request a} {caller : Roots} {oracle : ExternalOracle a} {rt out : Runtime a} {o : OpenSlots}
    {O : List Location} {v : Value a}
    (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q) (call : CallState m rt caller q o)
    (sub : ∀ i ∈ O, i ∈ caller.owned) (cells : ∀ c ∈ F, Anchored F O o c.loc) (kept : Kept rt.heap F)
    (live : ∀ i ∈ O, LiveAt rt.heap i)
    (run : external oracle q rt = .ok (out,v)) : Kept out.heap F := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨reply,resp,run⟩ := bind_ok run
  cases reply with
  | refuse | panic => contradiction
  | ok u h w report =>
    have post := adm.preserves rt caller q o rule.valid call u h w report (Except.ok.inj resp)
    have safe : ∀ i, Anchored F O o i → Protected rt.heap o caller q i ∧ LiveAt rt.heap i := by
      intro i path
      induction path with
      | own mem => exact ⟨.root (.inl (sub _ mem)),live _ mem⟩
      | field mem _ field shut pt ih =>
        obtain ⟨prot,d,e,ld⟩ := ih
        obtain ⟨d',e',eq,_⟩ := kept _ mem
        rw [e] at e'; cases e'
        rw [← eq] at field
        exact ⟨.field prot e ld field shut pt,
          call.owned.maintained.account.liveAt (Nat.add_pos_right _ (edge_count e ld field shut pt))⟩
    have keep : Kept h F := by
      intro c mem
      obtain ⟨prot,d,e,ld⟩ := safe _ (cells c mem)
      obtain ⟨d',e',eq,shape⟩ := kept _ mem
      rw [e] at e'; cases e'
      obtain ⟨g,new,_,same,_⟩ := post.immutable _ d e ld prot
      exact ⟨g,new,same ▸ eq,fun is => same ▸ shape is⟩
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    split at run
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact keep
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact keep

theorem foreign {attr : ExternAttrData} (found : m.program.findDecl? f = some d)
    (reg : (m.metaOf f).initClass = .regular) (ne : d.params.isEmpty = false)
    (ty : ImpureType.ofExpr? d.type = some t) (kind : d.value = .extern attr)
    (unique : (d.params.toList.map (·.fvarId)).Nodup)
    (leaf : isPanicCore f attr = false) (value : (t == .erased || t == .void) = false)
    (mode : (m.metaOf f).resultMode = .owned)
    (free : (tier || unconditioned a f (m.metaOf f).publicIO) = true) : Enters R m f d.params t := by
  intro base fr σ F hold stack cont xs rt ok kept back
  let q : Request a := ⟨f,d.params,t,xs,(m.metaOf f).publicIO,attr,.owned⟩
  have host : HostRule m q :=
    ⟨reg,nonempty ne ok,⟨rfl,d,found,kind,rfl,ty,rfl,mode,_,ok.bind,ok.dispatch unique⟩,leaf,value⟩
  apply readyWith
  intro pre p
  have initial : Ownership m rt (requestRoots (codeRoots m fr σ base) q) (holes σ) := by
    have h := pre.heap
    simp only [State.roots,Roots.arguments,found] at h
    exact h
  have live : ∀ i ∈ (locals σ base).owned, LiveAt rt.heap i := fun i mem => initial.rootsLive i
    (List.mem_append_left _ (requestRoots_owned _ q i (by
      rw [codeRoots,stack.saved]; exact List.mem_append_right _ mem)))
  have lent := stack.callerBacked (q := q) fun i mem =>
    ((back i mem).caller initial.maintained kept live fun _ h => h).1
  refine hosted host free stack.reserved pre lent ?_
  intro o adm next e
  change step m p o ⟨.call q.name q.args,fr,rt⟩ = _ at e
  rw [step,host.advance_eq] at e
  cases reply : external o q rt with
  | error fault => rw [reply] at e; cases fault <;> contradiction
  | ok pair =>
    obtain ⟨out,v⟩ := pair
    rw [reply] at e
    cases e
    exact cont v out (hostKept adm host ⟨initial,host.closed stack.reserved pre,lent⟩
      (by rw [codeRoots,stack.saved]; exact fun _ h => List.mem_append_right _ h) stack.cells kept live reply)
      (by simpa [ne] using host_type host reply)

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
      i ∈ r.borrowed ∨ i ∈ (locals γ base).borrowed ∨
        i ∈ (locals γ base).owned ∧ ∃ y v, Reads y v γ ∧ v.loc? = some i := by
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
            exact (List.mem_append.mp (read.root (base := base) e)).symm.imp_right fun own => ⟨own,_,_,read,e⟩
        · exact .inl prev
      · exact .inr own

def boundType (t u : ImpureType) := if fits t u then t else u

theorem resume {decl : LCNF.LetDecl .impure} {h : Heap a} (stack : Stack m base fr σ F hold)
    (cont : Returns R m base fr σ result F) (here : Here J result Φ F base σ h sc Γ γ G)
    (fit : edgeFits tier t u) (tail : Body R m result (bind Γ decl (boundType t u)) k J (prune Φ decl.fvarId)) :
    Returns R m base (.bind sc decl.fvarId u k :: fr) (γ ++ σ) t G := by
  intro v rt val kept
  obtain ck | ⟨soft,_,_,bad⟩ := edge_type val fit
  case inr =>
    apply readyWith
    intro _ _
    exact stopped soft (.bind bad) fun o next h => by
      simp [step,advance,continueLet,bad,Bind.bind,Except.bind] at h
  have repr : HasType v (boundType t u) := by unfold boundType; split <;> assumption
  have eq : (boundScope sc decl.fvarId v).env = env (⟨decl.fvarId,v,.own 0⟩ :: γ) :=
    congrArg ((decl.fvarId,v) :: ·) here.names
  unfold HasType at ck
  apply ready
  intro _ p
  refine ⟨cut ((⟨decl.fvarId,v,.own 0⟩ :: γ) ++ σ),.control (.resume ck
    ⟨stack.align eq,?_,?_⟩),?_⟩
  · change (codeRoots m fr ((⟨decl.fvarId,v,.own 0⟩ :: γ) ++ σ) base).owned.Perm
      ((codeRoots m fr (γ ++ σ) base).add v false).owned
    refine (stack.bound _ v _).trans ?_
    cases e : v.loc? <;> simp [tokens,e,Roots.add]
  · intro i mem
    left
    change i ∈ (codeRoots m fr ((⟨decl.fvarId,v,.own 0⟩ :: γ) ++ σ) base).borrowed at mem
    change i ∈ ((codeRoots m fr (γ ++ σ) base).add v false).borrowed
    rw [stack.lenders] at mem
    cases e : v.loc? <;> simpa [Roots.add,e,stack.lenders,locals] using mem
  · intro o _ next e
    simp [step,advance,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure] at e
    subst next; exact tail stack cont _ _ _ G ((here.at kept).bind (rt := rt) decl.fvarId repr kept)

/-- The step of a call, up to the entry of the callee. With `loose` the arguments at erased parameters are spent as
object words: the callee has a body, and in Tier 1 a heap reference there stops the machine by the guard. -/
theorem sendTo (loose : Bool) {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d) (ne : d.params.isEmpty = false)
    (allowed : loose = true → lax = true ∧ tier = true ∧ ∃ k, d.value = .code k)
    (argsOk : arguments Γ (signatureFor loose tier d.params.toList) args.toList = some Δ)
    (kept : held Δ d.params.toList args.toList) (ok : steady Φ Δ)
    (stack : Stack m base fr σ F hold) (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (enter : ∀ δ vs G', Here J result (survive Δ Φ) F base σ rt.heap sc Δ δ G' →
      Stack m base (.bind sc decl.fvarId u k :: fr) (δ ++ σ) G' hold → Operands γ sc args vs → env δ = env γ →
      Framed rt.heap (holes (δ ++ σ)) (codeRoots m fr (δ ++ σ) base) → Admits tier m f d.params vs →
      (∀ i ∈ (actuals d.params.toList vs.toList (locals (δ ++ σ) base)).borrowed,
        Anchored G' (locals (δ ++ σ) base).owned (holes (δ ++ σ)) i) →
      Soon R m base ⟨.call f vs,.bind sc decl.fvarId u k :: fr,rt⟩ (cut (δ ++ σ))) :
    Ready R m base ⟨.code sc (.let decl k),fr,rt⟩ (cut (γ ++ σ)) := by
  have model := here.model
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model here.names argsOk
  have align := here.names.trans same.symm
  have lent : ∀ i ∈ (actuals d.params.toList vs.toList (locals (δ ++ σ) base)).borrowed,
      i ∈ (locals (δ ++ σ) base).borrowed ∨
        i ∈ (locals (δ ++ σ) base).owned ∧ ∃ y v, Reads y v δ ∧ v.loc? = some i := by
    have act := ops.1
    rw [Array.mapM_eq_mapM_toList] at act
    cases e : args.toList.mapM sc.arg with
    | error => rw [e] at act; contradiction
    | ok vals =>
      rw [e] at act; cases act
      rw [List.toList_toArray]
      intro i mem
      rcases held_spec post align e kept (locals (δ ++ σ) base) i mem with old | loan | ⟨own,read⟩
      · exact .inl old
      · exact .inl (by rw [(splitRoots δ σ base).2]; exact List.mem_append_left _ loan)
      · exact .inr ⟨by rw [(splitRoots δ σ base).1]; exact own,read⟩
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
  intro pre p
  have still := arguments_holes model argsOk post same
  have sub := arguments_sub model argsOk post same
  obtain ⟨_,_,framed⟩ := here.spent stack pre.heap post same still sub ok (arguments_loans model argsOk post same) move
  have next := (here.spend stack pre.heap post same still sub ok here.kept).trim stack pre.heap still
  have saved := next.suspend stack trim_anchored decl.fvarId u k
  refine ⟨cut (δ ++ σ),controlStep still (.send rhs ty (extendArgs ops σ)
    ⟨saved.aligned,?_⟩),?_⟩
  · simp only [atCut,State.roots,saved.saved,actual_roots found]
    obtain ⟨own,loan⟩ := heldArgs d.params.toList vs.toList (locals (δ ++ σ) base) hold
    refine ⟨?_,fun i mem => ?_⟩
    · rw [stack.owners]
      rw [(splitRoots δ σ base).1] at perm
      exact own.trans ((perm.trans move.symm).append_left hold)
    · rcases lent i (by rw [← loan]; exact mem) with old | ⟨mine,_,_,read,e⟩
      · refine .inl ?_
        rw [(splitRoots _ _ _).2] at old
        rw [stack.lenders]
        exact List.mem_append.mpr ((List.mem_append.mp old).imp_left (arguments_loans model argsOk post same i))
      · refine .inr ⟨own.mem_iff.mpr (List.mem_append_right _ (perm.mem_iff.mpr (List.mem_append_right _ mine))),?_⟩
        rw [← holes_under (σ := σ) still] at framed
        change Closed (holes (γ ++ σ)) i
        rw [← holes_under (σ := σ) still]
        exact stack.closedRead framed (extend read σ) e
  · intro o _ next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,need,ops.1,Bind.bind,Except.bind,pure,Except.pure] at run
    subst next
    rcases inputs with good | ⟨soft,bad⟩
    · exact enter δ vs _ next saved ops same (holes_under (σ := σ) still ▸ framed) good
        fun i mem => (lent i mem).elim (next.loans i) fun own => .own own.1
    · left
      apply readyWith
      intro _ _
      refine stopped soft (.argument found bad) (closed := .mismatch found bad) fun o next h => by
        simp [step,advance,invoke,found,need,bad.bindAt [],Bind.bind,Except.bind] at h

/-- A call. -/
theorem sendWith (loose : Bool) {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : Callable R m f d.params t) (ne : d.params.isEmpty = false) (fit : edgeFits tier t u)
    (allowed : loose = true → lax = true ∧ tier = true ∧ ∃ k, d.value = .code k)
    (argsOk : arguments Γ (signatureFor loose tier d.params.toList) args.toList = some Δ)
    (kept : held Δ d.params.toList args.toList) (ok : steady Φ Δ)
    (tail : Body R m result (bind Δ decl (boundType t u)) k J (prune (survive Δ Φ) decl.fvarId)) :
    Body R m result Γ (.let decl k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  exact sendTo loose rhs ty found ne allowed argsOk kept ok stack here fun δ vs G' next saved _ _ _ good lent =>
    call saved (fun v out kept val => resume stack cont next fit tail v out (by simpa [ne] using val) kept) vs rt good
      next.kept lent

theorem send {decl : LCNF.LetDecl .impure} {args : Array Arg}
    (rhs : decl.value = .fap f args) (ty : ImpureType.ofExpr? decl.type = some u)
    (found : m.program.findDecl? f = some d)
    (call : Callable R m f d.params t) (ne : d.params.isEmpty = false) (fit : edgeFits tier t u)
    (argsOk : arguments Γ (callSignature tier d.params.toList) args.toList = some Δ)
    (kept : held Δ d.params.toList args.toList) (ok : steady Φ Δ)
    (tail : Body R m result (bind Δ decl (boundType t u)) k J (prune (survive Δ Φ) decl.fvarId)) :
    Body R m result Γ (.let decl k) J Φ :=
  sendWith false rhs ty found call ne fit nofun argsOk kept ok tail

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
  refine ⟨dst,.inr ⟨soft,.of_body found body,?_⟩,fun o adm next' e => next o adm next' (by rw [← act]; exact e)⟩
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
      | report q dispatch =>
        obtain ⟨_,_,find,ext,_⟩ := dispatch
        cases found.symm.trans find
        rw [body] at ext; cases ext

/-- A declaration that is entered with values of its types is entered with
every argument array that a call admits. -/
theorem Enters.admits (enter : Enters R m f ps t) (stack : Stack m base fr σ F hold)
    (cont : Receives R m base fr σ ps t F) (xs : Array (Value a)) (rt : Runtime a)
    (ok : Admits tier m f ps xs)
    (kept : Kept rt.heap F)
    (back : ∀ i ∈ (actuals ps.toList xs.toList (locals σ base)).borrowed, Anchored F (locals σ base).owned (holes σ) i) :
    Ready R m base ⟨.call f xs,fr,rt⟩ (cut σ) := by
  rcases ok with ok | ⟨soft,⟨d,k,found,rfl,body⟩,ws,bind⟩
  · exact enter stack cont xs rt ok kept back
  obtain ⟨good,same⟩ := bind.canonical
  refine Ready.uncanonical (ws := ws.toArray) soft found body bind good same
    (enter stack cont ws.toArray rt good kept ?_)
  rw [same.actuals]; exact back

/-! Recursion. Pending is the greatest set of calls to declarations in P
whose continuations are ready assuming Pending. A call is a guarded use:
invoking the callee is itself a step. -/
def Calls (P : Name → Decl → ImpureType → Prop) (m : Module)
    (R : Assumptions a tier clo lax) (base : List Location) (s : State a) (c : Cut a) : Prop :=
  ∃ (f : Name) (d : Decl) (t : ImpureType) (xs : Array (Value a)) (fr : List (Frame a)) (rt : Runtime a) (σ : Locals a)
    (F : Cells a) (hold : List Location),
    P f d t ∧ s = ⟨.call f xs,fr,rt⟩ ∧ c = cut σ ∧
    Stack m base fr σ F hold ∧ Receives R m base fr σ d.params t F ∧ Admits tier m f d.params xs ∧
    Kept rt.heap F ∧
    ∀ i ∈ (actuals d.params.toList xs.toList (locals σ base)).borrowed, Anchored F (locals σ base).owned (holes σ) i

def Pending {a : WordSize} {tier clo lax : Bool} (P : Name → Decl → ImpureType → Prop) (m : Module)
    : Assumptions a tier clo lax := ⟨fun base s c =>
  ∃ Y : Assumptions a tier clo lax,
    (∀ b s c, Y b s c → Calls P m Y b s c) ∧ Y base s c⟩

variable {P : Name → Decl → ImpureType → Prop}

theorem Calls.mono {S : Assumptions a tier clo lax} {s : State a} {c : Cut a}
    (sub : ∀ b s c, R b s c → S b s c) (h : Calls P m R base s c) : Calls P m S base s c := by
  obtain ⟨f,d,t,xs,fr,rt,σ,F,hold,p,e,e',stack,cont,rest⟩ := h
  exact ⟨f,d,t,xs,fr,rt,σ,F,hold,p,e,e',stack,fun v rt kept ty => (cont v rt kept ty).mono sub,rest⟩

theorem Pending.open {s : State a} {c : Cut a} (h : Pending (tier := tier) (clo := clo) (lax := lax) P m base s c) :
    Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m) base s c := by
  obtain ⟨Y,closed,here⟩ := h
  exact (closed _ _ _ here).mono fun _ _ _ y => ⟨Y,closed,y⟩

theorem Pending.close {s : State a} {c : Cut a} (h : Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m) base s c) :
    Pending (tier := tier) (clo := clo) (lax := lax) P m base s c :=
  ⟨⟨Calls P m (Pending (tier := tier) (clo := clo) (lax := lax) P m)⟩,fun _ _ _ h => h.mono fun _ _ _ => Pending.open,h⟩

/-- Every declaration may be called from the bodies while they are checked. -/
theorem assumed (p : P f d t) : Callable (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m f d.params t := by
  intro base fr σ F hold stack cont xs rt inputs kept back
  exact .inr (Pending.close ⟨f,d,t,xs,fr,rt,σ,F,hold,p,rfl,rfl,stack,cont,inputs,kept,back⟩)

theorem pending_rules (bodies : ∀ f d t, P f d t → Enters (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m f d.params t) :
    Rules tier m (Ready (a := a) (Pending (tier := tier) (clo := clo) (lax := lax) P m) m base) base := by
  apply collapse
  intro s c h
  obtain ⟨f,d,t,xs,fr,rt,σ,F,hold,p,rfl,rfl,stack,cont,inputs,kept,back⟩ := Pending.open h
  exact Enters.admits (bodies f d t p) stack cont xs rt inputs kept back

end Fir.LeanIR.Spec.RC
