module

public import Fir.LeanIR.Spec.Ownership.Call

/-! Closures in the ownership judgement. An application is decided at the
state `.apply`: the instruction does not know whether the call is partial,
exact or in excess. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module}

/-- What a continuing application does to control and frames. The cells keep
their fields. -/
theorem applyClosure_outcome {st next : State a} {fn : Value a} {xs : Array (Value a)}
    (run : applyClosure m st fn xs = .ok next) :
    SameFields st.rt.heap next.rt.heap ∧ ∃ f arity fixed d env, m.program.findDecl? f = some d ∧ boxedABI d = true ∧
      (m.metaOf f).boxedABI = true ∧ d.params.size = arity ∧ fixed.size < arity ∧
      bindParams [] (d.params.extract 0 (fixed ++ xs).size) ((fixed ++ xs).extract 0 arity) =
        .ok env ∧
      (((fixed ++ xs).size < arity ∧ ∃ l, next.control = .ret (.object (.heap l)) ∧
          next.frames = st.frames) ∨
       (¬ (fixed ++ xs).size < arity ∧
          next.control = .call f ((fixed ++ xs).extract 0 arity) ∧
          next.frames = if arity < (fixed ++ xs).size then
            .apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: st.frames
          else st.frames)) := by
  unfold applyClosure at run
  obtain ⟨i,_,run⟩ := bind_ok run
  obtain ⟨c,cell,run⟩ := bind_ok run
  obtain ⟨old,_⟩ := live_ok cell
  split at run
  next f arity fixed obj =>
    obtain ⟨d,hd,run⟩ := bind_ok run
    obtain ⟨_,guard,run⟩ := bind_ok run
    obtain ⟨env,bound,run⟩ := bind_ok run
    have test := ensure_ok guard
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨_,flag⟩,abi⟩,size⟩,under⟩ := test
    suffices both : SameFields st.rt.heap next.rt.heap ∧ _ from
      ⟨both.1,f,arity,fixed,d,env,need_ok hd,abi,flag,size,under,bound,both.2⟩
    dsimp only at run
    split at run
    · obtain ⟨h,eq,run⟩ := bind_ok run
      cases eq
      have same := SameFields.setSame (d := {c with live := false, rc := 0}) old rfl
      split at run
      next lt => cases run; exact ⟨same.trans (.push _ _),.inl ⟨lt,_,rfl,rfl⟩⟩
      next ge => cases run; exact ⟨same,.inr ⟨ge,rfl,rfl⟩⟩
    · obtain ⟨_,inc,run⟩ := bind_ok run
      obtain ⟨h,dec,run⟩ := bind_ok run
      have same := (fold_ok (P := SameFields st.rt.heap) (fun _ _ _ prev act => prev.trans (.retain_run act)) (.refl _)
        inc).trans (.release_run dec)
      split at run
      next lt => cases run; exact ⟨same.trans (.push _ _),.inl ⟨lt,_,rfl,rfl⟩⟩
      next ge => cases run; exact ⟨same,.inr ⟨ge,rfl,rfl⟩⟩
  · contradiction

end Fir.LeanIR.Spec

namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {σ : Locals a} {hold : List Location}
  {fr : List (Frame a)} {t : ImpureType} {f : Name} {d : Decl} {ps : Array Param}
  {F G : Cells a} {Φ : Facts} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {s : State a} {c : Cut a}

/-- Every declaration that a well-formed closure can name is checked. -/
def Targets {a : WordSize} {tier clo lax : Bool} (R : Assumptions a tier clo lax) (m : Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → boxedABI d = true → (m.metaOf f).boxedABI = true →
    ∃ t, ImpureType.ofExpr? d.type = some t ∧ EntersBoxed R m f d.params t

/-- A pending application: at least one boxed argument and a continuation for
any boxed result. Nothing is asked of the applied value. -/
def Applied (m : Module) (R : Assumptions a tier clo lax) (base : List Location)
    (s : State a) (c : Cut a) : Prop :=
  ∃ (fn : Value a) (xs : Array (Value a)) (fr : List (Frame a)) (rt : Runtime a)
    (σ : Locals a) (F : Cells a) (hold : List Location),
    s = ⟨.apply fn xs,fr,rt⟩ ∧ c = cut σ ∧ Stack m base fr σ F hold ∧
    Returns R m base fr σ .tobject F ∧ Kept rt.heap F ∧ xs.isEmpty = false ∧ ∀ v ∈ xs, HasType v .tobject

private theorem whole (ps : Array Param) {n : Nat} (le : ps.size ≤ n) : ps.extract 0 n = ps := by
  apply Array.ext
  · simp [Array.size_extract]; omega
  · intro i h₁ h₂; simp

private theorem surplus {fixed xs : Array (Value a)} {arity : Nat} (under : fixed.size < arity) :
    ∀ v ∈ (fixed ++ xs).extract arity (fixed ++ xs).size, v ∈ xs := by
  intro v mem
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp mem
  simp only [Array.size_extract,Array.size_append] at hj
  simp only [Array.getElem_extract]
  rw [Array.getElem_append_right (by omega)]
  exact Array.getElem_mem _

/-- A result that meets leftover arguments is applied to them. -/
theorem reapplied (stack : Stack m base fr σ F hold) (v : Value a)
    (extra : Array (Value a)) :
    Rebind m base (atCut m (.ret v .owned) (.apply extra :: fr) σ base) (holes σ)
      (.apply v extra) fr σ := by
  refine ⟨stack.aligned,?_⟩
  obtain ⟨own,loan⟩ := pendingRoots extra.toList
    (Roots.add {locals σ base with owned := hold ++ (locals σ base).owned} v)
  have src : atCut m (.ret v .owned) (.apply extra :: fr) σ base =
      Roots.add {locals σ base with owned :=
        (hold ++ (extra.toList.filterMap Value.loc?).reverse) ++ (locals σ base).owned} v := by
    simp only [atCut,State.roots,(stack.apply extra).saved]; rfl
  have dst : atCut m (.apply v extra) fr σ base =
      extra.toList.foldl (fun acc v => acc.add v)
        (Roots.add {locals σ base with owned := hold ++ (locals σ base).owned} v) := by
    simp only [atCut,State.roots,stack.saved,← Array.foldl_toList]
  rw [src,dst]
  constructor
  · rw [own]
    apply List.perm_iff_count.mpr
    intro l
    cases e : v.loc? <;> simp [Roots.add,e,List.count_append,List.count_cons] <;> omega
  · intro i mem
    rw [loan] at mem
    left
    cases e : v.loc? <;> simpa [Roots.add,e] using mem

/-- The main lemma. With every closure target checked, a pending application
is ready: it faults by the guard, returns a new closure, enters the target, or
enters it above the leftover arguments and comes back as a pending application. -/
theorem applied_ready (soft : tier = true) (targets : Targets R m)
    (call : ∀ b s c, Applied m R b s c → R b s c) (h : Applied m R base s c) :
    Ready R m base s c := by
  obtain ⟨fn,xs,fr,rt,σ,F,hold,rfl,rfl,stack,cont,kept,ne,words⟩ := h
  apply soonWith
  intro pre p
  by_cases shape : ApplyShape m rt.heap fn xs
  case neg =>
    have readable : Readable rt fn := by
      intro i pt
      apply pre.heap.rootsLive i
      obtain ⟨own,_⟩ := pendingRoots xs.toList
        ((savedRoots m fr (locals σ base)).add fn)
      simp only [State.roots,← Array.foldl_toList]
      rw [List.mem_append,own]
      unfold pointsTo at pt
      left
      simp [Roots.add,pt]
    obtain ⟨dst,rule,next⟩ := stopped (R := R) (base := base) (c := cut σ) (p := p) soft
      (.apply readable shape) (ShapeGuard.apply_stop shape)
    exact ⟨dst,rule,fun o adm st e => .inl (next o adm st e)⟩
  refine ⟨cut σ,.inl (.control (.apply rfl stack.reserved ne shape (referenceFields pre.heap) ?_)),?_⟩
  · have shares : ∀ i ∈ (locals σ base).owned, i ∈ (savedRoots m fr (locals σ base)).owned := by
      rw [stack.saved]; exact fun _ h => List.mem_append_right _ h
    intro i mem
    refine ((stack.loans i (by rw [stack.saved] at mem; exact mem)).caller pre.heap.maintained kept
      (fun i mem => pre.heap.rootsLive i (List.mem_append_left _ ?_)) shares).1
    obtain ⟨own,_⟩ := pendingRoots xs.toList ((savedRoots m fr (locals σ base)).add fn)
    simp only [State.roots,← Array.foldl_toList]
    rw [own]
    refine List.mem_append_right _ ?_
    cases e : fn.loc? <;> simp [Roots.add,e,shares i mem]
  intro o _ next e
  have run : applyClosure m ⟨.apply fn xs,fr,rt⟩ fn xs = .ok next := by
    simp only [step,advance] at e
    cases act : applyClosure m ⟨.apply fn xs,fr,rt⟩ fn xs with
    | error fault => rw [act] at e; cases fault <;> contradiction
    | ok out => rw [act] at e; cases e; rfl
  obtain ⟨same,f,arity,fixed,d,env,found,abi,flag,size,under,bound,outcome⟩ := applyClosure_outcome run
  replace kept := kept.move same
  obtain ⟨heap,frames,control⟩ := next
  rcases outcome with ⟨_,l,rfl,rfl⟩ | ⟨ge,rfl,rfl⟩
  · exact .inl (cont _ _ rfl kept)
  obtain ⟨t,ty,enters⟩ := targets f d found abi flag
  have params : d.params.isEmpty = false := by
    simp only [boxedABI,Bool.and_eq_true] at abi
    simpa using abi.1.1.1.1
  have boxed : t.isObjectField = true := by
    simp only [boxedABI,Bool.and_eq_true,ty,Option.any_some] at abi
    exact abi.2
  rw [whole d.params (by omega)] at bound
  left
  by_cases gt : arity < (fixed ++ xs).size
  · rw [ite_eq_left gt]
    refine enters (stack.apply _) (fun v out kept val => ?_) _ _ env bound kept
    apply soon
    intro _ _
    refine ⟨cut σ,.control (.reapply (reapplied stack v _)),?_⟩
    intro o _ next e
    simp only [step,advance] at e
    cases e
    refine .inr (call _ _ _ ⟨v,_,fr,out,σ,F,hold,rfl,rfl,stack,cont,kept,?_,
      fun w mem => words w (surplus under w mem)⟩)
    have pos : 0 < ((fixed ++ xs).extract arity (fixed ++ xs).size).size := by
      rw [Array.size_extract]; omega
    simpa [Array.isEmpty] using Nat.ne_of_gt pos
  · rw [ite_eq_right gt]
    refine enters stack (fun v out kept val => ?_) _ _ env bound kept
    rw [params] at val
    exact cont v out (HasType.widen val (.inr ⟨rfl,boxed⟩)) kept

/-! ## The two bindings -/

variable {γ : Locals a} {Γ Γ' Δ : Context} {sc : Scope a} {u result : ImpureType} {k : Code}
  {J : Sites} {x : FVarId}

/-- Owned parameters are paid with every pointer among their arguments. -/
theorem Passed.owned {loose : Bool} {ps : List Param} {vs : List (Value a)} {used : List Location}
    (args : Passed (signatureFor loose tier ps) vs used) (own : ∀ p ∈ ps, p.borrow = false) :
    used = vs.filterMap Value.loc? := by
  have all : ∀ e ∈ signatureFor loose tier ps, e.2 = false := by
    intro e mem
    cases loose <;>
      · simp only [signatureFor,callSignature,laxSignature,List.mem_map] at mem
        obtain ⟨p,mem,rfl⟩ := mem
        exact own p mem
  generalize signatureFor loose tier ps = ts at args all
  induction args with
  | nil => rfl
  | @cons v t b ts vs ls _ _ ih =>
    have flag : b = false := all _ List.mem_cons_self
    subst flag
    rw [ih fun e mem => all e (List.mem_cons_of_mem _ mem)]
    cases e : v.loc? <;> simp [cost,tokens,e]

theorem Passed.words {xs : List Arg} {vs : List (Value a)} {used : List Location}
    (args : Passed (fields xs) vs used) : ∀ v ∈ vs, HasType v .tobject := by
  induction xs generalizing vs used with
  | nil => cases args; simp
  | cons x xs ih =>
    cases args with
    | @cons v _ _ _ _ _ ty rest =>
      intro w mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ty
      · exact ih rest w mem

/-- A partial application. Its captures are spent as the first parameters of
the target; the closure is an owned object. In Tier 1 a capture of the wrong
representation stops the machine by the guard. With `loose` a capture at an
erased parameter is spent as an object word, and a heap reference there stops
the machine by the same guard. -/
theorem papWith (loose : Bool) {d : LCNF.LetDecl .impure} {args : Array Arg} {decl : Decl}
    {R : Assumptions a tier true lax}
    (rhs : d.value = .pap f args) (ty : ImpureType.ofExpr? d.type = some u)
    (fit : fits .object u)
    (found : m.program.findDecl? f = some decl) (abi : boxedABI decl = true)
    (flag : (m.metaOf f).boxedABI = true) (under : args.size < decl.params.size)
    (allowed : loose = true → lax = true ∧ tier = true)
    (argsOk : arguments Γ (signatureFor loose tier (decl.params.toList.take args.size))
      args.toList = some Δ) (ok : steady Φ Δ)
    (tail : Body R m result (bind Δ d .object) k J (prune Φ d.fvarId)) : Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model here.names argsOk
  have paid := pass.owned fun p mem => boxedABI_owned abi p (List.mem_of_mem_take mem)
  subst paid
  have typed := pass.relax (lax := lax) fun on => (allowed on).1
  have kept : KeptProducer m sc d true lax := by
    simp only [KeptProducer,rhs]
    refine ⟨⟨decl,vs,_,tier,found,abi,flag,under,ops.1,typed⟩,?_⟩
    intro w h
    cases ty.symm.trans h
    simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at fit
    rcases fit with rfl | ⟨rfl,_⟩ <;> simp
  have prefixEq : (decl.params.extract 0 args.size).toList = decl.params.toList.take args.size := by
    simp
  have inputs : (∃ received, bindParams [] (decl.params.extract 0 args.size) vs = .ok received) ∨
      tier = true ∧ Mismatch (decl.params.toList.take args.size) vs.toList := by
    cases loose with
    | false =>
      refine (pass.edge (locals (δ ++ σ) base)).1.imp (fun good => ?_) id
      rw [← prefixEq] at good
      exact ⟨_,good.bind⟩
    | true =>
      refine (Passed.binds pass (locals (δ ++ σ) base)).1.imp ?_ fun bad => ⟨(allowed rfl).2,bad⟩
      rintro ⟨ws,good⟩
      rw [← prefixEq] at good
      exact ⟨_,good.bindAt []⟩
  rcases inputs with ⟨_,bound⟩ | ⟨soft,bad⟩
  case inr =>
    rw [← prefixEq] at bad
    apply readyWith
    refine ⟨kept,?_⟩
    intro _ _
    exact stopped soft (.capture rhs found ops.1 bad)
      (ShapeGuard.capture_stop rhs found ops.1 bad)
  let v := freshValue rt.heap
  have val : checkedValue v u = .ok v := fits_sound fit (v := v) rfl
  let δ' : Locals a := ⟨d.fvarId,v,.own 0⟩ :: δ
  apply ready
  refine ⟨kept,?_⟩
  intro pre p
  have still := arguments_holes model argsOk post same
  have sub := arguments_sub model argsOk post same
  obtain ⟨moved,dest,framed⟩ := here.spent stack pre.heap post same still sub ok
    (arguments_loans model argsOk post same) move
  have next := here.spend stack pre.heap post same still sub ok here.kept
  refine ⟨cut (δ' ++ σ),framedStep (δ := δ') still (.pap rhs ty val found abi flag under (extendArgs ops σ) bound
    (stack.bindTo _ _ next.names (.inr ⟨_,rfl⟩) dest.sponsors) (codeRoots m fr (δ ++ σ) base) moved
    (stack.under (.refl _)))
    (stack.fresh framed (fresh_away fun _ _ => pre.heap.permissions.inside pre.heap.maintained)),?_⟩
  · intro o _ out e
    have run := code_step e
    have val' : checkedValue (.object (.heap rt.heap.size) : Value a) u =
        .ok (.object (.heap rt.heap.size)) := val
    simp [runCode,evalLet,rhs,ty,found,abi,flag,under,ops.1,bound,need,ensure,Bind.bind,
      Except.bind,pure,Except.pure,alloc,continueLet,val'] at run
    cases run
    exact tail stack cont _ _ _ G (next.bind (v := v) (t := .object) d.fvarId rfl (here.kept.move (.push _ _)))

theorem pap {d : LCNF.LetDecl .impure} {args : Array Arg} {decl : Decl}
    {R : Assumptions a tier true lax}
    (rhs : d.value = .pap f args) (ty : ImpureType.ofExpr? d.type = some u)
    (fit : fits .object u)
    (found : m.program.findDecl? f = some decl) (abi : boxedABI decl = true)
    (flag : (m.metaOf f).boxedABI = true) (under : args.size < decl.params.size)
    (argsOk : arguments Γ (callSignature tier (decl.params.toList.take args.size))
      args.toList = some Δ) (ok : steady Φ Δ)
    (tail : Body R m result (bind Δ d .object) k J (prune Φ d.fvarId)) : Body R m result Γ (.let d k) J Φ :=
  papWith false rhs ty fit found abi flag under nofun argsOk ok tail

/-- An application of a local value. The closure and every argument are
spent as object words. Whether the call is partial, exact or in excess is
decided at the pending application. -/
theorem applyVar {d : LCNF.LetDecl .impure} {args : Array Arg}
    {R : Assumptions a tier true lax}
    (rhs : d.value = .fvar x args) (ty : ImpureType.ofExpr? d.type = some u)
    (ne : args.isEmpty = false)
    (fn : access .spend x Γ = some (t,Γ'))
    (argsOk : arguments Γ' (fields args.toList) args.toList = some Δ) (ok : steady Φ Δ)
    (fit : edgeFits tier .tobject u)
    (call : ∀ b s c, Applied m R b s c → R b s c)
    (tail : Body R m result (bind Δ d (boundType .tobject u)) k J (prune (survive Δ Φ) d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model; have eq := here.names
  obtain ⟨v,δ₁,read,_,post₁,same₁,sub,spent⟩ := access_sound model fn
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ :=
    arguments_sound post₁ (eq.trans same₁.symm) argsOk
  obtain ⟨rfl,_⟩ := pass.fields_ok
  have align : sc.env = env δ := (eq.trans same₁.symm).trans same.symm
  have op := operand read eq
  have some : vs.isEmpty = false := by
    have size := arg_count ops
    simp only [Array.isEmpty,decide_eq_false_iff_not] at ne ⊢
    omega
  have kept : KeptProducer m sc d true lax := by
    simp only [KeptProducer,rhs]
    refine ⟨⟨ne,vs,_,ops.1,pass⟩,?_⟩
    intro w h
    cases ty.symm.trans h
    rcases Bool.or_eq_true_iff.mp fit with ok | narrow
    · simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases ok with rfl | ⟨rfl,_⟩ <;> simp
    · obtain ⟨_,test⟩ := Bool.and_eq_true_iff.mp narrow
      cases u <;> first | contradiction | simp
  apply soon
  refine ⟨kept,?_⟩
  intro pre p
  have holes₁ := access_holes model fn post₁ same₁
  have still := (arguments_holes post₁ argsOk post same).trans holes₁
  have both := same.trans same₁
  have subs : Subreads γ δ := fun y w r => sub y w (arguments_sub post₁ argsOk post same y w r)
  have next := (here.spend stack pre.heap post both still subs ok here.kept).trim stack pre.heap still
  have saved := next.suspend stack trim_anchored d.fvarId u k
  refine ⟨cut (δ ++ σ),controlStep still (.applyTo rhs ty ⟨op.lookup,extend read _⟩
    (extendArgs ⟨ops.1,fun y mem => (ops.2 y mem).imp fun _ r => sub _ _ r⟩ σ)
    ⟨saved.aligned,?_,?_⟩),?_⟩
  · obtain ⟨own,_⟩ := pendingRoots vs.toList
      (Roots.add {locals (δ ++ σ) base with owned := hold ++ (locals (δ ++ σ) base).owned} v)
    simp only [atCut,State.roots,saved.saved,← Array.foldl_toList]
    rw [own,stack.owners,(splitRoots δ σ base).1]
    change (locals γ (locals σ base).owned).owned.Perm
      (tokens v ++ (locals δ₁ (locals σ base).owned).owned) at spent
    apply List.perm_iff_count.mpr
    intro l
    have c₁ := spent.count_eq l
    have c₂ := move.count_eq l
    cases e : v.loc? <;>
      simp [Roots.add,tokens,e,List.count_append,List.count_cons] at c₁ c₂ ⊢ <;> omega
  · intro i mem
    obtain ⟨own,loan⟩ := pendingRoots vs.toList
      (Roots.add {locals (δ ++ σ) base with owned := hold ++ (locals (δ ++ σ) base).owned} v)
    simp only [atCut,State.roots,saved.saved,← Array.foldl_toList] at mem ⊢
    rw [loan] at mem
    have lender : i ∈ (locals (δ ++ σ) base).borrowed := by
      cases e : v.loc? <;> simpa [Roots.add,e] using mem
    left
    rw [stack.lenders]
    rw [(splitRoots δ σ base).2] at lender
    exact List.mem_append.mpr ((List.mem_append.mp lender).imp_left fun mem =>
      borrowSubset model fn post₁ same₁ i (arguments_loans post₁ argsOk post same i mem))
  · intro o _ next e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,need,op.lookup,ops.1,Bind.bind,Except.bind,pure,
      Except.pure] at run
    subst next
    exact .inr (call _ _ _ ⟨v,vs,_,rt,δ ++ σ,_,hold,rfl,rfl,saved,
      resume stack cont next fit tail,next.kept,some,
      fun w mem => pass.words w (by simpa using mem)⟩)

/-! ## Recursion through closures

The greatest set of calls to listed declarations and of pending applications
whose continuations are ready assuming the set. It extends `Pending`, which
stays as it is for certificates without closures. -/

variable {P : Name → Decl → ImpureType → Prop}

theorem Applied.mono {S : Assumptions a tier clo lax} (sub : ∀ b s c, R b s c → S b s c)
    (h : Applied m R base s c) : Applied m S base s c := by
  obtain ⟨fn,xs,fr,rt,σ,F,hold,e,e',stack,cont,rest⟩ := h
  exact ⟨fn,xs,fr,rt,σ,F,hold,e,e',stack,fun v rt ty kept => (cont v rt ty kept).mono sub,rest⟩

def PendingClosures {a : WordSize} {tier lax : Bool} (P : Name → Decl → ImpureType → Prop)
    (m : Module) : Assumptions a tier true lax := ⟨fun base s c =>
  ∃ Y : Assumptions a tier true lax,
    (∀ b s c, Y b s c → Calls P m Y b s c ∨ Applied m Y b s c) ∧ Y base s c⟩

theorem PendingClosures.open (h : PendingClosures (tier := tier) (lax := lax) P m base s c) :
    Calls P m (PendingClosures (tier := tier) (lax := lax) P m) base s c ∨
      Applied m (PendingClosures (tier := tier) (lax := lax) P m) base s c := by
  obtain ⟨Y,closed,here⟩ := h
  exact (closed _ _ _ here).imp (·.mono fun _ _ _ y => ⟨Y,closed,y⟩)
    (·.mono fun _ _ _ y => ⟨Y,closed,y⟩)

theorem PendingClosures.close
    (h : Calls P m (PendingClosures (tier := tier) (lax := lax) P m) base s c ∨
      Applied m (PendingClosures (tier := tier) (lax := lax) P m) base s c) :
    PendingClosures (tier := tier) (lax := lax) P m base s c :=
  ⟨⟨fun b s c => Calls P m (PendingClosures (tier := tier) (lax := lax) P m) b s c ∨
      Applied m (PendingClosures (tier := tier) (lax := lax) P m) b s c⟩,
    fun _ _ _ h => h.imp (·.mono fun _ _ _ => PendingClosures.open)
      (·.mono fun _ _ _ => PendingClosures.open),h⟩

/-- Every listed declaration may be called from the bodies while they are checked. -/
theorem assumedCall (p : P f d t) :
    Callable (a := a) (PendingClosures (tier := tier) (lax := lax) P m) m f d.params t := by
  intro base fr σ F hold stack cont xs rt inputs kept back
  exact .inr (PendingClosures.close
    (.inl ⟨f,d,t,xs,fr,rt,σ,F,hold,p,rfl,rfl,stack,cont,inputs,kept,back⟩))

/-- Every application may be assumed while the bodies are checked. This is
the premise `call` of the rule `applyVar`. -/
theorem assumedApplied {b : List Location} (h : Applied m (PendingClosures (tier := tier) (lax := lax) P m) b s c) :
    PendingClosures (tier := tier) (lax := lax) P m b s c :=
  PendingClosures.close (.inr h)

theorem closure_rules (soft : tier = true)
    (bodies : ∀ f d t, P f d t →
      Enters (a := a) (PendingClosures (tier := tier) (lax := lax) P m) m f d.params t)
    (targets : Targets (a := a) (PendingClosures (tier := tier) (lax := lax) P m) m) :
    Rules tier m (Ready (a := a) (PendingClosures (tier := tier) (lax := lax) P m) m base) base := by
  apply collapse
  intro s c h
  rcases PendingClosures.open h with call | applied
  · obtain ⟨f,d,t,xs,fr,rt,σ,F,hold,p,rfl,rfl,stack,cont,inputs,kept,back⟩ := call
    exact Enters.admits (bodies f d t p) stack cont xs rt inputs kept back
  · exact applied_ready soft targets (fun _ _ _ => assumedApplied) applied

end Fir.LeanIR.Spec.RC
