module

public import Fir.LeanIR.Spec.Ownership.Call

/-! ## The panic report

`panicCore` is an import that the machine answers itself. It consumes the message, returns the borrowed default with a
share of its own, and records the message in the trace. So the call is an ordinary step of a checked run. A message that
is no live string has another type than Lean gives it, and the machine stops there. -/

@[expose] public section

set_option autoImplicit false

namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {σ : Locals a} {hold : List Location}
  {fr : List (Frame a)} {rt : Runtime a} {t : ImpureType} {f : Name} {d : Decl} {attr : ExternAttrData}
  {F : Cells a} {tier clo lax : Bool} {R : Assumptions a tier clo lax}

/-- An object word. -/
def isWord (t : ImpureType) : Bool := t == .object || t == .tobject || t == .tagged

theorem HasType.word {v : Value a} (ty : HasType v t) (word : isWord t) : v.matchesType .tobject := by
  refine (ty.widen (u := .tobject) ?_).matches
  cases t <;> first | contradiction | exact .inr ⟨rfl,rfl⟩ | exact .inl rfl

/-- What the checker asks of a declaration of the panic report. -/
structure Report (a : WordSize) (m : Module) (f : Name) (d : Decl) (attr : ExternAttrData) (t : ImpureType) : Prop where
  found : m.program.findDecl? f = some d
  kind : d.value = .extern attr
  panics : isPanicCore f attr = true
  regular : (m.metaOf f).initClass = .regular
  mode : (m.metaOf f).resultMode = .owned
  free : unconditioned a f (m.metaOf f).publicIO = true
  result : ImpureType.ofExpr? d.type = some t
  word : isWord t = true
  unique : (d.params.toList.map (·.fvarId)).Nodup
  params : ∃ p i x u, d.params = #[p,i,x] ∧ ImpureType.ofExpr? p.type = some .erased ∧
    ImpureType.ofExpr? i.type = some t ∧ ImpureType.ofExpr? x.type = some u ∧ isWord u = true ∧
    i.borrow = true ∧ x.borrow = false

theorem sizeLe {h g : Heap a} (same : SameFields h g) : h.size ≤ g.size := by
  refine Nat.le_of_not_lt fun lt => ?_
  obtain ⟨_,new,_⟩ := same g.size h[g.size] (Array.getElem?_eq_getElem lt)
  simp at new

/-- Only a report of a live string returns. -/
theorem external_message {q : Request a} {o : ExternalOracle a} {out : Runtime a} {v msg w : Value a}
    (panics : isPanicCore q.name q.attr = true) (args : q.args.toList = [.erased,v,msg])
    (run : external o q rt = .ok (out,w)) : Message rt.heap msg := by
  unfold external at run
  obtain ⟨_,_,run⟩ := bind_ok run
  unfold ask at run
  simp only [panics,↓reduceIte] at run
  obtain ⟨_,resp,_⟩ := bind_ok run
  unfold reportPanic at resp
  rw [args] at resp
  dsimp only at resp
  split at resp
  · obtain ⟨_,_,resp⟩ := bind_ok resp
    obtain ⟨l,loc,resp⟩ := bind_ok resp
    obtain ⟨c,cell,resp⟩ := bind_ok resp
    split at resp
    · next s obj =>
      have loc := need_ok loc
      unfold live at cell
      obtain ⟨c',old,cell⟩ := bind_ok cell
      obtain ⟨_,lc,cell⟩ := bind_ok cell
      cases cell
      cases msg with
      | object ref => cases ref with
        | heap i => cases loc; exact ⟨_,_,s,rfl,need_ok old,ensure_ok lc,obj⟩
        | tagged => contradiction
      | _ => contradiction
    · contradiction
  · contradiction

/-- A report of a live string runs, and each step of it keeps the caller. -/
theorem report_step {v msg : Value a} (ok : Report a m f d attr t) (stack : Stack m base fr σ F hold)
    (inputs : Inputs d.params.toList [.erased,v,msg]) (kept : Kept rt.heap F)
    (loans : ∀ i ∈ (actuals d.params.toList [.erased,v,msg] (locals σ base)).borrowed,
      Anchored F (locals σ base).owned (holes σ) i) (text : Message rt.heap msg)
    (pre : Owned m ⟨.call f #[.erased,v,msg],fr,rt⟩ σ (holes σ) base) (p : ExclusivityPolicy a) :
    ∃ out : Runtime a, Kept out.heap F ∧ ∀ o : ExternalOracle a,
      step m p o ⟨.call f #[.erased,v,msg],fr,rt⟩ = .inr ⟨.ret v,fr,out⟩ ∧
      (ExternalOracle.Admissible m o → m.WF a →
        Progress m base p o ⟨.call f #[.erased,v,msg],fr,rt⟩ σ σ (holes σ) (holes σ)) := by
  obtain ⟨p₀,p₁,p₂,u,ps,ty₀,ty₁,ty₂,word,lent,own⟩ := ok.params
  let q : Request a := ⟨f,d.params,t,#[.erased,v,msg],(m.metaOf f).publicIO,attr,.owned⟩
  have bound : bindParams [] d.params #[.erased,v,msg] = .ok _ := Inputs.bind (vs := #[.erased,v,msg]) inputs
  have dispatch : Dispatched m q.name q.args q :=
    ⟨rfl,d,ok.found,ok.kind,rfl,ok.result,rfl,ok.mode,_,bound,Inputs.dispatch (vs := #[.erased,v,msg]) inputs ok.unique⟩
  have binds : q.binds := ⟨_,bound⟩
  have types : HasType v t ∧ HasType msg u := by
    rw [ps] at inputs
    cases inputs with | cons _ _ rest => cases rest with | cons e ty rest => cases rest with | cons e' ty' _ =>
      rw [ty₁] at e; cases e; rw [ty₂] at e'; cases e'; exact ⟨ty,ty'⟩
  have wv := types.1.word ok.word
  have wm := types.2.word word
  generalize hc : codeRoots m fr σ base = caller at *
  have rootsEq : State.roots ⟨.call f #[.erased,v,msg],fr,rt⟩ m (locals σ base) = requestRoots caller q := by
    simp only [State.roots,Roots.arguments,ok.found,requestRoots,q]
    rw [← hc]
  have shape : requestRoots caller q = (caller.add v true).add msg false := by
    simp [requestRoots,q,ps,lent,own,Roots.add,Value.loc?]
  have shares : (requestRoots caller q).shares = pay caller.shares msg := by
    rw [shape,Roots.add_shares]
    congr 1
    funext i
    cases e : v.loc? <;> simp [Roots.add,Roots.shares,e]
  have init : Ownership m rt (requestRoots caller q) (holes σ) := rootsEq ▸ pre.heap
  have keep : Reserved (holes σ) caller.shares := hc ▸ stack.reserved
  have liveOwn : ∀ i ∈ (locals σ base).owned, LiveAt rt.heap i := fun i mem => init.rootsLive i
    (List.mem_append_left _ (requestRoots_owned _ q i (by
      rw [← hc,codeRoots,stack.saved]; exact List.mem_append_right _ mem)))
  have back : CallerBacked rt.heap (holes σ) caller q := hc ▸ stack.callerBacked (q := q) fun i mem =>
    ((loans i mem).caller init.maintained kept liveOwn fun _ h => h).1
  have closed := requestClosed binds keep init
  have shutV : ∀ i, pointsTo v i → Closed (holes σ) i := fun i pt => closed i (.root (by simp [q]) pt)
  have liveV : ∀ i, pointsTo v i → LiveAt rt.heap i := fun i pt => init.rootsLive i (by
    have e : v.loc? = some i := pt
    rw [shape]; cases e' : msg.loc? <;> simp [Roots.add,e,e'])
  -- the two updates of the heap
  obtain ⟨g,inc⟩ : ∃ g, retains rt.heap v = .ok g := by
    cases v with
    | scalar => contradiction
    | erased => exact ⟨_,rfl⟩
    | object ref => cases ref with
      | tagged => exact ⟨_,rfl⟩
      | heap l =>
        obtain ⟨c,cell,lc⟩ := liveV l rfl
        exact ⟨_,by simp [retains,ensure,live_of cell lc,Bind.bind,Except.bind]; rfl⟩
  have had := init.maintained
  rw [shares] at had
  have mid : Maintained m g (holes σ) (pay (pay caller.shares v) msg) := by
    have := had.retain inc
    rwa [show pay (pay caller.shares msg) v = pay (pay caller.shares v) msg by
      funext i; simp [pay]; omega] at this
  have keepV : Reserved (holes σ) (pay caller.shares v) := fun i ne => Nat.add_pos_left (keep i ne) _
  obtain ⟨k,dec⟩ := mid.release_progress keepV ((referenceFields init).sub (Subgraph.retain_run inc)) wm
  have post := mid.release keepV dec
  have same : SameFields rt.heap k := (SameFields.retain_run inc).trans (SameFields.release_run dec)
  have kept' := kept.move same
  have sg := (Subgraph.retain_run inc).trans (Subgraph.release_run dec)
  have owners : ∀ i ∈ (locals σ base).owned, i ∈ caller.owned := fun i mem => by
    rw [← hc,codeRoots,stack.saved]; exact List.mem_append_right _ mem
  have lenders : ∀ i ∈ caller.borrowed, i ∈ (locals σ base).borrowed := fun i mem => by
    rw [← hc,codeRoots,stack.saved] at mem; exact mem
  have liveK : ∀ i ∈ caller.borrowed, LiveAt k i := fun i mem =>
    ((stack.loans i (lenders i mem)).caller (s := caller) post kept'
      (fun j own => post.account.liveAt (Nat.add_pos_left (Nat.add_pos_left
        (List.count_pos_iff.mpr (owners j own)) _) _)) owners).2.2
  have loansSame : (caller.add v false).borrowed = caller.borrowed := by
    cases e : v.loc? <;> simp [Roots.add,e]
  have post' : Maintained m k (holes σ) (caller.add v false).shares := by rw [Roots.add_shares]; exact post
  have awayV : ∀ i j, holes σ i j → v.loc? ≠ some i := fun i j opened e => by
    rw [shutV i e j] at opened; contradiction
  have rights : Permissions k (holes σ) (caller.add v false) := by
    refine post'.rightsOpen ((init.permissions.cells.retain inc awayV).release dec) (by rw [loansSame]; exact liveK) ?_ ?_
    · intro i j opened
      have one := (init.permissions.openSlot i j opened).1
      have pos : 0 < caller.owned.count i := keep i fun h => by rw [h j] at opened; contradiction
      have le : caller.owned.count i ≤ 1 := by
        rw [← one]
        have := congrFun shares i
        simp only [Roots.shares,pay] at this
        omega
      have eq := congrFun (Roots.add_shares caller v) i
      simp only [Roots.shares,pay,awayV i j opened,↓reduceIte] at eq
      omega
    · intro i mem j
      rw [loansSame] at mem
      refine Bool.eq_false_iff.mpr fun opened => (init.permissions.openSlot i j opened).2.2.1 ?_
      rw [shape]
      cases e : v.loc? <;> cases e' : msg.loc? <;> simp [Roots.add,e,e',mem]
  -- the machine
  obtain ⟨obs,seen⟩ := arguments_observable binds init keep
  have whole : Ownership m {rt with heap := k} (caller.add v false) (holes σ) :=
    post'.ownership rights ((show Globals rt from init.global).move rfl sg.perm)
  obtain ⟨res,shown⟩ := whole.snapshot (v := v) fun i pt =>
    ⟨whole.rootsLive i (by have e : v.loc? = some i := pt; simp [Roots.add,e]),shutV i pt⟩
  let out : Runtime a := {rt with heap := k, trace := rt.trace.push (Event.mk f obs res rt.world none)}
  have typed : q.typed rt.heap = true := Request.typed_of_unconditioned ok.free _
  have run (o : ExternalOracle a) : external o q rt = .ok (out,v) := by
    obtain ⟨i,c,s,rfl,cell,lc,obj⟩ := text
    have report : reportPanic q rt = .ok (.ok v k rt.world) := by
      simp [reportPanic,q,ps,lent,own,ensure,need,Value.loc?,live_of cell lc,obj,inc,dec,Bind.bind,Except.bind,pure,Except.pure]
    rw [external_ask typed (arguments_live binds init keep back)]
    unfold ask
    have fits : checkedValue v t = .ok v := types.1
    simp only [show isPanicCore q.name q.attr = true from ok.panics,↓reduceIte,report,Bind.bind,Except.bind]
    simp only [show checkedValue v q.result = .ok v from fits,seen,shown,sizeLe same,ensure,decide_true,↓reduceIte]
    cases q.publicIO <;> simp [out,q,pure,Except.pure]
  have adv (o : ExternalOracle a) : advance m p o ⟨.call f #[.erased,v,msg],fr,rt⟩ = .ok (.inr ⟨.ret v,fr,out⟩) := by
    have := dispatch.advance_eq (policy := p) (oracle := o) (fr := fr) (rt := rt) ok.regular rfl
    rw [run o] at this
    exact this
  refine ⟨out,kept',fun o => ⟨by rw [step,adv],fun adm wf => ?_⟩⟩
  have after : State.roots ⟨.ret v,fr,out⟩ m (locals σ base) = caller.add v false := by
    rw [← hc]; rfl
  refine progress_more (next := ⟨.ret v,fr,out⟩) wf adm pre (adv o) pre.aligned ?_ (by rw [after]; exact rights)
  rw [rootsEq,after]
  refine ⟨rfl,fun eq => ?_,?_⟩
  · have := congrArg (fun rt : Runtime a => rt.trace.size) eq
    simp [out] at this
  · intro other w disp ret
    have eq := dispatch.unique disp
    subst other
    cases ret
    rw [ite_eq_left (show isPanicCore f q.attr = true from ok.panics)]
    intro v' msg' args
    cases args
    exact ⟨caller.shares,shares,Roots.add_shares caller v,by rw [Roots.add_shares]; exact keepV⟩

/-- A call of the panic report. -/
theorem reports (soft : tier = true) (ok : Report a m f d attr t) : Enters R m f d.params t := by
  intro base fr σ F hold stack cont xs rt inputs kept back
  obtain ⟨p₀,p₁,p₂,u,ps,ty₀,ty₁,ty₂,word,_,_⟩ := ok.params
  obtain ⟨v,msg,rfl,tv⟩ : ∃ v msg, xs = #[.erased,v,msg] ∧ HasType v t := by
    obtain ⟨xs⟩ := xs
    have inputs := inputs
    rw [ps] at inputs
    cases inputs with | cons e ty rest => cases rest with | cons e' ty' rest => cases rest with | cons _ _ rest =>
      cases rest
      rw [ty₀] at e; cases e
      rw [ty₁] at e'; cases e'
      rename_i w _ _ _ _ _
      have : w = .erased := by
        simp only [HasType,checkedValue] at ty
        obtain ⟨_,_,ty⟩ := bind_ok ty
        cases ty; rfl
      subst this
      exact ⟨_,_,rfl,ty'⟩
  let q : Request a := ⟨f,d.params,t,#[.erased,v,msg],(m.metaOf f).publicIO,attr,.owned⟩
  have dispatch : Dispatched m q.name q.args q :=
    ⟨rfl,d,ok.found,ok.kind,rfl,ok.result,rfl,ok.mode,_,Inputs.bind (vs := #[.erased,v,msg]) inputs,
      Inputs.dispatch (vs := #[.erased,v,msg]) inputs ok.unique⟩
  have border {o r} : Boundary m ⟨.call f #[.erased,v,msg],fr,rt⟩ o r := by
    refine ⟨?_,nofun,?_⟩
    · intro ⟨name,_,_,_,_,attr',_⟩ at_ rule
      cases at_
      obtain ⟨_,_,find,ext,_⟩ := rule.dispatch
      cases ok.found.symm.trans find
      have same := ok.kind.symm.trans ext
      injection same with same
      have quiet := rule.leaf
      rw [← same] at quiet
      exact absurd ok.panics (by rw [quiet]; exact Bool.false_ne_true)
    · intro _ _ at_ _ _ find _ _ _
      cases at_
      cases ok.found.symm.trans find
      refine ⟨by rw [ps]; rfl,fun s e => ?_⟩
      cases ok.result.symm.trans e
      have word := ok.word
      cases t <;> first | rfl | contradiction
  apply readyWith
  intro pre p
  by_cases text : Message rt.heap msg
  · obtain ⟨out,keep,run⟩ := report_step ok stack inputs kept back text pre p
    refine ⟨cut σ,.inr ⟨soft,border,fun o adm wf => ⟨fun next e => ?_,fun tr e => ?_⟩⟩,fun o _ next e => ?_⟩
    · cases (run o).2 adm wf with
      | done stop => rw [stop] at e; contradiction
      | more go use own => rw [go] at e; cases e; exact ⟨own.aligned,use⟩
    · rw [(run o).1] at e; contradiction
    · rw [(run o).1] at e; cases e
      exact cont v out keep (by simpa [ps] using tv)
  · refine stopped soft (.report q dispatch ok.panics rfl text) (fun o next e => ?_) border
    rw [step] at e
    have eq := dispatch.advance_eq (policy := p) (oracle := o) (fr := fr) (rt := rt) ok.regular rfl
    change advance m p o ⟨.call f #[.erased,v,msg],fr,rt⟩ = _ at eq
    rw [eq] at e
    cases reply : external o q rt with
    | error fault => rw [reply] at e; cases fault <;> contradiction
    | ok pair => exact text (external_message ok.panics rfl reply)

end Fir.LeanIR.Spec.RC
