import Fir.LeanIR.Spec.Proofs.Control

/-! Regular leaf imports. Only the arguments of the current call are checked.
A refusal or fatal panic is a defined outcome. A successful reply is handled
using admissibility, including its bounds report, frame and result loan. -/
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {base : List Location} {m : Module} {rt : Runtime a} {caller : Roots}
  {fr : List (Frame a)} {γ : Locals a} {policy : ExclusivityPolicy a}
  {oracle : ExternalOracle a} {q : Request a}

private theorem argument_root {xs : List (Value a)} {ps : List Param} {x : Value a} {l : Nat}
    (pt : pointsTo x l) (arity : ps.length = xs.length) (use : x ∈ xs ∨
      l ∈ caller.owned ++ caller.borrowed) :
    let roots := (ps.zip xs).foldl (fun r arg => r.add arg.2 arg.1.borrow) caller
    l ∈ roots.owned ++ roots.borrowed := by
  induction xs generalizing ps caller with
  | nil => cases ps <;> simp_all
  | cons v xs ih =>
    cases ps with
    | nil => simp at arity
    | cons p ps =>
      simp only [List.length_cons,Nat.succ.injEq] at arity
      refine ih (caller := caller.add v p.borrow) arity ?_
      rcases use with mem | mem
      · rcases List.mem_cons.mp mem with rfl | rest
        · exact .inr (Roots.add_live pt)
        · exact .inl rest
      · right
        cases e : v.loc? <;> cases b : p.borrow <;> simp [Roots.add,e,b] at * <;> grind

variable {slots : OpenSlots}

private theorem added {x : Value a} {l : Nat} {b : Bool} (pt : pointsTo x l) (r : Roots) :
    l ∈ (r.add x b).borrowed ∨ r.owned.count l < (r.add x b).owned.count l := by
  cases b <;> simp [Roots.add,show x.loc? = some l from pt]

private theorem extra {xs : List (Param × Value a)} {x : Value a} {l : Nat}
    (pt : pointsTo x l) (use : x ∈ xs.map Prod.snd) (r : Roots) :
    let actual := xs.foldl (fun a p => a.add p.2 p.1.borrow) r
    l ∈ actual.borrowed ∨ r.owned.count l < actual.owned.count l := by
  suffices ∀ (ls : List (Param × Value a)) (s : Roots), r.owned.count l ≤ s.owned.count l → x ∈ ls.map Prod.snd ∨
      l ∈ s.borrowed ∨ r.owned.count l < s.owned.count l →
      let actual := ls.foldl (fun a p => a.add p.2 p.1.borrow) s
      l ∈ actual.borrowed ∨ r.owned.count l < actual.owned.count l from
    this xs r (Nat.le_refl _) (.inl use)
  intro ls
  induction ls with
  | nil => simp
  | cons p ls ih =>
    intro s le h
    apply ih
    · cases b : p.1.borrow <;> cases e : p.2.loc? <;> simp [Roots.add,b,e,List.count_cons] <;> omega
    rcases h with mem | old
    · rcases List.mem_cons.mp mem with eq | mem
      · subst x
        have step := added (b := p.1.borrow) pt s
        exact .inr (step.imp_right (Nat.lt_of_le_of_lt le))
      · exact .inl mem
    · right
      cases b : p.1.borrow <;> cases e : p.2.loc? <;> simp [Roots.add,b,e,List.count_cons] <;>
        first | exact old | grind

theorem reservedClosed {r : Roots} {l : Nat} (init : Ownership m rt r slots)
    (reserve : Reserved slots caller.shares)
    (arg : l ∈ r.borrowed ∨ caller.owned.count l < r.owned.count l) : Closed slots l := by
  intro j
  by_cases op : slots l j
  · have pos : 0 < caller.owned.count l := reserve l (fun h => by rw [h] at op; contradiction)
    obtain ⟨one,_,no,_⟩ := init.permissions.openSlot l j op
    exact False.elim (by have := arg.resolve_left no; omega)
  · exact Bool.eq_false_iff.mpr op

/-- Lean's binder accepts the arguments of the request. -/
def Request.binds (q : Request a) : Prop := ∃ env, bindParams [] q.params q.args = .ok env

theorem Request.wellFormed.binds (req : q.wellFormed m) : q.binds := by
  obtain ⟨_,_,_,_,_,_,_,_,bound⟩ := req; exact bound

theorem requestClosed (req : q.binds) (reserve : Reserved slots caller.shares)
    (init : Ownership m rt (requestRoots caller q) slots) :
    ∀ l, Reachable rt.heap q.args l → Closed slots l := by
  intro l path
  induction path with
  | root mem pt =>
    obtain ⟨env,e⟩ := req
    unfold bindParams at e
    obtain ⟨_,test,_⟩ := bind_ok e
    have arity := beq_iff_eq.mp (ensure_ok test)
    apply reservedClosed init reserve
    simp only [requestRoots,← Array.foldl_toList,Array.toList_zip]
    apply extra pt
    rw [List.map_snd_zip]; simpa using mem
    simp [arity]
  | field _ cell lc mem pt ih =>
    obtain ⟨j,lt,ev⟩ := Array.getElem_of_mem mem
    apply init.edgeClosed
    exact edge_count cell lc (by rw [Array.getElem?_eq_getElem lt,ev]) (ih j) pt

theorem arguments_observable (req : q.binds)
    (ok : Ownership m rt (requestRoots caller q) slots) (reserve : Reserved slots caller.shares) :
    ∃ obs, q.args.mapM (observe rt.heap) = .ok obs := by
  have reqCopy := req
  obtain ⟨env,e⟩ := req
  unfold bindParams at e
  obtain ⟨_,test,_⟩ := bind_ok e
  have arity := beq_iff_eq.mp (ensure_ok test)
  have each (x) (mem : x ∈ q.args.toList) : ∃ y, observe rt.heap x = .ok y := by
    apply ok.snapshot
    intro i pt
    refine ⟨ok.rootsLive i ?_,requestClosed reqCopy reserve ok i (.root (by simpa using mem) pt)⟩
    simp only [requestRoots,← Array.foldl_toList,Array.toList_zip]
    exact argument_root pt (by simpa using arity) (.inl mem)
  obtain ⟨ys,all⟩ := map_progress each
  rw [Array.mapM_eq_mapM_toList,all]
  exact ⟨_,rfl⟩

structure HostRule (m : Module) (q : Request a) : Prop where
  regular : (m.metaOf q.name).initClass = .regular
  nonempty : q.args.isEmpty = false
  dispatch : Dispatched m q.name q.args q
  leaf : isPanicCore q.name q.attr = false
  value : (q.result == .erased || q.result == .void) = false

theorem HostRule.valid (rule : HostRule m q) : q.wellFormed m := by
  obtain ⟨_,d,find,kind,ps,ty,io,mode,env,bound,_⟩ := rule.dispatch
  exact ⟨rule.leaf,d,find,kind,ps,ty,io,mode,env,by rw [ps]; exact bound⟩

theorem Dispatched.unique {q' : Request a} (dispatch : Dispatched m q.name q.args q)
    (other : Dispatched m q.name q.args q') : q' = q := by
  obtain ⟨_,d,find,kind,ps,ty,io,mode,env,bound,args⟩ := dispatch
  obtain ⟨name,d',find',kind',ps',ty',io',mode',env',bound',args'⟩ := other
  rw [find] at find'; cases find'
  rw [kind] at kind'; injection kind' with attr
  rw [bound] at bound'; cases bound'
  rw [args] at args'
  rw [ty] at ty'
  cases q; cases q'; simp_all

theorem HostRule.unique {q' : Request a} (rule : HostRule m q)
    (other : Dispatched m q.name q.args q') : q' = q := rule.dispatch.unique other

theorem Dispatched.advance_eq (dispatch : Dispatched m q.name q.args q)
    (regular : (m.metaOf q.name).initClass = .regular) (nonempty : q.args.isEmpty = false) :
    advance m policy oracle ⟨.call q.name q.args,fr,rt⟩ = (do
      let (out,v) ← external oracle q rt
      return .inr ⟨.ret v q.resultMode,fr,out⟩) := by
  obtain ⟨_,d,find,kind,ps,ty,io,mode,env,bound,args⟩ := dispatch
  have eq : Request.mk q.name d.params q.result q.args (m.metaOf q.name).publicIO q.attr
      (m.metaOf q.name).resultMode = q := by
    rw [← ps,io,mode]
  unfold need at args
  simp [advance,invoke,regular,nonempty,find,kind,ty,bound,args,need,ensure,
    bind,Except.bind,eq]
  rw [mode]; cases external oracle q rt <;> rfl

theorem HostRule.advance_eq (rule : HostRule m q) :
    advance m policy oracle ⟨.call q.name q.args,fr,rt⟩ = (do
      let (out,v) ← external oracle q rt
      return .inr ⟨.ret v q.resultMode,fr,out⟩) :=
  rule.dispatch.advance_eq rule.regular rule.nonempty

private theorem host_reply (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q)
    (typed : q.typed rt.heap = true) (call : CallState m rt caller q slots)
    (reserve : Reserved slots caller.shares) :
    (∃ why, external oracle q rt = .error (.failure why)) ∨
    ∃ out v, external oracle q rt = .ok (out,v) ∧ out ≠ rt := by
  rw [external_ask typed]
  unfold ask
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte,pure_bind]
  cases reply : oracle q rt.heap rt.world with
  | refuse reason => exact .inl ⟨_,rfl⟩
  | panic msg => exact .inl ⟨_,rfl⟩
  | ok v h w report =>
    have post := adm.preserves rt caller q slots rule.valid call v h w report reply
    obtain ⟨xs,read⟩ := arguments_observable rule.valid.binds call.owned reserve
    have safe (l) (pt : pointsTo v l) : LiveAt h l :=
      post.preserved.rootsLive l (Roots.add_live pt)
    obtain ⟨obs,see⟩ := post.preserved.snapshot (v := v)
      (fun l pt => ⟨safe l pt,reservedClosed post.preserved reserve (added pt caller)⟩)
    have fits : checkedValue v q.result = .ok v := by
      simp [checkedValue,rule.value,ensure,post.typed]; rfl
    have consistent := post.privateWorld
    let event := Event.mk q.name xs obs w report
    refine .inr ⟨{rt with heap := h,world := w,trace := rt.trace.push event},v,?_,?_⟩
    · cases io : q.publicIO
      · have ww := consistent (by simp [io])
        simp [fits,read,see,post.monotone,ww,ensure,event,bind,Except.bind]; rfl
      · simp [fits,read,see,post.monotone,ensure,event,bind,Except.bind]; rfl
    · intro eq
      have := congrArg (fun st => st.trace.size) eq
      simp at this

theorem HostRule.progressReserved (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (rule : HostRule m q) (typed : q.typed rt.heap = true)
    (reserve : Reserved slots (codeRoots m fr γ base).shares)
    (back : CallerBacked rt.heap slots (codeRoots m fr γ base) q)
    (pre : Owned m ⟨.call q.name q.args,fr,rt⟩ γ slots base) :
    Progress m base policy oracle ⟨.call q.name q.args,fr,rt⟩ γ γ slots slots := by
  obtain ⟨_,d,find,_,ps,_,_,mode,_⟩ := rule.dispatch
  let caller := codeRoots m fr γ base
  have args : State.roots ⟨.call q.name q.args,fr,rt⟩ m (locals γ base) = requestRoots caller q := by
    simp only [State.roots,Roots.arguments,find,requestRoots,ps]
    rfl
  have initial := pre.heap
  rw [args] at initial
  have call : CallState m rt caller q slots :=
    ⟨initial,requestClosed rule.valid.binds reserve initial,back⟩
  rcases host_reply adm rule typed call reserve with ⟨why,error⟩ | ⟨out,v,run,changed⟩
  · exact .done (b := .definedFail rt.trace rt.world why)
      (by rw [step,rule.advance_eq,error]; rfl) trivial
  · have post := external_preserves adm rule.valid call run
    let next : State a := ⟨.ret v q.resultMode,fr,out⟩
    refine progress_more (next := next) (δ := γ) (p := slots)
      wf adm pre ?_ pre.aligned ?_ post.permissions
    · rw [rule.advance_eq,run]; rfl
    · refine ⟨rfl,fun eq => False.elim (changed eq),?_⟩
      intro other val disp ret
      have eq := rule.unique disp
      subst other
      change Control.ret v q.resultMode = .ret val q.resultMode at ret
      cases ret
      rw [ite_eq_right (by simp [rule.leaf])]
      obtain ⟨_,_,_,_,_,_,_,_,bound⟩ := rule.valid
      refine ⟨bound,call.closed,caller,
        congrArg Roots.shares args,initial.permissions,back,?_⟩
      rw [← wf.mode find,mode]; rfl

theorem HostRule.progress (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (rule : HostRule m q) (typed : q.typed rt.heap = true)
    (back : CallerBacked rt.heap noSlots (codeRoots m fr γ base) q)
    (pre : Owned m ⟨.call q.name q.args,fr,rt⟩ γ noSlots base) :
    Progress m base policy oracle ⟨.call q.name q.args,fr,rt⟩ γ γ noSlots noSlots := by
  exact rule.progressReserved wf adm typed (by simp [Reserved,Closed,noSlots]) back pre

end Fir.LeanIR.Spec
