import Fir.LeanIR.Spec.Control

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

private theorem arguments_observable (req : q.wellFormed m)
    (ok : Ownership m rt (requestRoots caller q) noSlots) :
    ∃ obs, q.args.mapM (observe rt.heap) = .ok obs := by
  obtain ⟨_,_,_,_,_,_,_,_,env,e⟩ := req
  unfold bindParams at e
  obtain ⟨_,test,_⟩ := bind_ok e
  have arity := beq_iff_eq.mp (ensure_ok test)
  have each (x) (mem : x ∈ q.args.toList) : ∃ y, observe rt.heap x = .ok y := by
    apply ok.maintained.observe_progress
    intro i pt
    apply ok.rootsLive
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

theorem HostRule.unique {q' : Request a} (rule : HostRule m q)
    (other : Dispatched m q.name q.args q') : q' = q := by
  obtain ⟨_,d,find,kind,ps,ty,io,mode,env,bound,args⟩ := rule.dispatch
  obtain ⟨name,d',find',kind',ps',ty',io',mode',env',bound',args'⟩ := other
  rw [find] at find'; cases find'
  rw [kind] at kind'; injection kind' with attr
  rw [bound] at bound'; cases bound'
  rw [args] at args'
  rw [ty] at ty'
  cases q; cases q'; simp_all

theorem HostRule.advance_eq (rule : HostRule m q) :
    advance m policy oracle ⟨.call q.name q.args,fr,rt⟩ = (do
      let (out,v) ← external oracle q rt
      return .inr ⟨.ret v q.resultMode,fr,out⟩) := by
  obtain ⟨_,d,find,kind,ps,ty,io,mode,env,bound,args⟩ := rule.dispatch
  have eq : Request.mk q.name d.params q.result q.args (m.metaOf q.name).publicIO q.attr
      (m.metaOf q.name).resultMode = q := by
    rw [← ps,io,mode]
  unfold need at args
  simp [advance,invoke,rule.regular,rule.nonempty,find,kind,ty,bound,args,need,ensure,
    bind,Except.bind,eq]
  rw [mode]; cases external oracle q rt <;> rfl

private theorem host_reply (adm : ExternalOracle.Admissible m oracle) (rule : HostRule m q)
    (ok : Ownership m rt (requestRoots caller q) noSlots) :
    (∃ why, external oracle q rt = .error (.failure why)) ∨
    ∃ out v, external oracle q rt = .ok (out,v) ∧ out ≠ rt := by
  unfold external
  simp only [rule.leaf,Bool.false_eq_true,↓reduceIte,pure_bind]
  cases reply : oracle q rt.heap rt.world with
  | refuse reason => exact .inl ⟨_,rfl⟩
  | panic msg => exact .inl ⟨_,rfl⟩
  | ok v h w report =>
    have post := adm.preserves rt caller q noSlots rule.valid ok
      (fun _ _ _ => rfl) v h w report reply
    obtain ⟨xs,read⟩ := arguments_observable rule.valid ok
    have safe (l) (pt : pointsTo v l) : LiveAt h l :=
      post.preserved.rootsLive l (Roots.add_live pt)
    obtain ⟨obs,see⟩ := post.preserved.maintained.observe_progress safe
    have typed : checkedValue v q.result = .ok v := by
      simp [checkedValue,rule.value,ensure,post.typed]; rfl
    have consistent := post.privateWorld
    let event := Event.mk q.name xs obs w report
    refine .inr ⟨{rt with heap := h,world := w,trace := rt.trace.push event},v,?_,?_⟩
    · cases io : q.publicIO
      · have ww := consistent (by simp [io])
        simp [typed,read,see,post.monotone,ww,ensure,event,bind,Except.bind]; rfl
      · simp [typed,read,see,post.monotone,ensure,event,bind,Except.bind]; rfl
    · intro eq
      have := congrArg (fun st => st.trace.size) eq
      simp at this

theorem HostRule.progress (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (rule : HostRule m q)
    (pre : Owned m ⟨.call q.name q.args,fr,rt⟩ γ noSlots base) :
    Progress m base policy oracle ⟨.call q.name q.args,fr,rt⟩ γ γ noSlots noSlots := by
  obtain ⟨_,d,find,_,ps,_,_,mode,_⟩ := rule.dispatch
  let caller := codeRoots m fr γ base
  have args : State.roots ⟨.call q.name q.args,fr,rt⟩ m (locals γ base) = requestRoots caller q := by
    simp only [State.roots,Roots.arguments,find,requestRoots,ps]
    rfl
  have initial := pre.heap
  rw [args] at initial
  rcases host_reply adm rule initial with ⟨why,error⟩ | ⟨out,v,run,changed⟩
  · exact .done (b := .definedFail rt.trace rt.world why)
      (by rw [step,rule.advance_eq,error]; rfl) trivial
  · have post := external_preserves adm rule.valid initial (fun _ _ _ => rfl) run
    let next : State a := ⟨.ret v q.resultMode,fr,out⟩
    refine progress_more (next := next) (δ := γ) (p := noSlots)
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
      refine ⟨bound,fun _ _ _ => rfl,caller,
        congrArg Roots.shares args,initial.permissions,?_⟩
      rw [← wf.mode find,mode]; rfl

end Fir.LeanIR.Spec
