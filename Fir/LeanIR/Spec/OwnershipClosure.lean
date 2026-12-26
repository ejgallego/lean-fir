import Fir.LeanIR.Spec.OwnershipCall

/-! Closures in the ownership judgement. An application is decided at the
state `.apply`: the instruction does not know whether the call is partial,
exact or in excess. -/
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module}

/-- What a continuing application does to control and frames. The heap is not
described: the continuations hold for every heap. -/
theorem applyClosure_outcome {st next : State a} {fn : Value a} {xs : Array (Value a)}
    (run : applyClosure m st fn xs = .ok next) :
    ∃ f arity fixed d env, m.program.findDecl? f = some d ∧ boxedABI d = true ∧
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
  obtain ⟨c,_,run⟩ := bind_ok run
  split at run
  next f arity fixed obj =>
    obtain ⟨d,hd,run⟩ := bind_ok run
    obtain ⟨_,guard,run⟩ := bind_ok run
    obtain ⟨env,bound,run⟩ := bind_ok run
    have test := ensure_ok guard
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨_,flag⟩,abi⟩,size⟩,under⟩ := test
    refine ⟨f,arity,fixed,d,env,need_ok hd,abi,flag,size,under,bound,?_⟩
    dsimp only at run
    split at run
    · obtain ⟨h,_,run⟩ := bind_ok run
      split at run
      next lt => cases run; exact .inl ⟨lt,_,rfl,rfl⟩
      next ge => cases run; exact .inr ⟨ge,rfl,rfl⟩
    · obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨h,_,run⟩ := bind_ok run
      split at run
      next lt => cases run; exact .inl ⟨lt,_,rfl,rfl⟩
      next ge => cases run; exact .inr ⟨ge,rfl,rfl⟩
  · contradiction

end Fir.LeanIR.Spec

namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {σ : Locals a} {hold : List Location}
  {fr : List (Frame a)} {t : ImpureType} {f : Name} {d : Decl} {ps : Array Param}
  {tier clo : Bool} {R : Assumptions a tier clo} {s : State a} {c : Cut a}

/-- Every declaration that a well-formed closure can name is checked. -/
def Targets {a : WordSize} {tier clo : Bool} (R : Assumptions a tier clo) (m : Module) : Prop :=
  ∀ f d, m.program.findDecl? f = some d → boxedABI d = true → (m.metaOf f).boxedABI = true →
    ∃ t, ImpureType.ofExpr? d.type = some t ∧ EntersBoxed R m f d.params t

/-- A pending application: at least one boxed argument and a continuation for
any boxed result. Nothing is asked of the applied value. -/
def Applied (m : Module) (R : Assumptions a tier clo) (base : List Location)
    (s : State a) (c : Cut a) : Prop :=
  ∃ (fn : Value a) (xs : Array (Value a)) (fr : List (Frame a)) (rt : Runtime a)
    (σ : Locals a) (hold : List Location),
    s = ⟨.apply fn xs,fr,rt⟩ ∧ c = cut σ ∧ Stack m base fr σ (held := hold) ∧
    Returns R m base fr σ .tobject ∧ xs.isEmpty = false ∧ ∀ v ∈ xs, HasType v .tobject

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
theorem reapplied (stack : Stack m base fr σ (held := hold)) (v : Value a)
    (extra : Array (Value a)) :
    Rebind m base (atCut m (.ret v .owned) (.apply extra :: fr) σ base) noSlots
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
  obtain ⟨fn,xs,fr,rt,σ,hold,rfl,rfl,stack,cont,ne,words⟩ := h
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
  refine ⟨cut σ,.inl (.control (.apply rfl rfl ne shape (referenceFields pre.heap) ?_)),?_⟩
  · rw [stack.saved]
    exact fun i mem => List.mem_append_right _ (stack.loans i mem)
  intro o _ next e
  have run : applyClosure m ⟨.apply fn xs,fr,rt⟩ fn xs = .ok next := by
    simp only [step,advance] at e
    cases act : applyClosure m ⟨.apply fn xs,fr,rt⟩ fn xs with
    | error fault => rw [act] at e; cases fault <;> contradiction
    | ok out => rw [act] at e; cases e; rfl
  obtain ⟨f,arity,fixed,d,env,found,abi,flag,size,under,bound,outcome⟩ := applyClosure_outcome run
  obtain ⟨heap,frames,control⟩ := next
  rcases outcome with ⟨_,l,rfl,rfl⟩ | ⟨ge,rfl,rfl⟩
  · exact .inl (cont _ _ rfl)
  obtain ⟨t,ty,enters⟩ := targets f d found abi flag
  have params : d.params.isEmpty = false := by
    simp only [boxedABI,Bool.and_eq_true] at abi
    simpa using abi.1.1.1
  have boxed : t.isObjectField = true := by
    simp only [boxedABI,Bool.and_eq_true,ty,Option.any_some] at abi
    exact abi.2
  rw [whole d.params (by omega)] at bound
  left
  by_cases gt : arity < (fixed ++ xs).size
  · rw [ite_eq_left gt]
    refine enters (stack.apply _) (fun v out val => ?_) _ _ env bound
    apply soon
    intro _ _
    refine ⟨cut σ,.control (.reapply (reapplied stack v _)),?_⟩
    intro o _ next e
    simp only [step,advance] at e
    cases e
    refine .inr (call _ _ _ ⟨v,_,fr,out,σ,hold,rfl,rfl,stack,cont,?_,
      fun w mem => words w (surplus under w mem)⟩)
    have pos : 0 < ((fixed ++ xs).extract arity (fixed ++ xs).size).size := by
      rw [Array.size_extract]; omega
    simpa [Array.isEmpty] using Nat.ne_of_gt pos
  · rw [ite_eq_right gt]
    refine enters stack (fun v out val => ?_) _ _ env bound
    rw [params] at val
    exact cont v out (HasType.widen val (.inr ⟨rfl,boxed⟩))

end Fir.LeanIR.Spec.RC
