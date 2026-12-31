module

public import Fir.LeanIR.Spec.Ownership.Check
public import Fir.LeanIR.Spec.Execution
public import Fir.Wasm.Lower

/-!
# No refined parameter

`Fir.Wasm.erasedOnlyParameter` gives a parameter of an object type the erased
lane when its body only forwards it to erased parameters. The binary passes the
word 0 there, and the source binds the argument itself. The ownership checks do
not exclude such a parameter: they check the body of a join point only where a
jump enters it, and the classification reads every join point
(`bugs/FIR-BUG-wasm-none-refined-erased-parameter-reference.md`).

`unrefined` tests every declaration that a run can enter. The list is the one
that the ownership certificates with closures check. A certificate without
closures checks a part of it.
-/

@[expose] public section

namespace Fir.Compiler.Unrefined
open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Spec
variable {a : WordSize} {m : Spec.Module} {entry : Name}

/-- The declarations that a run from the entry can enter. -/
def entered (m : Spec.Module) (entry : Name) : List Name :=
  (RC.closureNames m false [entry]).2

/-- No declaration that a run can enter has a refined parameter. -/
def unrefined (m : Spec.Module) (entry : Name) : Bool :=
  (entered m entry).all fun f => (m.program.findDecl? f).all fun d =>
    d.params.all fun p => !Fir.Wasm.erasedOnlyParameter m.program d p

theorem unrefined_param (ok : unrefined m entry = true) {f : Name} (mem : f ∈ entered m entry)
    {d : Decl} (found : m.program.findDecl? f = some d) :
    ∀ p ∈ d.params, Fir.Wasm.erasedOnlyParameter m.program d p = false := by
  intro p hp
  have h := List.all_eq_true.mp ok f mem
  simp only [found,Option.all_some] at h
  simpa using Array.all_eq_true'.mp h p hp

/-- A program without a refined parameter passes for every entry. -/
theorem unrefined_of_program (h : ∀ d ∈ m.program.decls, ∀ p ∈ d.params,
    Fir.Wasm.erasedOnlyParameter m.program d p = false) : unrefined m entry = true := by
  refine List.all_eq_true.mpr fun f _ => ?_
  cases found : m.program.findDecl? f with
  | none => rfl
  | some d =>
    simp only [Option.all_some]
    exact Array.all_eq_true'.mpr fun p hp => by
      simp [h d (Array.mem_of_find?_eq_some found) p hp]

/-! ## The list is closed -/

/-- The names that `seen` still needs come from `todo`. -/
private def Open (m : Spec.Module) (todo seen : List Name) : Prop :=
  (∀ f ∈ todo, f ∈ seen) ∧
  ∀ f ∈ seen, f ∈ todo ∨ ∀ g, some g ∈ RC.bodyUses m f → g ∈ seen

private def Closed (m : Spec.Module) (names : List Name) : Prop :=
  ∀ f ∈ names, ∀ g, some g ∈ RC.bodyUses m f → g ∈ names

private def fresh (m : Spec.Module) (todo seen : List Name) : List Name :=
  ((todo.flatMap (RC.bodyUses m)).filterMap id).eraseDups.filter (!seen.contains ·)

private theorem mem_fresh {todo seen : List Name} {g : Name} :
    g ∈ fresh m todo seen ↔ (∃ f ∈ todo, some g ∈ RC.bodyUses m f) ∧ g ∉ seen := by
  simp [fresh,List.mem_eraseDups]

private theorem Open.done {todo seen : List Name} (o : Open m todo seen)
    (none_ : fresh m todo seen = []) : Closed m seen := by
  intro f mem g use
  rcases o.2 f mem with h | h
  · by_cases now : g ∈ seen
    · exact now
    · have : g ∈ fresh m todo seen := mem_fresh.mpr ⟨⟨f,h,use⟩,now⟩
      simp [none_] at this
  · exact h g use

private theorem Open.next {todo seen : List Name} (o : Open m todo seen) :
    Open m (fresh m todo seen) (fresh m todo seen ++ seen) := by
  refine ⟨fun f h => List.mem_append_left _ h,?_⟩
  intro f mem
  rcases List.mem_append.mp mem with h | h
  · exact .inl h
  · right
    intro g use
    rcases o.2 f h with t | t
    · by_cases now : g ∈ seen
      · exact List.mem_append_right _ now
      · exact List.mem_append_left _ (mem_fresh.mpr ⟨⟨f,t,use⟩,now⟩)
    · exact List.mem_append_right _ (t g use)

/-- The declarations that are not seen yet. They bound the rounds. -/
private def unseen (m : Spec.Module) (seen : List Name) : Nat :=
  m.program.decls.toList.countP fun d => !seen.contains d.name

private theorem countP_lt {α : Type} {p q : α → Bool} : {xs : List α} → (∀ x ∈ xs, q x → p x) →
    (∃ x ∈ xs, p x = true ∧ q x = false) → xs.countP q < xs.countP p
  | [], _, h => by simp at h
  | x :: xs, sub, h => by
    have le : xs.countP q ≤ xs.countP p :=
      List.countP_mono_left fun y my hy => sub y (List.mem_cons_of_mem _ my) hy
    have here := sub x List.mem_cons_self
    obtain ⟨y,my,py,qy⟩ := h
    rcases List.mem_cons.mp my with rfl | my
    · simp only [List.countP_cons,py,qy]; simp; omega
    · have lt := countP_lt (fun z mz => sub z (List.mem_cons_of_mem _ mz)) ⟨y,my,py,qy⟩
      simp only [List.countP_cons]
      cases e : q x with
      | false => simp; omega
      | true => simp [here e]; omega

private theorem undeclared_uses {f : Name} (no : m.program.findDecl? f = none) :
    RC.bodyUses m f = [] := by simp [RC.bodyUses,no]

private theorem reach_closed : (fuel : Nat) → (todo seen : List Name) → Open m todo seen →
    unseen m seen < fuel ∨ (∀ f ∈ todo, m.program.findDecl? f = none) →
    Closed m (RC.reachClosures m fuel todo seen)
  | 0, todo, seen, o, h => by
    rcases h with h | h
    · omega
    · refine o.done (List.eq_nil_iff_forall_not_mem.mpr fun g mem => ?_)
      obtain ⟨⟨f,hf,use⟩,_⟩ := mem_fresh.mp mem
      simp [undeclared_uses (h f hf)] at use
  | fuel+1, todo, seen, o, h => by
    unfold RC.reachClosures
    change Closed m (if (fresh m todo seen).isEmpty then seen else _)
    split
    next empty => exact o.done (by simpa using empty)
    next more =>
      refine reach_closed fuel _ _ o.next ?_
      by_cases new : ∃ f ∈ fresh m todo seen, (m.program.findDecl? f).isSome
      · left
        rcases h with h | h
        · obtain ⟨f,mem,some_⟩ := new
          obtain ⟨d,found⟩ := Option.isSome_iff_exists.mp some_
          have name : d.name = f := by simpa using Array.find?_some found
          have decl : d ∈ m.program.decls.toList := by
            simpa using Array.mem_of_find?_eq_some found
          have lt : unseen m (fresh m todo seen ++ seen) < unseen m seen := by
            refine countP_lt ?_ ⟨d,decl,?_,?_⟩
            · intro x _ hx
              simp only [List.contains_eq_mem,List.mem_append,Bool.not_eq_true',
                decide_eq_false_iff_not,not_or] at hx ⊢
              exact hx.2
            · simpa [name] using (mem_fresh.mp mem).2
            · simp [name,mem]
          have lt' : unseen m (fresh m todo seen ++ seen) < fuel := by omega
          exact lt'
        · obtain ⟨f,mem,_⟩ := new
          obtain ⟨⟨g,hg,use⟩,_⟩ := mem_fresh.mp mem
          simp [undeclared_uses (h g hg)] at use
      · right
        intro f mem
        cases e : m.program.findDecl? f with
        | none => rfl
        | some d => exact (new ⟨f,mem,by simp [e]⟩).elim

private theorem reach_seen : (fuel : Nat) → (todo seen : List Name) → ∀ f ∈ seen,
    f ∈ RC.reachClosures m fuel todo seen
  | 0, _, _, _, h => h
  | fuel+1, todo, seen, f, h => by
    unfold RC.reachClosures
    dsimp only
    split
    · exact h
    · exact reach_seen fuel _ _ f (List.mem_append_right _ h)

private theorem reach_all (seeds : List Name) :
    Closed m (RC.reachClosures m (m.program.decls.size+1) seeds seeds) :=
  reach_closed _ _ _ ⟨fun _ h => h,fun _ h => .inl h⟩
    (.inl (Nat.lt_succ_of_le (by
      have le := List.countP_le_length (p := fun d : Decl => !seeds.contains d.name)
        (l := m.program.decls.toList)
      simpa only [unseen,Array.length_toList] using le)))

/-- What a body can do: call or capture a listed declaration, and apply a value
only when every closure target is listed. -/
private def Allowed (m : Spec.Module) (names : List Name) : Option Name → Prop
  | some f => f ∈ names
  | none => ∀ f ∈ RC.capable m, f ∈ names

theorem entered_entry : entry ∈ entered m entry := by
  have here : entry ∈ RC.reachClosures m (m.program.decls.size+1) [entry] [entry] :=
    reach_seen _ _ _ entry (by simp)
  unfold entered RC.closureNames
  dsimp only
  split
  · exact reach_seen _ _ _ entry (by simp [List.mem_eraseDups,here])
  · exact here

private theorem entered_closed : ∀ f ∈ entered m entry, ∀ u ∈ RC.bodyUses m f,
    Allowed m (entered m entry) u := by
  intro f mem u use
  unfold entered RC.closureNames at mem ⊢
  dsimp only at mem ⊢
  split at mem
  next =>
    rename_i some_
    simp only [some_,↓reduceIte]
    cases u with
    | some g => exact reach_all _ f mem g use
    | none => exact fun g hg => reach_seen _ _ _ g (by simp [List.mem_eraseDups,hg])
  next =>
    rename_i none_
    simp only [none_,Bool.false_eq_true,↓reduceIte]
    cases u with
    | some g => exact reach_all _ f mem g use
    | none =>
      refine absurd ?_ none_
      simp only [Bool.false_or,RC.applies,List.any_eq_true]
      exact ⟨f,mem,by simpa using use⟩

/-! ## A run stays in the list -/

private def Fits (m : Spec.Module) (names : List Name) (k : Code) : Prop :=
  ∀ u ∈ RC.uses k, Allowed m names u

private inductive Joins (m : Spec.Module) (names : List Name) : List (FVarId × Join a) → Prop
  | nil : Joins m names []
  | cons {x j rest} : Fits m names j.decl.value → Joins m names j.joins → Joins m names rest →
      Joins m names ((x,j) :: rest)

private theorem Joins.lookup {names : List Name} {x : FVarId} {j : Join a} :
    {js : List (FVarId × Join a)} → Joins m names js → js.lookup x = some j →
    Fits m names j.decl.value ∧ Joins m names j.joins
  | _, .nil, h => by simp at h
  | _, .cons (x:=y) code own rest, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨code,own⟩
    · exact rest.lookup h

private def ControlIn (m : Spec.Module) (names : List Name) : Control a → Prop
  | .initialize rest e _ => rest = [] ∧ e ∈ names
  | .call f _ => f ∈ names
  | .apply .. => Allowed m names none
  | .code s k => Fits m names k ∧ Joins m names s.joins
  | .ret .. => True

private def FrameIn (m : Spec.Module) (names : List Name) : Frame a → Prop
  | .bind s _ _ k => Fits m names k ∧ Joins m names s.joins
  | .apply _ => Allowed m names none
  | .init .. => False
  | .cache _ => True

private def Within (m : Spec.Module) (names : List Name) (s : State a) : Prop :=
  ControlIn m names s.control ∧ ∀ f ∈ s.frames, FrameIn m names f

variable {names : List Name} {p : ExclusivityPolicy a} {o : ExternalOracle a}

private theorem capable_of {f : Name} {d : Decl} (found : m.program.findDecl? f = some d)
    (abi : boxedABI d = true) (flag : (m.metaOf f).boxedABI = true) : f ∈ RC.capable m := by
  have name : d.name = f := by simpa using Array.find?_some found
  simp only [RC.capable,List.mem_map,List.mem_filter,Array.mem_toList_iff,Bool.and_eq_true]
  exact ⟨d,⟨Array.mem_of_find?_eq_some found,abi,name ▸ flag⟩,name⟩

private theorem uses_alt : {alts : List (LCNF.Alt .impure)} → {alt : LCNF.Alt .impure} →
    alt ∈ alts → ∀ u ∈ RC.uses alt.getCode, u ∈ RC.armUses alts
  | [], _, h, _, _ => by simp at h
  | b :: rest, alt, h, u, hu => by
    unfold RC.armUses
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ hu
    · exact List.mem_append_right _ (uses_alt h u hu)

private theorem let_within {st next : State a} {s : Scope a} {d : LCNF.LetDecl .impure} {k : Code}
    (code : Fits m names (.let d k)) (joins : Joins m names s.joins)
    (saved : ∀ f ∈ st.frames, FrameIn m names f)
    (run : evalLet m p st s d k = .ok next) : Within m names next := by
  have tail : Fits m names k := by
    intro u hu
    refine code u ?_
    unfold RC.uses
    cases d.value <;> simp [hu]
  unfold evalLet at run
  obtain ⟨t,_,run⟩ := bind_ok run
  cases e : d.value <;> simp only [e] at run
  case fap f xs _ =>
    obtain ⟨vs,_,run⟩ := bind_ok run
    cases run
    refine ⟨code (some f) (by unfold RC.uses; simp [e]),?_⟩
    intro fr h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨tail,joins⟩
    · exact saved fr h
  case fvar x xs =>
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    refine ⟨code none (by unfold RC.uses; simp [e]),?_⟩
    intro fr h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨tail,joins⟩
    · exact saved fr h
  all_goals
    repeat' first
      | contradiction
      | split at run
      | obtain ⟨_,_,run⟩ := bind_ok run
    all_goals cases run; exact ⟨⟨tail,joins⟩,saved⟩

private theorem code_within {st next : State a} {s : Scope a} {k : Code}
    (code : Fits m names k) (joins : Joins m names s.joins)
    (saved : ∀ f ∈ st.frames, FrameIn m names f)
    (run : runCode m p st s k = .ok next) : Within m names next := by
  unfold runCode at run
  cases k <;> dsimp only at run
  case «let» d k => exact let_within code joins saved run
  case jp d k =>
    cases run
    refine ⟨⟨fun u hu => code u ?_,.cons (fun u hu => code u ?_) joins joins⟩,saved⟩
    · unfold RC.uses; exact List.mem_append_right _ hu
    · unfold RC.uses; exact List.mem_append_left _ hu
  case jmp j args =>
    obtain ⟨jc,look,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run
    exact ⟨joins.lookup (need_ok look),saved⟩
  case cases cs =>
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨alt,found,run⟩ := bind_ok run
    have mem : alt ∈ cs.alts.toList := by simpa using Array.mem_of_find?_eq_some (need_ok found)
    have fits : Fits m names alt.getCode := fun u hu => code u (by
      unfold RC.uses; exact uses_alt mem u hu)
    repeat' first
      | contradiction
      | split at run
      | obtain ⟨_,_,run⟩ := bind_ok run
    all_goals cases run; exact ⟨⟨fits,joins⟩,saved⟩
  case «return» x =>
    repeat' first
      | contradiction
      | split at run
      | obtain ⟨_,_,run⟩ := bind_ok run
    all_goals cases run; exact ⟨trivial,saved⟩
  case unreach => contradiction
  case «fun» => contradiction
  all_goals
    rename_i k _
    have tail : Fits m names k := fun u hu => code u (by unfold RC.uses; exact hu)
    repeat' first
      | contradiction
      | split at run
      | obtain ⟨_,_,run⟩ := bind_ok run
    all_goals cases run; exact ⟨⟨tail,joins⟩,saved⟩

private theorem invoke_within {st next : State a} {f : Name} {xs : Array (Value a)}
    (closed : ∀ f ∈ names, ∀ u ∈ RC.bodyUses m f, Allowed m names u) (mem : f ∈ names)
    (saved : ∀ f ∈ st.frames, FrameIn m names f)
    (run : invoke m o st f xs = .ok next) : Within m names next := by
  unfold invoke at run
  obtain ⟨d,found,run⟩ := bind_ok run
  have body : ∀ k, d.value = .code k → Fits m names k := by
    intro k e u hu
    refine closed f mem u ?_
    obtain ⟨sig,v,i⟩ := d
    cases e
    simpa [RC.bodyUses,need_ok found] using hu
  have more : ∀ fr ∈ Frame.cache (a := a) f :: st.frames, FrameIn m names fr := by
    intro fr h
    rcases List.mem_cons.mp h with rfl | h
    · trivial
    · exact saved fr h
  repeat' first
    | contradiction
    | split at run
    | obtain ⟨_,_,run⟩ := bind_ok run
  all_goals cases run
  all_goals first
    | exact ⟨trivial,saved⟩
    | exact ⟨trivial,more⟩
    | exact ⟨⟨body _ (by assumption),.nil⟩,saved⟩
    | exact ⟨⟨body _ (by assumption),.nil⟩,more⟩

private theorem step_within {s next : State a}
    (closed : ∀ f ∈ names, ∀ u ∈ RC.bodyUses m f, Allowed m names u)
    (now : Within m names s) (act : step m p o s = .inr next) : Within m names next := by
  have run : advance m p o s = .ok (.inr next) := by
    unfold step at act
    split at act <;> cases act; assumption
  obtain ⟨ctrl,saved⟩ := now
  unfold advance at run
  cases e : s.control <;> simp only [e] at run ctrl
  case «initialize» ns f xs =>
    obtain ⟨rfl,mem⟩ := ctrl
    cases run
    exact ⟨mem,saved⟩
  case call f xs =>
    obtain ⟨_,run,done⟩ := bind_ok run
    cases done
    exact invoke_within closed ctrl saved run
  case apply v xs =>
    obtain ⟨_,run,done⟩ := bind_ok run
    cases done
    obtain ⟨_,f,_,_,d,_,found,abi,flag,_,_,_,out⟩ := applyClosure_outcome run
    rcases out with ⟨_,_,c,fr⟩ | ⟨_,c,fr⟩
    · exact ⟨by rw [c]; trivial,by rw [fr]; exact saved⟩
    · refine ⟨?_,?_⟩
      · rw [c]
        exact ctrl f (capable_of found abi flag)
      · rw [fr]
        split
        · intro x h
          rcases List.mem_cons.mp h with rfl | h
          · exact ctrl
          · exact saved x h
        · exact saved
  case code sc k =>
    obtain ⟨_,run,done⟩ := bind_ok run
    cases done
    exact code_within ctrl.1 ctrl.2 saved run
  case ret v mode =>
    split at run
    next frame frames es =>
      have rest : ∀ f ∈ frames, FrameIn m names f :=
        fun f h => saved f (by rw [es]; exact List.mem_cons_of_mem _ h)
      have top := saved frame (by rw [es]; exact List.mem_cons_self)
      cases frame <;> dsimp only at run
      case bind sc x t k =>
        obtain ⟨_,run,done⟩ := bind_ok run
        cases done
        obtain ⟨_,_,run⟩ := bind_ok run
        cases run
        exact ⟨top,rest⟩
      case apply xs => cases run; exact ⟨top,rest⟩
      case init => exact top.elim
      all_goals
        obtain ⟨_,_,run⟩ := bind_ok run
        cases run
        exact ⟨trivial,rest⟩
    next =>
      obtain ⟨_,_,run⟩ := bind_ok run
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run

private theorem run_within {xs : Array (Value a)} {rt : Runtime a} (init : m.initOrder = []) :
    ∀ n s, atTime m p o (Spec.start m entry xs rt) n = .inr s → Within m (entered m entry) s
  | 0, s, e => by
    cases e
    exact ⟨⟨init,entered_entry⟩,by simp [Spec.start]⟩
  | n+1, s, e => by
    unfold atTime at e
    split at e
    · contradiction
    next prev h => exact step_within entered_closed (run_within init n prev h) e

/-- Every declaration that a run from the entry calls is in the list. This holds
for every module without an initialization order, accepted or not. The host may
hold closures: an application enters only a closure target. -/
theorem call_entered {xs : Array (Value a)} {rt : Runtime a} (init : m.initOrder = []) {n : Nat}
    {f : Name} {vs : Array (Value a)} {fr : List (Frame a)} {now : Runtime a}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.call f vs,fr,now⟩) :
    f ∈ entered m entry :=
  (run_within init n _ at_).1

/-- As `call_entered`, for a direct call that the run is about to make. -/
theorem direct_entered {xs : Array (Value a)} {rt : Runtime a} (init : m.initOrder = []) {n : Nat}
    {f : Name} {ys : Array Arg} {sc : Scope a} {e : LCNF.LetDecl .impure} {k : Code}
    {fr : List (Frame a)} {now : Runtime a}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.code sc (.let e k),fr,now⟩)
    (value : e.value = .fap f ys) : f ∈ entered m entry :=
  (run_within init n _ at_).1.1 (some f) (by unfold RC.uses; simp [value])

/-- As `call_entered`, for a closure that the run is about to apply. -/
theorem applied_entered {xs : Array (Value a)} {rt : Runtime a} (init : m.initOrder = []) {n : Nat}
    {f : Name} {v : Value a} {vs : Array (Value a)} {fr : List (Frame a)} {now : Runtime a} {d : Decl}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.apply v vs,fr,now⟩)
    (found : m.program.findDecl? f = some d) (abi : boxedABI d = true)
    (flag : (m.metaOf f).boxedABI = true) : f ∈ entered m entry :=
  (run_within init n _ at_).1 f (capable_of found abi flag)

/-- A run of a module that passes the test calls no declaration with a refined
parameter. -/
theorem called_unrefined {xs : Array (Value a)} {rt : Runtime a} (init : m.initOrder = [])
    (ok : unrefined m entry = true) {n : Nat} {f : Name} {vs : Array (Value a)}
    {fr : List (Frame a)} {now : Runtime a} {d : Decl}
    (at_ : atTime m p o (Spec.start m entry xs rt) n = .inr ⟨.call f vs,fr,now⟩)
    (found : m.program.findDecl? f = some d) :
    ∀ q ∈ d.params, Fir.Wasm.erasedOnlyParameter m.program d q = false :=
  unrefined_param ok (call_entered init at_) found

end Fir.Compiler.Unrefined
