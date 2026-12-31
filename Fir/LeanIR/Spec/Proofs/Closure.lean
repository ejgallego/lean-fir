module

public import Fir.LeanIR.Spec.Proofs.OpenCells

/-! Application of a closure, at the level of the machine. The shape is what
erased code cannot promise about the applied cell and the arguments. With the
shape and the ownership invariant, the application makes progress. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {base : List Location} {rt : Runtime a} {γ : Locals a}
  {fr : List (Frame a)} {policy : ExclusivityPolicy a} {oracle : ExternalOracle a}
  {fn : Value a} {xs : Array (Value a)} {o : OpenSlots}

/-- Everything that `applyClosure` asks of the closure and of the arguments,
apart from counts and liveness of the captures. -/
def ApplyShape (m : Module) (h : Heap a) (fn : Value a) (xs : Array (Value a)) : Prop :=
  ∃ i c f arity fixed d env, fn = .object (.heap i) ∧ h[i]? = some c ∧ c.live = true ∧
    c.object = .closure f arity fixed ∧ m.program.findDecl? f = some d ∧
    bindParams [] (d.params.extract 0 (fixed ++ xs).size) ((fixed ++ xs).extract 0 arity) = .ok env

/-- A continuing application has the shape. -/
theorem applyClosure_shape {st next : State a}
    (run : applyClosure m st fn xs = .ok next) : ApplyShape m st.rt.heap fn xs := by
  unfold applyClosure at run
  obtain ⟨i,hi,run⟩ := bind_ok run
  obtain ⟨c,hc,run⟩ := bind_ok run
  obtain ⟨old,lc⟩ := live_ok hc
  split at run
  next f arity fixed obj =>
    obtain ⟨d,hd,run⟩ := bind_ok run
    obtain ⟨_,_,run⟩ := bind_ok run
    obtain ⟨env,bound,_⟩ := bind_ok run
    have ptr := need_ok hi
    cases fn with
    | erased | scalar => cases ptr
    | object ref =>
      cases ref with
      | tagged => cases ptr
      | heap l =>
        simp [Value.loc?] at ptr
        subst l
        exact ⟨i,c,f,arity,fixed,d,env,rfl,old,lc,obj,need_ok hd,bound⟩
  · contradiction

/-- Without the shape the machine does not continue. -/
theorem ApplyShape.stop {st : State a} (at_ : st.control = .apply fn xs)
    (none : ¬ ApplyShape m st.rt.heap fn xs) (next : State a) :
    step m policy oracle st ≠ .inr next := by
  intro run
  unfold step at run
  split at run
  next result act =>
    cases run
    simp only [advance,at_] at act
    obtain ⟨_,app,rest⟩ := bind_ok act
    exact none (applyClosure_shape app)
  · cases run
  · cases run

/-! ## Roots of pending arguments -/

theorem Roots.add_shares (r : Roots) (v : Value a) : (r.add v).shares = pay r.shares v := by
  funext i
  cases e : v.loc? with
  | none => simp [Roots.add,e,pay]
  | some j =>
    by_cases eq : j = i
    · subst j; simp [Roots.add,e,pay,Roots.shares]
    · simp [Roots.add,e,pay,Roots.shares,eq]

theorem pay_give (r : Shares) (v : Value a) (vs : List (Value a)) :
    give (pay r v) vs = pay (give r vs) v := by
  funext j; simp [give,pay]; omega

theorem Roots.fold_shares (vs : List (Value a)) (r : Roots) :
    (vs.foldl (fun acc v => acc.add v) r).shares = give r.shares vs := by
  induction vs generalizing r with
  | nil => simp
  | cons v vs ih => rw [List.foldl_cons,ih,Roots.add_shares,give_cons,pay_give]

theorem Roots.fold_borrowed (vs : List (Value a)) (r : Roots) :
    (vs.foldl (fun acc v => acc.add v) r).borrowed = r.borrowed := by
  induction vs generalizing r with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    cases e : v.loc? <;> simp [Roots.add,e]

/-- Owned parameters take their arguments as pending arguments do. -/
theorem Roots.fold_owned (ps : List Param) (vs : List (Value a)) (r : Roots)
    (owned : ∀ p ∈ ps, p.borrow = false) (len : ps.length = vs.length) :
    (ps.zip vs).foldl (fun acc (q : Param × Value a) => acc.add q.2 q.1.borrow) r =
      vs.foldl (fun acc v => acc.add v) r := by
  induction ps generalizing vs r with
  | nil => cases vs <;> simp_all
  | cons p ps ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      simp only [List.zip_cons_cons,List.foldl_cons]
      rw [owned p List.mem_cons_self]
      exact ih vs _ (fun q mem => owned q (List.mem_cons_of_mem _ mem)) (by simpa using len)

theorem boxedABI_owned {d : Decl} (abi : boxedABI d = true) : ∀ p ∈ d.params.toList, p.borrow = false := by
  intro p mem
  have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp abi).1).2
  have one := (Bool.and_eq_true_iff.mp
    (Array.all_eq_true_iff_forall_mem.mp all p (by simpa using mem))).1
  simpa using one

/-- A call of a closure target takes every argument as an owned share. -/
theorem Roots.arguments_boxed {f : Name} {d : Decl} {vs : Array (Value a)} (r : Roots)
    (find : m.program.findDecl? f = some d) (abi : boxedABI d = true)
    (size : d.params.size = vs.size) :
    (r.arguments m f vs).borrowed = r.borrowed ∧
      (r.arguments m f vs).shares = give r.shares vs.toList := by
  have eq : r.arguments m f vs = vs.toList.foldl (fun acc v => acc.add v) r := by
    simp only [Roots.arguments,find]
    rw [← Array.foldl_toList,Array.toList_zip]
    exact Roots.fold_owned _ _ _ (boxedABI_owned abi) (by simpa using size)
  rw [eq]
  exact ⟨Roots.fold_borrowed _ _,Roots.fold_shares _ _⟩

private theorem add_split {α : Type} (f : α → Value a × Bool) (ys : List α) :
    ∃ A B : List Location, ∀ r : Roots,
      ys.foldl (fun acc y => acc.add (f y).1 (f y).2) r = ⟨A ++ r.owned,B ++ r.borrowed⟩ := by
  induction ys with
  | nil => exact ⟨[],[],fun r => rfl⟩
  | cons y ys ih =>
    obtain ⟨A,B,ih⟩ := ih
    cases e : (f y).1.loc? with
    | none => exact ⟨A,B,fun r => by rw [List.foldl_cons,ih]; simp [Roots.add,e]⟩
    | some l =>
      cases b : (f y).2
      · exact ⟨A ++ [l],B,fun r => by rw [List.foldl_cons,ih]; simp [Roots.add,e,b]⟩
      · exact ⟨A,B ++ [l],fun r => by rw [List.foldl_cons,ih]; simp [Roots.add,e,b]⟩

/-- Frames add roots in front of the lexical ones and never read them. -/
theorem savedRoots_split (m : Module) (fr : List (Frame a)) :
    ∃ A B : List Location, ∀ r : Roots,
      savedRoots m fr r = ⟨A ++ r.owned,B ++ r.borrowed⟩ := by
  induction fr with
  | nil => exact ⟨[],[],fun r => rfl⟩
  | cons frame fr ih =>
    obtain ⟨A,B,ih⟩ := ih
    have one : ∃ A' B' : List Location, ∀ r : Roots,
        savedRoots m (frame :: fr) r = savedRoots m fr ⟨A' ++ r.owned,B' ++ r.borrowed⟩ := by
      cases frame with
      | bind | cache => exact ⟨[],[],fun r => rfl⟩
      | apply ys =>
        obtain ⟨A',B',eq⟩ := add_split (fun v : Value a => (v,false)) ys.toList
        refine ⟨A',B',fun r => ?_⟩
        rw [← eq r,Array.foldl_toList]; rfl
      | init _ _ _ f ys =>
        cases find : m.program.findDecl? f with
        | none =>
          obtain ⟨A',B',eq⟩ := add_split (fun v : Value a => (v,false)) ys.toList
          refine ⟨A',B',fun r => ?_⟩
          rw [← eq r,Array.foldl_toList]
          simp [savedRoots,Roots.arguments,find]
        | some d =>
          obtain ⟨A',B',eq⟩ := add_split (fun q : Param × Value a => (q.2,q.1.borrow))
            (d.params.zip ys).toList
          refine ⟨A',B',fun r => ?_⟩
          rw [← eq r,Array.foldl_toList]
          simp [savedRoots,Roots.arguments,find]
    obtain ⟨A',B',one⟩ := one
    exact ⟨A ++ A',B ++ B',fun r => by rw [one,ih]; simp⟩

/-- A frame of pending arguments adds their shares and no loan. -/
theorem savedRoots_apply (m : Module) (fr : List (Frame a)) (ys : Array (Value a)) (r : Roots) :
    (savedRoots m (.apply ys :: fr) r).borrowed = (savedRoots m fr r).borrowed ∧
      (savedRoots m (.apply ys :: fr) r).shares = give (savedRoots m fr r).shares ys.toList := by
  obtain ⟨A,B,split⟩ := savedRoots_split m fr
  have eq : savedRoots m (.apply ys :: fr) r =
      savedRoots m fr (ys.toList.foldl (fun acc v => acc.add v) r) := by
    rw [Array.foldl_toList]; rfl
  rw [eq,split,split]
  refine ⟨by dsimp only; rw [Roots.fold_borrowed],?_⟩
  funext i
  have h := congrFun (Roots.fold_shares ys.toList r) i
  simp only [Roots.shares,give] at h ⊢
  rw [List.count_append,List.count_append,h]; omega

/-! ## The step -/

theorem retains_liveAt {h k : Heap a} {v : Value a} {n : Nat} {check : Bool} {l : Nat}
    (run : retains h v n check = .ok k) (lv : LiveAt h l) : LiveAt k l := by
  unfold retains at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases v with
  | scalar => cases run
  | erased =>
    obtain ⟨_,_,run⟩ := bind_ok run
    cases run; exact lv
  | object ref =>
    cases ref with
    | tagged =>
      obtain ⟨_,_,run⟩ := bind_ok run
      cases run; exact lv
    | heap j =>
      obtain ⟨c,hc,run⟩ := bind_ok run
      cases run
      obtain ⟨old,lc⟩ := live_ok hc
      obtain ⟨d,cell,ld⟩ := lv
      unfold LiveAt
      rw [Array.getElem?_setIfInBounds]
      by_cases eq : j = l
      · subst j
        rw [ite_eq_left rfl,ite_eq_left (Array.getElem?_eq_some_iff.mp old).choose]
        refine ⟨_,rfl,?_⟩
        unfold HeapCell.retain
        split
        · exact lc
        · split <;> exact lc
      · rw [ite_eq_right eq]; exact ⟨d,cell,ld⟩

/-- Retaining live object words cannot fail. -/
theorem retainMany_progress {h : Heap a} {vs : List (Value a)}
    (each : ∀ v ∈ vs, v.matchesType .tobject = true ∧ ∀ l, pointsTo v l → LiveAt h l) :
    ∃ k, vs.foldlM (fun h x => retains h x) h = .ok k := by
  induction vs generalizing h with
  | nil => exact ⟨h,rfl⟩
  | cons v vs ih =>
    obtain ⟨repr,lv⟩ := each v List.mem_cons_self
    have one : ∃ k, retains h v = .ok k := by
      cases v with
      | scalar => contradiction
      | erased => exact ⟨h,rfl⟩
      | object ref =>
        cases ref with
        | tagged => exact ⟨h,rfl⟩
        | heap l =>
          obtain ⟨c,cell,lc⟩ := lv l rfl
          exact ⟨_,by simp [retains,ensure,live_of cell lc,bind,Except.bind]; rfl⟩
    obtain ⟨k,act⟩ := one
    obtain ⟨t,rest⟩ := ih (h := k) fun w mem =>
      ⟨(each w (List.mem_cons_of_mem _ mem)).1,
        fun l pt => retains_liveAt act ((each w (List.mem_cons_of_mem _ mem)).2 l pt)⟩
    exact ⟨t,by rw [List.foldlM_cons,act]; exact rest⟩

theorem ReferenceFields.sub {h k : Heap a} (refs : ReferenceFields h) (sg : Subgraph h k) :
    ReferenceFields k := by
  intro i d cell ld x mem
  obtain ⟨c,old,lc,obj,_⟩ := sg.back i d cell ld
  rw [obj] at mem
  exact refs i c old lc x mem

/-- The three outcomes of an application whose guards hold. -/
theorem applyClosure_run {st : State a} {i : Nat} {c : HeapCell a} {f : Name} {arity : Nat}
    {fixed : Array (Value a)} {d : Decl} {env : Env a} {h : Heap a}
    (old : st.rt.heap[i]? = some c) (lc : c.live = true)
    (obj : c.object = .closure f arity fixed) (find : m.program.findDecl? f = some d)
    (ne : xs.isEmpty = false) (flag : (m.metaOf f).boxedABI = true) (abi : boxedABI d = true)
    (arityEq : arity = d.params.size) (under : fixed.size < arity)
    (bound : bindParams [] (d.params.extract 0 (fixed ++ xs).size)
      ((fixed ++ xs).extract 0 arity) = .ok env)
    (consume : (if c.exclusive then
        (pure (st.rt.heap.setIfInBounds i { c with live := false, rc := 0 }) : Exec (Heap a))
      else do
        let h ← fixed.foldlM (fun h x => retains h x) st.rt.heap
        release h (.object (.heap i))) = .ok h) :
    ∃ next, applyClosure m st (.object (.heap i)) xs = .ok next ∧
      (((fixed ++ xs).size < arity ∧ next = { st with
          control := .ret (.object (.heap h.size)),
          rt.heap := h.push { object := .closure f arity (fixed ++ xs) } }) ∨
       ((fixed ++ xs).size = arity ∧ next = { st with
          control := .call f ((fixed ++ xs).extract 0 arity), rt.heap := h }) ∨
       (arity < (fixed ++ xs).size ∧ next = { st with
          control := .call f ((fixed ++ xs).extract 0 arity),
          frames := .apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: st.frames,
          rt.heap := h })) := by
  have guard : (!xs.isEmpty && (m.metaOf f).boxedABI && boxedABI d &&
      d.params.size == arity && decide (fixed.size < arity)) = true := by
    simp [ne,flag,abi,arityEq]
    omega
  unfold applyClosure
  simp only [Value.loc?,need,live_of old lc,bind,Except.bind]
  split
  next f' arity' fixed' obj' =>
    rw [obj] at obj'
    cases obj'
    simp only [find,ensure,guard,bound,↓reduceIte]
    by_cases ex : c.exclusive = true
    · rw [ite_eq_left ex] at consume
      cases consume
      simp only [ex,↓reduceIte,pure,Except.pure,alloc]
      by_cases lt : (fixed ++ xs).size < arity
      · exact ⟨_,by rw [ite_eq_left lt],.inl ⟨lt,rfl⟩⟩
      · by_cases gt : arity < (fixed ++ xs).size
        · exact ⟨_,by rw [ite_eq_right lt,ite_eq_left gt],.inr (.inr ⟨gt,rfl⟩)⟩
        · exact ⟨_,by rw [ite_eq_right lt,ite_eq_right gt],.inr (.inl ⟨by omega,rfl⟩)⟩
    · rw [ite_eq_right ex] at consume
      obtain ⟨k,inc,dec⟩ := bind_ok consume
      simp only [ex,Bool.false_eq_true,↓reduceIte,inc,dec,pure,Except.pure,alloc]
      by_cases lt : (fixed ++ xs).size < arity
      · exact ⟨_,by rw [ite_eq_left lt],.inl ⟨lt,rfl⟩⟩
      · by_cases gt : arity < (fixed ++ xs).size
        · exact ⟨_,by rw [ite_eq_right lt,ite_eq_left gt],.inr (.inr ⟨gt,rfl⟩)⟩
        · exact ⟨_,by rw [ite_eq_right lt,ite_eq_right gt],.inr (.inl ⟨by omega,rfl⟩)⟩
  next none => exact (none f arity fixed obj).elim

/-- An application with the shape makes progress. The cut does not change:
closure and arguments belong to the control, the captures to the cell. The
loans of the saved frames must start at an owner there, because the applied
cell may die. -/
theorem apply_progress (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (ok : Owned m ⟨.apply fn xs,fr,rt⟩ γ o base) (ne : xs.isEmpty = false)
    (shape : ApplyShape m rt.heap fn xs) (refs : ReferenceFields rt.heap)
    (backed : ∀ i ∈ (savedRoots m fr (locals γ base)).borrowed,
      CallerOwned rt.heap o (savedRoots m fr (locals γ base)) i)
    (keep : Reserved o (savedRoots m fr (locals γ base)).shares) :
    Progress m base policy oracle ⟨.apply fn xs,fr,rt⟩ γ γ o o := by
  obtain ⟨i,c,f,arity,fixed,d,env,rfl,old,lc,obj,find,bound⟩ := shape
  have cwf := (ok.heap.coherent i c old lc).1
  rw [obj] at cwf
  obtain ⟨d',find',abi,flag,arityEq,under,_⟩ := cwf
  cases find.symm.trans find'
  generalize sv : savedRoots m fr (locals γ base) = S at backed keep
  have rootsEq : (State.roots ⟨.apply (.object (.heap i)) xs,fr,rt⟩ m (locals γ base)).shares =
      pay (give S.shares xs.toList) (.object (.heap i) : Value a) := by
    simp only [State.roots,sv]
    rw [← Array.foldl_toList,Roots.fold_shares,Roots.add_shares,pay_give]
  have pre : Maintained m rt.heap o
      (pay (give S.shares xs.toList) (.object (.heap i) : Value a)) :=
    rootsEq ▸ ok.heap.maintained
  /- The control has no reference to an open object, and its captures have none. -/
  have perms := ok.heap.permissions
  have single {j n} (opened : o j n) : S.shares j = 1 ∧ hits xs.toList j = 0 ∧ i ≠ j := by
    have one : (State.roots ⟨.apply (.object (.heap i)) xs,fr,rt⟩ m (locals γ base)).shares j = 1 :=
      (perms.openSlot j n opened).1
    have pos : 0 < S.shares j := keep j (fun shut => by simp [shut n] at opened)
    rw [rootsEq] at one
    simp only [pay,give,Value.loc?,Option.some.injEq] at one
    split at one
    · omega
    · next ne => exact ⟨by omega,by omega,ne⟩
  have shut : Closed o i := fun n => Bool.eq_false_iff.mpr fun opened => (single opened).2.2 rfl
  have capture : ∀ v ∈ fixed, ∀ j n, o j n → v.loc? ≠ some j := by
    intro v mem j n opened pt
    obtain ⟨b,at_⟩ := Array.mem_iff_getElem?.mp mem
    have some := edge_count old lc (by rw [obj]; exact at_) (shut b) pt
    exact Nat.lt_irrefl 0 ((perms.openSlot j n opened).2.1 ▸ some)
  have old_inside {j n} (opened : o j n) : j < rt.heap.size := by
    obtain ⟨_,e,_⟩ := pre.account.liveAt (i := j) (Nat.add_pos_left (by
      have := (single opened).1
      simp only [pay,give]; omega) _)
    exact (Array.getElem?_eq_some_iff.mp e).choose
  have passed : ∀ v ∈ fixed ++ xs, ∀ j n, o j n → v.loc? ≠ some j := by
    intro v mem j n opened pt
    rcases Array.mem_append.mp mem with mem | mem
    · exact capture v mem j n opened pt
    · have none := (single opened).2.1
      simp only [hits,List.countP_eq_zero] at none
      exact none v (by simpa using mem) (by simp [pt])
  have extracted {v : Value a} {p q : Nat} (mem : v ∈ (fixed ++ xs).extract p q) : v ∈ fixed ++ xs := by
    obtain ⟨b,at_,rfl⟩ := Array.mem_iff_getElem.mp mem
    rw [Array.getElem_extract]; exact Array.getElem_mem _
  have silent (vs : List (Value a)) (sub : ∀ v ∈ vs, v ∈ fixed ++ xs) {j n} (opened : o j n) : hits vs j = 0 := by
    simp only [hits,List.countP_eq_zero]
    intro v mem pt
    exact passed v (sub v mem) j n opened (by simpa using pt)
  have fields : c.object.fields = fixed := by rw [obj]; rfl
  have consume : ∃ h, (if c.exclusive then
        (pure (rt.heap.setIfInBounds i { c with live := false, rc := 0 }) : Exec (Heap a))
      else do
        let h ← fixed.foldlM (fun h x => retains h x) rt.heap
        release h (.object (.heap i))) = .ok h ∧ OpenCells h o ∧
      (∀ j n, o j n → j < h.size) ∧ Steady rt.heap h ∧ SameFields rt.heap h := by
    by_cases ex : c.exclusive = true
    · refine ⟨_,by rw [ite_eq_left ex]; rfl,?_,fun j n opened => by
        rw [Array.size_setIfInBounds]; exact old_inside opened,Steady.set old (by
          simp only [HeapCell.exclusive,Bool.and_eq_true,Bool.not_eq_true'] at ex
          simp [ex.1.1.2,ex.1.2]) (by simp),.setSame (d := {c with live := false, rc := 0}) old rfl⟩
      have loose : c.persistent = false := by
        simp only [HeapCell.exclusive,Bool.and_eq_true,Bool.not_eq_true'] at ex; exact ex.1.1.2
      refine perms.cells.shrink (Subgraph.set old lc (by simp [loose]) (by simp)) ?_
      exact fun _ _ _ d e f => Thaws.set (d := { c with live := false, rc := 0 }) old (fun h => h) _ d e f
    · rw [ite_eq_right ex]
      obtain ⟨rank,edges⟩ := ok.heap.graph
      obtain ⟨k,inc⟩ := retainMany_progress (h := rt.heap) (vs := fixed.toList) fun v mem => by
        refine ⟨refs i c old lc v (fields ▸ mem),fun l pt => ?_⟩
        obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
        rw [Array.getElem?_toList] at at_
        obtain ⟨e,cell,le,_⟩ := edges i c j v l old lc (fields ▸ at_) (shut j) pt
        exact ⟨e,cell,le⟩
      have sg : Subgraph rt.heap k :=
        fold_ok (xs := fixed) (P := Subgraph rt.heap)
          (fun _ _ _ prev act => prev.trans (Subgraph.retain_run act)) (.refl _)
          (by rw [← Array.foldlM_toList]; exact inc)
      obtain ⟨_,firm,same⟩ := fold_ok (xs := fixed)
        (P := fun g => Subgraph rt.heap g ∧ Steady rt.heap g ∧ SameFields rt.heap g)
        (fun _ _ _ prev act => ⟨prev.1.trans (Subgraph.retain_run act),
          prev.2.1.trans (Subgraph.retain_run act) (retained_cell act).1,prev.2.2.trans (.retain_run act)⟩)
        ⟨.refl _,.refl _,.refl _⟩ (by rw [← Array.foldlM_toList]; exact inc)
      have acc := pre.account.retainMany inc
      rw [pay_give] at acc
      have post : Maintained m k o
          (pay (give (give S.shares xs.toList) fixed.toList) (.object (.heap i) : Value a)) :=
        ⟨acc,sg.forest pre.forest⟩
      obtain ⟨h,dec⟩ := post.release_progress keep.give.give (refs.sub sg) rfl
      refine ⟨h,by rw [← Array.foldlM_toList,inc]; exact dec,
        (perms.cells.retainMany inc fun v mem => capture v (by simpa using mem)).release dec,fun j n opened => ?_,
        firm.trans (Subgraph.release_run dec) (Steady.release_run dec),same.trans (.release_run dec)⟩
      have pos : 0 < give (give S.shares xs.toList) fixed.toList j := by
        have := (single opened).1
        simp only [give]; omega
      obtain ⟨_,e,_⟩ := (post.release keep.give.give dec).account.liveAt (Nat.add_pos_left pos _)
      exact (Array.getElem?_eq_some_iff.mp e).choose
  obtain ⟨h,consume,cells,within,firm,same⟩ := consume
  obtain ⟨next,run,outcome⟩ := applyClosure_run (st := ⟨.apply (.object (.heap i)) xs,fr,rt⟩)
    old lc obj find ne flag abi arityEq under bound consume
  have facts : Aligned γ next.control next.frames ∧
      (next.roots m (locals γ base)).shares = applicationShares S.shares fr next ∧
      (next.roots m (locals γ base)).borrowed = S.borrowed ∧
      ∀ j, S.shares j ≤ (next.roots m (locals γ base)).shares j := by
    have align := ok.aligned
    have argSize : d.params.size ≤ (fixed ++ xs).size →
        d.params.size = ((fixed ++ xs).extract 0 arity).size := by
      intro le; rw [Array.size_extract]; omega
    rcases outcome with ⟨lt,rfl⟩ | ⟨eq,rfl⟩ | ⟨gt,rfl⟩
    · refine ⟨align,?_,?_,?_⟩
      · simp only [State.roots,sv,applicationShares]
        exact Roots.add_shares _ _
      · simp only [State.roots,sv]; rfl
      · intro j
        simp only [State.roots,sv]
        rw [show (S.add (.object (.heap h.size) : Value a) (ResultMode.owned == .borrowed)) =
          S.add (.object (.heap h.size) : Value a) from rfl,Roots.add_shares]
        simp [pay]
    · obtain ⟨loans,shares⟩ := Roots.arguments_boxed (m := m) S find abi (argSize (by omega))
      refine ⟨align,?_,?_,?_⟩
      · simp only [State.roots,sv,applicationShares,Nat.lt_irrefl,↓reduceIte,List.append_nil]
        exact shares
      · simpa only [State.roots,sv] using loans
      · intro j
        simp only [State.roots,sv]
        rw [shares]; simp [give]
    · obtain ⟨keepLoans,more⟩ := savedRoots_apply m fr
        ((fixed ++ xs).extract arity (fixed ++ xs).size) (locals γ base)
      rw [sv] at keepLoans more
      obtain ⟨loans,shares⟩ := Roots.arguments_boxed (m := m)
        (savedRoots m (.apply ((fixed ++ xs).extract arity (fixed ++ xs).size) :: fr)
          (locals γ base)) find abi (argSize (by omega))
      refine ⟨?_,?_,?_,?_⟩
      · simpa [Aligned,bindings] using align
      · simp only [State.roots,applicationShares,List.length_cons,Nat.lt_add_one,↓reduceIte]
        rw [shares,more,give_append]
      · simp only [State.roots]
        rw [loans,keepLoans]
      · intro j
        simp only [State.roots]
        rw [shares,more]; simp [give]; omega
  obtain ⟨align,sEq,loans,mono⟩ := facts
  have post : Maintained m next.rt.heap o (next.roots m (locals γ base)).shares := by
    rw [sEq]
    exact (pre.applyClosure (st := ⟨.apply (.object (.heap i)) xs,fr,rt⟩) ok.heap.global keep run).1
  have count : ∀ j n, o j n → (next.roots m (locals γ base)).owned.count j = 1 := by
    intro j n opened
    change (next.roots m (locals γ base)).shares j = 1
    rw [sEq]
    have one := (single opened).1
    rcases outcome with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · have lt := within j n opened
      simp only [applicationShares,pay,Value.loc?,Option.some.injEq]
      rw [ite_eq_right (Nat.ne_of_gt lt),one]
    · have none := silent ((fixed ++ xs).extract 0 arity).toList (by
        intro v mem; exact extracted (Array.mem_toList_iff.mp mem)) opened
      simp only [applicationShares,Nat.lt_irrefl,↓reduceIte,List.append_nil,give]
      omega
    · have none := silent (((fixed ++ xs).extract 0 arity).toList ++
          ((fixed ++ xs).extract arity (fixed ++ xs).size).toList) (by
        intro v mem
        rcases List.mem_append.mp mem with mem | mem <;>
          exact extracted (Array.mem_toList_iff.mp mem)) opened
      simp only [applicationShares,List.length_cons,Nat.lt_add_one,↓reduceIte,give]
      omega
  have open' : OpenCells next.rt.heap o := by
    rcases outcome with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact cells.push within passed
    · exact cells
    · exact cells
  have firm : Steady rt.heap next.rt.heap := by
    rcases outcome with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact firm.grow same _
    · exact firm
    · exact firm
  refine progress_more (next := next) wf adm ok ?_ align ⟨rfl,S.shares,rootsEq,keep,sEq⟩
    (post.rightsOpen open' (fun j mem => ?_) count fun j mem n => Bool.eq_false_iff.mpr fun opened => ?_)
  · simp only [advance,run,bind,Except.bind]; rfl
  · rw [loans] at mem
    exact ((backed j mem).mono fun l own => List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr own) (mono l))).survives firm post
  · rw [loans] at mem
    refine (perms.openSlot j n opened).2.2.1 ?_
    simp only [State.roots,sv]
    rw [← Array.foldl_toList]
    rw [Roots.fold_borrowed]
    simpa [Roots.add,Value.loc?] using mem

end Fir.LeanIR.Spec
