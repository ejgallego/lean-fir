module

public import Fir.LeanIR.Spec.Ownership.Slot

/-! After `isShared` answers 0, the object has one share and its fields may move to other names. A binding with the role
`hollow js` holds the object while the fields `js` are out. It is no operand until each of them is filled. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}
  {F G : Cells a} {Φ : Facts} {Γ Δ : Context} {result t u : ImpureType} {k : Code} {x y : FVarId}
  {γ δ σ : Locals a} {base hold : List Location} {fr : List (Frame a)} {sc : Scope a} {rt : Runtime a} {h : Heap a}
  {v w : Value a} {s : State a} {c : Cut a} {i l : Location} {j : Nat} {js : List Nat} {d : HeapCell a}

def Unique (h : Heap a) (sc : Scope a) (x : FVarId) : Prop :=
  ∃ i c, sc.get x = .ok (.object (.heap i)) ∧ h[i]? = some c ∧ c.exclusive

/-- A body that starts with `x` exclusive. -/
def Excl (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (Γ : Context) (x : FVarId) (k : Code)
    (J : Sites := []) (Φ : Facts := []) : Prop :=
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Returns R m base fr σ result F →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (G : Cells a), Here J result Φ F base σ rt.heap sc Γ γ G →
      Unique rt.heap sc x → Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem Body.excl (tail : Body R m result Γ k J Φ) : Excl R m result Γ x k J Φ :=
  fun stack cont rt sc γ G here _ => tail stack cont rt sc γ G here

/-- A constructor that is still in the hands of its producer. -/
theorem Excl.fresh {lay : ConstructorLayout} (tail : Excl R m result Γ x k J Φ) :
    Initializing R m result J Γ x lay k Φ :=
  fun stack cont rt sc γ G here i c _ get old ex _ _ => tail stack cont rt sc γ G here ⟨i,c,get,old,ex⟩

theorem Excl.freshBuilt {lay : ConstructorLayout} (tail : Excl R m result Γ x k J (⟨x,.built x lay.numObjs⟩ :: Φ)) :
    Initializing R m result J Γ x lay k Φ := by
  intro base fr σ F hold stack cont rt sc γ G here i c b get old ex obj size
  have look : sc.env.lookup x = some (.object (.heap i)) := by
    unfold Scope.get need at get
    cases e : sc.env.lookup x <;> simp_all
  exact tail stack cont rt sc γ _ (here.built (n := lay.numObjs) old obj look (fun n mem => by cases mem; rw [obj]; exact congrArg ConstructorLayout.numObjs size)) ⟨i,c,get,old,ex⟩

theorem underPre (repr : Represented m s clo lax) (tail : Owned m s c.vars c.slots base → Ready R m base s c) :
    Ready R m base s c :=
  soonWith (withCheck_iff.mpr ⟨repr,fun pre p => ready_step (tail pre) pre p⟩)

/-! ### The checker facts of the code -/

theorem exclusive_heap (h : Heap a) (i : Location) : ∃ g c, g[i]? = some c ∧ c.exclusive ∧ SameFields h g := by
  by_cases lt : i < h.size
  · let c : HeapCell a := {h[i] with live := true, persistent := false, frozen := false, rc := 1}
    exact ⟨h.setIfInBounds i c,c,by simp [lt],rfl,.setSame (Array.getElem?_eq_getElem lt) rfl⟩
  · have ge : h.size ≤ i := Nat.not_lt.mp lt
    let c : HeapCell a := {object := .ctor {tag := 0, objectFields := #[], usizeFields := #[], scalarBytes := #[]}}
    refine ⟨h ++ Array.replicate (i + 1 - h.size) c,c,?_,rfl,fun j d old => ⟨d,?_,rfl,id⟩⟩
    · rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate,ite_eq_left (by omega)]
    · have := (Array.getElem?_eq_some_iff.mp old).choose
      rw [Array.getElem?_append_left this,old]

theorem Excl.represented {b : List Location} {low : Location → Prop} {t : List (Frame a)}
    (tail : Excl R m result Γ x k J Φ) (model : Models b Γ γ) (names : sc.env = env γ) (res : sc.result = some result)
    (js : Captured J sc.joins sc.env) (kept : Kept h G) (facts : Φ.Hold G low sc.env)
    (get : sc.get x = .ok (.object (.heap i))) : Represented m ⟨.code sc k,t,rt⟩ clo lax := by
  obtain ⟨g,c,old,ex,same⟩ := exclusive_heap h i
  let all := (env γ).filterMap (·.2.loc?)
  have stack : Stack m all [] ([] : Locals a) [] [] := ⟨rfl,fun _ => rfl,by simp,by simp [locals]⟩
  refine (tail stack (fun v rt _ _ => finish v rt) {rt with heap := g} sc γ G
    ⟨model.any,names,res,js,by simp,kept.move same,?_,?_⟩ ⟨i,c,get,old,ex⟩).represented
  · intro f mem
    obtain ⟨w,look,holds⟩ := facts f mem
    refine ⟨w,look,?_⟩
    revert holds
    cases f.origin with
    | frame =>
      intro _ i pt
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp look
      refine .own (List.mem_filterMap.mpr ⟨(f.name,w),?_,pt⟩)
      rw [← names,eq]; simp
    | _ => exact id
  · intro i mem
    rw [List.append_nil] at mem ⊢
    have base := envLoans γ all []
    refine .own ((ownedBelow γ [] all) i ?_ |> fun h => by simpa using h)
    exact envBorrowed γ i (base ▸ mem)

theorem get_iff : sc.get x = .ok v ↔ sc.env.lookup x = some v := by
  unfold Scope.get need
  cases sc.env.lookup x <;> simp

theorem Models.hollow (model : Models base Γ γ) (look : roleOf x Γ = some (t,.hollow js))
    (get : (env γ).lookup x = some v) (pt : pointsTo v l) : 0 < hollows γ l := by
  induction model with
  | nil => contradiction
  | @cons y w u q Γ γ ty grant model ih =>
    unfold hollows
    rw [List.countP_cons]
    by_cases eq : x = y
    · subst y
      simp only [roleOf,beq_self_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at look
      obtain ⟨rfl,rfl⟩ := look
      have : w = v := by simpa [env] using get
      subst w
      simp [show v.loc? = some l from pt]
    · simp only [roleOf,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,↓reduceIte] at look
      have := ih look ((lookup_ne eq).symm.trans get)
      unfold hollows at this; omega

/-! ### A change of roles before an instruction -/

theorem Stack.landing {μ ν : Locals a} (stack : Stack m base fr σ F hold)
    (perm : Permissions h (holes μ) (codeRoots m fr μ base)) (was : Maintained m h (holes μ) (codeRoots m fr μ base).shares)
    (shift : Shift h G hold base μ ν) (free : ∀ i j, holes ν i j → ¬ holes μ i j → i ∉ (locals ν base).borrowed)
    (maint : Maintained m h (holes ν) (codeRoots m fr ν base).shares) (kept : Kept h G)
    (loans : ∀ i ∈ (locals ν base).borrowed, Anchored G (locals ν base).owned (holes ν) i) :
    Permissions h (holes ν) (codeRoots m fr ν base) := by
  have loansOf : ∀ μ : Locals a, (codeRoots m fr μ base).borrowed = (locals μ base).borrowed := fun μ => by
    rw [codeRoots,stack.saved]
  refine maint.rightsBy (stack.lenderLive maint kept loans) fun i j op => ⟨?_,?_,?_⟩
  · have := holes_hollows op
    have := countLocals ν base i
    rw [codeRoots,stack.saved,List.count_append]; omega
  · by_cases old : holes μ i j
    · intro mem
      apply (perm.openSlot i j old).2.2.1
      rw [loansOf] at mem ⊢
      exact shift.loans i mem
    · rw [loansOf]; exact free i j op old
  · rcases shift.fresh i j op with old | new
    · exact perm.cell was old
    · exact new

theorem shifted (soft : tier = true) (stack : Stack m base fr σ F hold) (here : Here J result Φ F base σ rt.heap sc Γ γ G)
    (post : Models (locals σ base).owned Δ δ) (same : env δ = env γ) (repr : Represented m ⟨.code sc k,fr,rt⟩ clo lax)
    (shift : Owned m ⟨.code sc k,fr,rt⟩ (γ ++ σ) (holes (γ ++ σ)) base →
      Shift rt.heap G hold base (γ ++ σ) (δ ++ σ) ∧
        ∀ i j, holes (δ ++ σ) i j → ¬ holes (γ ++ σ) i j → i ∉ (locals (δ ++ σ) base).borrowed)
    (tail : Here J result Φ F base σ rt.heap sc Δ δ G → Ready R m base ⟨.code sc k,fr,rt⟩ (cut (δ ++ σ))) :
    Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ)) := by
  have next := fun pre => (⟨post,here.names.trans same.symm,here.res,here.joins,here.more,here.kept,here.facts,
    fun i mem => (shift pre).1.path i (here.loans i ((shift pre).1.loans i mem))⟩ :
      Here J result Φ F base σ rt.heap sc Δ δ G)
  apply before (dst := cut (δ ++ σ)) soft ⟨_,_,rfl⟩ _ (stack.align (here.names.trans same.symm)) _
    (fun pre => tail (next pre)) repr
  · intro pre
    change Ghost rt.heap (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base).shares (holes (δ ++ σ))
      (codeRoots m fr (δ ++ σ) base).shares
    rw [stack.sharesOf,stack.sharesOf]
    exact (shift pre).1.ghost
  · intro pre maint
    exact stack.landing pre.heap.permissions pre.heap.maintained (shift pre).1 (shift pre).2 maint here.kept (next pre).loans

/-- The bindings that a step could read before the change. An open object is not among them, and no loan points to it. -/
theorem Here.apart (here : Here J result Φ F base σ h sc Γ γ G) (stack : Stack m base fr σ F hold)
    (pre : Ownership m rt (codeRoots m fr (γ ++ σ) base) (holes (γ ++ σ))) (heap : rt.heap = h)
    (post : Models (locals σ base).owned Δ δ) (same : env δ = env γ)
    (sub : ∀ y v, Reads y v δ → ∀ i j, pointsTo v i → ¬ holes (γ ++ σ) i j) (ok : steady Φ Δ)
    (shift : Shift h G hold base (γ ++ σ) (δ ++ σ)) (only : ∀ i j, holes (δ ++ σ) i j → holes (γ ++ σ) i j ∨ i = l)
    (held : 0 < hollows δ l) (old : h[l]? = some d) (ex : d.exclusive) : l ∉ (locals (δ ++ σ) base).borrowed := by
  subst heap
  have maint : Maintained m rt.heap (holes (δ ++ σ)) (sharesOf hold base (δ ++ σ)) :=
    shift.ghost.preserves (stack.sharesOf ▸ pre.maintained)
  have split : ∀ i, (locals σ base).owned.count i + hollows δ i ≤ (locals (δ ++ σ) base).owned.count i := fun i => by
    rw [(splitRoots _ _ _).1]; exact countLocals δ _ i
  have pos : 0 < sharesOf hold base (δ ++ σ) l := by have := split l; unfold sharesOf; omega
  obtain ⟨one,zero⟩ := maint.sole old ex pos
  unfold sharesOf at one
  let O := (locals (δ ++ σ) base).owned.filter (· != l)
  have inO : ∀ i ∈ (locals (δ ++ σ) base).owned, i ≠ l → i ∈ O := fun i mem ne =>
    List.mem_filter.mpr ⟨mem,by simpa using ne⟩
  have live : ∀ i ∈ O, LiveAt rt.heap i := fun i mem => maint.account.liveAt (Nat.add_pos_left (by
    have := List.count_pos_iff.mpr (List.mem_filter.mp mem).1
    unfold sharesOf; omega) _)
  have no : ¬ Anchored G O (holes (δ ++ σ)) l := by
    intro path
    cases path with
    | own mem => simpa using (List.mem_filter.mp mem).2
    | field cell path field shut pt =>
      obtain ⟨_,_,d',e,ld⟩ := path.caller (s := {owned := O}) maint here.kept live fun _ h => h
      obtain ⟨d'',e',eq,_⟩ := here.kept _ cell
      rw [e] at e'; cases e'
      have := edge_count e ld (eq ▸ field) shut pt
      omega
  have low : ∀ i, Anchored F (locals σ base).owned (holes σ) i → Anchored G O (holes (δ ++ σ)) i := by
    intro i path
    induction path with
    | @own i mem =>
      refine .own (inO i (ownedBelow δ σ base i mem) fun eq => ?_)
      subst eq
      have := split i; have := List.count_pos_iff.mpr mem
      omega
    | @field q b v i cell path field shut pt ih =>
      refine .field (here.more _ cell) ih field (Bool.eq_false_iff.mpr fun opened => ?_) pt
      rcases only _ _ opened with before | eq
      · have := (stack.lift pre (fun c mem => here.kept c (here.more c mem)) path rfl).2.2 b
        rw [holes_append,this,shut] at before; contradiction
      · exact no (eq ▸ ih)
  intro mem
  rw [(splitRoots _ _ _).2] at mem
  rcases List.mem_append.mp mem with own | below
  · refine no (steady_strict post ok (here.names.trans same.symm ▸ here.facts) (frame := (locals σ base).owned)
      (fun i more => ?_) (fun f _ p _ u read i pt path j => ?_) low l own)
    · have own := List.count_pos_iff.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
      refine inO i (by rw [(splitRoots _ _ _).1]; exact own) fun eq => ?_
      subst eq
      rw [(splitRoots _ _ _).1] at one
      omega
    · refine Bool.eq_false_iff.mpr fun opened => ?_
      rcases only _ _ opened with before | eq
      · exact sub _ _ read i j pt before
      · exact no (eq ▸ path)
  · exact no (low l (stack.loans l below))

/-! ### Fields that already have a name

The check knows that `y` is field `j` of `x`. When `x` is exclusive, `y` can take the share of the field. -/

def openNames (x : FVarId) (Φ : Facts) : List (FVarId × Nat) → Context → Option Context
  | [], Γ => some Γ
  | (y,j) :: ys, Γ => match roleOf x Γ with
    | some (_,.hollow js) =>
      if !js.contains j && Φ.any (· == ⟨y,.slot x j⟩) then
        match roleOf y (setRole x (.hollow (j :: js)) Γ) with
        | some (_,.loan n) => openNames x Φ ys (setRole y (.own n) (setRole x (.hollow (j :: js)) Γ))
        | _ => none
      else none
    | _ => none

theorem slotValue {low : Location → Prop} {E : Env a} (facts : Φ.Hold G low E) (mem : (⟨y,.slot x j⟩ : Fact) ∈ Φ)
    (kept : Kept h G) (at_ : E.lookup x = some (.object (.heap l))) (old : h[l]? = some d) :
    ∃ w b, E.lookup y = some w ∧ d.object.fields[j]? = some w ∧ d.object = .ctor b ∧
      ∃ q ∈ G, q.loc = l ∧ q.fields = d.object.fields := by
  obtain ⟨w,look,q,cell,par,ctor,field⟩ := facts _ mem
  change E.lookup x = _ at par
  rw [at_] at par; cases par
  obtain ⟨e,at',eq,shape⟩ := kept q cell
  rw [old] at at'; cases at'
  obtain ⟨b,obj⟩ := shape ctor
  exact ⟨w,b,look,eq ▸ field,obj,q,cell,rfl,eq.symm⟩

theorem openNames_sound {ys : List (FVarId × Nat)} {fund : List Location} {low : Location → Prop}
    (run : openNames x Φ ys Γ = some Δ) (model : Models fund Γ γ) (facts : Φ.Hold G low (env γ)) (kept : Kept h G)
    (at_ : (env γ).lookup x = some (.object (.heap l))) (old : h[l]? = some d) (ex : d.exclusive) :
    ∃ δ, Models fund Δ δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      ∀ σ hold base, Maintained m h (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) →
        Shift h G hold base (γ ++ σ) (δ ++ σ) ∧ ∀ i j, holes (δ ++ σ) i j → holes (γ ++ σ) i j ∨ i = l := by
  induction ys generalizing Γ γ with
  | nil =>
    cases run
    exact ⟨γ,model,rfl,fun _ _ h => h,fun σ hold base _ =>
      ⟨⟨.refl,fun _ h => h,fun _ h => h,fun _ _ h => .inl h⟩,fun _ _ h => .inl h⟩⟩
  | cons head ys ih =>
    obtain ⟨y,j⟩ := head
    simp only [openNames] at run
    split at run
    case h_2 => contradiction
    next t js xr =>
    split at run
    case isFalse => contradiction
    next new =>
    split at run
    case h_2 => contradiction
    next u n yr =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,beq_iff_eq] at new
    obtain ⟨closed,_,mem,rfl⟩ := new
    obtain ⟨w,b,look,field,obj,_⟩ := slotValue facts mem kept at_ old
    obtain ⟨v,ρ,get,_,grant,xs,_,next⟩ := model.focus xr
    rw [at_] at get; cases get
    obtain ⟨γ₁,model₁,same₁,xs₁,sub₁,_⟩ := next (.hollow (j :: js)) grant
    obtain ⟨w',ρ',get,_,_,ys',_,next'⟩ := model₁.focus yr
    rw [same₁,look] at get; cases get
    obtain ⟨γ₂,model₂,same₂,ys₂,sub₂,_⟩ := next' (.own n) trivial
    have eq := same₂.trans same₁
    obtain ⟨δ,post,same,sub,rest⟩ := ih run model₂ (eq ▸ facts) (eq ▸ at_)
    refine ⟨δ,post,same.trans eq,fun y w r => sub₁ id y w (sub₂ (fun _ => rfl) y w (sub y w r)),fun σ hold base maint => ?_⟩
    obtain ⟨one,only⟩ := openSlot (xs.under σ) rfl Nat.one_pos rfl closed old ex obj field kept maint
      (xs₁.under σ) (fun k => by by_cases e : k = j <;> simp [Role.opens,e]) (ys'.under σ) (fun _ => rfl) (ys₂.under σ) rfl
      (fun _ => rfl) rfl
    obtain ⟨more,only'⟩ := rest σ hold base (one.ghost.preserves maint)
    exact ⟨one.trans more,fun i j h => (only' i j h).elim (only i j) .inr⟩

/-- Open the fields that have a name. -/
theorem openRead {ys : List (FVarId × Nat)} (soft : tier = true) (xr : roleOf x Γ = some (t,.own 0))
    (run : openNames x Φ ys (setRole x (.hollow []) Γ) = some Δ) (xr' : roleOf x Δ = some (u,.hollow js))
    (ok : steady Φ Δ) (tail : Excl R m result Δ x k J Φ) : Excl R m result Γ x k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,d,get,old,ex⟩ := only
  have at_ : (env γ).lookup x = some (.object (.heap l)) := here.names ▸ get_iff.mp get
  obtain ⟨v,ρ,look,_,_,xs,_,next⟩ := here.model.focus xr
  rw [at_] at look; cases look
  obtain ⟨γ₁,model₁,same₁,xs₁,sub₁,_⟩ := next (.hollow []) rfl
  have names₁ := here.names.trans same₁.symm
  obtain ⟨δ,post,same,sub,rest⟩ := openNames_sound (m := m) run model₁ (names₁ ▸ here.facts) here.kept (same₁ ▸ at_) old ex
  have eq := same.trans same₁
  have reads : Subreads γ δ := fun y w r => sub₁ (fun _ => rfl) y w (sub y w r)
  refine shifted soft stack here post eq
    (tail.represented post (here.names.trans eq.symm) here.res here.joins here.kept here.facts get)
    (fun pre => ?_) (fun there => tail stack cont rt sc δ G there ⟨l,d,get,old,ex⟩)
  have one := relabelSlot (h := rt.heap) (G := G) (hold := hold) (base := base) (xs.under σ) (xs₁.under σ) rfl rfl fun _ => rfl
  have maint : Maintained m rt.heap (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) := stack.sharesOf ▸ pre.heap.maintained
  obtain ⟨more,only⟩ := rest σ hold base (one.ghost.preserves maint)
  have all := one.trans more
  have hol : holes (γ₁ ++ σ) = holes (γ ++ σ) := by
    funext i j
    rw [Bool.eq_iff_iff,(xs.under σ).opened,(xs₁.under σ).opened]; rfl
  rw [hol] at only
  have held := post.hollow xr' (show (env δ).lookup x = some (.object (.heap l)) from eq ▸ at_) rfl
  refine ⟨all,fun i j op no => ?_⟩
  obtain rfl := (only i j op).resolve_left no
  exact here.apart stack pre.heap rfl post eq
    (fun y v r _ _ pt op => stack.apart pre.heap.permissions (extend (reads y v r) σ) op pt) ok all only held old ex

/-- An object with an open field is exclusive. -/
theorem Body.ofOpen (xr : roleOf x Γ = some (t,.hollow (j :: js))) (tail : Excl R m result Γ x k J Φ) :
    Body R m result Γ k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,ρ,look,_,grant,xs,_,_⟩ := here.model.focus xr
  obtain ⟨l,rfl⟩ : ∃ l, v = .object (.heap l) := by
    cases v with
    | object q => cases q <;> first | exact ⟨_,rfl⟩ | contradiction
    | _ => contradiction
  have get : sc.get x = .ok (.object (.heap l)) := get_iff.mpr (here.names ▸ look)
  refine underPre (tail.represented here.model here.names here.res here.joins here.kept here.facts get) fun pre => ?_
  obtain ⟨c,_,old,ex,_⟩ := pre.heap.permissions.cell pre.heap.maintained
    (((xs.under σ).opened l j).mpr (.inl ⟨by simp [Role.opens],rfl⟩))
  exact tail stack cont rt sc γ G here ⟨l,c,get,old,ex⟩

/-! ### Fill a field with the value that it has -/

def hollowOf : List Nat → Role
  | [] => .own 0
  | js => .hollow js

def lessOwn : Nat → Role
  | 0 => .moved
  | n+1 => .own n

theorem hollowOf_shares (js : List Nat) : (hollowOf js).shares = 1 ∧ (hollowOf js).lends = false ∧
    ∀ k, (hollowOf js).opens k = js.contains k := by cases js <;> exact ⟨rfl,rfl,fun _ => rfl⟩

/-! ### An exclusive object without open fields -/

/-- A slot that no object has. While it is open, the object has one owner. -/
def reserved : Nat := ObjectLayoutLimits.leanC.maxObjectFields

/-- The check knows that `x` holds a constructor. -/
def isBuilt (Φ : Facts) (x : FVarId) : Bool :=
  Φ.any fun f => f.name == x && match f.origin with | .built .. => true | _ => false

theorem isBuilt_sound {low : Location → Prop} {E : Env a} (known : isBuilt Φ x) (facts : Φ.Hold G low E) (kept : Kept h G)
    (at_ : E.lookup x = some (.object (.heap l))) (old : h[l]? = some d) : ∃ b, d.object = .ctor b := by
  obtain ⟨f,mem,yes⟩ := List.any_eq_true.mp known
  obtain ⟨same,yes⟩ := Bool.and_eq_true _ _ ▸ yes
  obtain ⟨w,look,holds⟩ := facts f mem
  rw [beq_iff_eq.mp same,at_] at look; cases look
  revert yes holds
  cases f.origin with
  | built p n =>
    intro _ ⟨c,cell,_,eq,ctor,_⟩
    obtain ⟨d',e,_,shape⟩ := kept c cell
    cases eq
    rw [old] at e; cases e
    exact shape ctor
  | _ => intro yes; contradiction

/-- The number of fields of the object that `x` holds. -/
def sizeOf? (Φ : Facts) (x : FVarId) : Option Nat :=
  Φ.findSome? fun f => if f.name == x then (match f.origin with | .built _ n => n | _ => none) else none

theorem sizeOf?_sound {low : Location → Prop} {E : Env a} {n : Nat} (known : sizeOf? Φ x = some n) (facts : Φ.Hold G low E)
    (kept : Kept h G) (at_ : E.lookup x = some (.object (.heap l))) (old : h[l]? = some d) : d.object.fields.size = n := by
  obtain ⟨f,mem,yes⟩ := List.exists_of_findSome?_eq_some known
  split at yes
  case isFalse => contradiction
  next same =>
  obtain ⟨w,look,holds⟩ := facts f mem
  rw [beq_iff_eq.mp same,at_] at look; cases look
  revert yes holds
  cases f.origin with
  | built p size =>
    intro eq ⟨c,cell,_,is,_,ok⟩
    obtain ⟨d',e,fields,_⟩ := kept c cell
    cases is
    rw [old] at e; cases e
    rw [fields]; exact ok n eq
  | _ => intro yes; contradiction

/-- An exclusive object stays exclusive while its owner is no operand. -/
theorem Excl.reserve (soft : tier = true) (xr : roleOf x Γ = some (t,.own 0)) (known : isBuilt Φ x)
    (ok : steady Φ (setRole x (.hollow [reserved]) Γ))
    (tail : Body R m result (setRole x (.hollow [reserved]) Γ) k J Φ) : Excl R m result Γ x k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,d,get,old,ex⟩ := only
  have at_ : (env γ).lookup x = some (.object (.heap l)) := here.names ▸ get_iff.mp get
  obtain ⟨b,obj⟩ := isBuilt_sound known here.facts here.kept (here.names ▸ at_) old
  obtain ⟨v,ρ,look,_,_,xs,_,next⟩ := here.model.focus xr
  rw [at_] at look; cases look
  obtain ⟨δ,post,same,ys,sub,_⟩ := next (.hollow [reserved]) rfl
  refine shifted soft stack here post same
    (Excl.represented (Body.excl (x := x) tail) post (here.names.trans same.symm) here.res here.joins here.kept here.facts get)
    (fun pre => ?_) (fun there => tail stack cont rt sc δ G there)
  have maint : Maintained m rt.heap (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) := stack.sharesOf ▸ pre.heap.maintained
  obtain ⟨shift,only,_⟩ := reserveSlot (G := G) (j := reserved) (xs.under σ) rfl (ys.under σ) rfl rfl (Nat.le_refl _)
    (fun k ne => by simp [Role.opens,ne]) old ex obj here.kept maint
  have held : 0 < hollows δ l := by
    have : holes δ l reserved := (ys.opened _ _).mpr (.inl ⟨by simp [Role.opens],rfl⟩)
    exact holes_hollows this
  refine ⟨shift,fun i j op no => ?_⟩
  obtain rfl := (only i j op).resolve_left no
  exact here.apart stack pre.heap rfl post same
    (fun y v r _ _ pt op => stack.apart pre.heap.permissions (extend (sub (fun _ => rfl) y v r) σ) op pt) ok shift only held old ex

/-- The owner becomes an operand again. -/
theorem Excl.unreserve (soft : tier = true) (xr : roleOf x Γ = some (t,.hollow js)) (mem : js.contains reserved)
    (tail : Excl R m result (setRole x (hollowOf (js.filter (· != reserved))) Γ) x k J Φ) : Excl R m result Γ x k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,d,get,old,ex⟩ := only
  have at_ : (env γ).lookup x = some (.object (.heap l)) := here.names ▸ get_iff.mp get
  obtain ⟨v,ρ,look,_,grant,xs,_,next⟩ := here.model.focus xr
  rw [at_] at look; cases look
  obtain ⟨one,loan,slots⟩ := hollowOf_shares (js.filter (· != reserved))
  obtain ⟨δ,post,same,ys,_,_⟩ := next (hollowOf (js.filter (· != reserved))) (by
    cases js.filter (· != reserved) <;> first | trivial | exact grant)
  refine shifted soft stack here post same
    (tail.represented post (here.names.trans same.symm) here.res here.joins here.kept here.facts get)
    (fun pre => ?_) (fun there => tail stack cont rt sc δ G there ⟨l,d,get,old,ex⟩)
  have maint : Maintained m rt.heap (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) := stack.sharesOf ▸ pre.heap.maintained
  obtain ⟨c,b,old',_,obj,_⟩ := pre.heap.permissions.cell pre.heap.maintained
    (((xs.under σ).opened l reserved).mpr (.inl ⟨mem,rfl⟩))
  rw [old] at old'; cases old'
  obtain ⟨shift,_,less⟩ := reserveSlot (G := G) (j := reserved) (xs.under σ) rfl (ys.under σ) one.symm loan (Nat.le_refl _)
    (fun k ne => by rw [slots]; simp [Role.opens,ne]) old ex obj here.kept maint
  exact ⟨shift,fun i j op no => (no (less (by rw [slots]; simp) i j op)).elim⟩

/-- Two names for one value. -/
def sameName (Φ : Facts) (x z : FVarId) : Bool :=
  z == x || Φ.any (fun f => f == ⟨x,.alias z⟩ || f == ⟨z,.alias x⟩)

theorem sameName_lookup {low : Location → Prop} {E : Env a} {z : FVarId} (same : sameName Φ x z) (facts : Φ.Hold G low E)
    (at_ : E.lookup x = some v) : E.lookup z = some v := by
  simp only [sameName,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at same
  rcases same with rfl | ⟨_,mem,rfl | rfl⟩
  · exact at_
  · obtain ⟨w,look,holds⟩ := facts _ mem
    change E.lookup z = some w at holds
    rw [holds,← look]; exact at_
  · obtain ⟨w,look,holds⟩ := facts _ mem
    change E.lookup x = some w at holds
    rw [look,← holds]; exact at_

theorem closeName {n : Nat} {z : FVarId} (soft : tier = true) (xr : roleOf x Γ = some (t,.hollow js)) (mem : js.contains j)
    (yr : roleOf y Γ = some (u,.own n)) (known : (⟨y,.slot z j⟩ : Fact) ∈ Φ) (same : sameName Φ x z)
    (xr' : roleOf x (setRole y (lessOwn n) Γ) = some (t,.hollow js))
    (tail : Excl R m result (setRole x (hollowOf (js.filter (· != j))) (setRole y (lessOwn n) Γ)) x k J Φ) :
    Excl R m result Γ x k J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,d,get,old,ex⟩ := only
  have at_ : (env γ).lookup x = some (.object (.heap l)) := here.names ▸ get_iff.mp get
  obtain ⟨w,b,look,field,obj,listed⟩ := slotValue (here.names ▸ here.facts) known here.kept
    (sameName_lookup same (here.names ▸ here.facts) at_) old
  obtain ⟨v,ρ,look',_,grant,xs,_,_⟩ := here.model.focus xr
  rw [at_] at look'; cases look'
  obtain ⟨w',ρ',look',_,_,ys,_,next⟩ := here.model.focus yr
  rw [look] at look'; cases look'
  obtain ⟨γ₁,model₁,same₁,ys₁,_,_⟩ := next (lessOwn n) (by cases n <;> trivial)
  obtain ⟨v',ρ'',look',_,_,xs₁,_,next₁⟩ := model₁.focus xr'
  rw [same₁,at_] at look'; cases look'
  obtain ⟨one,loan,slots⟩ := hollowOf_shares (js.filter (· != j))
  obtain ⟨δ,post,same₂,zs,_,_⟩ := next₁ (hollowOf (js.filter (· != j))) (by
    cases js.filter (· != j) <;> first | trivial | exact grant)
  have eq := same₂.trans same₁
  refine shifted soft stack here post eq
    (tail.represented post (here.names.trans eq.symm) here.res here.joins here.kept here.facts get)
    (fun pre => ?_) (fun there => tail stack cont rt sc δ G there ⟨l,d,get,old,ex⟩)
  obtain ⟨shift,only⟩ := closeSlot (xs.under σ) rfl mem old ex field obj listed (stack.sharesOf ▸ pre.heap.maintained)
    (ys.under σ) (fun _ => rfl) (ys₁.under σ) (by cases n <;> rfl) (fun _ => by cases n <;> rfl) (by cases n <;> rfl)
    (xs₁.under σ) (zs.under σ) one loan (fun k => by rw [slots]; by_cases e : k = j <;> simp [e])
  exact ⟨shift,fun i j op no => (no (only i j op)).elim⟩

/-! ### Open a field with a projection -/

theorem openField {d : LCNF.LetDecl .impure} {r : Role} (soft : tier = true) (rhs : d.value = .oproj j x)
    (ty : ImpureType.ofExpr? d.type = some t) (small : t ≠ .erased ∧ t ≠ .void) (new : x ≠ d.fvarId)
    (xr : roleOf x Γ = some (u,r)) (one : r.shares = 1) (loan : r.lends = false) (closed : r.opens j = false)
    (slots : ∀ k, js.contains k = (r.opens k || k == j))
    (ctx : Δ = setRole d.fvarId (.own 0) (setRole x (.hollow js) (⟨d.fvarId,t,.moved⟩ :: Γ)))
    (dr : roleOf d.fvarId (setRole x (.hollow js) (⟨d.fvarId,t,.moved⟩ :: Γ)) = some (t,.moved))
    (xr' : roleOf x Δ = some (u,.hollow js))
    (ok : steady (prune Φ d.fvarId) Δ) (tail : Body R m result Δ k J (prune Φ d.fvarId)) :
    Excl R m result Γ x (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨l,c,get,old,ex⟩ := only
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  apply readyWith
  refine ⟨keptProducer_of_type ty small (by rw [rhs]; trivial),?_⟩
  intro pre p
  by_cases shape : ReadShape rt.heap (.object (.heap l)) t d.value
  · rw [rhs] at shape
    obtain ⟨b,w,ct,field,ck⟩ := shape
    have obj : c.object = .ctor b := by
      simp only [ctorAt,Value.loc?,need,live_of old live,Bind.bind,Except.bind] at ct
      cases o : c.object <;> simp [o,pure,Except.pure] at ct
      rw [ct]
    have field' : c.object.fields[j]? = some w := by rw [obj]; exact field
    let E : Locals a := ⟨d.fvarId,w,.moved⟩ :: γ
    have modelE : Models (locals σ base).owned (⟨d.fvarId,t,.moved⟩ :: Γ) E := .cons ck trivial here.model
    have namesE : (boundScope sc d.fvarId w).env = env E := congrArg ((d.fvarId,w) :: ·) here.names
    have at_ : (env E).lookup x = some (.object (.heap l)) := by
      change List.lookup x ((d.fvarId,w) :: env γ) = _
      rw [lookup_ne new]; exact here.names ▸ get_iff.mp get
    have xrE : roleOf x (⟨d.fvarId,t,.moved⟩ :: Γ) = some (u,r) := by
      simp only [roleOf,beq_eq_false_iff_ne.mpr new,Bool.false_eq_true,↓reduceIte]; exact xr
    obtain ⟨v,ρ,look,_,_,xs,_,next⟩ := modelE.focus xrE
    rw [at_] at look; cases look
    obtain ⟨γ₁,model₁,same₁,xs₁,sub₁,_⟩ := next (.hollow js) rfl
    obtain ⟨w',ρ',look,_,_,ds,_,next₁⟩ := model₁.focus dr
    have top : (env γ₁).lookup d.fvarId = some w := by rw [same₁]; simp [E,env]
    rw [top] at look; cases look
    obtain ⟨δ,post,same₂,ds₂,_,sub₂⟩ := next₁ (.own 0) trivial
    rw [← ctx] at post
    have eq := same₂.trans same₁
    have run : runCode m p ⟨.code sc (.let d k),fr,rt⟩ sc (.let d k) =
        .ok ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩ := by
      simp [runCode,evalLet,rhs,ty,get,ct,field,need,continueLet,ck,Bind.bind,Except.bind,pure,Except.pure]; rfl
    have shares : sharesOf hold base (E ++ σ) = sharesOf hold base (γ ++ σ) := rfl
    have hol : holes (E ++ σ) = holes (γ ++ σ) := by funext i j; simp [E,holes]
    have maint : Maintained m rt.heap (holes (E ++ σ)) (sharesOf hold base (E ++ σ)) := by
      rw [shares,hol]; exact stack.sharesOf ▸ pre.heap.maintained
    obtain ⟨shift,only⟩ := openSlot (xs.under σ) rfl (by omega) loan closed old ex obj field' here.kept maint
      (xs₁.under σ) slots (ds.under σ) (fun _ => rfl) (ds₂.under σ) rfl (fun _ => rfl) rfl
    have hereE : Here J result (prune Φ d.fvarId) F base σ rt.heap (boundScope sc d.fvarId w)
        (⟨d.fvarId,t,.moved⟩ :: Γ) E G :=
      ⟨modelE,namesE,here.res,here.joins.push,here.more,here.kept,here.facts.push _ _,fun i mem => hol ▸ here.loans i mem⟩
    have there : Here J result (prune Φ d.fvarId) F base σ rt.heap (boundScope sc d.fvarId w) Δ δ G :=
      ⟨post,namesE.trans eq.symm,here.res,here.joins.push,here.more,here.kept,hereE.facts,
        fun i mem => shift.path i (hereE.loans i (shift.loans i mem))⟩
    have reads : ∀ y v, Reads y v δ → ∀ i j, pointsTo v i → ¬ holes (E ++ σ) i j := by
      intro y v read i n pt op
      rw [hol] at op
      by_cases e : y = d.fvarId
      · subst e
        have val := (same₂ ▸ lookup read : (env γ₁).lookup d.fvarId = some v)
        rw [top] at val; cases val
        have edge := edge_count (o := holes (γ ++ σ)) old live field' (hol ▸ Bool.eq_false_iff.mpr fun h => by
          rcases ((xs.under σ).opened l j).mp h with ⟨h,_⟩ | h
          · rw [closed] at h; contradiction
          · exact ((xs.under σ).alone rfl (by omega) maint old ex).2.2.2.2 j h) pt
        have := (pre.heap.permissions.openSlot i n op).2.1
        exact Nat.lt_irrefl 0 (this ▸ edge)
      · have first : Reads y v (⟨d.fvarId,w,.moved⟩ :: γ) := sub₁ (fun h => by contradiction) y v (sub₂ y e v read)
        cases first with
        | here yes => contradiction
        | there _ read => exact stack.apart pre.heap.permissions (extend read σ) op pt
    have preE : Ownership m rt (codeRoots m fr (E ++ σ) base) (holes (E ++ σ)) := hol ▸ pre.heap
    have free := hereE.apart stack preE rfl post eq reads ok shift only
      (post.hollow xr' (show (env δ).lookup x = some (.object (.heap l)) from eq ▸ at_) rfl) old ex
    refine advanceTo (dst := cut (δ ++ σ)) (next := ⟨.code (boundScope sc d.fvarId w) k,fr,rt⟩) soft ?_
      (stack.align there.names) ⟨⟨_,holes (γ ++ σ),_,(codeRoots m fr (γ ++ σ) base).shares,.refl,?_,?_⟩,?_⟩
      (tail stack cont rt _ δ G there)
    · intro o; simp only [step,advance,run]; rfl
    · exact ⟨rfl,fun _ i => .inl rfl,fun obj eq => by
        have := congrArg Array.size (show rt.heap = rt.heap.push {object := obj} from eq); simp at this⟩
    · change Ghost rt.heap (holes (γ ++ σ)) (codeRoots m fr (γ ++ σ) base).shares (holes (δ ++ σ))
        (codeRoots m fr (δ ++ σ) base).shares
      rw [stack.sharesOf,stack.sharesOf,← hol]; exact shift.ghost
    · exact stack.landing preE.permissions preE.maintained shift
        (fun i j op no => by obtain rfl := (only i j op).resolve_left no; exact free)
        (stack.sharesOf ▸ shift.ghost.preserves maint) here.kept there.loans
  · refine stopped soft (.read get ?_ (.inl ⟨_,rhs⟩) ty shape) ?_
    · intro q pt; cases pt; exact ⟨_,old,live⟩
    intro o next e
    have run := code_step e
    simp only [runCode,evalLet,ty,need,Bind.bind,Except.bind,rhs,get] at run
    cases ct : ctorAt rt.heap (.object (.heap l)) with
    | error => simp [ct] at run
    | ok b =>
      simp only [ct] at run
      cases f : b.objectFields[j]? with
      | none => simp [f] at run
      | some w =>
        simp only [f,pure,Except.pure] at run
        apply shape; rw [rhs]
        exact ⟨b,w,ct,f,(continue_value small run).1⟩

end Fir.LeanIR.Spec.RC
