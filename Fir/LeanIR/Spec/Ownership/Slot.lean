module

public import Fir.LeanIR.Spec.Ownership.Focus

/-! Open one field of an exclusive object, and close it again. The value of the field gets a share from the object, or
gives it back. No path from an owner to a loan is lost: the path through the field is replaced by one from the owner of
the value, and the other way round. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {μ μ' ν ρ ρ' ρ₁ : Locals a} {r s s' : Role} {js : List Nat}
  {v w : Value a} {base hold : List Location} {h : Heap a} {G : Cells a} {i l : Location} {j : Nat} {c : HeapCell a}

/-- The shares of the bindings, with those that the frames hold. -/
def sharesOf (hold base : List Location) (γ : Locals a) : Shares := fun i =>
  hold.count i + (locals γ base).owned.count i

theorem Stack.sharesOf {F : Cells a} {fr : List (Frame a)} {σ γ : Locals a} (stack : Stack m base fr σ F hold) :
    (codeRoots m fr γ base).shares = sharesOf hold base γ := by
  funext i
  change (codeRoots m fr γ base).owned.count i = _
  rw [codeRoots,stack.saved,List.count_append]; rfl

/-- What a change of roles does while the machine stands still. -/
structure Shift (h : Heap a) (G : Cells a) (hold base : List Location) (μ ν : Locals a) : Prop where
  ghost : Ghost h (holes μ) (sharesOf hold base μ) (holes ν) (sharesOf hold base ν)
  path : ∀ i, Anchored G (locals μ base).owned (holes μ) i → Anchored G (locals ν base).owned (holes ν) i
  loans : ∀ i ∈ (locals ν base).borrowed, i ∈ (locals μ base).borrowed
  fresh : ∀ i j, holes ν i j → holes μ i j ∨
    ∃ c b, h[i]? = some c ∧ c.exclusive ∧ c.object = .ctor b ∧ Openable b j

theorem Shift.trans (f : Shift h G hold base μ ν) (g : Shift h G hold base ν ρ) : Shift h G hold base μ ρ :=
  ⟨f.ghost.trans g.ghost,fun i p => g.path i (f.path i p),fun i mem => f.loans i (g.loans i mem),
    fun i j h => (g.fresh i j h).elim (f.fresh i j) .inr⟩

/-- No other binding holds the exclusive object. -/
theorem Focus.alone (at_ : Focus μ v r ρ) (pt : pointsTo v l) (one : 0 < r.shares)
    (maint : Maintained m h (holes μ) (sharesOf hold base μ)) (old : h[l]? = some c) (ex : c.exclusive) :
    r.shares = 1 ∧ hold.count l = 0 ∧ (locals ρ base).owned.count l = 0 ∧ slotCount h (holes μ) l = 0 ∧
      ∀ j, ¬ holes ρ l j := by
  have here := at_.count base l
  rw [ite_eq_left pt] at here
  have pos : 0 < sharesOf hold base μ l := by unfold sharesOf; omega
  have sole := maint.sole old ex pos
  unfold sharesOf at sole
  refine ⟨by omega,by omega,by omega,sole.2,fun j opened => ?_⟩
  have := holes_hollows opened
  have := countLocals ρ base l
  omega

/-- The value of field `j` takes the share that the object had in it. -/
theorem openSlot (xs : Focus μ v r ρ) (pt : pointsTo v l) (one : 0 < r.shares) (loan : r.lends = false)
    (closed : r.opens j = false) (old : h[l]? = some c) (ex : c.exclusive) {b : Constructor a} (obj : c.object = .ctor b)
    (field : c.object.fields[j]? = some w) (kept : Kept h G) (maint : Maintained m h (holes μ) (sharesOf hold base μ))
    (xs' : Focus μ' v (.hollow js) ρ) (slots : ∀ k, js.contains k = (r.opens k || k == j))
    (ys : Focus μ' w s ρ') (solid : ∀ k, s.opens k = false)
    (ys' : Focus ν w s' ρ') (more : s'.shares = s.shares + 1) (solid' : ∀ k, s'.opens k = false) (own : s'.lends = false) :
    Shift h G hold base μ ν ∧ ∀ i k, holes ν i k → holes μ i k ∨ i = l := by
  obtain ⟨rs,_,_,_,free⟩ := xs.alone pt one maint old ex
  have hν : ∀ i k, holes ν i k ↔ holes μ i k ∨ (i = l ∧ k = j) := by
    intro i k
    rw [ys'.opened,solid' k,xs.opened]
    have := ys.opened i k
    rw [solid k,xs'.opened] at this
    simp only [Bool.false_eq_true,false_and,false_or] at this ⊢
    rw [← this]
    change (js.contains k ∧ _) ∨ _ ↔ _
    rw [slots]
    simp only [Bool.or_eq_true,beq_iff_eq]
    have ptIff : pointsTo v i ↔ i = l := by
      unfold pointsTo at pt ⊢; rw [pt]; simp [eq_comm]
    rw [ptIff]; grind
  have grow : ∀ i, (locals ν base).owned.count i = (locals μ base).owned.count i + if pointsTo w i then 1 else 0 := by
    intro i
    have e1 := xs.count base i; have e2 := xs'.count base i
    have e3 := ys.count base i; have e4 := ys'.count base i
    rw [more] at e4; rw [rs] at e1
    change _ = (if _ then 1 else 0) + _ at e2
    split at e1 <;> split at e3 <;> simp_all <;> omega
  refine ⟨⟨?_,?_,?_,fun i k h => ((hν i k).mp h).imp_right fun ⟨eq,eq'⟩ => ?_⟩,
    fun i k h => ((hν i k).mp h).imp_right (·.1)⟩
  · have shut : holes μ l j = false := Bool.eq_false_iff.mpr fun h => by
      rcases (xs.opened l j).mp h with ⟨h,_⟩ | h
      · rw [closed] at h; contradiction
      · exact free j h
    have eq : (holes ν).close l j = holes μ := by
      funext i k
      simp only [OpenSlots.close]
      split
      next h => simp only [Bool.and_eq_true,beq_iff_eq] at h; rw [h.1,h.2,shut]
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        have := hν i k
        rw [Bool.eq_iff_iff,this]; grind
    have paid : sharesOf hold base ν = pay (sharesOf hold base μ) w := by
      funext i
      unfold sharesOf pay
      rw [grow]; unfold pointsTo; by_cases p : w.loc? = some i <;> simp [p] <;> omega
    rw [paid]
    exact eq ▸ Ghost.take (p := holes ν) (r := sharesOf hold base μ) old ex ((hν l j).mpr (.inr ⟨rfl,rfl⟩)) field
  · have wide : ∀ i, i ∈ (locals μ base).owned → i ∈ (locals ν base).owned := fun i mem =>
      List.count_pos_iff.mp (by rw [grow]; have := List.count_pos_iff.mpr mem; omega)
    intro i path
    induction path with
    | own mem => exact .own (wide _ mem)
    | @field q b u i cell path f shut pt' ih =>
      by_cases here : q.loc = l ∧ b = j
      · obtain ⟨eq,rfl⟩ := here
        obtain ⟨d,e,same,_⟩ := kept q cell
        rw [eq,old] at e; cases e
        rw [← same,field] at f; cases f
        exact .own (List.count_pos_iff.mp (by rw [grow,ite_eq_left pt']; omega))
      · refine .field cell ih f (Bool.eq_false_iff.mpr fun h => ?_) pt'
        rcases (hν _ _).mp h with h | h
        · rw [shut] at h; contradiction
        · exact here h
  · intro i mem
    rw [ys'.loans,own] at mem
    have := (ys.loans base i).mpr (.inr (by simpa using mem))
    rw [xs'.loans] at this
    exact (xs.loans base i).mpr (.inr (by simpa [Role.lends] using this))
  · subst eq eq'
    rw [obj] at field
    exact ⟨c,b,old,ex,obj,.inl (Array.getElem?_eq_some_iff.mp field).choose⟩

/-- No incoming edge can point at an exclusive cell with a local share.
Raise its rank above every other cell when attaching a new child. -/
theorem storeLayout {o p : OpenSlots} {r s : Shares} {b : Constructor a} (ok : Maintained m h o r)
    (othersClosed : ∀ n, n ≠ j → p i n = false → o i n = false)
    (old : h[i]? = some c) (ex : c.exclusive) (owner : 0 < s i)
    (paid : r = pay s v) (val : v.matchesType .tobject)
    (obj : c.object = .ctor b) (field : b.objectFields[j]? = some w) :
    let next := {b with objectFields := b.objectFields.setIfInBounds j v}
    ObjectWF m (.ctor next) ∧
      Attaches h o p i (.ctor next) := by
  simp [HeapCell.exclusive] at ex
  obtain ⟨⟨⟨lc,hp⟩,hf⟩,one⟩ := ex
  obtain ⟨wf,rc⟩ := ok.account.atCell old lc
  simp [ValidRC,hp,hf,one] at rc
  have num : r i = s i + if v.loc? = some i then 1 else 0 := by rw [paid]; rfl
  have empty : slotCount h o i = 0 := by omega
  have neq : ¬ pointsTo v i := by
    intro pt
    rw [show v.loc? = some i from pt] at num; simp at num; omega
  have live (l) (pt : pointsTo v l) : LiveAt h l := by
    apply ok.account.liveAt
    rw [paid]; simp [pay,show v.loc? = some l from pt]; omega
  let next := {b with objectFields := b.objectFields.setIfInBounds j v}
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  have placed : next.objectFields[j]? = some v := by simp [next,lt]
  have others (n) (ne : n ≠ j) : next.objectFields[n]? = b.objectFields[n]? := by
    simp [next,Ne.symm ne]
  rw [obj] at wf
  have layout : ObjectWF m (.ctor next) := by
    have same : next.layout = b.layout := by simp [next,Constructor.layout]
    refine ⟨wf.1,same ▸ wf.2.1,same ▸ wf.2.2.1,same ▸ wf.2.2.2.1,?_⟩
    intro u mem
    obtain ⟨n,e⟩ := List.mem_iff_getElem?.mp (show u ∈ next.objectFields.toList by simpa using mem)
    rw [Array.getElem?_toList] at e
    by_cases eq : n = j
    · subst n; rw [placed] at e; cases e; exact val
    · rw [others _ eq] at e
      exact wf.2.2.2.2 _ (Array.mem_of_getElem? e)
  constructor
  · exact layout
  · obtain ⟨rank,edges,bounded⟩ := ok.bounded
    have other {q : Nat} {c : HeapCell a} {n : Nat} {u l} (cell : h[q]? = some c) (alive : c.live)
        (get : c.object.fields[n]? = some u) (closed : o q n = false) (pt : pointsTo u l) : l ≠ i := by
      intro eq; subst l
      have pos := edge_count cell alive get closed pt
      omega
    refine ⟨fun l => if l = i then h.size else rank l,?_,?_⟩
    · intro q cell n u l atQ alive get cl pt
      obtain ⟨below,perm⟩ := edges q cell n u l atQ alive get cl pt
      dsimp only
      rw [ite_eq_right (other atQ alive get cl pt)]
      split
      · exact ⟨Nat.lt_trans below (bounded q ⟨cell,atQ,alive⟩),perm⟩
      · exact ⟨below,perm⟩
    · intro n u l get cl pt
      change next.objectFields[n]? = some u at get
      dsimp only
      rw [ite_eq_left rfl]
      by_cases eq : n = j
      · subst n; rw [placed] at get; cases get
        rw [ite_eq_right (show l ≠ i by intro e; subst l; exact neq pt)]
        exact bounded l (live l pt)
      · rw [others _ eq] at get
        have edge : c.object.fields[n]? = some u := by rw [obj]; exact get
        rw [ite_eq_right (other old lc edge (othersClosed n eq cl) pt)]
        exact Nat.lt_trans (edges i c n u l old lc edge (othersClosed n eq cl) pt).1 (bounded i ⟨c,old,lc⟩)

/-- The value of field `j` goes back to the object. -/
theorem closeSlot (xs : Focus μ v (.hollow js) ρ) (pt : pointsTo v l) (mem : js.contains j)
    (old : h[l]? = some c) (ex : c.exclusive) (field : c.object.fields[j]? = some w)
    {b : Constructor a} (obj : c.object = .ctor b)
    (listed : ∃ q ∈ G, q.loc = l ∧ q.fields = c.object.fields)
    (maint : Maintained m h (holes μ) (sharesOf hold base μ))
    (ys : Focus μ w s ρ') (solid : ∀ k, s.opens k = false)
    (ys' : Focus μ' w s' ρ') (more : s.shares = s'.shares + 1) (solid' : ∀ k, s'.opens k = false) (own : s'.lends = false)
    (xs' : Focus μ' v (.hollow js) ρ₁) (zs : Focus ν v r ρ₁) (one : r.shares = 1) (loan : r.lends = false)
    (slots : ∀ k, r.opens k = (js.contains k && k != j)) :
    Shift h G hold base μ ν ∧ ∀ i k, holes ν i k → holes μ i k := by
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have pay1 : 0 < (Role.hollow js).shares := Nat.one_pos
  obtain ⟨_,_,none,_,_⟩ := xs.alone pt pay1 maint old ex
  have mid : ∀ i k, holes μ' i k ↔ holes μ i k := fun i k => by rw [ys.opened,ys'.opened,solid k,solid' k]
  have free : ∀ k, ¬ holes ρ₁ l k := fun k opened => by
    have := holes_hollows opened
    have := countLocals ρ₁ base l
    have e1 := xs.count base l; have e2 := xs'.count base l
    have e3 := ys.count base l; have e4 := ys'.count base l
    rw [ite_eq_left pt] at e1 e2
    split at e3 <;> simp_all <;> omega
  have ptIff : ∀ i, pointsTo v i ↔ i = l := fun i => by unfold pointsTo at pt ⊢; rw [pt]; simp [eq_comm]
  have hν : ∀ i k, holes ν i k ↔ holes μ i k ∧ ¬ (i = l ∧ k = j) := by
    intro i k
    rw [zs.opened,slots,← mid,xs'.opened,ptIff]
    change _ ↔ ((js.contains k ∧ _) ∨ _) ∧ _
    have := free k
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq]
    grind
  have grow : ∀ i, (locals μ base).owned.count i = (locals ν base).owned.count i + if pointsTo w i then 1 else 0 := by
    intro i
    have e1 := xs'.count base i; have e2 := zs.count base i
    have e3 := ys.count base i; have e4 := ys'.count base i
    rw [more] at e3; rw [one] at e2
    change _ = (if _ then 1 else 0) + _ at e1
    split at e1 <;> split at e3 <;> simp_all <;> omega
  have eq : (holes μ).close l j = holes ν := by
    funext i k
    rw [Bool.eq_iff_iff,hν]
    simp only [OpenSlots.close]
    split
    next h => simp only [Bool.and_eq_true,beq_iff_eq] at h; simp [h]
    next h => simp only [Bool.and_eq_true,beq_iff_eq] at h; simp [h]
  have opened : holes μ l j := (xs.opened l j).mpr (.inl ⟨mem,pt⟩)
  have paid : sharesOf hold base μ = pay (sharesOf hold base ν) w := by
    funext i
    unfold sharesOf pay
    rw [grow]; unfold pointsTo; by_cases p : w.loc? = some i <;> simp [p] <;> omega
  have owner : 0 < (locals ν base).owned.count l := by rw [zs.count,ite_eq_left pt]; omega
  refine ⟨⟨?_,?_,?_,fun i k h => .inl ((hν i k).mp h).1⟩,fun i k h => ((hν i k).mp h).1⟩
  · have wf := (maint.account.atCell old live).1
    rw [obj] at wf
    have field' : b.objectFields[j]? = some w := by rw [obj] at field; exact field
    have att := (storeLayout (p := (holes μ).close l j) maint (fun n ne h => by
        simpa [OpenSlots.close,ne] using h) old ex (s := sharesOf hold base ν) (by unfold sharesOf; omega) paid
        (wf.2.2.2.2 _ (Array.mem_of_getElem? field')) obj field').2
    have same : ({b with objectFields := b.objectFields.setIfInBounds j w} : Constructor a) = b := by
      have : b.objectFields.setIfInBounds j w = b.objectFields := by
        apply Array.ext_getElem?
        intro n; rw [Array.getElem?_setIfInBounds]
        split
        next e => subst e; rw [field',ite_eq_left (Array.getElem?_eq_some_iff.mp field').choose]
        next => rfl
      rw [this]
    rw [same,← obj] at att
    rw [paid]
    exact eq ▸ Ghost.put old ex opened field att
  · intro i path
    induction path with
    | @own i mem =>
      by_cases p : pointsTo w i
      · obtain ⟨q,cell,at_,same⟩ := listed
        refine .field (b := j) cell (at_ ▸ .own (List.count_pos_iff.mp owner)) (same ▸ field) ?_ p
        rw [at_]; exact Bool.eq_false_iff.mpr fun h => ((hν l j).mp h).2 ⟨rfl,rfl⟩
      · exact .own (List.count_pos_iff.mp (by
          have := List.count_pos_iff.mpr mem; rw [grow,ite_eq_right p] at this; omega))
    | field cell _ f shut pt' ih =>
      exact .field cell ih f (Bool.eq_false_iff.mpr fun h => by
        rw [((hν _ _).mp h).1] at shut; contradiction) pt'
  · intro i mem
    rw [zs.loans,loan] at mem
    have := (xs'.loans base i).mpr (.inr (by simpa using mem))
    rw [ys'.loans,own] at this
    exact (ys.loans base i).mpr (.inr (by simpa using this))

/-- A role with the same share, no loan and the same open fields. -/
theorem relabelSlot (xs : Focus μ v r ρ) (ys : Focus ν v s ρ) (same : r.shares = s.shares) (loan : s.lends = false)
    (slots : ∀ k, r.opens k = s.opens k) : Shift h G hold base μ ν := by
  have cnt : ∀ i, (locals μ base).owned.count i = (locals ν base).owned.count i := fun i => by
    rw [xs.count,ys.count,same]
  have hol : holes μ = holes ν := by funext i k; rw [Bool.eq_iff_iff,xs.opened,ys.opened,slots]
  refine ⟨?_,fun i path => ?_,fun i mem => ?_,fun i k h => .inl (hol ▸ h)⟩
  · rw [hol,show sharesOf hold base μ = sharesOf hold base ν from funext fun i => by unfold sharesOf; rw [cnt]]
    exact .refl
  · rw [← hol]
    exact path.mono (fun _ h => h) fun i mem => List.count_pos_iff.mp (cnt i ▸ List.count_pos_iff.mpr mem)
  · rw [ys.loans,loan] at mem
    exact (xs.loans base i).mpr (.inr (by simpa using mem))

/-- A slot that no constructor has opens and closes without a share. -/
theorem reserveSlot (xs : Focus μ v r ρ) (pt : pointsTo v l) (ys : Focus ν v s ρ) (same : r.shares = s.shares)
    (loan : s.lends = false) (far : ObjectLayoutLimits.leanC.maxObjectFields ≤ j)
    (slots : ∀ k, k ≠ j → r.opens k = s.opens k) (old : h[l]? = some c) (ex : c.exclusive) {b : Constructor a}
    (obj : c.object = .ctor b) (kept : Kept h G) (maint : Maintained m h (holes μ) (sharesOf hold base μ)) :
    Shift h G hold base μ ν ∧ (∀ i k, holes ν i k → holes μ i k ∨ i = l) ∧
      (s.opens j = false → ∀ i k, holes ν i k → holes μ i k) := by
  have cnt : ∀ i, (locals μ base).owned.count i = (locals ν base).owned.count i := fun i => by
    rw [xs.count,ys.count,same]
  have ptIff : ∀ i, pointsTo v i ↔ i = l := fun i => by unfold pointsTo at pt ⊢; rw [pt]; simp [eq_comm]
  have apart : ∀ i k, holes ν i k ≠ holes μ i k → i = l ∧ k = j := by
    intro i k ne
    rw [ne_eq,Bool.eq_iff_iff,xs.opened,ys.opened,ptIff] at ne
    by_cases e : k = j
    · refine ⟨Classical.byContradiction fun e' => ne ?_,e⟩
      simp [e']
    · rw [slots k e] at ne; exact (ne Iff.rfl).elim
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  refine ⟨⟨?_,fun i path => ?_,fun i mem => ?_,fun i k h => ?_⟩,fun i k h => ?_,fun shut i k h => ?_⟩
  · rw [show sharesOf hold base ν = sharesOf hold base μ from funext fun i => by unfold sharesOf; rw [cnt]]
    exact .reserve fun i k ne => by obtain ⟨rfl,rfl⟩ := apart i k ne; exact ⟨far,c,b,old,obj⟩
  · induction path with
    | own mem => exact .own (List.count_pos_iff.mp (cnt _ ▸ List.count_pos_iff.mpr mem))
    | @field q n u i cell path f shut pt' ih =>
      refine .field cell ih f ?_ pt'
      apply Classical.byContradiction; intro ne
      obtain ⟨at_,rfl⟩ := apart q.loc n (by rw [shut]; exact ne)
      obtain ⟨d,e,eq,_⟩ := kept q cell
      rw [at_,old] at e; cases e
      rw [← eq,obj] at f
      have wf := (maint.account.atCell old live).1
      rw [obj] at wf
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp f).choose (Nat.le_trans wf.2.1 far))
  · rw [ys.loans,loan] at mem
    exact (xs.loans base i).mpr (.inr (by simpa using mem))
  · by_cases e : holes ν i k = holes μ i k
    · exact .inl (e ▸ h)
    · obtain ⟨rfl,rfl⟩ := apart i k e
      exact .inr ⟨c,b,old,ex,obj,.inr far⟩
  · by_cases e : holes ν i k = holes μ i k
    · exact .inl (e ▸ h)
    · exact .inr (apart i k e).1
  · by_cases e : holes ν i k = holes μ i k
    · exact e ▸ h
    · obtain ⟨rfl,rfl⟩ := apart i k e
      rcases (ys.opened _ _).mp h with ⟨h,_⟩ | h
      · rw [shut] at h; contradiction
      · exact (xs.opened _ _).mpr (.inr h)

/-- The cells after a write to the object at `l`. -/
def rewrite (G : Cells a) (l : Location) (b : Constructor a) : Cells a :=
  ⟨l,b.objectFields,true⟩ :: G.filter (·.loc != l)

/-- A store fills field `j` with a value that the body owns. -/
theorem storeSlot {b : Constructor a} {δ : Locals a} (xs : Focus μ v (.hollow js) ρ) (pt : pointsTo v l)
    (mem : js.contains j) (old : h[l]? = some c) (ex : c.exclusive) (obj : c.object = .ctor b)
    (inside : j < b.objectFields.size) (val : w.matchesType .tobject) (kept : Kept h G)
    (maint : Maintained m h (holes μ) (sharesOf hold base μ))
    (spend : ∀ i, (locals μ base).owned.count i = (locals δ base).owned.count i + if pointsTo w i then 1 else 0)
    (still : holes δ = holes μ) (less : ∀ i ∈ (locals δ base).borrowed, i ∈ (locals μ base).borrowed)
    (xs' : Focus δ v (.hollow js) ρ₁) (zs : Focus ν v r ρ₁) (one : r.shares = 1) (loan : r.lends = false)
    (slots : ∀ k, r.opens k = (js.contains k && k != j)) :
    let next : Constructor a := {b with objectFields := b.objectFields.setIfInBounds j w}
    RowChange m l c {c with object := .ctor next} (holes μ) (holes ν) (sharesOf hold base μ) (sharesOf hold base ν) ∧
    Attaches h (holes μ) (holes ν) l (.ctor next) ∧
    (∀ i, Anchored G (locals μ base).owned (holes μ) i →
      Anchored (rewrite G l next) (locals ν base).owned (holes ν) i) ∧
    (∀ i ∈ (locals ν base).borrowed, i ∈ (locals μ base).borrowed) ∧
    ∀ i k, holes ν i k ↔ holes μ i k ∧ ¬ (i = l ∧ k = j) := by
  intro next
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  obtain ⟨_,_,_,_,_⟩ := xs.alone pt (r := .hollow js) Nat.one_pos maint old ex
  have ptIff : ∀ i, pointsTo v i ↔ i = l := fun i => by unfold pointsTo at pt ⊢; rw [pt]; simp [eq_comm]
  have free : ∀ k, ¬ holes ρ₁ l k := fun k opened => by
    have := holes_hollows opened
    have := countLocals ρ₁ base l
    have e1 := xs.count base l; have e2 := xs'.count base l
    have e3 := spend l
    rw [ite_eq_left pt] at e1 e2
    split at e3 <;> simp_all <;> omega
  have hν : ∀ i k, holes ν i k ↔ holes μ i k ∧ ¬ (i = l ∧ k = j) := by
    intro i k
    rw [zs.opened,slots,← still,xs'.opened,ptIff]
    change _ ↔ ((js.contains k ∧ _) ∨ _) ∧ _
    have := free k
    simp only [Bool.and_eq_true,bne_iff_ne,ne_eq]
    grind
  have grow : ∀ i, (locals μ base).owned.count i = (locals ν base).owned.count i + if pointsTo w i then 1 else 0 := by
    intro i
    have e1 := xs'.count base i; have e2 := zs.count base i
    rw [one] at e2
    change _ = (if _ then 1 else 0) + _ at e1
    rw [spend,e1,e2]
  have eq : (holes μ).close l j = holes ν := by
    funext i k
    rw [Bool.eq_iff_iff,hν]
    simp only [OpenSlots.close]
    split
    next h => simp only [Bool.and_eq_true,beq_iff_eq] at h; simp [h]
    next h => simp only [Bool.and_eq_true,beq_iff_eq] at h; simp [h]
  have opened : holes μ l j := (xs.opened l j).mpr (.inl ⟨mem,pt⟩)
  have paid : sharesOf hold base μ = pay (sharesOf hold base ν) w := by
    funext i
    unfold sharesOf pay
    rw [grow]; unfold pointsTo; by_cases p : w.loc? = some i <;> simp [p] <;> omega
  have owner : 0 < (locals ν base).owned.count l := by rw [zs.count,ite_eq_left pt]; omega
  obtain ⟨u,field⟩ : ∃ u, b.objectFields[j]? = some u := ⟨_,Array.getElem?_eq_getElem inside⟩
  obtain ⟨wf,att⟩ := storeLayout (p := (holes μ).close l j) maint (fun n ne h => by
    simpa [OpenSlots.close,ne] using h) old ex (s := sharesOf hold base ν) (by unfold sharesOf; omega) paid val obj field
  refine ⟨?_,eq ▸ att,?_,?_,hν⟩
  · rw [paid,← eq]
    exact RowChange.store (d := {c with object := .ctor next}) live opened
      (by simp [HeapObject.fields,next,inside]) wf (by simp [obj,next,HeapObject.fields])
      (by intro n ne; simp [obj,next,HeapObject.fields,Ne.symm ne])
  · have top : (⟨l,next.objectFields,true⟩ : Cell a) ∈ rewrite G l next := List.mem_cons_self
    have own : Anchored (rewrite G l next) (locals ν base).owned (holes ν) l := .own (List.count_pos_iff.mp owner)
    intro i path
    induction path with
    | @own i mem =>
      by_cases p : pointsTo w i
      · refine .field (b := j) top own (by simp [next,inside]) ?_ p
        exact Bool.eq_false_iff.mpr fun h => ((hν l j).mp h).2 ⟨rfl,rfl⟩
      · exact .own (List.count_pos_iff.mp (by
          have := List.count_pos_iff.mpr mem; rw [grow,ite_eq_right p] at this; omega))
    | @field q n u i cell _ f shut pt' ih =>
      have shut' : holes ν q.loc n = false := Bool.eq_false_iff.mpr fun h => by
        rw [((hν _ _).mp h).1] at shut; contradiction
      by_cases here : q.loc = l
      · have ne : n ≠ j := fun e => by rw [here,e,opened] at shut; contradiction
        obtain ⟨d,e,same,_⟩ := kept q cell
        rw [here,old] at e; cases e
        rw [← same,obj] at f
        rw [here] at shut'
        refine .field (b := n) top own ?_ shut' pt'
        change (b.objectFields.setIfInBounds j w)[n]? = some u
        rw [Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm ne)]; exact f
      · exact .field (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨cell,by simpa using here⟩)) ih f shut' pt'
  · intro i mem
    rw [zs.loans,loan] at mem
    exact less i ((xs'.loans base i).mpr (.inr (by simpa using mem)))

end Fir.LeanIR.Spec.RC
