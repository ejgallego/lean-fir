module

public import Fir.LeanIR.Spec.Ownership.Open

/-! Writes to an exclusive object: fill an open field, and write the scalar area or the tag. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}
  {F G : Cells a} {Φ : Facts} {Γ Δ Θ : Context} {result t u : ImpureType} {k : Code} {x y : FVarId}
  {γ δ σ : Locals a} {base hold fund : List Location} {fr : List (Frame a)} {sc : Scope a} {rt : Runtime a} {h : Heap a}
  {v w : Value a} {i l : Location} {j : Nat} {js : List Nat}

/-- The value of an argument moves out of the body. -/
def spendArg : Arg → Context → Option Context
  | .fvar y, Γ => match access .spend y Γ with
    | some (u,Δ) => if u.isObjectField then some Δ else none
    | none => none
  | .erased, Γ => some Γ
  | _, _ => none

theorem spendArg_sound {arg : Arg} (use : spendArg arg Γ = some Δ) (model : Models fund Γ γ) (names : sc.env = env γ) :
    ∃ v δ, sc.arg arg = .ok v ∧ v.matchesType .tobject ∧ Models fund Δ δ ∧ env δ = env γ ∧ Subreads γ δ ∧
      holes δ = holes γ ∧ (locals γ fund).owned.Perm (tokens v ++ (locals δ fund).owned) ∧
      ∀ i ∈ (locals δ fund).borrowed, i ∈ (locals γ fund).borrowed := by
  cases arg with
  | type => contradiction
  | erased => cases use; exact ⟨.erased,γ,rfl,rfl,model,rfl,fun _ _ h => h,rfl,.refl _,fun _ h => h⟩
  | fvar y =>
    simp only [spendArg] at use
    split at use
    case h_2 => contradiction
    next u Δ' got =>
    split at use
    case isFalse => contradiction
    next ref =>
    cases use
    obtain ⟨v,δ,read,ty,post,same,sub,move⟩ := access_sound model got
    exact ⟨v,δ,(operand read names).lookup,(ty.widen (.inr ⟨rfl,ref⟩)).matches,post,same,sub,
      access_holes model got post same,move,borrowSubset model got post same⟩

theorem roleOf_setRole_ne {q : FVarId} {s : Role} (ne : q ≠ x) : roleOf q (setRole x s Γ) = roleOf q Γ := by
  induction Γ with
  | nil => rfl
  | cons b Γ ih =>
    unfold setRole
    by_cases e : x = b.name
    · subst e; simp [roleOf,beq_eq_false_iff_ne.mpr ne]
    · simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,↓reduceIte,roleOf,ih]

/-- Two bindings with a share of the same object count twice. -/
theorem Models.twoShares {O : List Location} {q : FVarId} {u : ImpureType} {s : Role} (model : Models O Γ γ)
    (xr : roleOf x Γ = some (t,r)) (qr : roleOf q Γ = some (u,s)) (ne : q ≠ x) (one : 0 < r.shares) (two : 0 < s.shares)
    (at_ : (env γ).lookup x = some (.object (.heap l))) (at' : (env γ).lookup q = some (.object (.heap l)))
    (P : List Location) : 2 ≤ (locals γ P).owned.count l := by
  obtain ⟨v,ρ,look,_,_,xs,_,next⟩ := model.focus xr
  rw [at_] at look; cases look
  obtain ⟨δ,post,same,ys,_,_⟩ := next .moved trivial
  obtain ⟨w,τ,look,_,_,zs,_,_⟩ := post.focus ((roleOf_setRole_ne ne).trans qr)
  rw [same,at'] at look; cases look
  have c₁ := xs.count P l; have c₂ := ys.count P l; have c₃ := zs.count P l
  have pt : pointsTo (.object (.heap l) : Value a) l := rfl
  simp only [pt,↓reduceIte] at c₁ c₂ c₃
  have : Role.moved.shares = 0 := rfl
  omega

def Role.isHollow : Role → Bool
  | .hollow _ => true
  | _ => false

/-- `p` is no name of the open object `x`: it can be read, or it holds another open object. -/
def otherThan (x p : FVarId) (Γ : Context) : Bool :=
  (access .read p Γ).isSome || p != x && (roleOf p Γ).any (Role.isHollow ·.2)

/-- The facts that do not speak of field `j` of the object `x` that changes. That object is no operand, and it has one
owner. -/
def unwritten (x : FVarId) (j : Nat) (Γ : Context) (Φ : Facts) : Facts := Φ.filter fun f => match f.origin with
  | .slot p k => k != j || otherThan x p Γ
  | .element p _ => otherThan x p Γ
  | _ => true

theorem storeField {arg : Arg} (soft : tier = true) (real : j < ObjectLayoutLimits.leanC.maxObjectFields) (xr : roleOf x Γ = some (t,.hollow js)) (mem : js.contains j)
    (use : spendArg arg Γ = some Δ) (xr' : roleOf x Δ = some (t,.hollow js))
    (tail : Excl R m result (setRole x (hollowOf (js.filter (· != j))) Δ) x k J (unwritten x j Δ Φ)) :
    Body R m result Γ (.oset x j arg k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,ρ,look,_,grant,xs,_,_⟩ := here.model.focus xr
  obtain ⟨l,rfl⟩ : ∃ l, v = .object (.heap l) := by
    cases v with
    | object q => cases q <;> first | exact ⟨_,rfl⟩ | contradiction
    | _ => contradiction
  have get : sc.get x = .ok (.object (.heap l)) := get_iff.mpr (here.names ▸ look)
  obtain ⟨w,γ₁,read,val,model₁,same₁,sub₁,still₁,move,less⟩ := spendArg_sound use here.model here.names
  obtain ⟨v',ρ₁,look',_,_,xs₁,_,next₁⟩ := model₁.focus xr'
  rw [same₁,look] at look'; cases look'
  obtain ⟨one,loan,slots⟩ := hollowOf_shares (js.filter (· != j))
  obtain ⟨δ,post,same₂,zs,_,_⟩ := next₁ (hollowOf (js.filter (· != j))) (by
    cases js.filter (· != j) <;> first | trivial | exact grant)
  have eq := same₂.trans same₁
  apply readyWith
  intro pre p
  have opened : holes (γ ++ σ) l j := ((xs.under σ).opened l j).mpr (.inl ⟨mem,rfl⟩)
  obtain ⟨c,b,old,ex,obj,inside⟩ := pre.heap.permissions.cell pre.heap.maintained opened
  have inside : j < b.objectFields.size := inside.resolve_right (Nat.not_le.mpr real)
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have maint : Maintained m rt.heap (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) := stack.sharesOf ▸ pre.heap.maintained
  let next : Constructor a := {b with objectFields := b.objectFields.setIfInBounds j w}
  let out : Runtime a := {rt with heap := rt.heap.setIfInBounds l {c with object := .ctor next}}
  obtain ⟨row,att,path,loans,hol⟩ := storeSlot (w := w) (xs.under σ) rfl mem old ex obj inside val here.kept maint
    (δ := γ₁ ++ σ) (fun i => by
      rw [(splitRoots _ _ _).1,(splitRoots _ _ _).1,move.count_eq,List.count_append,Nat.add_comm]
      congr 1
      cases e : w.loc? <;> simp [tokens,pointsTo,e,List.count_cons])
    (holes_under still₁) (fun i mem => by
      rw [(splitRoots _ _ _).2] at mem ⊢
      exact List.mem_append.mpr ((List.mem_append.mp mem).imp_left (less i)))
    (xs₁.under σ) (zs.under σ) one loan (fun k => by rw [slots]; by_cases e : k = j <;> simp [e])
  have lt := (Array.getElem?_eq_some_iff.mp old).choose
  have new : out.heap[l]? = some {c with object := .ctor next} := by simp [out,lt]
  have elsewhere : ∀ i, i ≠ l → out.heap[i]? = rt.heap[i]? := fun i ne => by simp [out,Ne.symm ne]
  have kept : Kept out.heap (rewrite G l next) := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,new,rfl,fun _ => ⟨_,rfl⟩⟩
    · obtain ⟨mem,ne⟩ := List.mem_filter.mp mem
      obtain ⟨d,e,rest⟩ := here.kept q mem
      exact ⟨d,(elsewhere _ (by simpa using ne)).trans e,rest⟩
  have more : ∀ q ∈ F, q ∈ rewrite G l next := by
    intro q memF
    refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨here.more q memF,?_⟩)
    have closed := (stack.lift pre.heap (fun c mem => here.kept c (here.more c mem)) (stack.cells q memF) rfl).2.2 j
    simp only [bne_iff_ne,ne_eq]
    intro eq
    have := (xs.opened l j).mpr (.inl ⟨mem,rfl⟩)
    rw [← eq,closed] at this; contradiction
  have there : Here J result (unwritten x j Δ Φ) F base σ out.heap sc
      (setRole x (hollowOf (js.filter (· != j))) Δ) δ (rewrite G l next) := by
    refine ⟨post,here.names.trans eq.symm,here.res,here.joins,more,kept,?_,fun i mem => path i (here.loans i (loans i mem))⟩
    intro f mem
    obtain ⟨mem,keep⟩ := List.mem_filter.mp mem
    obtain ⟨u,at_,holds⟩ := here.facts f mem
    refine ⟨u,at_,?_⟩
    have apart : ∀ p q, otherThan x p Δ → sc.env.lookup p = some (.object (.heap q)) → q ≠ l := by
      intro p q yes at_ e
      rcases Bool.or_eq_true _ _ ▸ yes with yes | yes
      case inr =>
        subst e
        obtain ⟨ne,yes⟩ := Bool.and_eq_true _ _ ▸ yes
        obtain ⟨⟨u,s⟩,qr,hol⟩ := (Option.any_eq_true _ _).mp yes
        have two := model₁.twoShares xr' qr (by simpa using ne) Nat.one_pos
          (by cases s <;> first | contradiction | exact Nat.one_pos) (same₁ ▸ look)
          (by rw [same₁,← here.names]; exact at_) (locals σ base).owned
        have one : (codeRoots m fr (γ ++ σ) base).owned.count q = 1 := (pre.heap.permissions.openSlot q j opened).1
        rw [stack.owners,List.count_append,move.count_eq,List.count_append] at one
        omega
      obtain ⟨⟨_,_⟩,use⟩ := Option.isSome_iff_exists.mp yes
      obtain ⟨u',_,read,_⟩ := access_sound model₁ use
      have := lookup (sub₁ _ _ read)
      rw [← here.names,at_] at this; cases this
      exact stack.apart pre.heap.permissions (extend (sub₁ _ _ read) σ) opened (by rw [e]; rfl)
    have still : ∀ q ∈ G, q.loc ≠ l → q ∈ rewrite G l next := fun q mem ne =>
      List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem,by simpa using ne⟩)
    revert holds keep
    cases f.origin with
    | frame | «alias» => exact fun _ => id
    | built q n =>
      intro _ ⟨c',cell,get',is,ctor⟩
      by_cases e : c'.loc = l
      · refine ⟨⟨l,next.objectFields,true⟩,List.mem_cons_self,get',by rw [is,e],rfl,fun n mem => ?_⟩
        obtain ⟨d,e',same,_⟩ := here.kept c' cell
        rw [e,old] at e'; cases e'
        rw [← ctor.2 n mem,← same,obj]
        simp [next,HeapObject.fields]
      · exact ⟨c',still c' cell e,get',is,ctor⟩
    | slot q n =>
      intro keep ⟨c',cell,par,ctor,field⟩
      by_cases e : c'.loc = l
      · simp only [Bool.or_eq_true,bne_iff_ne,ne_eq] at keep
        have ne := keep.resolve_right fun yes => apart _ _ yes par e
        refine ⟨_,List.mem_cons_self,by rw [par,e],rfl,?_⟩
        obtain ⟨d,e',same,_⟩ := here.kept c' cell
        rw [e,old] at e'; cases e'
        rw [← same,obj] at field
        change (b.objectFields.setIfInBounds j w)[n]? = some u
        rw [Array.getElem?_setIfInBounds,ite_eq_right (Ne.symm ne)]; exact field
      · exact ⟨c',still c' cell e,par,ctor,field⟩
    | element q d =>
      intro keep holds
      exact holds.imp_right (.imp_right fun ⟨c',cell,n,par,field⟩ => ⟨c',still c' cell (apart _ _ keep par),n,par,field⟩)
  have ex' : ({c with object := .ctor next} : HeapCell a).exclusive := ex
  rw [← stack.sharesOf (γ := γ ++ σ),← stack.sharesOf (γ := δ ++ σ)] at row
  have after : Maintained m out.heap (holes (δ ++ σ)) (codeRoots m fr (δ ++ σ) base).shares :=
    pre.heap.maintained.row old ex row att
  refine advanceTo (dst := cut (δ ++ σ)) (next := ⟨.code sc k,fr,out⟩) soft ?_ (stack.align there.names)
    ⟨⟨_,_,_,_,.refl,writeUse get old ex obj row att,.refl⟩,?_⟩
    (tail stack cont out sc δ _ there ⟨l,_,get,new,ex'⟩)
  · intro o
    cases w with
    | scalar => contradiction
    | _ => simp [step,advance,runCode,read,get,modifyCtor,Value.loc?,live_of old live,ex,obj,inside,need,ensure,
        Bind.bind,Except.bind,pure,Except.pure,out,next]
  · refine after.rightsBy (stack.lenderLive after kept there.loans) fun i n op => ?_
    have was := ((hol i n).mp op).1
    refine ⟨?_,fun mem => ?_,?_⟩
    · have := holes_hollows op
      have := countLocals (δ ++ σ) base i
      rw [codeRoots,stack.saved,List.count_append]; omega
    · apply (pre.heap.permissions.openSlot i n was).2.2.1
      change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
      rw [codeRoots,stack.saved] at mem ⊢
      exact loans i mem
    · obtain ⟨c',b',e',ex',obj',lt'⟩ := pre.heap.permissions.cell pre.heap.maintained was
      by_cases e : i = l
      · subst e
        rw [old] at e'; cases e'
        rw [obj] at obj'; cases obj'
        exact ⟨_,next,new,ex,rfl,by simpa [Openable,next] using lt'⟩
      · exact ⟨c',b',(elsewhere i e).trans e',ex',obj',lt'⟩

/-! ### Free an object without its fields -/

/-- The object goes away. Every field was taken out before, so no share is lost. -/
theorem delete {n : Nat} (soft : tier = true) (xr : roleOf x Γ = some (t,.hollow (j :: js))) (known : sizeOf? Φ x = some n)
    (all : ∀ i < n, (j :: js).contains i) (tail : Body R m result (setRole x .moved Γ) k J Φ) :
    Body R m result Γ (.del x k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,ρ,look,_,grant,xs,_,next⟩ := here.model.focus xr
  obtain ⟨l,rfl⟩ : ∃ l, v = .object (.heap l) := by
    cases v with
    | object q => cases q <;> first | exact ⟨_,rfl⟩ | contradiction
    | _ => contradiction
  have get : sc.get x = .ok (.object (.heap l)) := get_iff.mpr (here.names ▸ look)
  obtain ⟨δ,post,same,ys,_,_⟩ := next .moved trivial
  apply readyWith
  intro pre p
  have opened : holes (γ ++ σ) l j := ((xs.under σ).opened l j).mpr (.inl ⟨by simp [Role.opens],rfl⟩)
  obtain ⟨c,b,old,ex,obj,_⟩ := pre.heap.permissions.cell pre.heap.maintained opened
  have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
  have maint : Maintained m rt.heap (holes (γ ++ σ)) (sharesOf hold base (γ ++ σ)) := stack.sharesOf ▸ pre.heap.maintained
  have size := sizeOf?_sound known here.facts here.kept (here.names ▸ look) old
  have all : ∀ i < c.object.fields.size, holes (γ ++ σ) l i := fun i lt =>
    ((xs.under σ).opened l i).mpr (.inl ⟨all i (size ▸ lt),rfl⟩)
  have alone := (xs.under σ).alone rfl Nat.one_pos maint old ex
  let out : Runtime a := {rt with heap := rt.heap.setIfInBounds l {c with live := false, rc := 0}}
  have cnt : ∀ i, (locals (γ ++ σ) base).owned.count i =
      (if (.object (.heap l) : Value a).loc? = some i then 1 else 0) + (locals (δ ++ σ) base).owned.count i := fun i => by
    have e1 := (xs.under σ).count base i; have e2 := (ys.under σ).count base i
    change _ = (if _ then 1 else 0) + _ at e1
    change _ = (if _ then 0 else 0) + _ at e2
    by_cases e : l = i <;> simp [pointsTo,Value.loc?,e] at e1 e2 ⊢ <;> omega
  have paid : sharesOf hold base (γ ++ σ) = pay (sharesOf hold base (δ ++ σ)) (.object (.heap l) : Value a) := by
    funext i
    have := cnt i
    by_cases e : l = i <;> simp [sharesOf,pay,Value.loc?,e] at this ⊢ <;> omega
  have hol : holes (δ ++ σ) = fun i k => if i == l then false else holes (γ ++ σ) i k := by
    funext i k
    rw [Bool.eq_iff_iff,(ys.under σ).opened]
    by_cases e : i = l
    · subst e
      simpa [Role.opens] using alone.2.2.2.2 k
    · rw [ite_eq_right (by simpa using e),(xs.under σ).opened]
      have : ¬ pointsTo (.object (.heap l) : Value a) i := fun pt => e (by cases pt; rfl)
      simp [Role.opens,this]
  have loans : ∀ i ∈ (locals (δ ++ σ) base).borrowed, i ∈ (locals (γ ++ σ) base).borrowed := fun i mem => by
    rw [(ys.under σ).loans] at mem
    exact ((xs.under σ).loans base i).mpr (.inr (by simpa [Role.lends] using mem))
  have away : ∀ i ∈ (locals (γ ++ σ) base).borrowed, i ≠ l := fun i mem e => by
    apply (pre.heap.permissions.openSlot l j opened).2.2.1
    change l ∈ (codeRoots m fr (γ ++ σ) base).borrowed
    rw [codeRoots,stack.saved]; exact e ▸ mem
  have path : ∀ i, Anchored G (locals (γ ++ σ) base).owned (holes (γ ++ σ)) i →
      i = l ∨ Anchored G (locals (δ ++ σ) base).owned (holes (δ ++ σ)) i := by
    intro i path
    induction path with
    | @own i mem =>
      by_cases e : i = l
      · exact .inl e
      · refine .inr (.own (List.count_pos_iff.mp ?_))
        have := List.count_pos_iff.mpr mem
        rw [cnt,ite_eq_right (by simp [Value.loc?]; exact Ne.symm e)] at this; omega
    | @field q n u i cell _ f shut pt ih =>
      have ne : q.loc ≠ l := fun e => by
        obtain ⟨d,e',same,_⟩ := here.kept q cell
        rw [e,old] at e'; cases e'
        rw [e] at shut
        rw [← same] at f
        rw [all n (Array.getElem?_eq_some_iff.mp f).choose] at shut; contradiction
      refine .inr (.field cell (ih.resolve_left ne) f ?_ pt)
      rw [hol]; simp [ne,shut]
  have kept : Kept out.heap G := here.kept.move (.setSame old rfl)
  have there : Here J result Φ F base σ out.heap sc (setRole x .moved Γ) δ G :=
    ⟨post,here.names.trans same.symm,here.res,here.joins,here.more,kept,here.facts,
      fun i mem => (path i (here.loans i (loans i mem))).resolve_left (away i (loans i mem))⟩
  have after : Maintained m out.heap (holes (δ ++ σ)) (codeRoots m fr (δ ++ σ) base).shares := by
    rw [stack.sharesOf,hol]; exact (paid ▸ maint).delete old ex all
  refine advanceTo (dst := cut (δ ++ σ)) (next := ⟨.code sc k,fr,out⟩) soft ?_ (stack.align there.names)
    ⟨⟨_,_,_,_,.refl,?_,.refl⟩,?_⟩ (tail stack cont out sc δ G there)
  · intro o
    simp [step,advance,runCode,get,Value.loc?,live_of old live,ex,obj,need,ensure,
      Bind.bind,Except.bind,pure,Except.pure,out]
  · refine ⟨(by intro h; rw [get] at h; cases h),?_⟩
    intro v idx cell ev ptr loc
    rw [get] at ev; cases ev; cases ptr; rw [old] at loc; cases loc
    refine ⟨?_,hol,all⟩
    change (codeRoots m fr (γ ++ σ) base).shares = pay (codeRoots m fr (δ ++ σ) base).shares _
    rw [stack.sharesOf,stack.sharesOf]; exact paid
  · refine after.rightsBy (stack.lenderLive after kept there.loans) fun i n op => ?_
    have was : i ≠ l ∧ holes (γ ++ σ) i n := by
      change holes (δ ++ σ) i n at op
      rw [hol] at op
      by_cases e : i = l <;> simp_all
    refine ⟨?_,fun mem => ?_,?_⟩
    · have := holes_hollows op
      have := countLocals (δ ++ σ) base i
      rw [codeRoots,stack.saved,List.count_append]; omega
    · apply (pre.heap.permissions.openSlot i n was.2).2.2.1
      change i ∈ (codeRoots m fr (γ ++ σ) base).borrowed
      rw [codeRoots,stack.saved] at mem ⊢
      exact loans i mem
    · obtain ⟨c',b',e',rest⟩ := pre.heap.permissions.cell pre.heap.maintained was.2
      exact ⟨c',b',by simpa [out,Ne.symm was.1] using e',rest⟩

/-! ### The scalar area and the tag -/

theorem storeTag {n : Nat} (soft : tier = true) (xr : roleOf x Γ = some (t,.hollow (j :: js)))
    (valid : n ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) (tail : Excl R m result Γ x k J Φ) :
    Body R m result Γ (.setTag x n k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨v,ρ,look,_,grant,xs,_,_⟩ := here.model.focus xr
  obtain ⟨l,rfl⟩ : ∃ l, v = .object (.heap l) := by
    cases v with
    | object q => cases q <;> first | exact ⟨_,rfl⟩ | contradiction
    | _ => contradiction
  have get : sc.get x = .ok (.object (.heap l)) := get_iff.mpr (here.names ▸ look)
  refine underPre trivial fun pre => ?_
  obtain ⟨c,b,old,ex,obj,_⟩ := pre.heap.permissions.cell pre.heap.maintained
    (((xs.under σ).opened l j).mpr (.inl ⟨by simp [Role.opens],rfl⟩))
  exact RC.fill soft (.inr (.inr ⟨_,_,rfl⟩)) (fillTag valid) tail.fresh stack cont rt sc γ G here l c b get old ex obj rfl

theorem storeWord {slot : Nat} (soft : tier = true) (read : access .read y Γ = some (.scalar .usize,Δ))
    (tail : Excl R m result Γ x k J Φ) : Excl R m result Γ x (.uset x slot y k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨i,c,get,old,ex⟩ := only
  by_cases ok : ∃ obj : Constructor a, c.object = .ctor obj ∧ obj.layout.numObjs ≤ slot ∧
        slot < obj.layout.numObjs + obj.layout.numUSizes
  · obtain ⟨obj,shape,fits⟩ := ok
    exact RC.fill soft (.inl ⟨_,_,_,rfl⟩) (fillWord read fits) tail.fresh
      stack cont rt sc γ G here i c obj get old ex shape rfl
  · apply readyWith
    intro _ p
    refine stopped soft (.word get old ex ok) ?_
    intro o next act
    have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
    obtain ⟨w,look,ty⟩ := getScalar here.model here.names read
    cases w <;> try contradiction
    have run := code_step act
    simp only [runCode,look,get,modifyCtor,Value.loc?,need,live_of old live,ensure,ex,
      ↓reduceIte,Bind.bind,Except.bind,pure,Except.pure] at run
    cases shape : c.object <;> rw [shape] at run <;> try contradiction
    rename_i obj
    obtain ⟨_,edit,_⟩ := bind_ok run
    obtain ⟨_,index,_⟩ := bind_ok edit
    unfold Constructor.usizeIndex at index
    obtain ⟨_,stepIx,_⟩ := bind_ok index
    obtain ⟨_,test,_⟩ := bind_ok stepIx
    exact ok ⟨obj,shape,by simpa [Constructor.layout] using ensure_ok test⟩

theorem storeScalar {slot off : Nat} {st : ScalarType} {e : Expr} (soft : tier = true)
    (read : access .read y Γ = some (.scalar st,Δ)) (ty : ImpureType.ofExpr? e = some (.scalar st)) (scalar : st ≠ .usize)
    (tail : Excl R m result Γ x k J Φ) : Excl R m result Γ x (.sset x slot off y e k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here only
  obtain ⟨i,c,get,old,ex⟩ := only
  by_cases ok : ∃ obj : Constructor a, c.object = .ctor obj ∧
      slot = obj.layout.numObjs + obj.layout.numUSizes ∧ off + st.byteWidth a ≤ obj.layout.scalarBytes
  · obtain ⟨obj,shape,fits⟩ := ok
    exact RC.fill soft (.inr (.inl ⟨_,_,_,_,_,rfl⟩)) (fillScalar read ty ⟨scalar,fits⟩) tail.fresh
      stack cont rt sc γ G here i c obj get old ex shape rfl
  · apply readyWith
    intro _ p
    refine stopped soft (.scalarSlot get old ex ty scalar ok) ?_
    intro o next act
    have live : c.live := by simp [HeapCell.exclusive] at ex; exact ex.1.1.1
    obtain ⟨w,look,rfl⟩ := getScalar here.model here.names read
    have run := code_step act
    have be : (ImpureType.scalar w.type == ImpureType.scalar w.type) = true := by cases w <;> rfl
    simp only [runCode,look,ty,Option.some_beq_some,be,get,modifyCtor,Value.loc?,need,live_of old live,
      ensure,ex,↓reduceIte,Bind.bind,Except.bind,pure,Except.pure] at run
    cases shape : c.object <;> rw [shape] at run <;> try contradiction
    rename_i obj
    obtain ⟨_,edit,_⟩ := bind_ok run
    unfold Constructor.write at edit
    obtain ⟨_,body,_⟩ := bind_ok edit
    obtain ⟨_,width,_⟩ := bind_ok body
    unfold Constructor.width at width
    obtain ⟨_,test,_⟩ := bind_ok width
    have fits := ensure_ok test
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fits
    exact ok ⟨obj,shape,fits.1.2,fits.2⟩

end Fir.LeanIR.Spec.RC
