module

public import Fir.LeanIR.Spec.Ownership.Invariant

/-! Representation and RC effects of producing lets. No heap tests are
assumed of an input beyond initial ownership and parameter types. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {Γ Δ : Context} {t u result : ImpureType} {hold : List Location}
  {k : Code} {d : LCNF.LetDecl .impure}
  {Φ : Facts} {tier clo lax : Bool} {R : Assumptions a tier clo lax} {J : Sites}

def bind (Γ : Context) (d : LCNF.LetDecl .impure) (t : ImpureType) : Context :=
  ⟨d.fvarId,t,.own 0⟩ :: Γ

theorem ownTokens {γ : Locals a} {v : Value a} {x : FVarId} {base : List Location} :
    (locals (⟨x,v,.own 0⟩ :: γ) base).owned = tokens v ++ (locals γ base).owned := by
  cases e : v.loc? <;> simp [tokens,locals,e]

/-- A new owned binding adds its tokens above the held shares. -/
theorem Stack.bound {F : Cells a} {m : Module} {fr : List (Frame a)} {σ : Locals a}
    {base : List Location} (stack : Stack m base fr σ F hold)
    (x : FVarId) (v : Value a) (γ : Locals a) :
    (codeRoots m fr ((⟨x,v,.own 0⟩ :: γ) ++ σ) base).owned.Perm
      (tokens v ++ (codeRoots m fr (γ ++ σ) base).owned) :=
  stack.under (by rw [ownTokens])

theorem fresh_away {ω : OpenSlots} {h : Heap a} (inside : ∀ i j, ω i j → i < h.size) :
    ∀ i j, ω i j → (freshValue h).loc? ≠ some i := by
  intro i j opened e
  have := inside i j opened
  simp [freshValue,Value.loc?] at e
  subst e; exact Nat.lt_irrefl _ this

theorem _root_.Fir.LeanIR.Spec.LeafEffect.away {ω : OpenSlots} {m : Module} {h g : Heap a} {v : Value a}
    (effect : LeafEffect m h g v) (inside : ∀ i j, ω i j → i < h.size) : ∀ i j, ω i j → v.loc? ≠ some i := by
  cases effect with
  | immediate none => intro _ _ _ e; rw [none] at e; contradiction
  | fresh => exact fresh_away inside

def Atomic (a : WordSize) (m : Module) (Γ : Context) (d : LCNF.LetDecl .impure)
    (t : ImpureType) : Prop :=
  ∀ {base} (h : Heap a) (sc : Scope a) (γ σ : Locals a), Models base Γ γ → sc.env = env γ →
    ∃ g v, Leaf h sc (γ ++ σ) d.value g v ∧ LeafEffect m h g v ∧ HasType v t

private theorem leaf_erased {h g : Heap a} {sc : Scope a} {γ : Locals a}
    {r : LCNF.LetValue .impure} (rule : Leaf h sc γ r g .erased) : r = .erased := by
  cases rule with
  | erased => rfl
  | @lit l _ _ run =>
    cases l with
    | nat n =>
      by_cases b : n ≤ a.maxTaggedPayload <;>
        simp [literal,b,tag,alloc,Bind.bind,Except.bind,pure,Except.pure] at run
    | _ => cases run
  | enum _ _ _ run => unfold tag at run; split at run <;> cases run
  | box _ _ run =>
    split at run
    · obtain ⟨_,bound,eq⟩ := bind_ok run
      cases eq
      unfold tag at bound; split at bound <;> cases bound
    · cases run

theorem keptProducer_of_leaf {h g : Heap a} {sc : Scope a} {γ : Locals a} {v : Value a}
    (rule : Leaf h sc γ d.value g v) (ty : ImpureType.ofExpr? d.type = some u)
    (ck : HasType v u) : KeptProducer m sc d clo lax := by
  by_cases erase : u = .erased ∨ u = .void
  · rw [ck.erased_eq erase] at rule
    simp [KeptProducer,leaf_erased rule]
  · apply keptProducer_of_type ty (not_or.mp erase)
    generalize d.value = val at rule ⊢
    cases rule <;> trivial

theorem _root_.Fir.LeanIR.Spec.LeafEffect.grow {m : Module} {h g : Heap a} {v : Value a} (effect : LeafEffect m h g v) :
    g = h ∨ ∃ c, g = h.push c := by
  cases effect with
  | immediate => exact .inl rfl
  | fresh => exact .inr ⟨_,rfl⟩

theorem Kept.grow {h g : Heap a} {F : Cells a} (kept : Kept h F) (grow : g = h ∨ ∃ c, g = h.push c) : Kept g F := by
  rcases grow with rfl | ⟨c,rfl⟩
  · exact kept
  · exact kept.move (.push _ c)

theorem atom (ty : ImpureType.ofExpr? d.type = some u) (fit : fits t u)
    (rhs : Atomic a m Γ d t) (tail : Body R m result (bind Γ d t) k J (prune Φ d.fvarId)) :
    Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  obtain ⟨g,v,rule,effect,val⟩ := rhs rt.heap sc γ σ here.model here.names
  have ck := fits_sound fit val
  apply ready
  refine ⟨keptProducer_of_leaf rule ty ck,?_⟩
  intro pre p
  obtain ⟨back,framed⟩ := here.still stack pre.heap
  refine ⟨cut ((⟨d.fvarId,v,.own 0⟩ :: γ) ++ σ),framedStep rfl (.leaf rule ty ck effect
    (stack.bindTo _ _ here.names effect.grow back) (stack.bound _ _ _))
    (stack.fresh framed (effect.away fun _ _ => pre.heap.permissions.inside pre.heap.maintained)),?_⟩
  · intro o _ next e
    have run := code_step e
    rw [rule.run ty ck] at run
    cases run; exact tail stack cont _ _ _ G (here.bind d.fvarId val (here.kept.grow effect.grow))

def literalType (a : WordSize) : LCNF.LitValue → ImpureType
  | .nat n => if n ≤ a.maxTaggedPayload then .tagged else .object
  | l => ImpureType.ofLiteral l

theorem literal_ok {l : LCNF.LitValue} (rhs : d.value = .lit l) :
    Atomic a m Γ d (literalType a l) := by
  intro base h sc γ σ _ _
  rw [rhs]
  cases l with
  | nat n =>
    by_cases b : n ≤ a.maxTaggedPayload
    · refine ⟨h,.object (.tagged n b),.lit ?_,.immediate rfl,?_⟩
      · simp [literal,b,tag,Bind.bind,Except.bind]; rfl
      · simp [literalType,b]; rfl
    · refine ⟨_,_,.lit ?_,.fresh (obj := .natural n) (Nat.lt_of_not_ge b) rfl,?_⟩
      · simp [literal,b]; rfl
      · simp [literalType,b]; rfl
  | str s => exact ⟨_,_,.lit rfl,.fresh (obj := .string s) trivial rfl,rfl⟩
  | _ => exact ⟨_,_,.lit rfl,.immediate rfl,rfl⟩

theorem erased_ok (rhs : d.value = .erased) : Atomic a m Γ d .erased := by
  intro base h sc γ σ _ _
  rw [rhs]; exact ⟨_,_,.erased,.immediate rfl,rfl⟩

theorem enum_ok {info : LCNF.CtorInfo} {args : Array Arg}
    (rhs : d.value = .ctor info args) (ref : info.isRef = false)
    (layout : layoutFits a .leanC info) (size : args.size = info.size) :
    Atomic a m Γ d .tagged := by
  intro base h sc γ σ _ _
  have b : info.cidx ≤ a.maxTaggedPayload := by simpa [layoutFits,ref] using layout
  rw [rhs]
  exact ⟨_,.object (.tagged _ b),.enum ref layout size (by simp [tag,b]),.immediate rfl,rfl⟩

private theorem box_bound {s : ScalarValue a} (tagged : s.type.boxIsTagged a) :
    s.bits ≤ a.maxTaggedPayload := by
  cases a <;> cases s <;> try contradiction
  all_goals
    rename_i n
    have h := n.toNat_lt
    simp [ScalarValue.bits,WordSize.maxTaggedPayload] <;> omega

def boxType (a : WordSize) (st : ScalarType) := if st.boxIsTagged a then ImpureType.tagged else .object

theorem box_ok {e : Expr} {x : FVarId} {st : ScalarType}
    (rhs : d.value = .box e x) (repr : ImpureType.ofExpr? e = some (.scalar st))
    (get : access .read x Γ = some (.scalar st,Δ)) :
    Atomic a m Γ d (boxType a st) := by
  intro base h sc γ σ model eq
  obtain ⟨v,_,read,ty,_⟩ := access_sound model get
  have mt := ty.matches
  rw [rhs]
  cases v with
  | object o => cases o <;> contradiction
  | erased => contradiction
  | scalar s =>
    have same : st = s.type := by
      cases s <;> cases st <;> first | rfl | contradiction
    subst st
    have op : Operand (γ ++ σ) sc x (.scalar s) := ⟨(operand read eq).lookup,extend read _⟩
    by_cases tagged : s.type.boxIsTagged a
    · have b := box_bound tagged
      refine ⟨h,.object (.tagged _ b),.box op repr ?_,.immediate rfl,?_⟩
      · simp [tagged,tag,b,Bind.bind,Except.bind]; rfl
      · simp [boxType,tagged]; rfl
    · refine ⟨_,_,.box op repr ?_,.fresh (obj := .boxed s) (Bool.eq_false_iff.mpr tagged) rfl,?_⟩
      · simp [tagged]; rfl
      · simp [boxType,tagged]; rfl

/-- A constructor under initialization. Its exclusive header and exact
layout are known from allocation, independently of the input data. -/
def Initializing (R : Assumptions a tier clo lax) (m : Module) (result : ImpureType) (J : Sites)
    (Γ : Context) (x : FVarId) (layout : ConstructorLayout) (k : Code) (Φ : Facts := []) : Prop :=
  ∀ {base fr σ F hold}, Stack m base fr σ F hold → Returns R m base fr σ result F →
    ∀ (rt : Runtime a) (sc : Scope a) (γ : Locals a) (G : Cells a), Here J result Φ F base σ rt.heap sc Γ γ G →
      ∀ i (c : HeapCell a) (b : Constructor a), sc.get x = .ok (.object (.heap i)) →
        rt.heap[i]? = some c → c.exclusive → c.object = .ctor b → b.layout = layout →
        Ready R m base ⟨.code sc k,fr,rt⟩ (cut (γ ++ σ))

theorem initialized {x layout} (proof : Body R m result Γ k J Φ) :
    Initializing R m result J Γ x layout k Φ :=
  fun stack cont rt sc γ G here _ _ _ _ _ _ _ _ => proof stack cont rt sc γ G here

theorem constructor_ok {info : LCNF.CtorInfo} {args : Array Arg}
    (ty : ImpureType.ofExpr? d.type = some .object)
    (rhs : d.value = .ctor info args) (ref : info.isRef)
    (layout : layoutFits a .leanC info) (size : args.size = info.size)
    (ev : arguments Γ (fields args.toList) args.toList = some Δ) (ok : steady Φ Δ)
    (tail : Initializing R m result J (bind Δ d .object) d.fvarId ⟨info.size,info.usize,info.ssize⟩ k
      (prune Φ d.fvarId)) : Body R m result Γ (.let d k) J Φ := by
  intro base fr σ F hold stack cont rt sc γ G here
  have model := here.model
  obtain ⟨vs,δ,ls,ops,pass,post,same,move⟩ := arguments_sound model here.names ev
  obtain ⟨rfl,all⟩ := pass.fields_ok
  let v := freshValue rt.heap
  let δ' : Locals a := ⟨d.fvarId,v,.own 0⟩ :: δ
  apply ready
  refine ⟨keptProducer_of_type ty (by simp) (by rw [rhs]; trivial),?_⟩
  intro pre p
  have still := arguments_holes model ev post same
  have sub := arguments_sub model ev post same
  obtain ⟨moved,dest,framed⟩ := here.spent stack pre.heap post same still sub ok (arguments_loans model ev post same) move
  have next := here.spend stack pre.heap post same still sub ok here.kept
  refine ⟨cut (δ' ++ σ),framedStep (δ := δ') still (.ctor rhs ty ref layout size (extendArgs ops σ)
    (by simpa using all) (stack.bindTo _ _ next.names (.inr ⟨_,rfl⟩) dest.sponsors) (codeRoots m fr (δ ++ σ) base) moved
    (stack.under (.refl _)))
    (stack.fresh framed (fresh_away fun _ _ => pre.heap.permissions.inside pre.heap.maintained)),?_⟩
  · intro o _ out e
    have run := code_step e
    simp [runCode,evalLet,rhs,ty,ref,layout,size,ops.1,need,ensure,Bind.bind,Except.bind,
      pure,Except.pure,alloc,continueLet,checkedValue,Value.matchesType] at run
    cases run
    refine tail stack cont _ _ _ G (next.bind (v := v) (t := .object) d.fvarId rfl (here.kept.move (.push _ _))) rt.heap.size
      {object := ctorObject info vs} _ ?_ ?_ rfl rfl ?_
    · simp [Scope.get,need]
    · simp [ctorObject]
    · simp [Constructor.layout,(arg_count ops).trans size]

end Fir.LeanIR.Spec.RC
