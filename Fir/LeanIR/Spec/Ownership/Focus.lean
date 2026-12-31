module

public import Fir.LeanIR.Spec.Ownership.Write

/-! A step on an open object changes the role of one or two bindings. Name the binding that changes, and say what the
other bindings contribute to the shares, the loans and the open slots. -/

@[expose] public section
namespace Fir.LeanIR.Spec.RC
open Lean Lean.Compiler
variable {a : WordSize} {m : Module} {Γ Δ : Context} {γ δ ρ σ : Locals a} {x : FVarId} {t : ImpureType} {r s : Role}
  {v : Value a} {base : List Location} {h : Heap a} {F G : Cells a} {o p : OpenSlots} {i : Location} {j : Nat}

/-- The first binding of a name. -/
def roleOf (x : FVarId) : Context → Option (ImpureType × Role)
  | [] => none
  | b :: Γ => if x == b.name then some (b.type,b.role) else roleOf x Γ

def setRole (x : FVarId) (r : Role) : Context → Context
  | [] => []
  | b :: Γ => if x == b.name then {b with role := r} :: Γ else b :: setRole x r Γ

def _root_.Fir.LeanIR.Spec.Role.shares : Role → Nat
  | .own n => n+1
  | .loan n => n
  | .hollow _ | .flag _ => 1
  | .moved => 0

def _root_.Fir.LeanIR.Spec.Role.lends : Role → Bool
  | .loan _ => true
  | _ => false

def _root_.Fir.LeanIR.Spec.Role.opens (j : Nat) : Role → Bool
  | .hollow js => js.contains j
  | _ => false

instance (v : Value a) (i : Location) : Decidable (pointsTo v i) := inferInstanceAs (Decidable (v.loc? = some i))

/-- One binding of `γ` has the value `v` and the role `r`. The others are `ρ`. -/
structure Focus (γ : Locals a) (v : Value a) (r : Role) (ρ : Locals a) : Prop where
  count : ∀ base i, (locals γ base).owned.count i =
    (if pointsTo v i then r.shares else 0) + (locals ρ base).owned.count i
  loans : ∀ base i, i ∈ (locals γ base).borrowed ↔ (r.lends ∧ pointsTo v i) ∨ i ∈ (locals ρ base).borrowed
  opened : ∀ i j, holes γ i j ↔ (r.opens j ∧ pointsTo v i) ∨ holes ρ i j

theorem Focus.at (γ₁ γ₂ : Locals a) (x : FVarId) (v : Value a) (r : Role) :
    Focus (γ₁ ++ ⟨x,v,r⟩ :: γ₂) v r (γ₁ ++ γ₂) := by
  refine ⟨fun base i => ?_,fun base i => ?_,fun i j => ?_⟩
  · induction γ₁ with
    | nil =>
      rw [show (if pointsTo v i then r.shares else 0) = if v.loc? = some i then r.shares else 0 from rfl]
      cases r <;> cases e : v.loc? <;> simp [locals,e,Role.shares,List.count_replicate,List.count_cons] <;> split <;> omega
    | cons b γ₁ ih =>
      obtain ⟨y,w,q⟩ := b
      cases q <;> cases e : w.loc? <;> simp [locals,e,List.count_cons,ih] <;> omega
  · induction γ₁ with
    | nil => unfold pointsTo; cases r <;> cases e : v.loc? <;> simp [locals,e,Role.lends,eq_comm]
    | cons b γ₁ ih =>
      obtain ⟨y,w,q⟩ := b
      cases q <;> cases e : w.loc? <;> simp [locals,e,ih]
      grind
  · unfold pointsTo
    simp only [holes,List.any_append,List.any_cons,Bool.or_eq_true]
    cases r <;> simp [Role.opens] <;> grind

/-- The bindings of the frames below do not change. -/
theorem Focus.under (f : Focus γ v r ρ) (σ : Locals a) : Focus (γ ++ σ) v r (ρ ++ σ) := by
  refine ⟨fun base i => ?_,fun base i => ?_,fun i j => ?_⟩
  · rw [(splitRoots _ _ _).1,(splitRoots _ _ _).1]; exact f.count _ _
  · rw [(splitRoots _ _ _).2,(splitRoots _ _ _).2,List.mem_append,List.mem_append,f.loans]; grind
  · rw [holes_append,holes_append,Bool.or_eq_true,Bool.or_eq_true,f.opened]; grind

theorem Subreads.swap {γ₁ γ₂ : Locals a} (less : s.readable → r.readable) :
    Subreads (γ₁ ++ ⟨x,v,r⟩ :: γ₂) (γ₁ ++ ⟨x,v,s⟩ :: γ₂) := by
  intro y w read
  induction γ₁ with
  | nil => cases read with
    | here yes => exact .here (less yes)
    | there ne read => exact .there ne read
  | cons b γ₁ ih => cases read with
    | here yes => exact .here yes
    | there ne read => exact .there ne (ih read)

theorem Reads.others {γ₁ γ₂ : Locals a} {y : FVarId} {w : Value a} (ne : y ≠ x)
    (read : Reads y w (γ₁ ++ ⟨x,v,s⟩ :: γ₂)) : Reads y w (γ₁ ++ ⟨x,v,r⟩ :: γ₂) := by
  induction γ₁ with
  | nil => cases read with
    | here => contradiction
    | there ne read => exact .there ne read
  | cons b γ₁ ih => cases read with
    | here yes => exact .here yes
    | there ne read => exact .there ne (ih read)

theorem Models.focus (model : Models base Γ γ) (look : roleOf x Γ = some (t,r)) :
    ∃ v ρ, (env γ).lookup x = some v ∧ HasType v t ∧ Grant base v r ∧ Focus γ v r ρ ∧
      (r.readable → Reads x v γ) ∧
      ∀ s, Grant base v s → ∃ δ, Models base (setRole x s Γ) δ ∧ env δ = env γ ∧ Focus δ v s ρ ∧
        ((s.readable → r.readable) → Subreads γ δ) ∧ ∀ y ≠ x, ∀ w, Reads y w δ → Reads y w γ := by
  suffices ∃ v γ₁ γ₂, (env γ).lookup x = some v ∧ HasType v t ∧ Grant base v r ∧ γ = γ₁ ++ ⟨x,v,r⟩ :: γ₂ ∧
      (r.readable → Reads x v γ) ∧ ∀ s, Grant base v s → Models base (setRole x s Γ) (γ₁ ++ ⟨x,v,s⟩ :: γ₂) by
    obtain ⟨v,γ₁,γ₂,get,ty,grant,rfl,read,next⟩ := this
    exact ⟨v,γ₁ ++ γ₂,get,ty,grant,.at _ _ _ _ _,read,fun s ok => ⟨_,next s ok,by simp [env],.at _ _ _ _ _,.swap,fun y ne w => Reads.others ne⟩⟩
  induction model with
  | nil => contradiction
  | @cons y w u q Γ γ ty grant model ih =>
    by_cases eq : x = y
    · subst y
      simp only [roleOf,beq_self_eq_true,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at look
      obtain ⟨rfl,rfl⟩ := look
      refine ⟨w,[],γ,by simp [env],ty,grant,rfl,.here,fun s ok => ?_⟩
      simp only [setRole,beq_self_eq_true,↓reduceIte,List.nil_append]
      exact .cons ty ok model
    · simp only [roleOf,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,↓reduceIte] at look
      obtain ⟨v,γ₁,γ₂,get,ty',grant',rfl,read,next⟩ := ih look
      refine ⟨v,⟨y,w,q⟩ :: γ₁,γ₂,?_,ty',grant',rfl,fun yes => .there (Ne.symm eq) (read yes),fun s ok => ?_⟩
      · change List.lookup x ((y,w) :: env _) = _
        rw [lookup_ne eq]; exact get
      · simp only [setRole,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,↓reduceIte,List.cons_append]
        exact .cons ty grant (next s ok)

/-! ### An exclusive cell -/

/-- An exclusive cell has one share. If a root has it, no field points to the cell. -/
theorem _root_.Fir.LeanIR.Spec.Maintained.sole {r : Shares} {c : HeapCell a} (ok : Maintained m h o r) (old : h[i]? = some c)
    (ex : c.exclusive) (pos : 0 < r i) : r i = 1 ∧ slotCount h o i = 0 := by
  simp [HeapCell.exclusive] at ex
  have counts := (ok.account.atCell old ex.1.1.1).2
  simp [ValidRC,ex.1.1.2,ex.1.2,ex.2] at counts
  omega

theorem _root_.Fir.LeanIR.Spec.Permissions.cell {r : Roots} (pre : Permissions h o r) (ok : Maintained m h o r.shares)
    (opened : o i j) : ∃ c x, h[i]? = some c ∧ c.exclusive ∧ c.object = .ctor x ∧ Openable x j := by
  obtain ⟨one,zero,_,shape⟩ := pre.openSlot i j opened
  obtain ⟨c,e,lc⟩ := ok.account.liveAt (i := i) (Nat.add_pos_left (by change 0 < r.owned.count i; omega) _)
  obtain ⟨hp,hf,x,obj,lt⟩ := shape c e
  have counts := (ok.account.atCell e lc).2
  change ValidRC c (r.owned.count i + _) at counts
  simp [ValidRC,hp,hf,one,zero] at counts
  exact ⟨c,x,e,by simp [HeapCell.exclusive,lc,hp,hf,counts.2],obj,lt⟩

/-- The rights after a step, from the shares. -/
theorem _root_.Fir.LeanIR.Spec.Maintained.rightsBy {s : Roots} (ok : Maintained m h o s.shares) (live : ∀ i ∈ s.borrowed, LiveAt h i)
    (opened : ∀ i j, o i j → 0 < s.owned.count i ∧ i ∉ s.borrowed ∧
      ∃ c x, h[i]? = some c ∧ c.exclusive ∧ c.object = .ctor x ∧ Openable x j) :
    Permissions h o s := by
  refine ⟨fun i mem => ok.sponsored (live i mem),fun i j op => ?_⟩
  obtain ⟨pos,free,c,x,e,ex,obj,lt⟩ := opened i j op
  obtain ⟨one,zero⟩ := ok.sole e ex pos
  refine ⟨one,zero,free,fun d e' => ?_⟩
  rw [e] at e'; cases e'
  simp [HeapCell.exclusive] at ex
  exact ⟨ex.1.1.2,ex.1.2,x,obj,lt⟩

end Fir.LeanIR.Spec.RC
