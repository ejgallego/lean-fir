module

public import Fir.LeanIR.Spec.Proofs.Traversal
public import Fir.LeanIR.Spec.Proofs.StepProof

/-! Live-variable ownership at a particular machine instruction. Roles
are assigned to the actual lexical bindings in stack order. Moved values
may remain in a runtime environment but cannot be used as operands.
Pending argument vectors are already counted by State.roots. -/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean Lean.Compiler

inductive Role where
  | moved
  /-- A loan, plus shares retained through it. -/
  | loan (extra : Nat := 0)
  | own (extra : Nat := 0)
  /-- One share of an object whose fields `slots` have moved to other names. It
  is no operand until a store fills the last slot. -/
  | hollow (slots : List Nat)
  /-- The known answer of `isShared`: 0 for an exclusive object, else 1. -/
  | flag (fast : Bool)
  deriving DecidableEq

def Role.readable : Role → Bool
  | .moved | .hollow _ => false
  | _ => true

structure Binding (a : WordSize) where
  name : FVarId
  value : Value a
  role : Role

abbrev Locals (a : WordSize) := List (Binding a)
variable {a : WordSize} {base : List Location} {m : Module} {rt : Runtime a} {o : OpenSlots} {r s : Roots}
  {st next : State a} {γ δ : Locals a} {i : Nat} {x : FVarId} {v : Value a}

/-- The embedder keeps these shares for the entire run. They count towards
RC and back loans, but cannot be looked up as lexical operands. -/
def locals (γ : Locals a) (base : List Location := []) : Roots :=
  match γ with
  | [] => {owned := base}
  | b :: bs =>
    let tail := locals bs base
    match b.role, b.value.loc? with
    | .own n, some i => {tail with owned := List.replicate (n+1) i ++ tail.owned}
    | .hollow _, some i | .flag _, some i => {tail with owned := i :: tail.owned}
    | .loan n, some i => {owned := List.replicate n i ++ tail.owned, borrowed := i :: tail.borrowed}
    | _, _ => tail

def bindings (ctrl : Control a) (frames : List (Frame a)) : Env a :=
  let active := match ctrl with | .code sc _ => sc.env | _ => []
  active ++ frames.flatMap fun frame => match frame with
    | .bind sc .. => sc.env
    | _ => []

def Aligned (γ : Locals a) (ctrl : Control a) (frames : List (Frame a)) : Prop :=
  γ.map (fun b => (b.name,b.value)) = bindings ctrl frames

/-- A lookup stops at the first binder, including a moved binder. -/
inductive Reads (x : FVarId) (v : Value a) : Locals a → Prop where
  | here {role rest} : role.readable → Reads x v (⟨x,v,role⟩ :: rest)
  | there {b : Binding a} {rest} : b.name ≠ x → Reads x v rest → Reads x v (b :: rest)

structure Operand (γ : Locals a) (sc : Scope a) (x : FVarId) (v : Value a) : Prop where
  lookup : sc.get x = .ok v
  live : Reads x v γ

def Operands (γ : Locals a) (sc : Scope a) (args : Array Arg) (vs : Array (Value a)) : Prop :=
  args.mapM sc.arg = .ok vs ∧ ∀ x, .fvar x ∈ args → ∃ v, Reads x v γ

def atCut (m : Module) (ctrl : Control a) (frames : List (Frame a)) (γ : Locals a)
    (base : List Location := []) : Roots :=
  State.roots ⟨ctrl,frames,{}⟩ m (locals γ base)

structure Owned (m : Module) (st : State a) (γ : Locals a) (o : OpenSlots)
    (base : List Location := []) : Prop where
  aligned : Aligned γ st.control st.frames
  heap : Ownership m st.rt (st.roots m (locals γ base)) o

theorem Reads.root (read : Reads x v γ) (pt : pointsTo v i) :
    i ∈ (locals γ base).owned ++ (locals γ base).borrowed := by
  unfold pointsTo at pt
  induction read with
  | @here role rest ne =>
    cases role <;> simp [locals,pt,Role.readable] at *
  | @there b rest _ _ ih =>
    cases b with
    | mk name value role =>
      cases role <;> cases h : value.loc? <;> simp [locals,h] at * <;> grind

private theorem inArguments (f : Name) (vs : Array (Value a)) (m : Module)
    (prev : i ∈ r.owned ++ r.borrowed) :
    i ∈ (r.arguments m f vs).owned ++ (r.arguments m f vs).borrowed := by
  have add (r : Roots) (v : Value a) (b : Bool) (h : i ∈ r.owned ++ r.borrowed) :
      i ∈ (r.add v b).owned ++ (r.add v b).borrowed := by
    cases e : v.loc? <;> cases b <;> simp [Roots.add,e] at * <;> grind
  unfold Roots.arguments
  split <;> simp only [← Array.foldl_toList]
  all_goals
    generalize Array.toList _ = xs
    induction xs generalizing r with
    | nil => exact prev
    | cons _ _ ih => exact ih (add _ _ _ prev)

theorem Owned.live {sc : Scope a} {body : Code} {fr : List (Frame a)}
    (ok : Owned m ⟨.code sc body,fr,rt⟩ γ o base) (read : Reads x v γ) (pt : pointsTo v i) :
    LiveAt rt.heap i := by
  apply ok.heap.rootsLive i
  have mem := read.root (base := base) pt
  simp only [State.roots,savedRoots]
  generalize locals γ base = r at *
  clear ok
  induction fr generalizing r with
  | nil => exact mem
  | cons frame fr ih =>
    apply ih
    cases frame with
    | bind | cache => exact mem
    | init => exact inArguments _ _ _ mem
    | apply xs =>
      dsimp only
      rw [← Array.foldl_toList]
      generalize xs.toList = ys
      induction ys generalizing r with
      | nil => exact mem
      | cons v _ ih =>
        apply ih
        cases e : v.loc? <;> simp [Roots.add,e] at * <;> grind

theorem sponsor {h : Heap a} (pos : slotCount h o i > 0) :
    ∃ j c b v, h[j]? = some c ∧ c.live ∧ c.object.fields[b]? = some v ∧
      o j b = false ∧ pointsTo v i := by
  apply Classical.byContradiction
  intro none
  have zero (j : Nat) : outgoing o j i h[j]? = 0 := by
    cases e : h[j]? with
    | none => rfl
    | some c =>
      by_cases lc : c.live
      · simp only [outgoing,lc,↓reduceIte,List.countP_eq_zero]
        intro b _ bad
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at bad
        cases ev : c.object.fields[b]? with
        | none => simp [ev] at bad
        | some v =>
          exact none ⟨j,c,b,v,e,lc,ev,bad.1,by simpa [pointsTo,ev] using bad.2⟩
      · simp [outgoing,lc]
  unfold slotCount at pos
  simp only [zero] at pos
  generalize List.range h.size = xs at pos
  induction xs <;> simp_all

theorem Ownership.permissions (ok : Ownership m rt r o) : Permissions rt.heap o r := by
  constructor
  · intro i mem
    obtain ⟨c,old,loan⟩ := ok.loans i mem
    obtain ⟨_,e,lc⟩ := ok.rootsLive i (List.mem_append_right _ mem)
    rw [old] at e; cases e
    rcases loan with paid | edge | permanent
    · exact .inl paid
    · exact .inr (.inl (sponsor edge))
    · exact .inr (.inr ⟨c,old,lc,permanent⟩)
  · intro i j openAt
    obtain ⟨c,obj,old,ex,no,yes,eq,lt⟩ := ok.opened i j openAt
    simp [HeapCell.exclusive] at ex
    have rc := (ok.coherent i c old ex.1.1.1).2
    have pos := List.count_pos_iff.mpr yes
    simp [ex.1.1.2,ex.1.2,ex.2] at rc
    refine ⟨by omega,by omega,no,fun d e => ?_⟩
    rw [old] at e; cases e; exact ⟨ex.1.1.2,ex.1.2,obj,eq,lt⟩

/-- At a control-only transfer all shares survive. Loans can be forgotten
or forwarded. A new loan may point to a retained owner without open slots. -/
structure Move (o : OpenSlots) (r s : Roots) : Prop where
  owners : s.owned.Perm r.owned
  loans : ∀ i ∈ s.borrowed, i ∈ r.borrowed ∨ (i ∈ s.owned ∧ Closed o i)

theorem Move.shares (mv : Move o r s) : s.shares = r.shares :=
  funext fun i => mv.owners.count_eq i

theorem Move.rights (mv : Move o r s) (pre : Ownership m rt r o) :
    Permissions rt.heap o s := by
  have same i : s.owned.count i = r.owned.count i := congrFun mv.shares i
  constructor
  · intro i mem
    rcases mv.loans i mem with old | ⟨yes,_⟩
    · rcases pre.permissions.borrow i old with owned | rest
      · exact .inl (List.count_pos_iff.mp (by rw [same]; exact List.count_pos_iff.mpr owned))
      · exact .inr rest
    · exact .inl yes
  · intro i j op
    obtain ⟨one,none,no,good⟩ := pre.permissions.openSlot i j op
    refine ⟨(same i).trans one,none,fun h => ?_,good⟩
    rcases mv.loans i h with bad | ⟨_,closed⟩
    · exact no bad
    · rw [closed j] at op; contradiction

/-- A loan is good when a remaining owner, permanent data, or a chain of
live fields starting there still leads to it. -/
inductive Backed (h : Heap a) (r : Roots) : Location → Prop where
  | own {l : Nat} : l ∈ r.owned → Backed h r l
  | permanent {l : Nat} : Permanent h l → Backed h r l
  | field {j l b : Nat} {c : HeapCell a} {w : Value a} : Backed h r j → h[j]? = some c → c.live →
      c.object.fields[b]? = some w → pointsTo w l → Backed h r l

theorem Backed.callerOwned {h : Heap a} {r : Roots} (b : Backed h r i)
    (sub : ∀ l ∈ r.owned, l ∈ s.owned) : CallerOwned h noSlots s i := by
  induction b with
  | own mem => exact .own (sub _ mem)
  | permanent per => obtain ⟨_,cell,live,pers⟩ := per; exact .permanent cell live (.inl pers)
  | field _ cell live edge pt ih => exact .field ih cell live edge rfl pt

theorem Backed.live {h k : Heap a} (b : Backed h s i) (sg : Subgraph h k)
    (ok : Maintained m k noSlots s.shares) : LiveAt k i := by
  induction b with
  | own mem => exact ok.account.liveAt (Nat.add_pos_left (List.count_pos_iff.mpr mem) _)
  | permanent per => obtain ⟨c,e,lc,_⟩ := sg.perm _ per; exact ⟨c,e,lc⟩
  | @field j i b c v _ old _ ev pt ih =>
    obtain ⟨d,e,ld⟩ := ih
    obtain ⟨c',old',_,obj,_⟩ := sg.back j d e ld
    rw [old] at old'; cases old'
    exact ok.account.liveAt (Nat.add_pos_right _ (edge_count e ld (obj ▸ ev) rfl pt))

/-- With exact counts, a live loan always has a sponsor. -/
theorem Maintained.rights {k : Heap a} (ok : Maintained m k noSlots s.shares)
    (live : ∀ i ∈ s.borrowed, LiveAt k i) : Permissions k noSlots s := by
  refine ⟨fun i mem => ?_,by simp [noSlots]⟩
  obtain ⟨c,e,lc⟩ := live i mem
  rcases (ok.account.atCell e lc).2 with per | fr | ⟨_,_,pos,_,eq⟩
  · exact .inr (.inr ⟨c,e,lc,.inl per.1⟩)
  · exact .inr (.inr ⟨c,e,lc,.inr fr.2.1⟩)
  · by_cases own : i ∈ s.owned
    · exact .inl own
    · have : s.shares i = 0 := List.count_eq_zero.mpr own
      exact .inr (.inl (sponsor (by omega)))

variable {policy : ExclusivityPolicy a} {oracle : ExternalOracle a} {p : OpenSlots}

/-- The conclusion exposes the next instruction's concrete binding table.
The current rule never takes a successful step or StepUse as input. -/
inductive Progress (m : Module) (base : List Location) (policy : ExclusivityPolicy a) (oracle : ExternalOracle a)
    (st : State a) (γ δ : Locals a) (o p : OpenSlots) : Prop where
  | done {b} : step m policy oracle st = .inl b → Fir.Compiler.Behavior.isSafe b →
      Progress m base policy oracle st γ δ o p
  | more {next : _} : step m policy oracle st = .inr next →
      StepUse m st next o p (locals γ base) (locals δ base) → Owned m next δ p base →
      Progress m base policy oracle st γ δ o p

theorem Progress.safe (ok : Progress m base policy oracle st γ δ o p) (t : Array (Event a)) :
    step m policy oracle st ≠ .inl (.goesWrong t) := by
  intro bad
  cases ok with
  | done act safe => rw [act] at bad; cases bad; exact safe
  | more act => rw [act] at bad; contradiction

theorem progress_more (wf : m.WF a) (adm : ExternalOracle.Admissible m oracle)
    (pre : Owned m st γ o base) (act : advance m policy oracle st = .ok (.inr next))
    (align : Aligned δ next.control next.frames)
    (transfer : Transfer m st next o p (st.roots m (locals γ base)).shares
      (next.roots m (locals δ base)).shares)
    (rights : Permissions next.rt.heap p (next.roots m (locals δ base))) :
    Progress m base policy oracle st γ δ o p := by
  have run : step m policy oracle st = .inr next := by rw [step,act]
  have use : StepUse m st next o p (locals γ base) (locals δ base) :=
    ⟨⟨_,_,_,_,.refl,transfer,.refl⟩,rights⟩
  exact .more run use ⟨align,step_ownership wf adm pre.heap use run⟩

/-- A syntax-directed control transfer chooses a new annotation of the
destination registers. No destination heap enters this judgment. -/
structure Rebind (m : Module) (base : List Location) (src : Roots) (o : OpenSlots)
    (ctrl : Control a) (frames : List (Frame a)) (δ : Locals a) : Prop where
  aligned : Aligned δ ctrl frames
  move : Move o src (atCut m ctrl frames δ base)

theorem Ownership.edgeClosed {rt : Runtime a} {s : Roots} (ok : Ownership m rt s o)
    (l : Nat) (edge : 0 < slotCount rt.heap o l) : Closed o l := by
  intro j
  by_cases op : o l j
  · have := (ok.permissions.openSlot l j op).2.1
    omega
  · exact Bool.eq_false_iff.mpr op

theorem Ownership.deepLive {rt : Runtime a} {s : Roots} (ok : Ownership m rt s o)
    (safe : ∀ l, pointsTo v l → LiveAt rt.heap l ∧ Closed o l) : deepLive rt.heap.size rt.heap v = true := by
  obtain ⟨rank,ord,lt⟩ := ok.maintained.bounded
  exact deepLiveAt ok.maintained ord ok.edgeClosed fun l pt =>
    ⟨(safe l pt).1,lt l (safe l pt).1,(safe l pt).2⟩

theorem Ownership.snapshot {rt : Runtime a} {s : Roots} (ok : Ownership m rt s o)
    (safe : ∀ l, pointsTo v l → LiveAt rt.heap l ∧ Closed o l) : ∃ y, observe rt.heap v = .ok y := by
  obtain ⟨rank,ord,lt⟩ := ok.maintained.bounded
  exact snapshotAt (depth := rt.heap.size) ok.maintained ord ok.edgeClosed fun l pt =>
    ⟨(safe l pt).1,lt l (safe l pt).1,(safe l pt).2⟩

/-- The roots of consistent ownership keep every live cell alive: follow a
live parent as long as there is one. -/
theorem Ownership.callerOwned {rt : Runtime a} {r : Roots} (ok : Ownership m rt r o)
    (live : LiveAt rt.heap i) : CallerOwned rt.heap o r i := by
  obtain ⟨rank,ord,lt⟩ := ok.maintained.bounded
  suffices ∀ n i, LiveAt rt.heap i → rt.heap.size ≤ rank i + n → CallerOwned rt.heap o r i from
    this rt.heap.size i live (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero => intro i live le; have := lt i live; omega
  | succ n ih =>
    intro i live le
    obtain ⟨c,cell,lc⟩ := live
    rcases (ok.account.atCell cell lc).2 with per | fr | ⟨_,_,pos,_,eq⟩
    · exact .permanent cell lc (.inl per.1)
    · exact .permanent cell lc (.inr fr.2.1)
    · by_cases own : i ∈ r.owned
      · exact .own own
      · have : r.shares i = 0 := List.count_eq_zero.mpr own
        obtain ⟨j,d,b,v,parent,ld,edge,closed,pt⟩ := sponsor (h := rt.heap) (o := o) (i := i) (by omega)
        have less := (ord j d b v i parent ld edge closed pt).1
        exact .field (ih j ⟨d,parent,ld⟩ (by omega)) parent ld edge closed pt

/-- A call that takes no share leaves the caller all that backs its loans. -/
theorem Ownership.callerBacked {rt : Runtime a} {caller : Roots} {q : Request a}
    (ok : Ownership m rt (requestRoots caller q) o)
    (none : (requestRoots caller q).owned = caller.owned) : CallerBacked rt.heap o caller q := by
  intro l mem
  have path := ok.callerOwned (ok.rootsLive l (List.mem_append_right _ mem))
  clear mem
  induction path with
  | own own => exact .own (none ▸ own)
  | permanent cell live per => exact .permanent cell live per
  | field _ cell live edge closed pt ih => exact .field ih cell live edge closed pt

end Fir.LeanIR.Spec
