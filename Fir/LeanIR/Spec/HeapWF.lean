module

public import Fir.LeanIR.Spec.Step

/-!
# Ownership invariant and host assumptions

Terms used here and in the proofs:

- *share*: one unit of a reference count. Its holder must consume it once.
- *owned root*: a live variable, or a saved argument, that holds a share.
- *borrowed root*, or *loan*: a live variable that refers to an object without a
  share. Something else must keep the object alive.
- *open slot*: a field whose share the program has already moved out, while the
  object still exists. `ExpandResetReuse` creates this state.
- *cut*: a machine state together with its roots and open slots.

`Ownership` says that every reference count is the number of its owned roots and
closed fields. Roots and open slots are not part of the state: the proofs supply
them. `ExternalOracle.Admissible` is the assumption about the host.
-/

@[expose] public section
namespace Fir.LeanIR.Spec
open Lean

variable {a : WordSize}

structure Roots where
  owned : List Location := []
  borrowed : List Location := []

def Roots.add (r : Roots) (v : Value a) (borrow : Bool := false) : Roots :=
  match v.loc? with
  | none => r
  | some l => if borrow then { r with borrowed := l :: r.borrowed }
              else { r with owned := l :: r.owned }

/-- A live let starts with a loan for projections, nullary data and
borrowed array reads. ExplicitRC may later acquire shares with inc. -/
def bindingMode (m : Module) : Lean.Compiler.LCNF.LetValue .impure → ResultMode
  | .oproj .. => .borrowed
  | .fap f xs => if xs.isEmpty then .borrowed else (m.metaOf f).resultMode
  | _ => .owned

def Roots.bindLet (r : Roots) (m : Module) (d : Lean.Compiler.LCNF.LetDecl .impure)
    (v : Value a) := r.add v (bindingMode m d.value == .borrowed)

abbrev OpenSlots := Location → Nat → Bool

def pointsTo (v : Value a) (l : Location) : Prop := v.loc? = some l
def LiveAt (h : Heap a) (l : Location) : Prop := ∃ c, h[l]? = some c ∧ c.live = true

def outgoing (o : OpenSlots) (i l : Location) (cell : Option (HeapCell a)) : Nat :=
  match cell with
  | none => 0
  | some c =>
    if c.live then (List.range c.object.fields.size).countP (fun j =>
      !o i j && (c.object.fields[j]?.bind Value.loc?) == some l)
    else 0

def slotCount (h : Heap a) (o : OpenSlots) (l : Location) : Nat :=
  ((List.range h.size).map fun i => outgoing o i l h[i]?).sum

def ObjectWF (m : Module) (obj : HeapObject a) : Prop :=
  match obj with
  | .ctor c =>
    c.tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag ∧
    c.layout.numObjs ≤ ObjectLayoutLimits.leanC.maxObjectFields ∧
    c.layout.numUSizes * a.wordBytes + c.layout.scalarBytes ≤
      ObjectLayoutLimits.leanC.maxScalarAreaBytes ∧
    c.layout.numObjs + c.layout.numUSizes + c.layout.scalarBytes > 0 ∧
    ∀ v ∈ c.objectFields, v.matchesType .tobject = true
  | .closure f arity fixed =>
    ∃ d, m.program.findDecl? f = some d ∧ boxedABI d = true ∧
      (m.metaOf f).boxedABI = true ∧ arity = d.params.size ∧ fixed.size < arity ∧
      ∃ env, bindParams [] (d.params.extract 0 fixed.size) fixed = .ok env
  | .natural n => n > a.maxTaggedPayload
  | .integer i => a.isSmallInt i = false
  | .boxed v => v.type.boxIsTagged a = false
  | .array xs => ∀ v ∈ xs, v.matchesType .tobject = true
  | _ => True

/-- Link between the two parameters of an expanded reset continuation.
The original location comes from the isShared producer, even on the slow
path, where the original reference may already have been consumed. -/
structure ResetPair (a : WordSize) where
  original : Location
  token : Value a
  shared : Value a

def ResetPair.valid (h : Heap a) (pair : ResetPair a) : Prop :=
  (pair.shared = .scalar (.uint8 0) ∧ pair.token = .object (.heap pair.original) ∧
    ∃ c, h[pair.original]? = some c ∧ c.exclusive = true) ∨
  (pair.shared = .scalar (.uint8 1) ∧ pair.token = .erased)

/-- The slots that can be open in a constructor: its fields, and the slots from `maxObjectFields` on, which no object has.
An open slot of the second kind takes no share away. It only says that the object has one owner. -/
def Openable (obj : Constructor a) (j : Nat) : Prop :=
  j < obj.objectFields.size ∨ ObjectLayoutLimits.leanC.maxObjectFields ≤ j

/-- The invariant between two steps. -/
structure Ownership (m : Module) (rt : Runtime a) (roots : Roots) (o : OpenSlots) : Prop where
  rootsLive : ∀ l ∈ roots.owned ++ roots.borrowed, LiveAt rt.heap l
  loans : ∀ l ∈ roots.borrowed, ∃ c, rt.heap[l]? = some c ∧
    (l ∈ roots.owned ∨ slotCount rt.heap o l > 0 ∨ c.persistent ∨ c.frozen)
  global : ∀ p ∈ rt.globals, ∀ l, pointsTo p.2 l →
    ∃ c, rt.heap[l]? = some c ∧ c.live ∧ c.persistent
  coherent : ∀ l c, rt.heap[l]? = some c → c.live →
    ObjectWF m c.object ∧
    ((c.persistent = true ∧ c.frozen = false ∧ c.rc = 0) ∨
     (c.persistent = false ∧ c.frozen = true ∧ c.rc = maxExactRC + 1) ∨
     (c.persistent = false ∧ c.frozen = false ∧ 0 < c.rc ∧ c.rc ≤ maxExactRC ∧
      c.rc = roots.owned.count l + slotCount rt.heap o l))
  opened : ∀ l j, o l j → ∃ c obj, rt.heap[l]? = some c ∧ c.exclusive ∧
    l ∉ roots.borrowed ∧ l ∈ roots.owned ∧ c.object = .ctor obj ∧ Openable obj j
  /-- A ranking simultaneously rules out cycles and validates every closed edge. -/
  graph : ∃ rank : Location → Nat, ∀ l c j v child, rt.heap[l]? = some c → c.live →
    c.object.fields[j]? = some v → o l j = false → pointsTo v child →
    ∃ d, rt.heap[child]? = some d ∧ d.live ∧ rank child < rank l ∧
      (c.persistent → d.persistent)

def HeapWF (m : Module) (rt : Runtime a) (roots : Roots) : Prop :=
  ∃ o, Ownership m rt roots o

/-- Obligations for a particular witness. A self-store optimized away closes
the slot by returning the share, without a write to the machine. -/
def CanWrite (rt : Runtime a) (roots : Roots) (l : Location) : Prop :=
  l ∉ roots.borrowed ∧ ∃ c, rt.heap[l]? = some c ∧ c.exclusive

def CanDelete (o : OpenSlots) (rt : Runtime a) (roots : Roots) (l : Location) : Prop :=
  CanWrite rt roots l ∧ ∀ c, rt.heap[l]? = some c → ∀ j < c.object.fields.size, o l j

def Closed (o : OpenSlots) (l : Location) : Prop := ∀ j, o l j = false

def OpenSlots.close (o : OpenSlots) (l : Location) (j : Nat) : OpenSlots :=
  fun i k => if i == l && k == j then false else o i k

/-- The live bindings of a cut, including suspended lexical environments
and free variables of live joins. Argument vectors are counted separately. -/
structure LiveContext (a : WordSize) where
  roots : Roots
  pairs : List (ResetPair a)

def Roots.arguments (r : Roots) (m : Module) (f : Name) (xs : Array (Value a)) : Roots :=
  match m.program.findDecl? f with
  | none => xs.foldl (fun acc v => acc.add v) r
  | some d => (d.params.zip xs).foldl (fun acc (p,v) => acc.add v p.borrow) r

/-- Pending over-application and entry arguments survive every intermediate call. -/
def savedRoots (m : Module) (frames : List (Frame a)) (lexical : Roots) : Roots :=
  frames.foldl (fun r frame => match frame with
    | .apply xs => xs.foldl (fun acc v => acc.add v) r
    | .init _ _ _ f xs => r.arguments m f xs
    | _ => r) lexical

/-- A return carries the declared ownership mode through the bind cut. -/
def State.roots (s : State a) (m : Module) (lexical : Roots) : Roots :=
  let saved := savedRoots m s.frames lexical
  match s.control with
  | .call f xs | .initialize _ f xs => saved.arguments m f xs
  | .apply fn xs => xs.foldl (fun r v => r.add v) (saved.add fn)
  | .ret v mode => saved.add v (mode == .borrowed)
  | .code .. => saved

def StateWF (m : Module) (s : State a) (ctx : LiveContext a) : Prop :=
  HeapWF m s.rt (s.roots m ctx.roots) ∧ ∀ pair ∈ ctx.pairs, pair.valid s.rt.heap

def requestRoots (r : Roots) (q : Request a) : Roots :=
  (q.params.zip q.args).foldl (fun acc (p,v) => acc.add v p.borrow) r

/-- Kept live by the caller's own shares or by permanent cells, through closed
fields. `Backed` is the same without open slots and saturated counts. -/
inductive CallerOwned (h : Heap a) (o : OpenSlots) (caller : Roots) : Location → Prop where
  | own {l} : l ∈ caller.owned → CallerOwned h o caller l
  | permanent {l c} : h[l]? = some c → c.live → (c.persistent ∨ c.frozen) →
      CallerOwned h o caller l
  | field {l c i v k} : CallerOwned h o caller l → h[l]? = some c → c.live →
      c.object.fields[i]? = some v → o l i = false → pointsTo v k → CallerOwned h o caller k

/-- No loan at the call depends only on a share that the call itself consumes. -/
def CallerBacked (h : Heap a) (o : OpenSlots) (caller : Roots) (q : Request a) : Prop :=
  ∀ l ∈ (requestRoots caller q).borrowed, CallerOwned h o caller l

inductive Reachable (h : Heap a) (args : Array (Value a)) : Location → Prop where
  | root {v l} : v ∈ args → pointsTo v l → Reachable h args l
  | field {l c v k} : Reachable h args l → h[l]? = some c → c.live →
      v ∈ c.object.fields → pointsTo v k → Reachable h args k

theorem deepLive_field {h : Heap a} {l k : Location} {c : HeapCell a} {v : Value a} {depth : Nat}
    (top : deepLive depth h (.object (.heap l)) = true) (cell : h[l]? = some c)
    (mem : v ∈ c.object.fields) (pt : pointsTo v k) :
    c.live = true ∧ ∃ n, n < depth ∧ deepLive n h (.object (.heap k)) = true := by
  cases depth with
  | zero => cases top
  | succ n =>
    simp only [deepLive,cell,Bool.and_eq_true,List.all_eq_true] at top
    refine ⟨top.1,n,Nat.lt_succ_self n,?_⟩
    have at_ := top.2 v (by simpa using mem)
    cases v with
    | object r => cases r with
      | heap i => cases pt; exact at_
      | tagged => cases pt
    | erased | scalar => cases pt

/-- What the machine checks before it asks a host: all that the arguments reach is live. -/
theorem Request.argsLive_reachable {q : Request a} {h : Heap a} (ok : q.argsLive h = true) {l : Location}
    (path : Reachable h q.args l) : LiveAt h l := by
  have deep : ∃ n, deepLive n h (.object (.heap l)) = true := by
    induction path with
    | @root v l mem pt =>
      unfold Request.argsLive at ok
      rw [Bool.and_eq_true,List.all_eq_true] at ok
      have ok := ok.1
      have at_ := ok v (by simpa using mem)
      cases v with
      | object r => cases r with
        | heap i => cases pt; exact ⟨_,at_⟩
        | tagged => cases pt
      | erased | scalar => cases pt
    | field _ cell _ mem pt ih =>
      obtain ⟨_,top⟩ := ih
      obtain ⟨_,n,_,below⟩ := deepLive_field top cell mem pt
      exact ⟨n,below⟩
  obtain ⟨n,top⟩ := deep
  cases n with
  | zero => cases top
  | succ n =>
    unfold deepLive at top
    split at top
    · next c cell =>
      simp only [Bool.and_eq_true] at top
      exact ⟨c,cell,top.1⟩
    · cases top

theorem Request.argsLive_paid {q : Request a} {h : Heap a} (ok : q.argsLive h = true) : q.argsPaid h = true :=
  (Bool.and_eq_true_iff.mp ok).2

private theorem payArgs_lent {xs : List (Param × Value a)} (h : Heap a)
    (lent : ∀ p v, (p,v) ∈ xs → v.loc? = none ∨ p.borrow = true) : payArgs xs h = .ok h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,v⟩ := x
    have rest := ih fun p v mem => lent p v (List.mem_cons_of_mem _ mem)
    unfold payArgs
    rcases lent p v List.mem_cons_self with none | lends
    · rw [none]; exact rest
    · cases v.loc? <;> simp [lends,rest]

/-- A call that takes over no object needs no references. -/
theorem Request.argsLive_lent {q : Request a} {h : Heap a} (live : ∀ v ∈ q.args, deepLive h.size h v = true)
    (lent : ∀ p v, (p,v) ∈ q.params.toList.zip q.args.toList → v.loc? = none ∨ p.borrow = true) :
    q.argsLive h = true := by
  unfold Request.argsLive Request.argsPaid
  rw [Bool.and_eq_true,List.all_eq_true,payArgs_lent h lent]
  refine ⟨fun v mem => live v (by simpa using mem),?_⟩
  simp only [List.all_eq_true]
  intro ⟨p,v⟩ mem
  simp [live v (by simpa using (List.of_mem_zip mem).2)]

theorem Request.argsLive_borrowed {q : Request a} {h : Heap a} (live : ∀ v ∈ q.args, deepLive h.size h v = true)
    (all : q.params.toList.all (·.borrow) = true) : q.argsLive h = true :=
  q.argsLive_lent live fun p _ mem => .inr (List.all_eq_true.mp all p (List.of_mem_zip mem).1)

/-- Live roots are enough for arguments without references inside. -/
theorem Request.deepLive_leaves {q : Request a} {h : Heap a}
    (live : ∀ l, Reachable h q.args l → LiveAt h l)
    (leaf : ∀ v ∈ q.args, ∀ l c, pointsTo v l → h[l]? = some c → c.object.fields = #[]) :
    ∀ v ∈ q.args, deepLive h.size h v = true := by
  intro v mem
  cases v with
  | erased | scalar => simp [deepLive]
  | object r => cases r with
    | tagged => simp [deepLive]
    | heap l =>
      obtain ⟨c,cell,lc⟩ := live l (.root mem rfl)
      have none := leaf _ mem l c rfl cell
      obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp cell
      obtain ⟨n,eq⟩ : ∃ n, h.size = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      rw [eq]
      simp [deepLive,cell,lc,none]

/-- For arguments without references inside, live roots and enough references are enough. -/
theorem Request.argsLive_of_leaves {q : Request a} {h : Heap a}
    (live : ∀ l, Reachable h q.args l → LiveAt h l)
    (leaf : ∀ v ∈ q.args, ∀ l c, pointsTo v l → h[l]? = some c → c.object.fields = #[])
    (paid : q.argsPaid h = true) : q.argsLive h = true := by
  unfold Request.argsLive
  rw [Bool.and_eq_true,List.all_eq_true]
  exact ⟨fun v mem => q.deepLive_leaves live leaf v (by simpa using mem),paid⟩

theorem Request.argsLive_scalars {q : Request a} (scalars : ∀ v ∈ q.args, ∃ x, v = .scalar x) (h : Heap a) :
    q.argsLive h = true := by
  refine q.argsLive_lent (fun v mem => ?_) fun p v mem => .inl ?_
  · obtain ⟨x,rfl⟩ := scalars v mem; simp [deepLive]
  · obtain ⟨x,rfl⟩ := scalars v (by simpa using (List.of_mem_zip mem).2); rfl

/-- The memory at an external call: the caller and the arguments account for
every share, the arguments reach no open field, and no loan depends only on a
share that the call consumes. The machine calls the host in no other state. -/
structure CallState (m : Module) (rt : Runtime a) (caller : Roots) (q : Request a)
    (o : OpenSlots) : Prop where
  owned : Ownership m rt (requestRoots caller q) o
  closed : ∀ l, Reachable rt.heap q.args l → Closed o l
  backed : CallerBacked rt.heap o caller q

/-- A caller retains its entire closed graph, including a borrowed child's
descendants. A moved-out field no longer protects its former contents. -/
inductive Protected (h : Heap a) (o : OpenSlots) (caller : Roots) (q : Request a) :
    Location → Prop where
  | root {l} : (l ∈ caller.owned ∨ l ∈ (requestRoots caller q).borrowed) →
      Protected h o caller q l
  | permanent {l c} : h[l]? = some c → c.live → (c.persistent ∨ c.frozen) →
      Protected h o caller q l
  | field {l c i v k} : Protected h o caller q l → h[l]? = some c → c.live →
      c.object.fields[i]? = some v → o l i = false → pointsTo v k → Protected h o caller q k

/-- The loan must be backed by the selected cell of the borrowed array
or, for the reporting read, by its particular borrowed default. FIR uses
exact counts here. `lean.h` (1144–1145, Lean v4.37.1) increments the
default before returning the panic result as borrowed. Under the native
ownership annotations this leaks one share for a nonpersistent default. -/
def Request.readLoan (q : Request a) (h : Heap a) (v : Value a) (report : Option String) : Prop :=
  let bang := q.name == `Array.get!InternalBorrowed
  let i := if bang then 2 else 1
  ∃ l c xs idx n, q.args[i]? = some (.object (.heap l)) ∧
    (q.params[i]?.map (·.borrow)) = some true ∧ h[l]? = some c ∧ c.live ∧ c.object = .array xs ∧
    q.args[i+1]? = some idx ∧ indexOf h idx = some n ∧
    ((xs[n]? = some v ∧ report = none) ∨
      (bang ∧ xs.size ≤ n ∧ q.args[1]? = some v ∧
       (q.params[1]?.map (·.borrow)) = some true ∧ report.isSome))

/-- Owned array operations must report a bounds failure too. Positions
refer to logical arguments including the erased type parameter. -/
def Request.boundsPanic (q : Request a) (h : Heap a) : Bool := Id.run do
  let i : Nat ← match q.name with
    | `Array.get!Internal => pure 2
    | `Array.set! => pure 1
    | _ => return false
  let some (.object (.heap l)) := q.args[i]? | return false
  let some c := h[l]? | return false
  let .array xs := c.object | return false
  let some n := q.args[i+1]?.bind (indexOf h) | return false
  return xs.size ≤ n

/-- Explicit framing, including the shape of every retained, borrowed or
persistent cell. RC conservation is checked against the new graph, so a
returned argument and a child of a newly allocated cell are counted once
per actual share. -/
structure LeafPost (m : Module) (rt : Runtime a) (caller : Roots) (q : Request a)
    (o : OpenSlots) (v : Value a) (h : Heap a) (w : Nat) (report : Option String) : Prop where
  bounds : q.boundsPanic rt.heap → report.isSome
  loan : q.resultMode = .borrowed → q.readLoan rt.heap v report
  typed : v.matchesType q.result
  monotone : rt.heap.size ≤ h.size
  privateWorld : !q.publicIO → w = rt.world
  /-- All open slots belong to the caller. The leaf cannot forget them or
  leave new ones open when returning to its caller. -/
  preserved : Ownership m { rt with heap := h, world := w } (caller.add v (q.resultMode == .borrowed)) o
  frame : ∀ l, l < rt.heap.size → ¬ Reachable rt.heap q.args l → h[l]? = rt.heap[l]?
  immutable : ∀ l c, rt.heap[l]? = some c → c.live →
    Protected rt.heap o caller q l →
    ∃ d, h[l]? = some d ∧ d.live ∧ d.object = c.object ∧
      (c.persistent → d.persistent) ∧ (c.frozen → d.frozen ∨ d.persistent)

/-- A renaming of locations. `Renaming.heap` makes it a bijection between two
heaps, dead cells included. -/
structure Renaming where
  pairs : Location → Location → Prop
  unique : ∀ {x y z}, pairs x y → pairs x z → y = z
  injective : ∀ {x y z}, pairs x z → pairs y z → x = y

def Renaming.value (ρ : Renaming) (v w : Value a) : Prop :=
  match v, w with
  | .object (.heap x), .object (.heap y) => ρ.pairs x y
  | _, _ => v = w

def Renaming.heap (ρ : Renaming) (h k : Heap a) : Prop :=
  (∀ i < h.size, ∃ j, ρ.pairs i j) ∧
  (∀ j < k.size, ∃ i, ρ.pairs i j) ∧
  ∀ i j, ρ.pairs i j → ∃ c d, h[i]? = some c ∧ k[j]? = some d ∧
    c.rc = d.rc ∧ c.live = d.live ∧ c.persistent = d.persistent ∧ c.frozen = d.frozen ∧
    match c.object, d.object with
    | .ctor x, .ctor y =>
      x.tag = y.tag ∧ x.scalarBytes = y.scalarBytes ∧ x.usizeFields = y.usizeFields ∧
      Fir.Compiler.TraceRel ρ.value x.objectFields y.objectFields
    | .array x, .array y => Fir.Compiler.TraceRel ρ.value x y
    | .closure f n xs, .closure g m ys =>
      f = g ∧ n = m ∧ Fir.Compiler.TraceRel ρ.value xs ys
    | x, y => x = y

def Renaming.reply (ρ : Renaming) (h k : Heap a) (x y : Reply a) : Prop :=
  match x, y with
  | .ok v h' w r, .ok u k' z s =>
    r = s ∧ w = z ∧ ∃ σ : Renaming, (∀ i j, ρ.pairs i j → σ.pairs i j) ∧
      (∀ i j, σ.pairs i j → ρ.pairs i j ∨ (h.size ≤ i ∧ k.size ≤ j)) ∧
      σ.value v u ∧ σ.heap h' k'
  | .refuse s, .refuse t | .panic s, .panic t => s = t
  | _, _ => False

/-- Only requests dispatched to the external oracle. The machine itself
implements the reporting protocol for panicCore. -/
def Request.wellFormed (m : Module) (q : Request a) : Prop :=
  isPanicCore q.name q.attr = false ∧
  ∃ d, m.program.findDecl? q.name = some d ∧ d.value = .extern q.attr ∧
    q.params = d.params ∧ ImpureType.ofExpr? d.type = some q.result ∧
    (m.metaOf q.name).publicIO = q.publicIO ∧
    (m.metaOf q.name).resultMode = q.resultMode ∧
    ∃ env, bindParams [] q.params q.args = .ok env

/-- What the theorems assume about a host. `preserves` concerns only replies, so a
host may refuse any call: a refusal is a defined end of the run. No host that
writes to `ST.Ref` or `IO.Ref` satisfies it: `LeafPost.immutable` forbids changing
an object that the program only lent. `equivariant`
says that a host cannot depend on the numbering of locations. -/
structure ExternalOracle.Admissible (m : Module) (oracle : ExternalOracle a) : Prop where
  preserves : ∀ rt caller (q : Request a) o, q.wellFormed m →
    CallState m rt caller q o →
    ∀ v h w r, oracle q rt.heap rt.world = .ok v h w r → LeafPost m rt caller q o v h w r
  equivariant : ∀ (ρ : Renaming) (q : Request a) args h k w,
    ρ.heap h k → Fir.Compiler.TraceRel ρ.value q.args args →
    ρ.reply h k (oracle q h w) (oracle { q with args } k w)

end Fir.LeanIR.Spec
