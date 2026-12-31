module

public import Fir.Compiler.ArrayReads
public import Fir.LeanIR.Spec.Ownership.Soundness

@[expose] public section

set_option autoImplicit false

/-!
# Array writes and allocations

The seven clean non-panicking array allocation and mutation primitives:
`Array.mkEmpty`, `Array.emptyWithCapacity`, `Array.push`, `Array.pop`,
`Array.uset`, `Array.set`, and `Array.swap`.

`planWrite` is the single request parser shared between the source heap
(`sourceWriteReader`) and Wasm32 memory (`hostWriteReader` in
`Fir.Compiler.ArrayWriteHost`), mirroring `find` in `Fir.Compiler.ArrayReads`.

## Representation and contract notes

1. **Exclusive `Array.push` and exclusive nonempty `Array.pop`:**
   `Spec.HeapObject.array` does not record physical capacity, and `Frugal`
   requires `heapBytes` not to shrink (`mem'.heapCursor + heapBytes h ≤
   mem.heapCursor + heapBytes h' + requestBytes h req`). Therefore, exclusive
   `Array.push` and exclusive nonempty `Array.pop` detach the old array cell
   (`live := false, rc := 0`, preserving its `objectBytes` contribution) and
   allocate a fresh cell at `h.size`. On the target side, Wasm in-place
   updates map `h.size` back to the same address `a` via `am.extend h.size a`
   (legal because `l` is now dead), while grow allocations map `h.size` to the
   newly allocated block `dst`.
2. **Exclusive `Array.uset`, `Array.set`, and `Array.swap`:**
   These preserve `xs.size` and mutate in place on both source and target,
   incurring zero `heapBytes` growth (so long loops of exclusive writes remain
   within `SmallRun`).
3. **Shared `Array.pop` (empty) and shared `Array.swap` (same index):**
   Matches `ResidentArray` (`pop_shared_empty_allocates_32_witness` and
   `swap_shared_same_index_allocates_witness`): both allocate a fresh array
   cell even when the input is empty or `i = j`.
4. **Ownership.** The source uses `Spec.CallState`, including its loan
   backing and closed-argument invariants. `arrayWrite_preserves` proves
   the postcondition for each successful call and `arrayWrite_pure_owned`
   relates the results of two such calls.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Contract

/-! ## 1. Operations, reader, and planning -/

inductive WriteOp where
  | mkEmpty
  | emptyWithCapacity
  | push
  | pop
  | uset
  | set
  | swap
  deriving DecidableEq, Repr

def writeOp : Name → Option WriteOp
  | ``Array.mkEmpty => some .mkEmpty
  | ``Array.emptyWithCapacity => some .emptyWithCapacity
  | ``Array.push => some .push
  | ``Array.pop => some .pop
  | ``Array.uset => some .uset
  | ``Array.set => some .set
  | ``Array.swap => some .swap
  | _ => none

def isArrayWrite (f : Name) : Bool := (writeOp f).isSome

/-- The allocator test and the array planner classify the same operation. -/
def isArrayAlloc (f : Name) : Bool :=
  match writeOp f with
  | some .mkEmpty | some .emptyWithCapacity => true
  | _ => false

theorem isArrayAlloc_op {n : Name} {op : WriteOp} (row : writeOp n = some op) :
    isArrayAlloc n = true ↔ op = .mkEmpty ∨ op = .emptyWithCapacity := by
  unfold isArrayAlloc
  rw [row]
  cases op <;> simp

theorem isArrayAlloc_iff {n : Name} :
    isArrayAlloc n = true ↔ n = ``Array.mkEmpty ∨ n = ``Array.emptyWithCapacity := by
  constructor
  · intro yes
    unfold isArrayAlloc writeOp at yes
    split at yes
    · next eq => split at eq <;> cases eq <;> simp_all
    · next eq => split at eq <;> cases eq <;> simp_all
    · contradiction
  · rintro (rfl | rfl) <;> rfl

/-- A parsed write request, independent of whether values live in `Spec.Heap`
or `MemoryState`. -/
inductive WritePlan (α : Type) where
  | alloc (cap : Nat)
  | push (arr : α) (val : α) (excl : Bool)
  | pop (arr : α) (size : Nat) (excl : Bool)
  | set (arr : α) (idx : Nat) (val : α) (excl : Bool)
  | swap (arr : α) (i j : Nat) (excl : Bool)

/-- How to inspect arguments of an array write request. -/
structure WriteReader (α : Type) where
  /-- True when the value carries no heap location (erased, tagged, or scalar). -/
  noHeap : Spec.Param → α → Bool
  /-- Live array value: returns `(size, exclusive)`. -/
  array : Spec.Param → α → Option (Nat × Bool)
  /-- Decode a `Nat` argument (`tagged` or heap `.natural`). -/
  nat : Spec.Param → α → Option Nat
  /-- Decode a `USize` scalar argument. -/
  usize : Spec.Param → α → Option Nat
  /-- True when the value fits in an object slot (`matchesType .tobject`). -/
  isWord : Spec.Param → α → Bool

def planWrite {α : Type} (rd : WriteReader α) : WriteOp → List (Spec.Param × α) → Option (WritePlan α)
  | .mkEmpty, [(p0, v0), (p1, c)]
  | .emptyWithCapacity, [(p0, v0), (p1, c)] =>
    if rd.noHeap p0 v0 && (p1.borrow || rd.noHeap p1 c) then
      (rd.nat p1 c).map .alloc
    else none
  | .push, [(p0, v0), (p1, a), (p2, val)] =>
    if rd.noHeap p0 v0 && !p1.borrow && !p2.borrow && rd.isWord p2 val then
      (rd.array p1 a).map fun (_, excl) => .push a val excl
    else none
  | .pop, [(p0, v0), (p1, a)] =>
    if rd.noHeap p0 v0 && !p1.borrow then
      (rd.array p1 a).map fun (sz, excl) => .pop a sz excl
    else none
  | .uset, [(p0, v0), (p1, a), (p2, idx), (p3, val), (p4, v4)] =>
    if rd.noHeap p0 v0 && !p1.borrow && rd.noHeap p2 idx && !p3.borrow && rd.isWord p3 val && rd.noHeap p4 v4 then
      match rd.array p1 a, rd.usize p2 idx with
      | some (sz, excl), some k => if k < sz then some (.set a k val excl) else none
      | _, _ => none
    else none
  | .set, [(p0, v0), (p1, a), (p2, idx), (p3, val), (p4, v4)] =>
    if rd.noHeap p0 v0 && !p1.borrow && (p2.borrow || rd.noHeap p2 idx) && !p3.borrow && rd.isWord p3 val && rd.noHeap p4 v4 then
      match rd.array p1 a, rd.nat p2 idx with
      | some (sz, excl), some k => if k < sz then some (.set a k val excl) else none
      | _, _ => none
    else none
  | .swap, [(p0, v0), (p1, a), (p2, i), (p3, j), (p4, v4), (p5, v5)] =>
    if rd.noHeap p0 v0 && !p1.borrow && (p2.borrow || rd.noHeap p2 i) && (p3.borrow || rd.noHeap p3 j) &&
        rd.noHeap p4 v4 && rd.noHeap p5 v5 then
      match rd.array p1 a, rd.nat p2 i, rd.nat p3 j with
      | some (sz, excl), some ki, some kj =>
        if ki < sz && kj < sz then some (.swap a ki kj excl) else none
      | _, _, _ => none
    else none
  | _, _ => none

/-- Both empty-array operations use the same two arguments. This inversion
works for the source and host readers, even on an arbitrary parameter list. -/
theorem planWrite_of_alloc {α : Type} {rd : WriteReader α} {op : WriteOp}
    {zs : List (Spec.Param × α)} {p : WritePlan α}
    (kind : op = .mkEmpty ∨ op = .emptyWithCapacity) (hp : planWrite rd op zs = some p) :
    ∃ cap, p = .alloc cap ∧ ∃ p0 v0 p1 c,
      zs = [(p0, v0), (p1, c)] ∧ rd.noHeap p0 v0 = true ∧ (p1.borrow || rd.noHeap p1 c) = true ∧
        rd.nat p1 c = some cap := by
  rcases kind with rfl | rfl <;> (
    match zs with
    | [(p0, v0), (p1, c)] =>
      simp only [planWrite] at hp
      split at hp
      · next guard =>
        obtain ⟨cap, read, rfl⟩ := Option.map_eq_some_iff.mp hp
        simp only [Bool.and_eq_true] at guard
        obtain ⟨first, second⟩ := guard
        exact ⟨cap, rfl, p0, v0, p1, c, rfl, first, second, read⟩
      · cases hp
    | [] | [_] | _ :: _ :: _ :: _ => cases hp)

/-- A successful push plan always has the push constructor, even for an
arbitrary reader or a malformed argument list. -/
theorem planWrite_of_push {α : Type} {rd : WriteReader α} {zs : List (Spec.Param × α)}
    {p : WritePlan α} (hp : planWrite rd .push zs = some p) :
    ∃ a v exclusive, p = .push a v exclusive := by
  match zs with
  | [(_, _), (_, a), (_, v)] =>
    simp only [planWrite] at hp
    split at hp
    · obtain ⟨⟨_, ex⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨a, v, ex, rfl⟩
    · cases hp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hp

/-- All 7 array writes return an owned heap object (`object` or `tobject`). -/
def admitsWrite (mode : ResultMode) (result : ImpureType) : Bool :=
  decide (mode = .owned) && (decide (result = .object) || decide (result = .tobject))

section WriteAgreement
variable {α β : Type}

inductive WritePlanRel (E : α → β → Prop) : Option (WritePlan α) → Option (WritePlan β) → Prop
  | none : WritePlanRel E none none
  | alloc (cap) : WritePlanRel E (some (.alloc cap)) (some (.alloc cap))
  | push {a b v w} (excl) : E a b → E v w → WritePlanRel E (some (.push a v excl)) (some (.push b w excl))
  | pop {a b} (sz excl) : E a b → WritePlanRel E (some (.pop a sz excl)) (some (.pop b sz excl))
  | set {a b v w} (idx excl) : E a b → E v w → WritePlanRel E (some (.set a idx v excl)) (some (.set b idx w excl))
  | swap {a b} (i j excl) : E a b → WritePlanRel E (some (.swap a i j excl)) (some (.swap b i j excl))

inductive WritePlanSameRel (E : α → β → Prop) : Option (WritePlan α) → Option (WritePlan β) → Prop
  | none : WritePlanSameRel E none none
  | alloc (cap) : WritePlanSameRel E (some (.alloc cap)) (some (.alloc cap))
  | push {a b v w} (e₁ e₂) : E a b → E v w → WritePlanSameRel E (some (.push a v e₁)) (some (.push b w e₂))
  | pop {a b} (sz e₁ e₂) : E a b → WritePlanSameRel E (some (.pop a sz e₁)) (some (.pop b sz e₂))
  | set {a b v w} (idx e₁ e₂) : E a b → E v w → WritePlanSameRel E (some (.set a idx v e₁)) (some (.set b idx w e₂))
  | swap {a b} (i j e₁ e₂) : E a b → WritePlanSameRel E (some (.swap a i j e₁)) (some (.swap b i j e₂))

/-- Two readers agreeing on values, array sizes, and exclusivity. -/
structure WriteAgree (R : Spec.Param → α → β → Prop) (E : α → β → Prop)
    (rd : WriteReader α) (rd' : WriteReader β) : Prop where
  noHeap : ∀ {p v w}, R p v w → rd.noHeap p v = rd'.noHeap p w
  array : ∀ {p v w}, R p v w → rd.array p v = rd'.array p w
  nat : ∀ {p v w}, R p v w → rd.nat p v = rd'.nat p w
  usize : ∀ {p v w}, R p v w → rd.usize p v = rd'.usize p w
  isWord : ∀ {p v w}, R p v w → rd.isWord p v = rd'.isWord p w
  same : ∀ {p v w}, R p v w → E v w

/-- Two readers agreeing on values and array sizes, ignoring exclusivity. -/
structure WriteAgreeSame (R : Spec.Param → α → β → Prop) (E : α → β → Prop)
    (rd : WriteReader α) (rd' : WriteReader β) : Prop where
  noHeap : ∀ {p v w}, R p v w → rd.noHeap p v = rd'.noHeap p w
  array : ∀ {p v w}, R p v w →
    (rd.array p v = none ∧ rd'.array p w = none) ∨
    ∃ sz e₁ e₂, rd.array p v = some (sz, e₁) ∧ rd'.array p w = some (sz, e₂)
  nat : ∀ {p v w}, R p v w → rd.nat p v = rd'.nat p w
  usize : ∀ {p v w}, R p v w → rd.usize p v = rd'.usize p w
  isWord : ∀ {p v w}, R p v w → rd.isWord p v = rd'.isWord p w
  same : ∀ {p v w}, R p v w → E v w

theorem planWrite_agree {R : Spec.Param → α → β → Prop} {E : α → β → Prop}
    {rd : WriteReader α} {rd' : WriteReader β}
    (ag : WriteAgree R E rd rd') (op : WriteOp) {xs ys} (all : Pairs R xs ys) :
    WritePlanRel E (planWrite rd op xs) (planWrite rd' op ys) := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    match all with
    | .cons r0 (.cons r1 .nil) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r1, ag.nat r1]
      split
      · cases rd'.nat _ _ with
        | none => exact .none
        | some cap => exact .alloc cap
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact .none
  | push =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 .nil)) =>
      simp only [planWrite, ag.noHeap r0, ag.isWord r2, ag.array r1]
      split
      · cases rd'.array _ _ with
        | none => exact .none
        | some p => exact .push p.2 (ag.same r1) (ag.same r2)
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) => exact .none
  | pop =>
    match all with
    | .cons r0 (.cons r1 .nil) =>
      simp only [planWrite, ag.noHeap r0, ag.array r1]
      split
      · cases rd'.array _ _ with
        | none => exact .none
        | some p => exact .pop p.1 p.2 (ag.same r1)
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact .none
  | uset =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 .nil)))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r4, ag.isWord r3, ag.array r1, ag.usize r2]
      split
      · cases rd'.array _ _ with
        | none => exact .none
        | some p =>
          cases rd'.usize _ _ with
          | none => exact .none
          | some k =>
            simp only
            split
            · exact .set k p.2 (ag.same r1) (ag.same r3)
            · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => exact .none
  | set =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 .nil)))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r4, ag.isWord r3, ag.array r1, ag.nat r2]
      split
      · cases rd'.array _ _ with
        | none => exact .none
        | some p =>
          cases rd'.nat _ _ with
          | none => exact .none
          | some k =>
            simp only
            split
            · exact .set k p.2 (ag.same r1) (ag.same r3)
            · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => exact .none
  | swap =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 .nil))))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r3, ag.noHeap r4, ag.noHeap r5,
        ag.array r1, ag.nat r2, ag.nat r3]
      split
      · cases rd'.array _ _ with
        | none => exact .none
        | some p =>
          cases rd'.nat _ _ with
          | none => exact .none
          | some ki =>
            cases rd'.nat _ _ with
            | none => exact .none
            | some kj =>
              simp only
              split
              · exact .swap ki kj p.2 (ag.same r1)
              · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))) => exact .none

theorem planWrite_agree_same {R : Spec.Param → α → β → Prop} {E : α → β → Prop}
    {rd : WriteReader α} {rd' : WriteReader β}
    (ag : WriteAgreeSame R E rd rd') (op : WriteOp) {xs ys} (all : Pairs R xs ys) :
    WritePlanSameRel E (planWrite rd op xs) (planWrite rd' op ys) := by
  cases op with
  | mkEmpty | emptyWithCapacity =>
    match all with
    | .cons r0 (.cons r1 .nil) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r1, ag.nat r1]
      split
      · cases rd'.nat _ _ with
        | none => exact .none
        | some cap => exact .alloc cap
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact .none
  | push =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 .nil)) =>
      simp only [planWrite, ag.noHeap r0, ag.isWord r2]
      split
      · rcases ag.array r1 with ⟨a, b⟩ | ⟨sz, e₁, e₂, a, b⟩ <;> rw [a, b]
        · exact .none
        · exact .push e₁ e₂ (ag.same r1) (ag.same r2)
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ (.cons _ _))) => exact .none
  | pop =>
    match all with
    | .cons r0 (.cons r1 .nil) =>
      simp only [planWrite, ag.noHeap r0]
      split
      · rcases ag.array r1 with ⟨a, b⟩ | ⟨sz, e₁, e₂, a, b⟩ <;> rw [a, b]
        · exact .none
        · exact .pop sz e₁ e₂ (ag.same r1)
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact .none
  | uset =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 .nil)))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r4, ag.isWord r3, ag.usize r2]
      split
      · rcases ag.array r1 with ⟨a, b⟩ | ⟨sz, e₁, e₂, a, b⟩ <;> rw [a, b]
        · exact .none
        · cases rd'.usize _ _ with
          | none => exact .none
          | some k =>
            simp only
            split
            · exact .set k e₁ e₂ (ag.same r1) (ag.same r3)
            · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => exact .none
  | set =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 .nil)))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r4, ag.isWord r3, ag.nat r2]
      split
      · rcases ag.array r1 with ⟨a, b⟩ | ⟨sz, e₁, e₂, a, b⟩ <;> rw [a, b]
        · exact .none
        · cases rd'.nat _ _ with
          | none => exact .none
          | some k =>
            simp only
            split
            · exact .set k e₁ e₂ (ag.same r1) (ag.same r3)
            · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) => exact .none
  | swap =>
    match all with
    | .cons r0 (.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 .nil))))) =>
      simp only [planWrite, ag.noHeap r0, ag.noHeap r2, ag.noHeap r3, ag.noHeap r4, ag.noHeap r5,
        ag.nat r2, ag.nat r3]
      split
      · rcases ag.array r1 with ⟨a, b⟩ | ⟨sz, e₁, e₂, a, b⟩ <;> rw [a, b]
        · exact .none
        · cases rd'.nat _ _ with
          | none => exact .none
          | some ki =>
            cases rd'.nat _ _ with
            | none => exact .none
            | some kj =>
              simp only
              split
              · exact .swap ki kj e₁ e₂ (ag.same r1)
              · exact .none
      · exact .none
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
    | .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))) => exact .none

end WriteAgreement

/-! ## 2. Source heap execution -/

def natContent : Content → Option Nat
  | .tagged n _ | .leaf (.natural n) => some n
  | _ => none

def usizeContent : Content → Option Nat
  | .scalar (.usize i) => some i.toNat
  | _ => none

/-- A live array cell together with its elements and exclusivity flag. -/
def arrayCellAt (h : Heap .bits32) : Value .bits32 → Option (Location × HeapCell .bits32 × Array (Value .bits32))
  | .object (.heap l) =>
    match h[l]? with
    | some c =>
      match c.live, c.object with
      | true, .array xs => some (l, c, xs)
      | _, _ => none
    | none => none
  | _ => none

theorem arrayCellAt_some {h : Heap .bits32} {v : Value .bits32} {l c xs}
    (e : arrayCellAt h v = some (l, c, xs)) :
    v = .object (.heap l) ∧ h[l]? = some c ∧ c.live = true ∧ c.object = .array xs := by
  unfold arrayCellAt at e
  split at e
  · next l' =>
    split at e
    · next c' cell =>
      cases live : c'.live <;> cases obj : c'.object <;> simp [live, obj] at e
      rcases e with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, cell, live, obj⟩
    · cases e
  · cases e

theorem arrayCellAt_of {h : Heap .bits32} {l : Location} {c : HeapCell .bits32} {xs}
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs) :
    arrayCellAt h (.object (.heap l)) = some (l, c, xs) := by
  simp [arrayCellAt, cell, live, obj]

def sourceWriteReader (h : Heap .bits32) : WriteReader (Value .bits32) where
  noHeap _ v := v.loc?.isNone
  array _ v := (arrayCellAt h v).map fun (_, c, xs) => (xs.size, c.exclusive)
  nat _ v := (content h v).bind natContent
  usize _ v := (content h v).bind usizeContent
  isWord _ v := v.matchesType .tobject

/-- Retain a list of values one by one. -/
def retainsList (h : Heap .bits32) : List (Value .bits32) → Exec (Heap .bits32)
  | [] => .ok h
  | v :: vs => do
    let h₁ ← retains h v
    retainsList h₁ vs

/-- Decrement a shared live array cell without releasing its children.
On any live shared cell with `c.persistent ∨ c.frozen ∨ 1 < c.rc`, this agrees
with `Spec.release h (.object (.heap l)) true none`. -/
def consumeSharedCell (h : Heap .bits32) (l : Location) : Heap .bits32 :=
  match h[l]? with
  | some c =>
    if !c.live || c.persistent || c.frozen || c.rc ≤ 1 then h
    else h.setIfInBounds l { c with rc := c.rc - 1 }
  | none => h

theorem consumeSharedCell_size (h : Heap .bits32) (l : Location) :
    (consumeSharedCell h l).size = h.size := by
  unfold consumeSharedCell
  cases h[l]? with
  | none => rfl
  | some c =>
    dsimp only
    split
    · rfl
    · exact Array.size_setIfInBounds

theorem consumeSharedCell_eq_release {h : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    (cell : h[l]? = some c) (live : c.live = true)
    (shared : c.persistent = true ∨ c.frozen = true ∨ 1 < c.rc) :
    Spec.release h (.object (.heap l)) true none = .ok (consumeSharedCell h l) := by
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  cases hs : h.size with
  | zero => omega
  | succ n =>
    unfold Spec.release
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, Spec.releaseAt,
      Spec.live, Spec.need, cell, Spec.ensure, live, bind, Except.bind, pure, Except.pure]
    unfold consumeSharedCell
    rw [cell]
    rcases shared with p | f | big
    · simp [live, p]
    · simp [live, f]
    · by_cases pf : c.persistent || c.frozen
      · simp [live, pf]
      · have hpf := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr pf)
        have pos : decide (c.rc > 0) = true := decide_eq_true (by omega)
        have notLe : ¬ c.rc ≤ 1 := by omega
        simp [live, hpf.1, hpf.2, pos, big, notLe]

theorem retainsList_size {h k : Heap .bits32} {vs : List (Value .bits32)}
    (run : retainsList h vs = .ok k) : k.size = h.size := by
  induction vs generalizing h with
  | nil => cases run; rfl
  | cons v vs ih =>
    simp only [retainsList, bind, Except.bind] at run
    cases step : retains h v with
    | error => rw [step] at run; cases run
    | ok mid =>
      rw [step] at run
      exact (ih run).trans (retains_size step)

theorem retainsList_preserveCell {h k : Heap .bits32} {vs : List (Value .bits32)}
    (run : retainsList h vs = .ok k) {i : Nat} {c : HeapCell .bits32} (cell : h[i]? = some c) :
    ∃ d, k[i]? = some d ∧ d.live = c.live ∧ d.object = c.object ∧
      (c.persistent = true → d.persistent = true) ∧ (c.frozen = true → d.frozen = true) ∧
      (c.rc > 1 → d.persistent = true ∨ d.frozen = true ∨ d.rc > 1) := by
  induction vs generalizing h c with
  | nil =>
    cases run
    exact ⟨c, cell, rfl, rfl, id, id, fun h => .inr (.inr h)⟩
  | cons v vs ih =>
    simp only [retainsList, bind, Except.bind] at run
    cases step : retains h v with
    | error => rw [step] at run; cases run
    | ok mid =>
      rw [step] at run
      obtain ⟨c₁, cell₁, live₁, obj₁, pers₁, froz₁⟩ := retainsPreserveCell step cell
      have rc₁ : c.rc > 1 → c₁.persistent = true ∨ c₁.frozen = true ∨ c₁.rc > 1 := by
        intro big
        cases v with
        | erased => cases step; rw [cell] at cell₁; cases cell₁; exact .inr (.inr big)
        | scalar => cases step
        | object r =>
          cases r with
          | tagged => cases step; rw [cell] at cell₁; cases cell₁; exact .inr (.inr big)
          | heap l =>
            rw [retains_cell] at step
            split at step
            · next c0 hc0 =>
              split at step
              · next hl0 =>
                cases step
                by_cases eq : l = i
                · subst eq
                  rw [cell] at hc0; cases hc0
                  have lt := (Array.getElem?_eq_some_iff.mp cell).1
                  rw [Array.getElem?_setIfInBounds, ite_eq_left lt] at cell₁
                  simp only [ite_true] at cell₁
                  cases cell₁
                  unfold HeapCell.retain
                  split
                  · next keep =>
                    simp only [hl0, Bool.not_true, Bool.false_or, Bool.or_eq_true] at keep
                    rcases keep with f | p
                    · exact .inr (.inl f)
                    · exact .inl p
                  · split
                    · exact .inr (.inl rfl)
                    · exact .inr (.inr (by simp; omega))
                · rw [Array.getElem?_setIfInBounds_ne (h := eq)] at cell₁
                  rw [cell] at cell₁; cases cell₁
                  exact .inr (.inr big)
              · cases step
            · cases step
      obtain ⟨d, cell₂, live₂, obj₂, pers₂, froz₂, rc₂⟩ := ih run cell₁
      refine ⟨d, cell₂, live₂.trans live₁, obj₂.trans obj₁, pers₂ ∘ pers₁, froz₂ ∘ froz₁, fun big => ?_⟩
      rcases rc₁ big with p | f | big₁
      · exact .inl (pers₂ p)
      · exact .inr (.inl (froz₂ f))
      · exact rc₂ big₁

def execWrite (h : Heap .bits32) (w : Nat) : WritePlan (Value .bits32) → Reply .bits32
  | .alloc _ =>
    let (h', v) := Spec.alloc h (.array #[])
    .ok v h' w none
  | .push arr val excl =>
    match arrayCellAt h arr with
    | none => .refuse "unsupported array write"
    | some (l, c, xs) =>
      if excl then
        let h₁ := h.setIfInBounds l { c with live := false, rc := 0 }
        let (h', res) := Spec.alloc h₁ (.array (xs.push val))
        .ok res h' w none
      else
        match retainsList h xs.toList with
        | .error _ => .refuse "unsupported array write"
        | .ok h₁ =>
          let h₂ := consumeSharedCell h₁ l
          let (h', res) := Spec.alloc h₂ (.array (xs.push val))
          .ok res h' w none
  | .pop arr _ excl =>
    match arrayCellAt h arr with
    | none => .refuse "unsupported array write"
    | some (l, c, xs) =>
      if excl then
        if hPos : 0 < xs.size then
          let removed := xs[xs.size - 1]
          let h₁ := h.setIfInBounds l { c with object := .array xs.pop }
          match Spec.release h₁ removed true none with
          | .error _ => .refuse "unsupported array write"
          | .ok h₂ =>
            match Spec.live h₂ l with
            | .error _ => .refuse "unsupported array write"
            | .ok c₂ =>
              let h₃ := h₂.setIfInBounds l { c₂ with live := false, rc := 0 }
              let (h', res) := Spec.alloc h₃ (.array xs.pop)
              .ok res h' w none
        else
          .ok arr h w none
      else
        match retainsList h xs.pop.toList with
        | .error _ => .refuse "unsupported array write"
        | .ok h₁ =>
          let h₂ := consumeSharedCell h₁ l
          let (h', res) := Spec.alloc h₂ (.array xs.pop)
          .ok res h' w none
  | .set arr idx val excl =>
    match arrayCellAt h arr with
    | none => .refuse "unsupported array write"
    | some (l, c, xs) =>
      if hLt : idx < xs.size then
        let old := xs[idx]
        let xs' := xs.set idx val
        if excl then
          let h₁ := h.setIfInBounds l { c with object := .array xs' }
          match Spec.release h₁ old true none with
          | .ok h' => .ok arr h' w none
          | .error _ => .refuse "unsupported array write"
        else
          match retainsList h (xs.toList.eraseIdx idx) with
          | .error _ => .refuse "unsupported array write"
          | .ok h₁ =>
            let h₂ := consumeSharedCell h₁ l
            let (h', res) := Spec.alloc h₂ (.array xs')
            .ok res h' w none
      else .refuse "unsupported array write"
  | .swap arr i j excl =>
    match arrayCellAt h arr with
    | none => .refuse "unsupported array write"
    | some (l, c, xs) =>
      if hi : i < xs.size then
        if hj : j < xs.size then
          let xs' := xs.swap i j
          if excl then
            let h' := h.setIfInBounds l { c with object := .array xs' }
            .ok arr h' w none
          else
            match retainsList h xs.toList with
            | .error _ => .refuse "unsupported array write"
            | .ok h₁ =>
              let h₂ := consumeSharedCell h₁ l
              let (h', res) := Spec.alloc h₂ (.array xs')
              .ok res h' w none
        else .refuse "unsupported array write"
      else .refuse "unsupported array write"

/-- Retaining a list succeeds when its values are object words and every
referenced heap cell is live.  This statement is independent of the target
memory relation. -/
theorem retainsList_ok_of_liveElements {h : Spec.Heap .bits32}
    {vs : List (Spec.Value .bits32)}
    (each : ∀ v ∈ vs,
      v.matchesType .tobject = true ∧
        ∀ l, Spec.pointsTo v l → Spec.LiveAt h l) :
    ∃ h', retainsList h vs = .ok h' := by
  induction vs generalizing h with
  | nil => exact ⟨h, rfl⟩
  | cons v vs ih =>
    obtain ⟨vWord, vLive⟩ := each v (by simp)
    have step : ∃ mid, Spec.retains h v = .ok mid := by
      cases v with
      | scalar _ => cases vWord
      | erased => exact ⟨h, rfl⟩
      | object r =>
        cases r with
        | tagged n fits => exact ⟨h, rfl⟩
        | heap l =>
          obtain ⟨c, hc, hLive⟩ := vLive l rfl
          refine ⟨h.setIfInBounds l (c.retain 1), ?_⟩
          rw [retains_cell, hc]
          simp [hLive]
    obtain ⟨mid, step⟩ := step
    have eachMid : ∀ u ∈ vs,
        u.matchesType .tobject = true ∧
          ∀ l, Spec.pointsTo u l → Spec.LiveAt mid l := by
      intro u hu
      obtain ⟨uWord, uLive⟩ := each u (List.mem_cons_of_mem _ hu)
      refine ⟨uWord, ?_⟩
      intro l points
      obtain ⟨c, hc, cLive⟩ := uLive l points
      obtain ⟨d, hd, dLive, _, _, _⟩ :=
        Spec.retainsPreserveCell step hc
      exact ⟨d, hd, dLive.trans cLive⟩
    obtain ⟨last, tail⟩ := ih eachMid
    exact ⟨last, by simp [retainsList, step, tail, Bind.bind, Except.bind]⟩

/-- Both exclusive transfer and shared copy return after validating a live array. -/
theorem execWrite_push_ok {h : Heap .bits32} {a : Value .bits32} {l : Location}
    {c : HeapCell .bits32} {xs : Array (Value .bits32)}
    (w : Nat) (val : Value .bits32) (exclusive : Bool)
    (at_ : arrayCellAt h a = some (l, c, xs))
    (each : ∀ v ∈ xs, v.matchesType .tobject = true ∧ ∀ x, v.loc? = some x → LiveAt h x) :
    ∃ v h', execWrite h w (.push a val exclusive) = .ok v h' w none := by
  simp only [execWrite, at_]
  cases exclusive with
  | true => exact ⟨_, _, rfl⟩
  | false =>
    obtain ⟨_, ret⟩ := retainsList_ok_of_liveElements (h := h) (vs := xs.toList)
      fun v mem => each v (Array.mem_toList_iff.mp mem)
    rw [ret]
    exact ⟨_, _, rfl⟩

def arrayWriteMeaning : ExternalOracle .bits32 := fun q h w =>
  if admitsWrite q.resultMode q.result then
    match (writeOp q.name).bind fun op => planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) with
    | none => .refuse "unsupported array write"
    | some plan => execWrite h w plan
  else .refuse "unsupported array write"

/-- Restriction of `arrayWriteMeaning` to `Array.mkEmpty` and
`Array.emptyWithCapacity` (both all-lent, unconditional `Primitives`). -/
def arrayAllocMeaning : ExternalOracle .bits32 := fun q h w =>
  if isArrayAlloc q.name then arrayWriteMeaning q h w else .refuse "unsupported array alloc"

theorem arrayWriteMeaning_ok {q : Request .bits32} {h h' : Heap .bits32} {w w' : Nat}
    {v : Value .bits32} {r : Option String} (ok : arrayWriteMeaning q h w = .ok v h' w' r) :
    admitsWrite q.resultMode q.result = true ∧ ∃ op plan,
      writeOp q.name = some op ∧
      planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = some plan ∧
      execWrite h w plan = .ok v h' w' r := by
  unfold arrayWriteMeaning at ok
  split at ok
  · next fine =>
    cases hPlan : (writeOp q.name).bind fun op => planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) with
    | none => rw [hPlan] at ok; cases ok
    | some plan =>
      rw [hPlan] at ok
      obtain ⟨op, hop, hp⟩ := Option.bind_eq_some_iff.mp hPlan
      exact ⟨fine, op, plan, hop, hp, ok⟩
  · cases ok

/-! ## 3. Equivariance under renaming (unconditional for all 7 ops) -/

theorem renaming_writeReader {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k) :
    WriteAgree (fun _ => ρ.value) ρ.value (sourceWriteReader h) (sourceWriteReader k) where
  noHeap rel := (renaming_loc rel).1
  array {p v w} rel := by
    simp only [sourceWriteReader]
    unfold Renaming.value at rel
    split at rel
    · next i j =>
      obtain ⟨c, d, hi, hj, rc, live, pers, froz, objects⟩ := heaps.2.2 i j rel
      have exclEq : c.exclusive = d.exclusive := by
        simp [HeapCell.exclusive, live, pers, froz, rc]
      simp only [arrayCellAt, hi, hj, ← live]
      split at objects
      · next a b => rw [a, b]; cases c.live <;> rfl
      · next a b =>
        rw [a, b]
        cases c.live
        · rfl
        · simp [objects.1, exclEq]
      · next a b => rw [a, b]; cases c.live <;> rfl
      · next other _ =>
        rw [← objects]
        cases o : c.object <;> cases c.live <;> first | rfl | exact absurd (objects ▸ o) (other _ _ o)
    · next apart =>
      subst rel
      cases v with
      | object r =>
        cases r with
        | heap i => exact absurd rfl (apart i i rfl)
        | tagged => rfl
      | _ => rfl
  nat rel := by simp only [sourceWriteReader, content_renamed heaps rel]
  usize rel := by simp only [sourceWriteReader, content_renamed heaps rel]
  isWord rel := (renaming_loc rel).2
  same rel := rel

theorem renaming_retainsList {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {xs ys : List (Value .bits32)} (len : xs.length = ys.length)
    (each : ∀ (i : Nat) v w, xs[i]? = some v → ys[i]? = some w → ρ.value v w) :
    (∃ e e', retainsList h xs = .error e ∧ retainsList k ys = .error e') ∨
    ∃ h' k', retainsList h xs = .ok h' ∧ retainsList k ys = .ok k' ∧ ρ.heap h' k' := by
  induction xs generalizing ys h k with
  | nil =>
    cases ys with
    | nil => exact .inr ⟨h, k, rfl, rfl, heaps⟩
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [retainsList, bind, Except.bind]
      rcases renaming_retain heaps (each 0 x y rfl rfl) with ⟨e, e', a, b⟩ | ⟨h₁, k₁, a, b, heaps₁⟩
      · rw [a, b]; exact .inl ⟨e, e', rfl, rfl⟩
      · rw [a, b]
        exact ih heaps₁ (Nat.succ.inj len) (fun i v w hv hw => each (i + 1) v w hv hw)

theorem renaming_consumeSharedCell {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {i j : Location} (pair : ρ.pairs i j) :
    ρ.heap (consumeSharedCell h i) (consumeSharedCell k j) := by
  obtain ⟨c, d, hi, hj, rc, live, pers, froz, objects⟩ := heaps.2.2 i j pair
  unfold consumeSharedCell
  rw [hi, hj]
  have guardEq : (!c.live || c.persistent || c.frozen || decide (c.rc ≤ 1)) =
      (!d.live || d.persistent || d.frozen || decide (d.rc ≤ 1)) := by
    simp [live, pers, froz, rc]
  by_cases g : !c.live || c.persistent || c.frozen || decide (c.rc ≤ 1)
  · have gd : (!d.live || d.persistent || d.frozen || decide (d.rc ≤ 1)) = true := guardEq ▸ g
    simp [g, gd, heaps]
  · have gd : (!d.live || d.persistent || d.frozen || decide (d.rc ≤ 1)) = false := by
      rw [← guardEq]; exact Bool.eq_false_iff.mpr g
    simp only [g, gd, Bool.false_eq_true, ↓reduceIte]
    have hiLt := (Array.getElem?_eq_some_iff.mp hi).1
    have hjLt := (Array.getElem?_eq_some_iff.mp hj).1
    refine ⟨fun x hx => heaps.1 x (by simpa using hx), fun y hy => heaps.2.1 y (by simpa using hy), ?_⟩
    intro x y xy
    by_cases eq : i = x
    · subst eq
      have := ρ.unique pair xy; subst this
      refine ⟨{ c with rc := c.rc - 1 }, { d with rc := d.rc - 1 }, by simp [hiLt], by simp [hjLt],
        by simp [rc], live, pers, froz, objects⟩
    · have ne : j ≠ y := by rintro rfl; exact eq (ρ.injective pair xy)
      obtain ⟨c', d', hx, hy, rest⟩ := heaps.2.2 x y xy
      exact ⟨c', d', by simpa [Array.getElem?_setIfInBounds, eq] using hx,
        by simpa [Array.getElem?_setIfInBounds, ne] using hy, rest⟩

theorem renaming_setArray {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {i j : Location} (pair : ρ.pairs i j) {c d : HeapCell .bits32}
    (hi : h[i]? = some c) (hj : k[j]? = some d)
    {xs ys : Array (Value .bits32)} (rel : TraceRel ρ.value xs ys) :
    ρ.heap (h.setIfInBounds i { c with object := .array xs })
      (k.setIfInBounds j { d with object := .array ys }) := by
  obtain ⟨c', d', hi', hj', rc, live, pers, froz, _⟩ := heaps.2.2 i j pair
  rw [hi] at hi'; cases hi'
  rw [hj] at hj'; cases hj'
  have hiLt := (Array.getElem?_eq_some_iff.mp hi).1
  have hjLt := (Array.getElem?_eq_some_iff.mp hj).1
  refine ⟨fun x hx => heaps.1 x (by simpa using hx), fun y hy => heaps.2.1 y (by simpa using hy), ?_⟩
  intro x y xy
  by_cases eq : i = x
  · subst eq
    have := ρ.unique pair xy; subst this
    exact ⟨{ c with object := .array xs }, { d with object := .array ys }, by simp [hiLt], by simp [hjLt],
      rc, live, pers, froz, rel⟩
  · have ne : j ≠ y := by rintro rfl; exact eq (ρ.injective pair xy)
    obtain ⟨c₂, d₂, hx, hy, rest⟩ := heaps.2.2 x y xy
    exact ⟨c₂, d₂, by simpa [Array.getElem?_setIfInBounds, eq] using hx,
      by simpa [Array.getElem?_setIfInBounds, ne] using hy, rest⟩

theorem renaming_detach {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {i j : Location} (pair : ρ.pairs i j) {c d : HeapCell .bits32}
    (hi : h[i]? = some c) (hj : k[j]? = some d) :
    ρ.heap (h.setIfInBounds i { c with live := false, rc := 0 })
      (k.setIfInBounds j { d with live := false, rc := 0 }) := by
  obtain ⟨c', d', hi', hj', _, _, pers, froz, objects⟩ := heaps.2.2 i j pair
  rw [hi] at hi'; cases hi'
  rw [hj] at hj'; cases hj'
  have hiLt := (Array.getElem?_eq_some_iff.mp hi).1
  have hjLt := (Array.getElem?_eq_some_iff.mp hj).1
  refine ⟨fun x hx => heaps.1 x (by simpa using hx), fun y hy => heaps.2.1 y (by simpa using hy), ?_⟩
  intro x y xy
  by_cases eq : i = x
  · subst eq
    have := ρ.unique pair xy; subst this
    exact ⟨{ c with live := false, rc := 0 }, { d with live := false, rc := 0 }, by simp [hiLt], by simp [hjLt],
      rfl, rfl, pers, froz, objects⟩
  · have ne : j ≠ y := by rintro rfl; exact eq (ρ.injective pair xy)
    obtain ⟨c₂, d₂, hx, hy, rest⟩ := heaps.2.2 x y xy
    exact ⟨c₂, d₂, by simpa [Array.getElem?_setIfInBounds, eq] using hx,
      by simpa [Array.getElem?_setIfInBounds, ne] using hy, rest⟩

theorem renaming_allocArray {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {xs ys : Array (Value .bits32)} (rel : TraceRel ρ.value xs ys) :
    ∃ σ : Renaming, (∀ i j, ρ.pairs i j → σ.pairs i j) ∧
      (∀ i j, σ.pairs i j → ρ.pairs i j ∨ (h.size ≤ i ∧ k.size ≤ j)) ∧
      σ.pairs h.size k.size ∧
      σ.heap (h.push { object := .array xs }) (k.push { object := .array ys }) := by
  have inside : ∀ {i j}, ρ.pairs i j → i < h.size ∧ j < k.size := by
    intro i j p
    obtain ⟨c, d, hi, hj, _⟩ := heaps.2.2 i j p
    exact ⟨(Array.getElem?_eq_some_iff.mp hi).1, (Array.getElem?_eq_some_iff.mp hj).1⟩
  let σ : Renaming :=
    { pairs := fun i j => ρ.pairs i j ∨ (i = h.size ∧ j = k.size)
      unique := by
        rintro x y z (a | ⟨rfl, rfl⟩) (b | ⟨e, rfl⟩)
        · exact ρ.unique a b
        · exact absurd (inside a).1 (by rw [e]; exact Nat.lt_irrefl _)
        · exact absurd (inside b).1 (Nat.lt_irrefl _)
        · rfl
      injective := by
        rintro x y z (a | ⟨rfl, rfl⟩) (b | ⟨rfl, e⟩)
        · exact ρ.injective a b
        · exact absurd (inside a).2 (by rw [e]; exact Nat.lt_irrefl _)
        · exact absurd (inside b).2 (Nat.lt_irrefl _)
        · rfl }
  have wider : ∀ v w : Value .bits32, ρ.value v w → σ.value v w := by
    intro v w r
    unfold Renaming.value at r ⊢
    split at r
    · exact .inl r
    · exact r
  refine ⟨σ, fun _ _ => .inl, ?_, .inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro i j (p | ⟨rfl, rfl⟩)
    · exact .inl p
    · exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with lt | rfl
    · obtain ⟨j, p⟩ := heaps.1 i lt; exact ⟨j, .inl p⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hj)) with lt | rfl
    · obtain ⟨i, p⟩ := heaps.2.1 j lt; exact ⟨i, .inl p⟩
    · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
  · rintro i j (p | ⟨rfl, rfl⟩)
    · obtain ⟨c, d, hi, hj, rc, live, pers, froz, objects⟩ := heaps.2.2 i j p
      have old := inside p
      refine ⟨c, d, ?_, ?_, rc, live, pers, froz, ?_⟩
      · rw [Array.getElem?_push_lt old.1]; exact hi ▸ (Array.getElem?_eq_getElem old.1).symm
      · rw [Array.getElem?_push_lt old.2]; exact hj ▸ (Array.getElem?_eq_getElem old.2).symm
      · split at objects
        · exact ⟨objects.1, objects.2.1, objects.2.2.1, objects.2.2.2.1,
            fun n a b => wider _ _ (objects.2.2.2.2 n a b)⟩
        · exact ⟨objects.1, fun n a b => wider _ _ (objects.2 n a b)⟩
        · exact ⟨objects.1, objects.2.1, objects.2.2.1, fun n a b => wider _ _ (objects.2.2.2 n a b)⟩
        · exact objects
    · exact ⟨{ object := .array xs }, { object := .array ys }, by simp, by simp, rfl, rfl, rfl, rfl,
        ⟨rel.1, fun n a b => wider _ _ (rel.2 n a b)⟩⟩

private theorem fin_le_of_inj : ∀ (n m : Nat) (f : Fin n → Fin m), Function.Injective f → n ≤ m
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
  | n + 1, m + 1, f, inj => by
    apply Nat.succ_le_succ
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let g : Fin n → Fin m := fun i =>
      let y := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      if h : y.1 < m then ⟨y.1, h⟩
      else ⟨(f last).1, by
        have hyLt : y.1 < m + 1 := y.2
        have hflLt : (f last).1 < m + 1 := (f last).2
        have ne : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ≠ f last := fun e => by
          have := congrArg Fin.val (inj e); dsimp [last] at this; omega
        have yEq : y = top := Fin.ext (show y.1 = m by omega)
        have flNe : (f last).1 ≠ m := fun e => ne (yEq.trans (Fin.ext e).symm)
        omega⟩
    refine fin_le_of_inj n m g fun i j eq => ?_
    have valEq : (g i).1 = (g j).1 := congrArg Fin.val eq
    dsimp [g] at valEq
    split at valEq <;> split at valEq
    · exact Fin.ext (by
        have := congrArg Fin.val (inj (Fin.ext valEq))
        simpa using this)
    · exfalso
      have := congrArg Fin.val (inj (Fin.ext valEq))
      dsimp [last] at this; omega
    · exfalso
      have := congrArg Fin.val (inj (Fin.ext valEq.symm))
      dsimp [last] at this; omega
    · have hyiLt : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 < m + 1 := (f _).2
      have hyjLt : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 < m + 1 := (f _).2
      have yi : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = m := by omega
      have yj : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 = m := by omega
      have := congrArg Fin.val (inj (Fin.ext (yi.trans yj.symm)))
      exact Fin.ext (by simpa using this)

private theorem renaming_heap_size {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k) :
    h.size = k.size := by
  have le1 : h.size ≤ k.size := by
    refine fin_le_of_inj h.size k.size (fun i => ⟨(heaps.1 i.1 i.2).choose, ?_⟩) ?_
    · obtain ⟨_, _, _, hj, _⟩ := heaps.2.2 i.1 _ (heaps.1 i.1 i.2).choose_spec
      exact (Array.getElem?_eq_some_iff.mp hj).1
    · intro x y eq
      have : (heaps.1 x.1 x.2).choose = (heaps.1 y.1 y.2).choose := congrArg Fin.val eq
      have h1 := (heaps.1 x.1 x.2).choose_spec
      have h2 := (heaps.1 y.1 y.2).choose_spec
      rw [this] at h1
      exact Fin.ext (ρ.injective h1 h2)
  have le2 : k.size ≤ h.size := by
    refine fin_le_of_inj k.size h.size (fun j => ⟨(heaps.2.1 j.1 j.2).choose, ?_⟩) ?_
    · obtain ⟨_, _, hi, _, _⟩ := heaps.2.2 _ j.1 (heaps.2.1 j.1 j.2).choose_spec
      exact (Array.getElem?_eq_some_iff.mp hi).1
    · intro x y eq
      have : (heaps.2.1 x.1 x.2).choose = (heaps.2.1 y.1 y.2).choose := congrArg Fin.val eq
      have h1 := (heaps.2.1 x.1 x.2).choose_spec
      have h2 := (heaps.2.1 y.1 y.2).choose_spec
      rw [this] at h1
      exact Fin.ext (ρ.unique h1 h2)
  exact Nat.le_antisymm le1 le2

private theorem renaming_fields {ρ : Renaming} {h k : Heap .bits32} {i j : Location}
    {c d : HeapCell .bits32} (heaps : ρ.heap h k) (rel : ρ.pairs i j)
    (hi : h[i]? = some c) (hj : k[j]? = some d) :
    TraceRel ρ.value c.object.fields d.object.fields := by
  obtain ⟨c', d', hi', hj', _, _, _, _, objects⟩ := heaps.2.2 i j rel
  rw [hi] at hi'; cases hi'
  rw [hj] at hj'; cases hj'
  have emptyRel : TraceRel ρ.value (#[] : Array (Value .bits32)) (#[] : Array (Value .bits32)) :=
    ⟨rfl, fun _ hi _ => by simp at hi⟩
  cases ho : c.object <;> cases hp : d.object <;> simp only [ho, hp] at objects <;>
    simp only [HeapObject.fields]
  all_goals first
    | exact objects.2.2.2
    | exact objects.2.2
    | exact objects
    | exact emptyRel
    | cases objects

private theorem renaming_releaseAt (depth : Nat) {ρ : Renaming} {h k : Heap .bits32}
    (heaps : ρ.heap h k) {v w : Value .bits32} (rel : ρ.value v w) :
    (∃ e e', releaseAt depth h v = .error e ∧ releaseAt depth k w = .error e') ∨
    ∃ h' k', releaseAt depth h v = .ok h' ∧ releaseAt depth k w = .ok k' ∧ ρ.heap h' k' := by
  induction depth generalizing h k v w with
  | zero =>
    unfold Renaming.value at rel
    split at rel
    · exact .inl ⟨_, _, rfl, rfl⟩
    · subst rel
      cases v with
      | erased => exact .inr ⟨h, k, rfl, rfl, heaps⟩
      | scalar => exact .inl ⟨_, _, rfl, rfl⟩
      | object r =>
        cases r with
        | tagged => exact .inr ⟨h, k, rfl, rfl, heaps⟩
        | heap i => exact absurd rfl (by next apart => exact apart i i rfl)
  | succ depth ih =>
    unfold Renaming.value at rel
    split at rel
    · next i j =>
      obtain ⟨c, d, hi, hj, rc, live, pers, froz, objects⟩ := heaps.2.2 i j rel
      simp only [releaseAt, Spec.live, Spec.need, hi, hj, Spec.ensure, bind, Except.bind, pure, Except.pure]
      rw [← live]
      cases hLive : c.live with
      | false => exact .inl ⟨_, _, rfl, rfl⟩
      | true =>
        have hpf : (d.persistent || d.frozen) = (c.persistent || c.frozen) := by rw [pers, froz]
        simp only [↓reduceIte, hpf]
        by_cases pf : c.persistent || c.frozen
        · simp [pf, heaps]
        · simp only [pf, Bool.false_eq_true, ↓reduceIte]
          have hpos : (d.rc > 0) = (c.rc > 0) := by rw [rc]
          have hbig : (d.rc > 1) = (c.rc > 1) := by rw [rc]
          simp only [hpos, hbig]
          by_cases pos : c.rc > 0
          · simp only [pos, decide_true, ↓reduceIte]
            by_cases big : c.rc > 1
            · simp only [big, ↓reduceIte]
              have hiLt := (Array.getElem?_eq_some_iff.mp hi).1
              have hjLt := (Array.getElem?_eq_some_iff.mp hj).1
              refine .inr ⟨_, _, rfl, rfl, fun x hx => heaps.1 x (by simpa using hx),
                fun y hy => heaps.2.1 y (by simpa using hy), ?_⟩
              intro x y xy
              by_cases eq : i = x
              · subst eq
                have := ρ.unique rel xy; subst this
                exact ⟨{ c with rc := c.rc - 1 }, { d with rc := d.rc - 1 }, by simp [hiLt],
                  by simp [hjLt], by simp [rc], live, pers, froz, objects⟩
              · have ne : j ≠ y := by rintro rfl; exact eq (ρ.injective rel xy)
                obtain ⟨c', d', hx, hy, rest⟩ := heaps.2.2 x y xy
                exact ⟨c', d', by simpa [Array.getElem?_setIfInBounds_ne (h := eq)] using hx,
                  by simpa [Array.getElem?_setIfInBounds_ne (h := ne)] using hy, rest⟩
            · simp only [big, ↓reduceIte, ← Array.foldlM_toList]
              have heaps₁ := renaming_detach heaps rel hi hj
              have flds := renaming_fields heaps rel hi hj
              have go : ∀ (xs ys : List (Value .bits32)) (h₁ k₁ : Heap .bits32),
                  ρ.heap h₁ k₁ → xs.length = ys.length →
                  (∀ (n : Nat) a b, xs[n]? = some a → ys[n]? = some b → ρ.value a b) →
                  (∃ e e', xs.foldlM (releaseAt depth) h₁ = .error e ∧ ys.foldlM (releaseAt depth) k₁ = .error e') ∨
                  ∃ h₂ k₂, xs.foldlM (releaseAt depth) h₁ = .ok h₂ ∧ ys.foldlM (releaseAt depth) k₁ = .ok k₂ ∧
                    ρ.heap h₂ k₂ := by
                intro xs
                induction xs with
                | nil =>
                  intro ys h₁ k₁ h₁₂ len _
                  cases ys with
                  | nil => exact .inr ⟨h₁, k₁, rfl, rfl, h₁₂⟩
                  | cons => simp at len
                | cons x xs ihList =>
                  intro ys h₁ k₁ h₁₂ len each
                  cases ys with
                  | nil => simp at len
                  | cons y ys =>
                    simp only [List.foldlM_cons, bind, Except.bind]
                    rcases ih h₁₂ (each 0 x y rfl rfl) with ⟨e, e', a, b⟩ | ⟨h₂, k₂, a, b, h₂₂⟩
                    · rw [a, b]; exact .inl ⟨e, e', rfl, rfl⟩
                    · rw [a, b]
                      exact ihList ys h₂ k₂ h₂₂ (Nat.succ.inj len) (fun n u v hu hv => each (n + 1) u v hu hv)
              exact go c.object.fields.toList d.object.fields.toList _ _ heaps₁ (by simpa using flds.1)
                (fun n u v hu hv => by
                  have hlt : n < c.object.fields.size := by simpa using (List.getElem?_eq_some_iff.mp hu).1
                  have klt : n < d.object.fields.size := by simpa using (List.getElem?_eq_some_iff.mp hv).1
                  have hu' := Array.getElem?_eq_getElem hlt
                  have hv' := Array.getElem?_eq_getElem klt
                  simp only [Array.getElem?_toList] at hu hv
                  rw [hu'] at hu; rw [hv'] at hv
                  cases hu; cases hv
                  exact flds.2 n hlt klt)
          · simp only [pos, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact .inl ⟨_, _, rfl, rfl⟩
    · next apart =>
      subst rel
      cases v with
      | erased => exact .inr ⟨h, k, rfl, rfl, heaps⟩
      | scalar => exact .inl ⟨_, _, rfl, rfl⟩
      | object r =>
        cases r with
        | tagged => exact .inr ⟨h, k, rfl, rfl, heaps⟩
        | heap i => exact absurd rfl (apart i i rfl)

theorem renaming_release {ρ : Renaming} {h k : Heap .bits32} (heaps : ρ.heap h k)
    {v w : Value .bits32} (rel : ρ.value v w) :
    (∃ e e', Spec.release h v true none = .error e ∧ Spec.release k w true none = .error e') ∨
    ∃ h' k', Spec.release h v true none = .ok h' ∧ Spec.release k w true none = .ok k' ∧ ρ.heap h' k' := by
  have eqSize := renaming_heap_size heaps
  simp only [Spec.release, Bool.not_true, Bool.false_eq_true, ↓reduceIte, eqSize]
  exact renaming_releaseAt k.size heaps rel

private theorem traceRel_push {R : Value .bits32 → Value .bits32 → Prop} {xs ys : Array (Value .bits32)}
    {v w : Value .bits32} (all : TraceRel R xs ys) (rv : R v w) :
    TraceRel R (xs.push v) (ys.push w) := by
  have szEq : xs.size = ys.size := all.1
  refine ⟨by simp [szEq], fun i hi hj => ?_⟩
  rw [Array.size_push] at hi hj
  by_cases lt : i < xs.size
  · have lt' : i < ys.size := by omega
    rw [Array.getElem_push_lt lt, Array.getElem_push_lt lt']
    exact all.2 i lt lt'
  · have eq : i = xs.size := by omega
    subst eq
    rw [Array.getElem_push_eq]
    have eqY : xs.size = ys.size := szEq
    simp only [eqY, Array.getElem_push_eq]
    exact rv

private theorem traceRel_pop {R : Value .bits32 → Value .bits32 → Prop} {xs ys : Array (Value .bits32)}
    (all : TraceRel R xs ys) : TraceRel R xs.pop ys.pop := by
  refine ⟨by simp [all.1], fun i hi hj => ?_⟩
  rw [Array.size_pop] at hi hj
  rw [Array.getElem_pop, Array.getElem_pop]
  exact all.2 i (by omega) (by omega)

private theorem traceRel_set {R : Value .bits32 → Value .bits32 → Prop} {xs ys : Array (Value .bits32)}
    {idx : Nat} {v w : Value .bits32} (all : TraceRel R xs ys) (rv : R v w)
    (hi : idx < xs.size) (hj : idx < ys.size) :
    TraceRel R (xs.set idx v hi) (ys.set idx w hj) := by
  refine ⟨by simp [all.1], fun i hi' hj' => ?_⟩
  rw [Array.size_set] at hi' hj'
  by_cases eq : idx = i
  · subst eq; simp [rv]
  · rw [Array.getElem_set_ne (h := eq), Array.getElem_set_ne (h := eq)]
    exact all.2 i hi' hj'

private theorem traceRel_swap {R : Value .bits32 → Value .bits32 → Prop} {xs ys : Array (Value .bits32)}
    {a b : Nat} (all : TraceRel R xs ys)
    (ha₁ : a < xs.size) (hb₁ : b < xs.size) (ha₂ : a < ys.size) (hb₂ : b < ys.size) :
    TraceRel R (xs.swap a b ha₁ hb₁) (ys.swap a b ha₂ hb₂) := by
  refine ⟨by simp [all.1], fun i hi hj => ?_⟩
  rw [Array.size_swap] at hi hj
  rw [Array.getElem_swap, Array.getElem_swap]
  split
  · exact all.2 b hb₁ hb₂
  · split
    · exact all.2 a ha₁ ha₂
    · exact all.2 i hi hj

private theorem listRel_of_traceRel {R : Value .bits32 → Value .bits32 → Prop} {xs ys : Array (Value .bits32)}
    (all : TraceRel R xs ys) :
    xs.toList.length = ys.toList.length ∧
    ∀ (i : Nat) v w, xs.toList[i]? = some v → ys.toList[i]? = some w → R v w := by
  refine ⟨by simpa using all.1, fun i v w hv hw => ?_⟩
  simp only [Array.getElem?_toList] at hv hw
  have hi := (Array.getElem?_eq_some_iff.mp hv).1
  have hj := (Array.getElem?_eq_some_iff.mp hw).1
  rw [Array.getElem?_eq_getElem hi] at hv
  rw [Array.getElem?_eq_getElem hj] at hw
  cases hv; cases hw
  exact all.2 i hi hj

private theorem listRel_eraseIdx {R : Value .bits32 → Value .bits32 → Prop} {xs ys : List (Value .bits32)}
    (len : xs.length = ys.length) (each : ∀ (i : Nat) v w, xs[i]? = some v → ys[i]? = some w → R v w)
    (idx : Nat) :
    (xs.eraseIdx idx).length = (ys.eraseIdx idx).length ∧
    ∀ (i : Nat) v w, (xs.eraseIdx idx)[i]? = some v → (ys.eraseIdx idx)[i]? = some w → R v w := by
  refine ⟨by simp [List.length_eraseIdx, len], fun i v w hv hw => ?_⟩
  rw [List.getElem?_eraseIdx] at hv hw
  by_cases lt : i < idx
  · simp only [lt, ↓reduceIte] at hv hw; exact each i v w hv hw
  · simp only [lt, ↓reduceIte] at hv hw; exact each (i + 1) v w hv hw

theorem release_size {h h' : Heap .bits32} {v : Value .bits32}
    (run : Spec.release h v true none = .ok h') : h'.size = h.size := by
  have go : ∀ (depth : Nat) {h h' : Heap .bits32} {v : Value .bits32},
      releaseAt depth h v = .ok h' → h'.size = h.size := by
    intro depth
    induction depth with
    | zero =>
      intro h h' v act
      cases v with
      | erased => cases act; rfl
      | scalar => cases act
      | object r => cases r with | tagged => cases act; rfl | heap => cases act
    | succ depth ih =>
      intro h h' v act
      cases v with
      | erased => cases act; rfl
      | scalar => cases act
      | object r =>
        cases r with
        | tagged => cases act; rfl
        | heap i =>
          simp only [releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at act
          cases hi : h[i]? with
          | none => rw [hi] at act; cases act
          | some c =>
            rw [hi] at act; dsimp only at act
            cases hl : c.live with
            | false => rw [hl] at act; cases act
            | true =>
              simp only [hl, ↓reduceIte] at act
              by_cases pf : c.persistent || c.frozen
              · simp only [pf, ↓reduceIte, Except.ok.injEq] at act; subst act; rfl
              · simp only [pf, Bool.false_eq_true, ↓reduceIte] at act
                by_cases pos : c.rc > 0
                · simp only [pos, decide_true, ↓reduceIte] at act
                  by_cases big : c.rc > 1
                  · simp only [big, ↓reduceIte, Except.ok.injEq] at act; subst act; exact Array.size_setIfInBounds
                  · simp only [big, ↓reduceIte, ← Array.foldlM_toList] at act
                    have fold : ∀ (us : List (Value .bits32)) (hA hB : Heap .bits32),
                        us.foldlM (releaseAt depth) hA = .ok hB → hB.size = hA.size := by
                      intro us
                      induction us with
                      | nil => intro _ _ e; cases e; rfl
                      | cons u us ihL =>
                        intro hA hB e
                        simp only [List.foldlM_cons, bind, Except.bind] at e
                        cases step : releaseAt depth hA u with
                        | error => rw [step] at e; cases e
                        | ok mid => rw [step] at e; exact (ihL mid hB e).trans (ih step)
                    exact (fold c.object.fields.toList _ h' act).trans Array.size_setIfInBounds
                · simp only [pos, decide_false, Bool.false_eq_true, ↓reduceIte] at act; cases act
  unfold Spec.release at run
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run
  exact go h.size run

theorem arrayWrite_equivariant (ρ : Renaming) (q : Request .bits32) (args : Array (Value .bits32))
    (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k) (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (arrayWriteMeaning q h w) (arrayWriteMeaning { q with args } k w) := by
  unfold arrayWriteMeaning
  cases fine : admitsWrite q.resultMode q.result with
  | false => rfl
  | true =>
    simp only [ite_true]
    cases hop : writeOp q.name with
    | none => rfl
    | some op =>
      simp only [Option.bind_some]
      have both := planWrite_agree (renaming_writeReader heaps) op (pairs_of q.params.toList related)
      generalize planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = px at both
      generalize planWrite (sourceWriteReader k) op (q.params.toList.zip args.toList) = py at both
      cases both with
      | none => rfl
      | alloc cap =>
        simp only [execWrite, Spec.alloc]
        obtain ⟨σ, ext, fresh, atNew, next⟩ := renaming_allocArray (xs := #[]) (ys := #[]) heaps
          ⟨rfl, fun i hi _ => by simp at hi⟩
        exact ⟨rfl, rfl, σ, ext, fresh, atNew, next⟩
      | @push a b v u excl rab rvu =>
        simp only [execWrite]
        cases ca : arrayCellAt h a with
        | none =>
          have cb : arrayCellAt k b = none := by
            have := (renaming_writeReader heaps).array (p := default) rab
            simp only [sourceWriteReader, ca, Option.map_none] at this
            cases cb' : arrayCellAt k b <;> simp [cb'] at this ⊢
          rw [cb]; rfl
        | some p1 =>
          rcases p1 with ⟨l₁, c₁, xs⟩
          obtain ⟨rfl, hi, hl₁, ho₁⟩ := arrayCellAt_some ca
          cases b with
          | erased | scalar => cases rab
          | object rb =>
            cases rb with
            | tagged => cases rab
            | heap l₂ =>
              have pair : ρ.pairs l₁ l₂ := rab
              obtain ⟨c₁', c₂, hi', hj, rc, live, pers, froz, objects⟩ := heaps.2.2 l₁ l₂ pair
              rw [hi] at hi'; cases hi'
              rw [ho₁] at objects
              cases ho₂ : c₂.object with
              | array ys =>
                rw [ho₂] at objects
                rw [arrayCellAt_of hj (live.symm.trans hl₁) ho₂]
                cases excl with
                | true =>
                  simp only [ite_true, Spec.alloc]
                  have hDet := renaming_detach heaps pair hi hj
                  obtain ⟨σ, ext, fresh, atNew, next⟩ := renaming_allocArray hDet (traceRel_push objects rvu)
                  refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, next⟩
                  rcases fresh x y p with old | ⟨hx, hy⟩
                  · exact .inl old
                  · exact .inr ⟨by simpa using hx, by simpa using hy⟩
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  have lr := listRel_of_traceRel objects
                  rcases renaming_retainsList heaps lr.1 lr.2 with ⟨e, e', a', b'⟩ | ⟨h₁, k₁, a', b', heaps₁⟩
                  · rw [a', b']; rfl
                  · rw [a', b']
                    simp only [Spec.alloc]
                    have hCon := renaming_consumeSharedCell heaps₁ pair
                    obtain ⟨σ, ext, fresh, atNew, next⟩ := renaming_allocArray hCon (traceRel_push objects rvu)
                    refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, next⟩
                    rcases fresh x y p with old | ⟨hx, hy⟩
                    · exact .inl old
                    · rw [consumeSharedCell_size, retainsList_size a'] at hx
                      rw [consumeSharedCell_size, retainsList_size b'] at hy
                      exact .inr ⟨hx, hy⟩
              | _ => rw [ho₂] at objects; cases objects
      | @pop a b sz excl rab =>
        simp only [execWrite]
        cases ca : arrayCellAt h a with
        | none =>
          have cb : arrayCellAt k b = none := by
            have := (renaming_writeReader heaps).array (p := default) rab
            simp only [sourceWriteReader, ca, Option.map_none] at this
            cases cb' : arrayCellAt k b <;> simp [cb'] at this ⊢
          rw [cb]; rfl
        | some p1 =>
          rcases p1 with ⟨l₁, c₁, xs⟩
          obtain ⟨rfl, hi, hl₁, ho₁⟩ := arrayCellAt_some ca
          cases b with
          | erased | scalar => cases rab
          | object rb =>
            cases rb with
            | tagged => cases rab
            | heap l₂ =>
              have pair : ρ.pairs l₁ l₂ := rab
              obtain ⟨c₁', c₂, hi', hj, rc, live, pers, froz, objects⟩ := heaps.2.2 l₁ l₂ pair
              rw [hi] at hi'; cases hi'
              rw [ho₁] at objects
              cases ho₂ : c₂.object with
              | array ys =>
                rw [ho₂] at objects
                rw [arrayCellAt_of hj (live.symm.trans hl₁) ho₂]
                cases excl with
                | true =>
                  simp only [ite_true]
                  by_cases hPos : 0 < xs.size
                  · have hPos' : 0 < ys.size := by rw [← objects.1]; exact hPos
                    simp only [hPos, hPos', ↓reduceDIte]
                    have heaps₁ := renaming_setArray heaps pair hi hj (traceRel_pop objects)
                    have lastRel : ρ.value xs[xs.size - 1] ys[ys.size - 1] := by
                      have r0 := objects.2 (xs.size - 1) (by omega) (by rw [← objects.1]; omega)
                      have eqEl : ys[ys.size - 1] = ys[xs.size - 1]'(by rw [← objects.1]; omega) := by
                        congr 1; exact congrArg (· - 1) objects.1.symm
                      rw [eqEl]; exact r0
                    rcases renaming_release heaps₁ lastRel with ⟨e, e', a', b'⟩ | ⟨h₂, k₂, a', b', heaps₂⟩
                    · rw [a', b']; rfl
                    · rw [a', b']
                      obtain ⟨d₁, d₂, hd₁, hd₂, drc, dlive, dpers, dfroz, _⟩ := heaps₂.2.2 l₁ l₂ pair
                      simp only [Spec.live, Spec.need, hd₁, hd₂, bind, Except.bind, pure, Except.pure]
                      rw [← dlive]
                      cases hdl : d₁.live with
                      | false => rfl
                      | true =>
                        simp only [Spec.alloc]
                        have hDet := renaming_detach heaps₂ pair hd₁ hd₂
                        obtain ⟨σ, ext, fresh, atNew, heaps'⟩ := renaming_allocArray hDet (traceRel_pop objects)
                        refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, heaps'⟩
                        rcases fresh x y p with old | ⟨hx, hy⟩
                        · exact .inl old
                        · rw [Array.size_setIfInBounds, release_size a', Array.size_setIfInBounds] at hx
                          rw [Array.size_setIfInBounds, release_size b', Array.size_setIfInBounds] at hy
                          exact .inr ⟨hx, hy⟩
                  · have hPos' : ¬ 0 < ys.size := by rw [← objects.1]; exact hPos
                    simp only [hPos, hPos', ↓reduceDIte]
                    exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, pair, heaps⟩
                | false =>
                  simp only [Bool.false_eq_true, ite_false]
                  have lr := listRel_of_traceRel (traceRel_pop objects)
                  rcases renaming_retainsList heaps lr.1 lr.2 with ⟨e, e', a', b'⟩ | ⟨h₁, k₁, a', b', heaps₁⟩
                  · rw [a', b']; rfl
                  · rw [a', b']
                    simp only [Spec.alloc]
                    have hCon := renaming_consumeSharedCell heaps₁ pair
                    obtain ⟨σ, ext, fresh, atNew, next⟩ := renaming_allocArray hCon (traceRel_pop objects)
                    refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, next⟩
                    rcases fresh x y p with old | ⟨hx, hy⟩
                    · exact .inl old
                    · rw [consumeSharedCell_size, retainsList_size a'] at hx
                      rw [consumeSharedCell_size, retainsList_size b'] at hy
                      exact .inr ⟨hx, hy⟩
              | _ => rw [ho₂] at objects; cases objects
      | @set a b v u idx excl rab rvu =>
        simp only [execWrite]
        cases ca : arrayCellAt h a with
        | none =>
          have cb : arrayCellAt k b = none := by
            have := (renaming_writeReader heaps).array (p := default) rab
            simp only [sourceWriteReader, ca, Option.map_none] at this
            cases cb' : arrayCellAt k b <;> simp [cb'] at this ⊢
          rw [cb]; rfl
        | some p1 =>
          rcases p1 with ⟨l₁, c₁, xs⟩
          obtain ⟨rfl, hi, hl₁, ho₁⟩ := arrayCellAt_some ca
          cases b with
          | erased | scalar => cases rab
          | object rb =>
            cases rb with
            | tagged => cases rab
            | heap l₂ =>
              have pair : ρ.pairs l₁ l₂ := rab
              obtain ⟨c₁', c₂, hi', hj, rc, live, pers, froz, objects⟩ := heaps.2.2 l₁ l₂ pair
              rw [hi] at hi'; cases hi'
              rw [ho₁] at objects
              cases ho₂ : c₂.object with
              | array ys =>
                rw [ho₂] at objects
                rw [arrayCellAt_of hj (live.symm.trans hl₁) ho₂]
                by_cases hLt : idx < xs.size
                · have hLt' : idx < ys.size := by rw [← objects.1]; exact hLt
                  simp only [hLt, hLt', ↓reduceDIte]
                  cases excl with
                  | true =>
                    simp only [ite_true]
                    have heaps₁ := renaming_setArray heaps pair hi hj (traceRel_set objects rvu hLt hLt')
                    have oldRel : ρ.value xs[idx] ys[idx] := objects.2 idx hLt hLt'
                    rcases renaming_release heaps₁ oldRel with ⟨e, e', a', b'⟩ | ⟨h', k', a', b', heaps'⟩
                    · rw [a', b']; rfl
                    · rw [a', b']
                      exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, pair, heaps'⟩
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    have lr := listRel_eraseIdx (listRel_of_traceRel objects).1 (listRel_of_traceRel objects).2 idx
                    rcases renaming_retainsList heaps lr.1 lr.2 with ⟨e, e', a', b'⟩ | ⟨h₁, k₁, a', b', heaps₁⟩
                    · rw [a', b']; rfl
                    · rw [a', b']
                      simp only [Spec.alloc]
                      have hCon := renaming_consumeSharedCell heaps₁ pair
                      obtain ⟨σ, ext, fresh, atNew, next⟩ :=
                        renaming_allocArray hCon (traceRel_set objects rvu hLt hLt')
                      refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, next⟩
                      rcases fresh x y p with old | ⟨hx, hy⟩
                      · exact .inl old
                      · rw [consumeSharedCell_size, retainsList_size a'] at hx
                        rw [consumeSharedCell_size, retainsList_size b'] at hy
                        exact .inr ⟨hx, hy⟩
                · have hLt' : ¬ idx < ys.size := by rw [← objects.1]; exact hLt
                  simp only [hLt, hLt', ↓reduceDIte]; rfl
              | _ => rw [ho₂] at objects; cases objects
      | @swap a b ki kj excl rab =>
        simp only [execWrite]
        cases ca : arrayCellAt h a with
        | none =>
          have cb : arrayCellAt k b = none := by
            have := (renaming_writeReader heaps).array (p := default) rab
            simp only [sourceWriteReader, ca, Option.map_none] at this
            cases cb' : arrayCellAt k b <;> simp [cb'] at this ⊢
          rw [cb]; rfl
        | some p1 =>
          rcases p1 with ⟨l₁, c₁, xs⟩
          obtain ⟨rfl, hi, hl₁, ho₁⟩ := arrayCellAt_some ca
          cases b with
          | erased | scalar => cases rab
          | object rb =>
            cases rb with
            | tagged => cases rab
            | heap l₂ =>
              have pair : ρ.pairs l₁ l₂ := rab
              obtain ⟨c₁', c₂, hi', hj, rc, live, pers, froz, objects⟩ := heaps.2.2 l₁ l₂ pair
              rw [hi] at hi'; cases hi'
              rw [ho₁] at objects
              cases ho₂ : c₂.object with
              | array ys =>
                rw [ho₂] at objects
                rw [arrayCellAt_of hj (live.symm.trans hl₁) ho₂]
                by_cases hki : ki < xs.size
                · have hki' : ki < ys.size := by rw [← objects.1]; exact hki
                  by_cases hkj : kj < xs.size
                  · have hkj' : kj < ys.size := by rw [← objects.1]; exact hkj
                    simp only [hki, hki', hkj, hkj', ↓reduceDIte]
                    cases excl with
                    | true =>
                      simp only [ite_true]
                      have heaps' := renaming_setArray heaps pair hi hj
                        (traceRel_swap objects hki hkj hki' hkj')
                      exact ⟨rfl, rfl, ρ, fun _ _ => id, fun _ _ => .inl, pair, heaps'⟩
                    | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      have lr := listRel_of_traceRel objects
                      rcases renaming_retainsList heaps lr.1 lr.2 with ⟨e, e', a', b'⟩ | ⟨h₁, k₁, a', b', heaps₁⟩
                      · rw [a', b']; rfl
                      · rw [a', b']
                        simp only [Spec.alloc]
                        have hCon := renaming_consumeSharedCell heaps₁ pair
                        obtain ⟨σ, ext, fresh, atNew, next⟩ :=
                          renaming_allocArray hCon (traceRel_swap objects hki hkj hki' hkj')
                        refine ⟨rfl, rfl, σ, ext, fun x y p => ?_, atNew, next⟩
                        rcases fresh x y p with old | ⟨hx, hy⟩
                        · exact .inl old
                        · rw [consumeSharedCell_size, retainsList_size a'] at hx
                          rw [consumeSharedCell_size, retainsList_size b'] at hy
                          exact .inr ⟨hx, hy⟩
                  · have hkj' : ¬ kj < ys.size := by rw [← objects.1]; exact hkj
                    simp only [hki, hki', hkj, hkj', ↓reduceDIte]; rfl
                · have hki' : ¬ ki < ys.size := by rw [← objects.1]; exact hki
                  simp only [hki, hki', ↓reduceDIte]; rfl
              | _ => rw [ho₂] at objects; cases objects

theorem arrayAlloc_equivariant (ρ : Renaming) (q : Request .bits32) (args : Array (Value .bits32))
    (h k : Heap .bits32) (w : Nat) (heaps : ρ.heap h k) (related : TraceRel ρ.value q.args args) :
    ρ.reply h k (arrayAllocMeaning q h w) (arrayAllocMeaning { q with args } k w) := by
  unfold arrayAllocMeaning
  cases isArrayAlloc q.name with
  | false => rfl
  | true => exact arrayWrite_equivariant ρ q args h k w heaps related

/-! ## 4. Ownership preservation (`CallerBacked` and `arrayWrite_preserves`) -/

theorem Protected.owned {h : Heap .bits32} {o : OpenSlots} {caller : Roots} {q : Request .bits32}
    {l : Location}
    (backed : CallerBacked h o caller q) (p : Protected h o caller q l) : CallerOwned h o caller l := by
  induction p with
  | root mem => exact mem.elim .own (backed _)
  | permanent cell alive perm => exact .permanent cell alive perm
  | field _ cell alive edge closed points ih => exact .field ih cell alive edge closed points

/-- Any `CallerOwned` location has a live backing independent of `q`'s consumed shares. -/
private theorem callerOwned_not_exclusive_consumed {m : Spec.Module} {rt : Runtime .bits32}
    {caller : Roots} {o : OpenSlots} {r_extra : Shares} {l : Location} {c : HeapCell .bits32}
    (acc : Account m rt.heap o (fun x => caller.shares x + r_extra x))
    (cell : rt.heap[l]? = some c) (excl : c.exclusive = true) (extra : 0 < r_extra l) :
    ¬ CallerOwned rt.heap o caller l := by
  intro owned
  simp only [HeapCell.exclusive, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at excl
  obtain ⟨⟨⟨live, np⟩, nf⟩, rc1⟩ := excl
  have coh := acc.atCell cell live
  rcases coh.2 with ⟨p, _⟩ | ⟨_, f, _⟩ | ⟨_, _, _, _, eq⟩
  · rw [np] at p; cases p
  · rw [nf] at f; cases f
  · cases owned with
    | own mem =>
      have pos : 0 < caller.shares l := List.count_pos_iff.mpr mem
      omega
    | permanent cell' _ pf =>
      rw [cell] at cell'; cases cell'
      rcases pf with p | f
      · rw [np] at p; cases p
      · rw [nf] at f; cases f
    | field _ cellP liveP fld cl pt =>
      have pos := edge_count (o := o) cellP liveP fld cl pt
      omega

private theorem callerOwned_preserved_of_untouched {h h' : Heap .bits32} {o : OpenSlots}
    {caller : Roots} {l : Location}
    (stay : ∀ x c, CallerOwned h o caller x → h[x]? = some c → c.live = true →
      ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = c.object ∧
        (c.persistent = true → d.persistent = true) ∧
        (c.frozen = true → d.frozen = true ∨ d.persistent = true))
    (own : CallerOwned h o caller l) :
    CallerOwned h' o caller l := by
  induction own with
  | own mem => exact .own mem
  | permanent cell live pf =>
    obtain ⟨d, cell', live', _, hp, hf⟩ := stay _ _ (.permanent cell live pf) cell live
    rcases pf with p | f
    · exact .permanent cell' live' (.inl (hp p))
    · rcases hf f with f' | p'
      · exact .permanent cell' live' (.inr f')
      · exact .permanent cell' live' (.inl p')
  | field parent cell live fld cl pt ih =>
    obtain ⟨d, cell', live', obj', _, _⟩ := stay _ _ parent cell live
    exact .field ih cell' live' (by rw [obj']; exact fld) cl pt

private theorem callerOwned_loans {m : Spec.Module} {h : Heap .bits32} {o : OpenSlots}
    {caller : Roots} {r : Roots} {l : Location}
    (_acc : Account m h o r.shares) (sub : ∀ x, x ∈ caller.owned → x ∈ r.owned)
    (own : CallerOwned h o caller l) :
    l ∈ r.owned ∨ (∃ (j : Nat) (c : HeapCell .bits32) (b : Nat) (v : Value .bits32),
      h[j]? = some c ∧ c.live = true ∧ c.object.fields[b]? = some v ∧ o j b = false ∧ pointsTo v l) ∨
    ∃ c, h[l]? = some c ∧ c.live = true ∧ (c.persistent = true ∨ c.frozen = true) := by
  cases own with
  | own mem => exact .inl (sub l mem)
  | permanent cell live pf => exact .inr (.inr ⟨_, cell, live, pf⟩)
  | field _ cell live fld cl pt => exact .inr (.inl ⟨_, _, _, _, cell, live, fld, cl, pt⟩)

private theorem callerOwned_live_of_account {m : Spec.Module} {h : Heap .bits32} {o : OpenSlots}
    {caller : Roots} {r : Shares}
    (acc : Account m h o r) (sub : ∀ x, x ∈ caller.owned → 0 < r x)
    {l : Location} (own : CallerOwned h o caller l) :
    ∃ c, h[l]? = some c ∧ c.live = true := by
  cases own with
  | own mem => exact acc.liveAt (Nat.add_pos_left (sub l mem) _)
  | permanent cell live _ => exact ⟨_, cell, live⟩
  | field _ cell live fld cl pt => exact acc.liveAt (Nat.add_pos_right _ (edge_count cell live fld cl pt))

private theorem release_preserves_callerOwned {m : Spec.Module} {h h' : Heap .bits32} {o : OpenSlots}
    {caller : Roots} {r : Shares} {u : Value .bits32}
    (acc' : Account m h' o r) (sub : ∀ x, x ∈ caller.owned → 0 < r x)
    (run : Spec.release h u true none = .ok h')
    {l : Location} (own : CallerOwned h o caller l) :
    CallerOwned h' o caller l ∧
    ∀ c, h[l]? = some c → c.live = true →
      ∃ d, h'[l]? = some d ∧ d.live = true ∧ d.object = c.object ∧
        (c.persistent = true → d.persistent = true) ∧
        (c.frozen = true → d.frozen = true ∨ d.persistent = true) := by
  have subg := Subgraph.release_run run
  induction own with
  | @own x mem =>
    have ⟨d, cell', live'⟩ := acc'.liveAt (Nat.add_pos_left (sub x mem) _)
    refine ⟨.own mem, fun c cell hlv => ?_⟩
    obtain ⟨c₀, cell₀, _, obj, persEq⟩ := subg.back x d cell' live'
    rw [cell] at cell₀; cases cell₀
    refine ⟨d, cell', live', obj, fun p => persEq.trans p, fun f => ?_⟩
    obtain ⟨d', cell'', _, _, pf'⟩ := release_preserves_frozen run cell hlv f
    rw [cell'] at cell''; cases cell''; exact pf'
  | @permanent x c₀ cell₀ live₀ pf₀ =>
    have stay : ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = c₀.object ∧
        (c₀.persistent = true → d.persistent = true) ∧
        (c₀.frozen = true → d.frozen = true ∨ d.persistent = true) := by
      rcases pf₀ with p | f
      · obtain ⟨d, cell', live', p'⟩ := subg.perm x ⟨c₀, cell₀, live₀, p⟩
        obtain ⟨c₁, cell₁, _, obj, _⟩ := subg.back x d cell' live'
        rw [cell₀] at cell₁; cases cell₁
        exact ⟨d, cell', live', obj, fun _ => p', fun _ => .inr p'⟩
      · obtain ⟨d, cell', live', obj, pf'⟩ := release_preserves_frozen run cell₀ live₀ f
        exact ⟨d, cell', live', obj, fun p => by
          obtain ⟨d', cell'', _, p'⟩ := subg.perm x ⟨c₀, cell₀, live₀, p⟩
          rw [cell'] at cell''; cases cell''; exact p',
          fun _ => pf'⟩
    obtain ⟨d, cell', live', obj', hp, hf⟩ := stay
    refine ⟨?_, fun c cell _ => by rw [cell₀] at cell; cases cell; exact ⟨d, cell', live', obj', hp, hf⟩⟩
    rcases pf₀ with p | f
    · exact .permanent cell' live' (.inl (hp p))
    · rcases hf f with f' | p'
      · exact .permanent cell' live' (.inr f')
      · exact .permanent cell' live' (.inl p')
  | @field x cP j v y parent cellP liveP fld cl pt ih =>
    obtain ⟨parent', stayP⟩ := ih
    obtain ⟨dP, cellP', liveP', objP', _, _⟩ := stayP cP cellP liveP
    have fld' : dP.object.fields[j]? = some v := by rw [objP']; exact fld
    have ⟨dY, cellY', liveY'⟩ := acc'.liveAt (Nat.add_pos_right _ (edge_count cellP' liveP' fld' cl pt))
    refine ⟨.field parent' cellP' liveP' fld' cl pt, fun cY cellY liveY => ?_⟩
    obtain ⟨c₁, cell₁, _, objY, persEq⟩ := subg.back y dY cellY' liveY'
    rw [cellY] at cell₁; cases cell₁
    refine ⟨dY, cellY', liveY', objY, fun p => persEq.trans p, fun f => ?_⟩
    obtain ⟨d', cell'', _, _, pf'⟩ := release_preserves_frozen run cellY liveY f
    rw [cellY'] at cell''; cases cell''; exact pf'
where
  release_preserves_frozen {h h' : Heap .bits32} {u : Value .bits32} {x : Location} {c : HeapCell .bits32}
      (run : Spec.release h u true none = .ok h') (cell : h[x]? = some c) (live : c.live = true)
      (froz : c.frozen = true) :
      ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = c.object ∧ (d.frozen = true ∨ d.persistent = true) := by
    have go : ∀ (depth : Nat) {h h' : Heap .bits32} {v : Value .bits32},
        releaseAt depth h v = .ok h' →
        ∀ {c : HeapCell .bits32}, h[x]? = some c → c.live = true → c.frozen = true →
        ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = c.object ∧ (d.frozen = true ∨ d.persistent = true) := by
      intro depth
      induction depth with
      | zero =>
        intro h h' v act c cell live froz
        cases v with
        | erased => cases act; exact ⟨c, cell, live, rfl, .inl froz⟩
        | scalar => cases act
        | object r => cases r with | tagged => cases act; exact ⟨c, cell, live, rfl, .inl froz⟩ | heap => cases act
      | succ depth ih =>
        intro h h' v act c cell live froz
        cases v with
        | erased => cases act; exact ⟨c, cell, live, rfl, .inl froz⟩
        | scalar => cases act
        | object r =>
          cases r with
          | tagged => cases act; exact ⟨c, cell, live, rfl, .inl froz⟩
          | heap l =>
            simp only [releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at act
            cases hl : h[l]? with
            | none => rw [hl] at act; cases act
            | some cl =>
              rw [hl] at act; dsimp only at act
              cases hcl : cl.live with
              | false => rw [hcl] at act; cases act
              | true =>
                simp only [hcl, ↓reduceIte] at act
                by_cases pf : cl.persistent || cl.frozen
                · simp only [pf, ↓reduceIte, Except.ok.injEq] at act
                  subst act; exact ⟨c, cell, live, rfl, .inl froz⟩
                · simp only [pf, Bool.false_eq_true, ↓reduceIte] at act
                  have ne : l ≠ x := by
                    rintro rfl; rw [cell] at hl; cases hl
                    simp [froz] at pf
                  by_cases pos : cl.rc > 0
                  · simp only [pos, decide_true, ↓reduceIte] at act
                    by_cases big : cl.rc > 1
                    · simp only [big, ↓reduceIte, Except.ok.injEq] at act
                      subst act
                      exact ⟨c, by rwa [Array.getElem?_setIfInBounds_ne (h := ne)], live, rfl, .inl froz⟩
                    · simp only [big, ↓reduceIte, ← Array.foldlM_toList] at act
                      have cell₁ : (h.setIfInBounds l { cl with live := false, rc := 0 })[x]? = some c := by
                        rwa [Array.getElem?_setIfInBounds_ne (h := ne)]
                      have fold : ∀ (vs : List (Value .bits32)) (h₁ h₂ : Heap .bits32),
                          vs.foldlM (releaseAt depth) h₁ = .ok h₂ →
                          ∀ {c : HeapCell .bits32}, h₁[x]? = some c → c.live = true → c.frozen = true →
                          ∃ d, h₂[x]? = some d ∧ d.live = true ∧ d.object = c.object ∧
                            (d.frozen = true ∨ d.persistent = true) := by
                        intro vs
                        induction vs with
                        | nil => intro _ _ e _ hcx hlv hfr; cases e; exact ⟨_, hcx, hlv, rfl, .inl hfr⟩
                        | cons u us ihL =>
                          intro h₁ h₂ e c₁ hcx hlv hfr
                          simp only [List.foldlM_cons, bind, Except.bind] at e
                          cases step : releaseAt depth h₁ u with
                          | error => rw [step] at e; cases e
                          | ok mid =>
                            rw [step] at e; dsimp only at e
                            obtain ⟨c₂, hcx₂, hlv₂, obj₂, pf₂⟩ := ih step hcx hlv hfr
                            rcases pf₂ with f₂ | p₂
                            · obtain ⟨d, hdx, dlv, dobj, dpf⟩ := ihL mid h₂ e hcx₂ hlv₂ f₂
                              exact ⟨d, hdx, dlv, dobj.trans obj₂, dpf⟩
                            · have subM : Subgraph mid h₂ := by
                                have eArr : us.toArray.foldlM (releaseAt depth) mid = .ok h₂ := by
                                  rwa [← Array.foldlM_toList]
                                exact fold_ok (P := Subgraph mid)
                                  (fun _ _ _ prev s => prev.trans (Subgraph.release_at s)) (.refl _) eArr
                              obtain ⟨d, hdx, dlv, dp⟩ := subM.perm x ⟨c₂, hcx₂, hlv₂, p₂⟩
                              obtain ⟨c₃, hcx₃, _, dobj, _⟩ := subM.back x d hdx dlv
                              rw [hcx₂] at hcx₃; cases hcx₃
                              exact ⟨d, hdx, dlv, dobj.trans obj₂, .inr dp⟩
                      exact fold cl.object.fields.toList _ h' act cell₁ live froz
                  · simp only [pos, decide_false, Bool.false_eq_true, ↓reduceIte] at act; cases act
    unfold Spec.release at run
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run
    exact go h.size run cell live froz

private theorem retainsList_maintained {m : Spec.Module} {h k : Heap .bits32} {o : OpenSlots}
    {r : Shares} {vs : List (Value .bits32)}
    (ok : Maintained m h o r) (run : retainsList h vs = .ok k) :
    Maintained m k o (give r vs) ∧
    (∀ l, Permanent h l → Permanent k l) ∧
    (∀ l, l < h.size → (∀ v ∈ vs, ¬ pointsTo v l) → k[l]? = h[l]?) := by
  induction vs generalizing h r with
  | nil =>
    cases run
    exact ⟨by simpa [give] using ok, fun _ => id, fun _ _ _ => rfl⟩
  | cons v vs ih =>
    simp only [retainsList, bind, Except.bind] at run
    cases step : retains h v with
    | error => rw [step] at run; cases run
    | ok mid =>
      rw [step] at run
      have ok₁ := ok.retain step
      obtain ⟨ok₂, perm₂, frame₂⟩ := ih ok₁ run
      have eqShares : give (pay r v) vs = give r (v :: vs) := by
        funext l; simp [give, pay, hits, List.countP_cons]; omega
      rw [eqShares] at ok₂
      refine ⟨ok₂, fun l p => perm₂ l ((Subgraph.retain_run step).perm l p), fun l lt far => ?_⟩
      have f1 := retainFrameCell step (far v (List.mem_cons_self ..))
      have f2 := frame₂ l (by rw [retains_size step]; exact lt) (fun u hu => far u (List.mem_cons_of_mem _ hu))
      exact f2.trans f1

theorem release_frame {h h' : Heap .bits32} {v : Value .bits32} {l : Location}
    (run : Spec.release h v true none = .ok h') (far : ¬ Reachable h #[v] l) :
    h'[l]? = h[l]? := by
  have go : ∀ (depth : Nat) {h h' : Heap .bits32} {v : Value .bits32},
      releaseAt depth h v = .ok h' → (¬ Reachable h #[v] l) → h'[l]? = h[l]? := by
    intro depth
    induction depth with
    | zero =>
      intro h h' v act _
      cases v with
      | erased => cases act; rfl
      | scalar => cases act
      | object r => cases r with | tagged => cases act; rfl | heap => cases act
    | succ depth ih =>
      intro h h' v act far
      cases v with
      | erased => cases act; rfl
      | scalar => cases act
      | object r =>
        cases r with
        | tagged => cases act; rfl
        | heap i =>
          have ne : i ≠ l := fun e => far (.root (Array.mem_singleton.mpr rfl) (by subst e; rfl))
          simp only [releaseAt, Spec.live, Spec.need, Spec.ensure, bind, Except.bind, pure, Except.pure] at act
          cases hi : h[i]? with
          | none => rw [hi] at act; cases act
          | some c =>
            rw [hi] at act; dsimp only at act
            cases hl : c.live with
            | false => rw [hl] at act; cases act
            | true =>
              simp only [hl, ↓reduceIte] at act
              by_cases pf : c.persistent || c.frozen
              · simp only [pf, ↓reduceIte, Except.ok.injEq] at act; subst act; rfl
              · simp only [pf, Bool.false_eq_true, ↓reduceIte] at act
                by_cases pos : c.rc > 0
                · simp only [pos, decide_true, ↓reduceIte] at act
                  by_cases big : c.rc > 1
                  · simp only [big, ↓reduceIte, Except.ok.injEq] at act
                    subst act; exact Array.getElem?_setIfInBounds_ne (h := ne)
                  · simp only [big, ↓reduceIte, ← Array.foldlM_toList] at act
                    let h₁ := h.setIfInBounds i { c with live := false, rc := 0 }
                    have h₁Eq : h₁[l]? = h[l]? := Array.getElem?_setIfInBounds_ne (h := ne)
                    have childFar : ∀ u ∈ c.object.fields.toList, ¬ Reachable h₁ #[u] l := by
                      intro u hu reach
                      have lift : ∀ {x}, Reachable h₁ #[u] x → Reachable h #[.object (.heap i)] x := by
                        intro x rx
                        induction rx with
                        | root mem pt =>
                          have : _ = u := Array.mem_singleton.mp mem
                          subst this
                          exact .field (.root (Array.mem_singleton.mpr rfl) rfl) hi hl
                            (Array.mem_toList_iff.mp hu) pt
                        | field _ cellK liveK fldK ptK ihR =>
                          rename_i k _ _ _ _
                          by_cases eqK : i = k
                          · subst eqK
                            have lt := (Array.getElem?_eq_some_iff.mp hi).1
                            rw [Array.getElem?_setIfInBounds, ite_eq_left lt] at cellK
                            simp only [ite_true] at cellK
                            cases cellK; cases liveK
                          · rw [Array.getElem?_setIfInBounds_ne (h := eqK)] at cellK
                            exact .field ihR cellK liveK fldK ptK
                      exact far (lift reach)
                    have fold' : ∀ (us : List (Value .bits32)) (hA hB : Heap .bits32),
                        us.foldlM (releaseAt depth) hA = .ok hB →
                        (∀ u ∈ us, ¬ Reachable hA #[u] l) → hB[l]? = hA[l]? := by
                      intro us
                      induction us with
                      | nil => intro _ _ e _; cases e; rfl
                      | cons u us ihL =>
                        intro hA hB e fars
                        simp only [List.foldlM_cons, bind, Except.bind] at e
                        cases step : releaseAt depth hA u with
                        | error => rw [step] at e; cases e
                        | ok mid =>
                          rw [step] at e
                          have f1 := ih step (fars u (List.mem_cons_self ..))
                          have sub := Subgraph.release_at step
                          have subReach : ∀ {w x}, Reachable mid #[w] x → Reachable hA #[w] x := by
                            intro w x rx
                            induction rx with
                            | root mem pt => exact .root mem pt
                            | field _ cellM liveM fldM ptM ihR =>
                              obtain ⟨cA, cellA, liveA, objEq, _⟩ := sub.back _ _ cellM liveM
                              exact .field ihR cellA liveA (objEq ▸ fldM) ptM
                          exact (ihL mid hB e (fun w hw rw =>
                            fars w (List.mem_cons_of_mem _ hw) (subReach rw))).trans f1
                    exact (fold' c.object.fields.toList h₁ h' act childFar).trans h₁Eq
                · simp only [pos, decide_false, Bool.false_eq_true, ↓reduceIte] at act; cases act
  unfold Spec.release at run
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at run
  exact go h.size run far

/-- Exclusive in-place replacement of one array element keeps `Forest` because
an exclusive owned array has in-degree zero (`slotCount = 0`). -/
private theorem attaches_exclusive_array_set {m : Spec.Module} {h : Heap .bits32} {o : OpenSlots}
    {r : Shares} {l : Location} {c : HeapCell .bits32} {xs : Array (Value .bits32)}
    {idx : Nat} {val : Value .bits32} (hLt : idx < xs.size)
    (ok : Maintained m h o (pay (pay r (.object (.heap l) : Value .bits32)) val))
    (cell : h[l]? = some c) (excl : c.exclusive = true) (obj : c.object = .array xs)
    (clL : Closed o l) :
    Attaches h o o l (.array (xs.set idx val hLt)) := by
  simp only [HeapCell.exclusive, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at excl
  obtain ⟨⟨⟨live, np⟩, nf⟩, rc1⟩ := excl
  have coh := ok.account.atCell cell live
  rcases coh.2 with ⟨p, _⟩ | ⟨_, f, _⟩ | ⟨_, _, _, _, eq⟩
  · rw [np] at p; cases p
  · rw [nf] at f; cases f
  · have valNe : val.loc? ≠ some l := by
      intro pt
      have : (pay (pay r (.object (.heap l) : Value .bits32)) val) l ≥ 2 := by
        simp [pay, pt]; simp [Value.loc?]
      omega
    have zeroIn : slotCount h o l = 0 := by
      have : (pay (pay r (.object (.heap l) : Value .bits32)) val) l ≥ 1 := by
        simp [pay]; simp [Value.loc?]; omega
      omega
    obtain ⟨rank, edges⟩ := ok.forest
    let bound := ((List.range h.size).map rank).max?.getD 0
    let rank' : Location → Nat := fun x => if x = l then bound + 1 else rank x
    have prior (j : Location) (hj : LiveAt h j) : j ≠ l → rank' j = rank j ∧ rank j ≤ bound := by
      intro ne
      obtain ⟨cj, ej, _⟩ := hj
      have lt := (Array.getElem?_eq_some_iff.mp ej).1
      exact ⟨ite_eq_right ne,
        List.le_max?_getD_of_mem (List.mem_map_of_mem (List.mem_range.mpr lt))⟩
    have noEdgeToL : ∀ i ci j v, h[i]? = some ci → ci.live = true →
        ci.object.fields[j]? = some v → o i j = false → ¬ pointsTo v l := by
      intro i ci j v hci hlv hfld hcl hpt
      have pos := edge_count hci hlv hfld hcl hpt
      omega
    refine ⟨rank', fun i ci j v k hci hlv hfld hcl hpt => ?_, fun j v k hfld _ hpt => ?_⟩
    · have kNe : k ≠ l := fun e => noEdgeToL i ci j v hci hlv hfld hcl (e ▸ hpt)
      have kLive := ok.account.liveAt (Nat.add_pos_right _ (edge_count hci hlv hfld hcl hpt))
      obtain ⟨ltR, per⟩ := edges i ci j v k hci hlv hfld hcl hpt
      refine ⟨?_, per⟩
      rw [(prior k kLive kNe).1]
      by_cases eqI : i = l
      · rw [eqI]; simp only [rank', ↓reduceIte]
        have := (prior k kLive kNe).2; omega
      · dsimp only [rank']; rw [ite_eq_right eqI]; exact ltR
    · simp only [HeapObject.fields] at hfld
      have ltJ := (Array.getElem?_eq_some_iff.mp hfld).1
      rw [Array.size_set] at ltJ
      rw [Array.getElem?_eq_getElem (by simpa using ltJ)] at hfld
      cases hfld
      have kLiveAndNe : LiveAt h k ∧ k ≠ l := by
        by_cases eqJ : idx = j
        · subst eqJ
          simp only [Array.getElem_set_self] at hpt
          have kNe : k ≠ l := fun e => valNe (e ▸ hpt)
          have pos : 0 < (pay (pay r (.object (.heap l) : Value .bits32)) val) k := by
            simp only [pointsTo] at hpt; simp [pay, hpt]
          exact ⟨ok.account.liveAt (Nat.add_pos_left pos _), kNe⟩
        · rw [Array.getElem_set_ne (h := eqJ) (pj := ltJ)] at hpt
          have fldJ : c.object.fields[j]? = some xs[j] := by rw [obj]; exact Array.getElem?_eq_getElem ltJ
          exact ⟨ok.account.liveAt (Nat.add_pos_right _ (edge_count cell live fldJ (clL j) hpt)),
            fun e => noEdgeToL l c j xs[j] cell live fldJ (clL j) (e ▸ hpt)⟩
      rw [(prior k kLiveAndNe.1 kLiveAndNe.2).1]
      simp only [rank', ↓reduceIte]
      have := (prior k kLiveAndNe.1 kLiveAndNe.2).2
      omega

/-- Exclusive in-place swap keeps `Forest` with the exact same ranking. -/
private theorem attaches_exclusive_array_swap {m : Spec.Module} {h : Heap .bits32} {o : OpenSlots}
    {r : Shares} {l : Location} {c : HeapCell .bits32} {xs : Array (Value .bits32)}
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size)
    (ok : Maintained m h o r) (cell : h[l]? = some c) (live : c.live = true)
    (obj : c.object = .array xs) (clL : Closed o l) :
    Attaches h o o l (.array (xs.swap i j hi hj)) := by
  obtain ⟨rank, edges⟩ := ok.forest
  refine ⟨rank, edges, fun k v child hfld _ hpt => ?_⟩
  simp only [HeapObject.fields] at hfld
  have ltK := (Array.getElem?_eq_some_iff.mp hfld).1
  rw [Array.size_swap] at ltK
  rw [Array.getElem?_eq_getElem (by simpa using ltK)] at hfld
  cases hfld
  rw [Array.getElem_swap] at hpt
  split at hpt
  · exact (edges l c j xs[j] child cell live (by rw [obj]; exact Array.getElem?_eq_getElem hj) (clL j) hpt).1
  · split at hpt
    · exact (edges l c i xs[i] child cell live (by rw [obj]; exact Array.getElem?_eq_getElem hi) (clL i) hpt).1
    · exact (edges l c k xs[k] child cell live (by rw [obj]; exact Array.getElem?_eq_getElem ltK) (clL k) hpt).1

private theorem outgoing_array_closed {o : OpenSlots} {l x : Location} {c : HeapCell .bits32}
    {xs : Array (Value .bits32)} (live : c.live = true) (obj : c.object = .array xs) (cl : Closed o l) :
    outgoing o l x (some c) = hits xs.toList x := by
  have := outgoing_closed (o := o) (i := l) (l := x) live cl
  simpa [obj, HeapObject.fields] using this

private theorem hits_set {xs : Array (Value .bits32)} {idx : Nat} {val : Value .bits32}
    (hLt : idx < xs.size) (x : Location) :
    hits (xs.set idx val hLt).toList x + (if xs[idx].loc? = some x then 1 else 0) =
    hits xs.toList x + (if val.loc? = some x then 1 else 0) := by
  have go : ∀ (ls : List (Value .bits32)) (i : Nat) (lt : i < ls.length),
      hits (ls.set i val) x + (if ls[i].loc? = some x then 1 else 0) =
      hits ls x + (if val.loc? = some x then 1 else 0) := by
    intro ls
    induction ls with
    | nil => intro i lt; simp at lt
    | cons a ls ih =>
      intro i lt
      cases i with
      | zero => simp [hits, List.countP_cons]; omega
      | succ i =>
        have ih' := ih i (Nat.lt_of_succ_lt_succ lt)
        simp only [List.set_cons_succ, List.getElem_cons_succ, hits, List.countP_cons] at ih' ⊢
        omega
  have h1 : (xs.set idx val hLt).toList = xs.toList.set idx val := Array.toList_set ..
  rw [h1]
  have hGo := go xs.toList idx (by simpa using hLt)
  simpa [Array.getElem_toList] using hGo

private theorem hits_swap {xs : Array (Value .bits32)} {i j : Nat} (hi : i < xs.size) (hj : j < xs.size)
    (x : Location) : hits (xs.swap i j hi hj).toList x = hits xs.toList x := by
  by_cases eq : i = j
  · subst eq
    dsimp only [Array.swap]
    have h1 := hits_set (xs := xs) (idx := i) (val := xs[i]) hi x
    have h2 := hits_set (xs := xs.set i xs[i] hi) (idx := i) (val := xs[i]) (by simpa using hi) x
    simp only [Array.getElem_set_self] at h2
    omega
  · dsimp only [Array.swap]
    have h1 := hits_set (xs := xs) (idx := i) (val := xs[j]) hi x
    have h2 := hits_set (xs := xs.set i xs[j] hi) (idx := j) (val := xs[i]) (by simpa using hj) x
    rw [Array.getElem_set_ne (h := eq) (pj := hj)] at h2
    omega

private theorem hits_eraseIdx {xs : Array (Value .bits32)} {idx : Nat} (hLt : idx < xs.size) (x : Location) :
    hits (xs.toList.eraseIdx idx) x + (if xs[idx].loc? = some x then 1 else 0) = hits xs.toList x := by
  have go : ∀ (ls : List (Value .bits32)) (i : Nat) (lt : i < ls.length),
      hits (ls.eraseIdx i) x + (if ls[i].loc? = some x then 1 else 0) = hits ls x := by
    intro ls
    induction ls with
    | nil => intro i lt; simp at lt
    | cons a ls ih =>
      intro i lt
      cases i with
      | zero => simp [hits, List.countP_cons]
      | succ i =>
        have ih' := ih i (Nat.lt_of_succ_lt_succ lt)
        simp only [List.eraseIdx_cons_succ, List.getElem_cons_succ, hits, List.countP_cons] at ih' ⊢
        omega
  have hGo := go xs.toList idx (by simpa using hLt)
  simpa [Array.getElem_toList] using hGo

private theorem hits_pop {xs : Array (Value .bits32)} (hPos : 0 < xs.size) (x : Location) :
    hits xs.pop.toList x + (if xs[xs.size - 1].loc? = some x then 1 else 0) = hits xs.toList x := by
  have go : ∀ (ls : List (Value .bits32)) (ne : 0 < ls.length),
      hits ls.dropLast x + (if ls[ls.length - 1].loc? = some x then 1 else 0) = hits ls x := by
    intro ls
    induction ls with
    | nil => intro ne; simp at ne
    | cons a ls ih =>
      intro _
      cases ls with
      | nil => simp [hits, List.countP_cons]
      | cons b rest =>
        have ih' := ih (by simp)
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest), hits, List.countP_cons,
          List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ] at ih' ⊢
        omega
  rw [Array.toList_pop]
  have hGo := go xs.toList (by simpa using hPos)
  simpa [Array.getElem_toList] using hGo

private theorem requestRoots_fold_eq (caller : Roots) (q : Request .bits32) :
    requestRoots caller q =
      (q.params.toList.zip q.args.toList).foldl (fun acc (p, v) => acc.add v p.borrow) caller := by
  unfold requestRoots
  rw [← Array.foldl_toList, Array.toList_zip]

private theorem roots_add_noHeap {r : Roots} {v : Value .bits32} {b : Bool} (nh : v.loc?.isNone = true) :
    r.add v b = r := by
  rw [Option.isNone_iff_eq_none] at nh
  simp [Roots.add, nh]

private theorem roots_add_lent_owned {r : Roots} {v : Value .bits32} {b : Bool}
    (lent : (b || v.loc?.isNone) = true) :
    (r.add v b).owned = r.owned ∧ ∃ extra, (r.add v b).borrowed = extra ++ r.borrowed := by
  cases e : v.loc? with
  | none => exact ⟨by simp [Roots.add, e], [], by simp [Roots.add, e]⟩
  | some l =>
    have hb : b = true := by simpa [e] using lent
    exact ⟨by simp [Roots.add, e, hb], [l], by simp [Roots.add, e, hb]⟩

private theorem roots_shares_add_owned (r : Roots) (v : Value .bits32) :
    (r.add v false).shares = pay r.shares v := by
  funext l
  cases e : v.loc? <;> simp [Roots.add, Roots.shares, pay, e, List.count_cons]

private theorem open_slots_closed_at_new {m : Spec.Module} {rt : Runtime .bits32} {r : Roots}
    {o : OpenSlots} (pre : Ownership m rt r o) : Closed o rt.heap.size := by
  intro j
  apply Bool.eq_false_iff.mpr
  intro op
  obtain ⟨_, _, cell, _⟩ := pre.opened rt.heap.size j op
  simp at cell

private theorem reserved_of_closed_owned {m : Spec.Module} {rt : Runtime .bits32} {r : Roots}
    {o : OpenSlots} {s : Shares} (pre : Ownership m rt r o)
    (eq : ∀ x, Closed o x ∨ s x = r.shares x) : Reserved o s := by
  intro i notCl
  have hi : s i = r.shares i := (eq i).resolve_left notCl
  rw [hi]
  have ⟨j, op⟩ : ∃ j, o i j = true := by
    apply Classical.byContradiction; intro none
    exact notCl fun j => Bool.eq_false_iff.mpr fun h => none ⟨j, h⟩
  obtain ⟨_, _, _, _, _, mem, _⟩ := pre.opened i j op
  exact List.count_pos_iff.mpr mem

private theorem permissions_of_callerBacked {m : Spec.Module} {h : Heap .bits32} {o : OpenSlots}
    {caller : Roots} {v : Value .bits32}
    (acc : Account m h o (caller.add v false).shares)
    (loansOk : ∀ l ∈ caller.borrowed, CallerOwned h o caller l)
    (openOk : ∀ i j, o i j = true →
      (caller.add v false).shares i = 1 ∧ slotCount h o i = 0 ∧ i ∉ caller.borrowed ∧
      ∀ c, h[i]? = some c → c.persistent = false ∧ c.frozen = false ∧
        ∃ obj, c.object = .ctor obj ∧ Openable obj j) :
    Permissions h o (caller.add v false) := by
  have borrowEq : (caller.add v false).borrowed = caller.borrowed := by
    cases e : v.loc? <;> simp [Roots.add, e]
  have subOwn : ∀ x, x ∈ caller.owned → x ∈ (caller.add v false).owned := by
    intro x hx
    cases e : v.loc? <;> simp [Roots.add, e, hx]
  refine ⟨fun i mem => ?_, fun i j op => ?_⟩
  · rw [borrowEq] at mem
    exact callerOwned_loans acc subOwn (loansOk i mem)
  · obtain ⟨one, zero, unlent, cells⟩ := openOk i j op
    exact ⟨one, zero, by rw [borrowEq]; exact unlent, cells⟩

private theorem arrayWrite_no_boundsPanic {q : Request .bits32} {op : WriteOp}
    (hop : writeOp q.name = some op) (h : Heap .bits32) : q.boundsPanic h = false := by
  unfold writeOp at hop
  split at hop <;> cases hop <;> simp [Request.boundsPanic, *]

private theorem arrayWrite_result_owned {q : Request .bits32}
    (fine : admitsWrite q.resultMode q.result = true) :
    q.resultMode = .owned ∧ (q.result = .object ∨ q.result = .tobject) := by
  simp only [admitsWrite, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at fine
  exact fine

private theorem heapValue_matchesType {l : Location} {t : ImpureType}
    (ht : t = .object ∨ t = .tobject) : (Value.object (.heap l) : Value .bits32).matchesType t = true := by
  rcases ht with rfl | rfl <;> rfl

/-- The allocation branch borrows every parameter with a heap location. -/
theorem planWrite_alloc_lent {h : Heap .bits32} {op : WriteOp} {ps : Array Spec.Param}
    {vs : Array (Value .bits32)} {plan : WritePlan (Value .bits32)}
    (kind : op = .mkEmpty ∨ op = .emptyWithCapacity)
    (planned : planWrite (sourceWriteReader h) op (ps.toList.zip vs.toList) = some plan) :
    ∃ cap, plan = .alloc cap ∧ allLent ps vs = true := by
  obtain ⟨cap, rfl, _, _, _, _, shape, erased, lent, _⟩ := planWrite_of_alloc kind planned
  simp only [sourceWriteReader] at erased lent
  exact ⟨cap, rfl, by simp [allLent, shape, erased, lent]⟩

/-- Unconditional `LeafPost` for `Array.mkEmpty` and `Array.emptyWithCapacity`
(both take only lent arguments). -/
theorem arrayAlloc_preserves (m : Spec.Module) (rt : Runtime .bits32) (caller : Roots)
    (q : Request .bits32) (o : OpenSlots) (pre : Ownership m rt (requestRoots caller q) o)
    (v : Value .bits32) (h : Heap .bits32) (w : Nat) (r : Option String)
    (reply : arrayAllocMeaning q rt.heap rt.world = .ok v h w r) :
    LeafPost m rt caller q o v h w r := by
  unfold arrayAllocMeaning at reply
  cases ha : isArrayAlloc q.name with
  | false => rw [ha] at reply; cases reply
  | true =>
    rw [ha] at reply
    simp only [ite_true] at reply
    obtain ⟨fine, op, plan, hop, hplan, hexec⟩ := arrayWriteMeaning_ok reply
    obtain ⟨modeEq, tyDisj⟩ := arrayWrite_result_owned fine
    obtain ⟨cap, rfl, hLent⟩ := planWrite_alloc_lent ((isArrayAlloc_op hop).mp ha) hplan
    simp only [execWrite, Spec.alloc, Reply.ok.injEq] at hexec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
    have roots := requestRoots_lent caller q.params.toList q.args.toList hLent
    rw [← requestRoots_fold_eq] at roots
    have kept := Primitives.Ownership.dropBorrowed roots.1 roots.2 pre
    have pushed := ownership_push kept (obj := .array #[]) (by simp [ObjectWF]) rfl
    exact
      { bounds := fun b => by rw [arrayWrite_no_boundsPanic hop] at b; cases b
        loan := fun b => by rw [modeEq] at b; cases b
        typed := heapValue_matchesType tyDisj
        monotone := by simp
        privateWorld := fun _ => rfl
        preserved := by rw [modeEq]; exact pushed
        frame := fun l lt _ => by rw [Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
        immutable := fun l c cell live _ =>
          have lt := (Array.getElem?_eq_some_iff.mp cell).1
          ⟨c, by rw [Array.getElem?_push_lt lt, ← cell, Array.getElem?_eq_getElem lt], live, rfl, id, .inl⟩ }

private theorem list_sum_eq_zero_of_all {ls : List Nat} (h : ∀ x ∈ ls, x = 0) : ls.sum = 0 := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.sum_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem list_mem_eq_zero_of_sum_zero {ls : List Nat} (h : ls.sum = 0) : ∀ x ∈ ls, x = 0 := by
  induction ls with
  | nil => intro _ hx; cases hx
  | cons a ls ih =>
    simp only [List.sum_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · omega
    · exact ih (by omega) x mem

private theorem outgoing_eq_zero_of_no_ptr {o : OpenSlots} {j i : Location} {c : HeapCell .bits32}
    (noPtr : ∀ u ∈ c.object.fields, u.loc? ≠ some i) : outgoing o j i (some c) = 0 := by
  unfold outgoing
  dsimp only
  split
  · apply List.countP_eq_zero.mpr
    intro k hk
    have lt : k < c.object.fields.size := List.mem_range.mp hk
    rw [Array.getElem?_eq_getElem lt]
    have ne := noPtr c.object.fields[k] (Array.getElem_mem lt)
    simp only [Option.bind_some, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    intro h; exact ne h.2
  · rfl

private theorem slotCount_subgraph_zero {h k : Heap .bits32} {o : OpenSlots} {i : Location}
    (sg : Subgraph h k) (sz : k.size = h.size) (zero : slotCount h o i = 0) :
    slotCount k o i = 0 := by
  unfold slotCount at zero ⊢
  rw [sz]
  apply list_sum_eq_zero_of_all
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hjZero : outgoing o j i h[j]? = 0 :=
    list_mem_eq_zero_of_sum_zero zero _ (List.mem_map_of_mem hj)
  cases hk : k[j]? with
  | none => rfl
  | some d =>
    by_cases hlv : d.live = true
    · obtain ⟨c, hc, hlc, hobj, _⟩ := sg.back j d hk hlv
      simpa [outgoing, hlv, hlc, hobj, hc] using hjZero
    · simp [outgoing, hlv]

private theorem slotCount_push_zero {h : Heap .bits32} {o : OpenSlots} {i : Location}
    {obj : HeapObject .bits32} (zero : slotCount h o i = 0)
    (noPtr : ∀ u ∈ obj.fields, u.loc? ≠ some i) :
    slotCount (h.push { object := obj }) o i = 0 := by
  unfold slotCount at zero ⊢
  rw [Array.size_push, List.range_succ, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hLast : outgoing o h.size i (h.push { object := obj })[h.size]? = 0 := by
    simp only [Array.getElem?_push_size]
    exact outgoing_eq_zero_of_no_ptr (c := { object := obj }) noPtr
  have hInit : ((List.range h.size).map fun j => outgoing o j i (h.push { object := obj })[j]?).sum = 0 := by
    rw [List.map_congr_left (g := fun j => outgoing o j i h[j]?)]
    · exact zero
    · intro j hj
      have lt := List.mem_range.mp hj
      rw [Array.getElem?_push_lt lt, Array.getElem?_eq_getElem lt]
  omega

private theorem slotCount_set_zero {h : Heap .bits32} {o : OpenSlots} {l i : Location}
    {c : HeapCell .bits32} {obj : HeapObject .bits32} (zero : slotCount h o i = 0)
    (noPtr : ∀ u ∈ obj.fields, u.loc? ≠ some i) :
    slotCount (h.setIfInBounds l { c with object := obj }) o i = 0 := by
  unfold slotCount at zero ⊢
  rw [Array.size_setIfInBounds]
  apply list_sum_eq_zero_of_all
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  have hjZero : outgoing o j i h[j]? = 0 :=
    list_mem_eq_zero_of_sum_zero zero _ (List.mem_map_of_mem hj)
  by_cases eq : l = j
  · subst eq
    rw [Array.getElem?_setIfInBounds]
    simp only [↓reduceIte]
    split
    · exact outgoing_eq_zero_of_no_ptr (c := { c with object := obj }) noPtr
    · rfl
  · rw [Array.getElem?_setIfInBounds_ne (h := eq)]
    exact hjZero

private def planWriteTag {α : Type} : WritePlan α → Nat
  | .alloc _ => 0
  | .push _ _ _ => 1
  | .pop _ _ _ => 2
  | .set _ _ _ _ => 3
  | .swap _ _ _ _ => 4

private theorem planWrite_tag {α : Type} {rd : WriteReader α} {op : WriteOp} {zs} {p}
    (h : planWrite rd op zs = some p) :
    match op with
    | .mkEmpty | .emptyWithCapacity => planWriteTag p = 0
    | .push => planWriteTag p = 1
    | .pop => planWriteTag p = 2
    | .uset | .set => planWriteTag p = 3
    | .swap => planWriteTag p = 4 := by
  cases op <;> unfold planWrite at h
  · match zs with
    | [(_, v0), (p1, c)] =>
      dsimp only at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h
    | [] | [_] | _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, c)] =>
      dsimp only at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h
    | [] | [_] | _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, a), (p2, val)] =>
      dsimp only at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, a)] =>
      dsimp only at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h
    | [] | [_] | _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, a), (p2, idx), (p3, val), (_, v4)] =>
      dsimp only at h
      split at h
      · cases ha : rd.array p1 a <;> rw [ha] at h
        · cases h
        · cases hk : rd.usize p2 idx <;> rw [hk] at h
          · cases h
          · dsimp only at h; split at h <;> cases h; rfl
      · cases h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, a), (p2, idx), (p3, val), (_, v4)] =>
      dsimp only at h
      split at h
      · cases ha : rd.array p1 a <;> rw [ha] at h
        · cases h
        · cases hk : rd.nat p2 idx <;> rw [hk] at h
          · cases h
          · dsimp only at h; split at h <;> cases h; rfl
      · cases h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(_, v0), (p1, a), (p2, i), (p3, j), (_, v4), (_, v5)] =>
      dsimp only at h
      split at h
      · cases ha : rd.array p1 a <;> rw [ha] at h
        · cases h
        · cases hi : rd.nat p2 i <;> rw [hi] at h
          · cases h
          · cases hj : rd.nat p3 j <;> rw [hj] at h
            · cases h
            · dsimp only at h; split at h <;> cases h; rfl
      · cases h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h

theorem planWrite_alloc {α : Type} {rd : WriteReader α} {op : WriteOp} {zs cap}
    (h : planWrite rd op zs = some (.alloc cap)) :
    (op = .mkEmpty ∨ op = .emptyWithCapacity) ∧ ∃ p0 v0 p1 c,
      zs = [(p0, v0), (p1, c)] ∧ rd.noHeap p0 v0 = true ∧ (p1.borrow || rd.noHeap p1 c) = true ∧
      rd.nat p1 c = some cap := by
  have hOp : op = .mkEmpty ∨ op = .emptyWithCapacity := by
    have t := planWrite_tag h; cases op <;> simp [planWriteTag] at t ⊢
  obtain ⟨_, eq, args⟩ := planWrite_of_alloc hOp h
  cases eq
  exact ⟨hOp, args⟩

theorem planWrite_isAlloc {rd : WriteReader (Value .bits32)} {op : WriteOp} {zs cap}
    (h : planWrite rd op zs = some (.alloc cap)) : op = .mkEmpty ∨ op = .emptyWithCapacity :=
  (planWrite_alloc h).1

theorem planWrite_push {rd : WriteReader (Value .bits32)} {op : WriteOp} {zs arr val excl}
    (h : planWrite rd op zs = some (.push arr val excl)) :
    op = .push ∧ ∃ p0 v0 p1 p2 sz, zs = [(p0, v0), (p1, arr), (p2, val)] ∧
      rd.noHeap p0 v0 = true ∧ p1.borrow = false ∧ p2.borrow = false ∧ rd.isWord p2 val = true ∧
      rd.array p1 arr = some (sz, excl) := by
  have hOp : op = .push := by have t := planWrite_tag h; cases op <;> simp [planWriteTag] at t ⊢
  subst hOp
  match zs with
  | [(p0, v0), (p1, a), (p2, u)] =>
    simp only [planWrite] at h
    split at h
    · next g =>
      obtain ⟨⟨sz, ex⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
      exact ⟨rfl, p0, v0, p1, p2, sz, rfl, g.1.1.1, g.1.1.2, g.1.2, g.2, ha⟩
    · cases h
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases h

theorem planWrite_pop {rd : WriteReader (Value .bits32)} {op : WriteOp} {zs arr sz excl}
    (h : planWrite rd op zs = some (.pop arr sz excl)) :
    op = .pop ∧ ∃ p0 v0 p1, zs = [(p0, v0), (p1, arr)] ∧
      rd.noHeap p0 v0 = true ∧ p1.borrow = false ∧ rd.array p1 arr = some (sz, excl) := by
  have hOp : op = .pop := by have t := planWrite_tag h; cases op <;> simp [planWriteTag] at t ⊢
  subst hOp
  match zs with
  | [(p0, v0), (p1, a)] =>
    simp only [planWrite] at h
    split at h
    · next g =>
      obtain ⟨⟨sz', ex⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
      cases heq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
      exact ⟨rfl, p0, v0, p1, rfl, g.1, g.2, ha⟩
    · cases h
  | [] | [_] | _ :: _ :: _ :: _ => cases h

theorem planWrite_set {rd : WriteReader (Value .bits32)} {op : WriteOp} {zs arr idx val excl}
    (h : planWrite rd op zs = some (.set arr idx val excl)) :
    (op = .uset ∨ op = .set) ∧ ∃ p0 v0 p1 p2 idxV p3 p4 v4 sz,
      zs = [(p0, v0), (p1, arr), (p2, idxV), (p3, val), (p4, v4)] ∧
      rd.noHeap p0 v0 = true ∧ p1.borrow = false ∧ (p2.borrow || rd.noHeap p2 idxV) = true ∧
      p3.borrow = false ∧ rd.isWord p3 val = true ∧ rd.noHeap p4 v4 = true ∧
      rd.array p1 arr = some (sz, excl) ∧ idx < sz := by
  have hOp : op = .uset ∨ op = .set := by have t := planWrite_tag h; cases op <;> simp [planWriteTag] at t ⊢
  rcases hOp with rfl | rfl
  · match zs with
    | [(p0, v0), (p1, a), (p2, idxV), (p3, u), (p4, v4)] =>
      simp only [planWrite] at h
      split at h
      · next g =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
        cases ha : rd.array p1 a with
        | none => rw [ha] at h; cases h
        | some pr =>
          rw [ha] at h
          cases hk : rd.usize p2 idxV with
          | none => rw [hk] at h; cases h
          | some k =>
            rw [hk] at h
            dsimp only at h
            split at h
            · next lt =>
              cases h
              exact ⟨.inl rfl, p0, v0, p1, p2, idxV, p3, p4, v4, pr.1, rfl,
                g.1.1.1.1.1, g.1.1.1.1.2, by simp [g.1.1.1.2], g.1.1.2, g.1.2, g.2, ha, lt⟩
            · cases h
      · cases h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h
  · match zs with
    | [(p0, v0), (p1, a), (p2, idxV), (p3, u), (p4, v4)] =>
      simp only [planWrite] at h
      split at h
      · next g =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
        cases ha : rd.array p1 a with
        | none => rw [ha] at h; cases h
        | some pr =>
          rw [ha] at h
          cases hk : rd.nat p2 idxV with
          | none => rw [hk] at h; cases h
          | some k =>
            rw [hk] at h
            dsimp only at h
            split at h
            · next lt =>
              cases h
              exact ⟨.inr rfl, p0, v0, p1, p2, idxV, p3, p4, v4, pr.1, rfl,
                g.1.1.1.1.1, g.1.1.1.1.2, g.1.1.1.2, g.1.1.2, g.1.2, g.2, ha, lt⟩
            · cases h
      · cases h
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h

theorem planWrite_swap {rd : WriteReader (Value .bits32)} {op : WriteOp} {zs arr i j excl}
    (h : planWrite rd op zs = some (.swap arr i j excl)) :
    op = .swap ∧ ∃ p0 v0 p1 p2 iV p3 jV p4 v4 p5 v5 sz,
      zs = [(p0, v0), (p1, arr), (p2, iV), (p3, jV), (p4, v4), (p5, v5)] ∧
      rd.noHeap p0 v0 = true ∧ p1.borrow = false ∧
      (p2.borrow || rd.noHeap p2 iV) = true ∧ (p3.borrow || rd.noHeap p3 jV) = true ∧
      rd.noHeap p4 v4 = true ∧ rd.noHeap p5 v5 = true ∧
      rd.array p1 arr = some (sz, excl) ∧ i < sz ∧ j < sz := by
  have hOp : op = .swap := by have t := planWrite_tag h; cases op <;> simp [planWriteTag] at t ⊢
  subst hOp
  match zs with
  | [(p0, v0), (p1, a), (p2, iV), (p3, jV), (p4, v4), (p5, v5)] =>
    simp only [planWrite] at h
    split at h
    · next g =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at g
      cases ha : rd.array p1 a with
      | none => rw [ha] at h; cases h
      | some pr =>
        rw [ha] at h
        cases hi : rd.nat p2 iV with
        | none => rw [hi] at h; cases h
        | some ki =>
          rw [hi] at h
          cases hj : rd.nat p3 jV with
          | none => rw [hj] at h; cases h
          | some kj =>
            rw [hj] at h
            dsimp only at h
            split at h
            · next lts =>
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at lts
              exact ⟨rfl, p0, v0, p1, p2, iV, p3, jV, p4, v4, p5, v5, pr.1, rfl,
                g.1.1.1.1.1, g.1.1.1.1.2, g.1.1.1.2, g.1.1.2, g.1.2, g.2, ha, lts.1, lts.2⟩
            · cases h
    · cases h
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => cases h

private theorem open_slots_unchanged_after_owned_op {m : Spec.Module} {rt : Runtime .bits32}
    {caller : Roots} {q : Request .bits32} {o : OpenSlots}
    (pre : Ownership m rt (requestRoots caller q) o)
    (ownEqClosed : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x)
    (borrowSub : ∀ x, x ∈ caller.borrowed → x ∈ (requestRoots caller q).borrowed)
    {h' : Heap .bits32} {v : Value .bits32}
    (noOpenRes : ∀ i j, o i j = true → v.loc? ≠ some i)
    (slotZero : ∀ i j, o i j = true → slotCount h' o i = 0)
    (cellKept : ∀ i j c, o i j = true → h'[i]? = some c → rt.heap[i]? = some c) :
    ∀ i j, o i j = true →
      (caller.add v false).shares i = 1 ∧ slotCount h' o i = 0 ∧ i ∉ caller.borrowed ∧
      ∀ c, h'[i]? = some c → c.persistent = false ∧ c.frozen = false ∧
        ∃ obj, c.object = .ctor obj ∧ Openable obj j := by
  intro i j op
  have notCl : ¬ Closed o i := fun h => by have := h j; rw [op] at this; cases this
  obtain ⟨one, _, unlent, cells⟩ := pre.permissions.openSlot i j op
  have eqI := ownEqClosed i notCl
  have vNe := noOpenRes i j op
  refine ⟨?_, slotZero i j op, fun mem => unlent (borrowSub i mem), fun c cell => cells c (cellKept i j c op cell)⟩
  rw [roots_shares_add_owned]
  simp only [pay, vNe, ↓reduceIte, Nat.add_zero]
  change caller.owned.count i = 1
  change (requestRoots caller q).owned.count i = 1 at one
  omega

/-- Common preservation proof for the shared (copy-on-write) branch of all 5
mutating array operations (`push`, `pop`, `uset`, `set`, `swap`). -/
private theorem shared_alloc_preserves {m : Spec.Module} {rt : Runtime .bits32} {caller : Roots}
    {q : Request .bits32} {o : OpenSlots} (pre : Ownership m rt (requestRoots caller q) o)
    (closed : ∀ l, Reachable rt.heap q.args l → Closed o l)
    (backed : CallerBacked rt.heap o caller q)
    (borrowSub : ∀ x, x ∈ caller.borrowed → x ∈ (requestRoots caller q).borrowed)
    (ownEqClosed : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x)
    {l : Location} {c : HeapCell .bits32} {xs xs' : Array (Value .bits32)}
    {copied : List (Value .bits32)} {h₁ : Heap .bits32} {restShares : Shares}
    (hArrMem : Value.object (.heap l) ∈ q.args)
    (hCell : rt.heap[l]? = some c) (hLive : c.live = true) (hObj : c.object = .array xs)
    (hNotExcl : c.exclusive = false)
    (hReqShares : (requestRoots caller q).shares = pay restShares (.object (.heap l) : Value .bits32))
    (hCopiedSub : ∀ u ∈ copied, u ∈ xs)
    (hNewReach : ∀ u ∈ xs', ∀ x, pointsTo u x → Reachable rt.heap q.args x)
    (hSharesEq : give restShares copied = give caller.shares xs'.toList)
    (hWF : ObjectWF m (.array xs'))
    (hRet : retainsList rt.heap copied = .ok h₁)
    (modeEq : q.resultMode = .owned) (tyDisj : q.result = .object ∨ q.result = .tobject)
    (noBounds : q.boundsPanic rt.heap = false) :
    let h₂ := consumeSharedCell h₁ l
    let h' := h₂.push { object := .array xs' }
    LeafPost m rt caller q o (.object (.heap h₂.size)) h' rt.world none := by
  intro h₂ h'
  have hSz1 : h₁.size = rt.heap.size := retainsList_size hRet
  have hSz2 : h₂.size = rt.heap.size := (consumeSharedCell_size h₁ l).trans hSz1
  have hCoh := pre.coherent l c hCell hLive
  have hShared : c.persistent = true ∨ c.frozen = true ∨ 1 < c.rc := by
    simp only [HeapCell.exclusive, hLive, Bool.true_and, Bool.and_eq_false_iff, Bool.not_eq_false',
      beq_eq_false_iff_ne] at hNotExcl
    rcases hCoh.2 with ⟨p, _, _⟩ | ⟨_, f, _⟩ | ⟨_, _, pos, _, _⟩
    · exact .inl p
    · exact .inr (.inl f)
    · rcases hNotExcl with (p | f) | ne1
      · exact .inl p
      · exact .inr (.inl f)
      · exact .inr (.inr (by omega))
  -- Step 1: `retainsList` preserves `Maintained` and keeps `l` live & shared.
  obtain ⟨hMaint1, hPerm1, hFrame1⟩ := retainsList_maintained pre.maintained hRet
  obtain ⟨c₁, hCell1, hLive1, hObj1, hPers1, hFroz1, hRc1⟩ := retainsList_preserveCell hRet hCell
  have hShared1 : c₁.persistent = true ∨ c₁.frozen = true ∨ 1 < c₁.rc := by
    rcases hShared with p | f | big
    · exact .inl (hPers1 p)
    · exact .inr (.inl (hFroz1 f))
    · exact hRc1 big
  -- Step 2: `consumeSharedCell h₁ l` equals `Spec.release h₁ (.object (.heap l)) true none`.
  have hRelL : Spec.release h₁ (.object (.heap l)) true none = .ok h₂ :=
    consumeSharedCell_eq_release hCell1 (hLive1.trans hLive) hShared1
  have hShares1 : give (requestRoots caller q).shares copied =
      pay (give restShares copied) (.object (.heap l) : Value .bits32) := by
    funext x; rw [hReqShares]; simp [give, pay]; omega
  rw [hShares1] at hMaint1
  have hRes2 : Reserved o (give restShares copied) := by
    rw [hSharesEq]
    refine reserved_of_closed_owned pre (fun x => ?_)
    by_cases cl : Closed o x
    · exact .inl cl
    · right
      have noPtr : ∀ u ∈ xs', u.loc? ≠ some x := fun u hu pt => cl (closed x (hNewReach u hu x pt))
      have hHitsZero : hits xs'.toList x = 0 := by
        apply List.countP_eq_zero.mpr
        intro u hu
        simp only [beq_iff_eq]
        exact noPtr u (Array.mem_toList_iff.mp hu)
      simp only [give, hHitsZero, Nat.add_zero]
      exact (ownEqClosed x cl).symm
  have hMaint2 : Maintained m h₂ o (give caller.shares xs'.toList) := by
    rw [← hSharesEq]
    exact hMaint1.release hRes2 hRelL
  -- Step 3: `Maintained.alloc` allocates `h₂.size` with `.array xs'`.
  have hClNew : Closed o h₂.size := by rw [hSz2]; exact open_slots_closed_at_new pre
  have hMaintFinal := Maintained.alloc (obj := .array xs') hMaint2 hWF hClNew
  -- Step 4: Every live cell in `rt.heap` stays live & unchanged (shared path never frees any cell!).
  have hSg1 : Subgraph rt.heap h₁ := by
    have go : ∀ (vs : List (Value .bits32)) (hA hB : Heap .bits32),
        retainsList hA vs = .ok hB → Subgraph hA hB := by
      intro vs
      induction vs with
      | nil => intro _ _ e; cases e; exact .refl _
      | cons u us ih =>
        intro hA hB e
        simp only [retainsList, bind, Except.bind] at e
        cases step : retains hA u with
        | error => rw [step] at e; cases e
        | ok mid => rw [step] at e; exact (Subgraph.retain_run step).trans (ih mid hB e)
    exact go copied rt.heap h₁ hRet
  have hSg2 : Subgraph rt.heap h₂ := hSg1.trans (Subgraph.release_run hRelL)
  have hStay : ∀ (x : Location) (cx : HeapCell .bits32), rt.heap[x]? = some cx → cx.live = true →
      ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
        (cx.persistent = true → d.persistent = true) ∧
        (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
    intro x cx cellX liveX
    obtain ⟨c₁x, cell1x, live1x, obj1x, pers1x, froz1x, _⟩ := retainsList_preserveCell hRet cellX
    have ltX : x < h₁.size := (Array.getElem?_eq_some_iff.mp cell1x).1
    have hCell2 : ∃ c₂x, h₂[x]? = some c₂x ∧ c₂x.live = true ∧ c₂x.object = cx.object ∧
        (cx.persistent = true → c₂x.persistent = true) ∧
        (cx.frozen = true → c₂x.frozen = true ∨ c₂x.persistent = true) := by
      dsimp only [h₂, consumeSharedCell]
      rw [hCell1]; dsimp only
      split
      · exact ⟨c₁x, cell1x, live1x.trans liveX, obj1x, pers1x, fun f => .inl (froz1x f)⟩
      · by_cases eq : l = x
        · subst eq
          rw [cell1x] at hCell1; cases hCell1
          exact ⟨{ c₁ with rc := c₁.rc - 1 }, by simp [ltX], live1x.trans liveX, obj1x, pers1x,
            fun f => .inl (froz1x f)⟩
        · exact ⟨c₁x, by rwa [Array.getElem?_setIfInBounds_ne (h := eq)], live1x.trans liveX, obj1x, pers1x,
            fun f => .inl (froz1x f)⟩
    obtain ⟨c₂x, cell2x, live2x, obj2x, pers2x, froz2x⟩ := hCell2
    have lt2 : x < h₂.size := (Array.getElem?_eq_some_iff.mp cell2x).1
    exact ⟨c₂x, by rw [Array.getElem?_push_lt lt2, ← Array.getElem?_eq_getElem lt2]; exact cell2x,
      live2x, obj2x, pers2x, froz2x⟩
  -- Step 5: Frame for unreachable locations.
  have hFrame2 : ∀ x, x < rt.heap.size → ¬ Reachable rt.heap q.args x → h₂[x]? = rt.heap[x]? := by
    intro x lt far
    have neL : l ≠ x := fun e => far (.root hArrMem (by subst e; rfl))
    have f1 : h₁[x]? = rt.heap[x]? := hFrame1 x lt fun u hu pt =>
      far (.field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hCopiedSub u hu) pt)
    dsimp only [h₂, consumeSharedCell]
    rw [hCell1]; dsimp only
    split
    · exact f1
    · rw [Array.getElem?_setIfInBounds_ne (h := neL)]; exact f1
  have hOwnFinal : Ownership m { rt with heap := h' } (caller.add (.object (.heap h₂.size) : Value .bits32) false) o := by
    refine Maintained.ownership (by rw [roots_shares_add_owned]; exact hMaintFinal) ?_ ?_
    · refine permissions_of_callerBacked (by rw [roots_shares_add_owned]; exact hMaintFinal.account)
        (fun x hx => callerOwned_preserved_of_untouched (fun y cy _ => hStay y cy) (backed x (borrowSub x hx))) ?_
      refine open_slots_unchanged_after_owned_op pre ownEqClosed borrowSub
        (fun i j op pt => by
          cases pt
          have := open_slots_closed_at_new pre j; rw [← hSz2, op] at this; cases this)
        (fun i j op => by
          obtain ⟨_, zero, _, _⟩ := pre.permissions.openSlot i j op
          have z2 := slotCount_subgraph_zero hSg2 hSz2 zero
          exact slotCount_push_zero z2 fun u hu pt => by
            have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this)
        (fun i j ci op cell => by
          obtain ⟨_, _, old, _⟩ := pre.opened i j op
          have ltI : i < rt.heap.size := (Array.getElem?_eq_some_iff.mp old).1
          have farI : ¬ Reachable rt.heap q.args i := fun r => by
            have := closed i r j; rw [op] at this; cases this
          rw [Array.getElem?_push_lt (by rw [hSz2]; exact ltI),
            ← Array.getElem?_eq_getElem (by rw [hSz2]; exact ltI),
            hFrame2 i ltI farI] at cell
          exact cell)
    · intro p mem k pt
      exact (hSg2.perm k (pre.global p mem k pt)).push
  exact
    { bounds := fun b => by rw [noBounds] at b; cases b
      loan := fun b => by rw [modeEq] at b; cases b
      typed := heapValue_matchesType tyDisj
      monotone := by simp [h', hSz2]
      privateWorld := fun _ => rfl
      preserved := by rw [modeEq]; exact hOwnFinal
      frame := fun x lt far => by
        rw [Array.getElem?_push_lt (by rw [hSz2]; exact lt),
          ← Array.getElem?_eq_getElem (by rw [hSz2]; exact lt)]
        exact hFrame2 x lt far
      immutable := fun x cx cellX liveX _ => hStay x cx cellX liveX }

/-- Full `LeafPost` for all 7 array write/alloc primitives under `CallerBacked`
(every borrowed root active across the call is backed by `caller.owned` or
permanent cells, not solely by an owned argument consumed by `q`). -/
theorem arrayWrite_preserves (m : Spec.Module) (rt : Runtime .bits32) (caller : Roots)
    (q : Request .bits32) (o : OpenSlots) (_wf : q.wellFormed m)
    (pre : Ownership m rt (requestRoots caller q) o)
    (closed : ∀ l, Reachable rt.heap q.args l → Closed o l)
    (backed : CallerBacked rt.heap o caller q)
    (v : Value .bits32) (h : Heap .bits32) (w : Nat) (r : Option String)
    (reply : arrayWriteMeaning q rt.heap rt.world = .ok v h w r) :
    LeafPost m rt caller q o v h w r := by
  obtain ⟨fine, op, plan, hop, hplan, hexec⟩ := arrayWriteMeaning_ok reply
  obtain ⟨modeEq, tyDisj⟩ := arrayWrite_result_owned fine
  have noBounds : q.boundsPanic rt.heap = false := arrayWrite_no_boundsPanic hop rt.heap
  have noLoan : q.resultMode = .borrowed → q.readLoan rt.heap v r := fun b => by rw [modeEq] at b; cases b
  have eqFold := requestRoots_fold_eq caller q
  have callerBorrowSub : ∀ x, x ∈ caller.borrowed → x ∈ (requestRoots caller q).borrowed := by
    intro x hx
    rw [eqFold]
    have go : ∀ (zs : List (Spec.Param × Value .bits32)) (acc : Roots),
        x ∈ acc.borrowed → x ∈ (zs.foldl (fun a (p, u) => a.add u p.borrow) acc).borrowed := by
      intro zs
      induction zs with
      | nil => intro _ h; exact h
      | cons z zs ih =>
        intro acc h
        apply ih
        cases e : z.2.loc? <;> cases b : z.1.borrow <;> simp [Roots.add, e, b, h]
    exact go _ caller hx
  have callerLoansIn : ∀ x ∈ caller.borrowed, CallerOwned rt.heap o caller x :=
    fun x hx => backed x (callerBorrowSub x hx)
  cases plan with
  | alloc cap =>
    have isAlloc := (isArrayAlloc_op hop).mpr (planWrite_isAlloc hplan)
    exact arrayAlloc_preserves m rt caller q o pre v h w r (by simp [arrayAllocMeaning, isAlloc, reply])
  | push arr val excl =>
    obtain ⟨rfl, p0, v0, p1, p2, sz, hz, hv0, hp1, hp2, hValWord, hArrRd⟩ := planWrite_push hplan
    obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
    cases hPairEq
    obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
    have hArrMem : Value.object (.heap l) ∈ q.args := by
      have : (p1, Value.object (.heap l)) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hValMem : val ∈ q.args := by
      have : (p2, val) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hReqShares : (requestRoots caller q).shares =
        pay (pay caller.shares val) (.object (.heap l) : Value .bits32) := by
      funext x; rw [eqFold, hz]
      simp only [List.foldl_cons, List.foldl_nil, roots_add_noHeap hv0, hp1, hp2, roots_shares_add_owned]
      simp [pay]; omega
    have hOpenEq : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x := by
      intro x notCl
      have neL : x ≠ l := fun e => notCl (e ▸ closed l (.root hArrMem rfl))
      have neVal : val.loc? ≠ some x := fun pt => notCl (closed x (.root hValMem pt))
      change (requestRoots caller q).shares x = caller.shares x
      rw [hReqShares]; simp only [pay, neVal, ite_false, Nat.add_zero]; simp [Value.loc?, neL.symm]
    have hWF_xs : ObjectWF m (.array (xs.push val)) := by
      have wfOld := (pre.coherent l c hCell hLive).1
      rw [hObj] at wfOld
      intro u hu
      rcases Array.mem_push.mp hu with old | rfl
      · exact wfOld u old
      · exact hValWord
    have hNewReach : ∀ u ∈ xs.push val, ∀ x, pointsTo u x → Reachable rt.heap q.args x := by
      intro u hu x pt
      rcases Array.mem_push.mp hu with old | rfl
      · exact .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact old) pt
      · exact .root hValMem pt
    simp only [execWrite, hCellAt] at hexec
    cases hExcl : c.exclusive with
    | true =>
      simp only [hExcl, ite_true, Spec.alloc, Reply.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
      have hNotOwnL : ¬ CallerOwned rt.heap o caller l := by
        refine callerOwned_not_exclusive_consumed (m := m) (r_extra := fun x =>
          (if l = x then 1 else 0) + (if val.loc? = some x then 1 else 0)) ?_ hCell hExcl (by simp; omega)
        have eqS : (fun x => caller.shares x + ((if l = x then 1 else 0) + (if val.loc? = some x then 1 else 0))) =
            (requestRoots caller q).shares := by
          funext x; rw [hReqShares]; simp [pay, Value.loc?]; omega
        rw [eqS]; exact pre.account
      have hRes : Reserved o (pay caller.shares val) := by
        refine reserved_of_closed_owned pre (fun x => ?_)
        by_cases cl : Closed o x
        · exact .inl cl
        · right
          have neL : x ≠ l := fun e => cl (e ▸ closed l (.root hArrMem rfl))
          rw [hReqShares]; simp [pay, Value.loc?, neL.symm]
      have hAcc0 : Account m rt.heap o (pay (pay caller.shares val) (.object (.heap l) : Value .bits32)) := by
        rw [← hReqShares]; exact pre.account
      have hAccDet := hAcc0.detach hCell hExcl hRes
      have hSgDet := Subgraph.set (d := { c with live := false, rc := 0 }) hCell hLive
        (by simp [HeapCell.exclusive] at hExcl; simp [hExcl.1.1.2]) (by simp)
      have hMaintDet : Maintained m (rt.heap.setIfInBounds l { c with live := false, rc := 0 }) o
          (give caller.shares (xs.push val).toList) := by
        have eqG : give (pay caller.shares val) c.object.fields.toList =
            give caller.shares (xs.push val).toList := by
          funext x
          rw [hObj]; simp [HeapObject.fields, give, pay, hits, Array.toList_push, List.countP_append]; omega
        rw [← eqG]; exact ⟨hAccDet, hSgDet.forest pre.forest⟩
      have hClNew : Closed o (rt.heap.setIfInBounds l { c with live := false, rc := 0 }).size := by
        rw [Array.size_setIfInBounds]; exact open_slots_closed_at_new pre
      have hMaintFinal := Maintained.alloc (obj := .array (xs.push val)) hMaintDet hWF_xs hClNew
      rw [Array.size_setIfInBounds] at hMaintFinal
      have hStay : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
          ∃ d, ((rt.heap.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array (xs.push val) })[x]? = some d ∧
            d.live = true ∧ d.object = cx.object ∧
            (cx.persistent = true → d.persistent = true) ∧
            (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
        intro x cx ownX cellX liveX
        have neX : l ≠ x := fun e => hNotOwnL (e ▸ ownX)
        have ltX := (Array.getElem?_eq_some_iff.mp cellX).1
        refine ⟨cx, ?_, liveX, rfl, id, .inl⟩
        rw [Array.getElem?_push_lt (by simpa using ltX),
          ← Array.getElem?_eq_getElem (by simpa using ltX),
          Array.getElem?_setIfInBounds_ne (h := neX), cellX]
      have hOwnFinal : Ownership m
          { rt with heap := (rt.heap.setIfInBounds l { c with live := false, rc := 0 }).push { object := .array (xs.push val) } }
          (caller.add (.object (.heap rt.heap.size) : Value .bits32) false) o := by
        refine Maintained.ownership (by rw [roots_shares_add_owned]; exact hMaintFinal) ?_ ?_
        · refine permissions_of_callerBacked (by rw [roots_shares_add_owned]; exact hMaintFinal.account)
            (fun x hx => callerOwned_preserved_of_untouched hStay (callerLoansIn x hx)) ?_
          refine open_slots_unchanged_after_owned_op pre hOpenEq callerBorrowSub
            (fun i j op pt => by cases pt; have := open_slots_closed_at_new pre j; rw [op] at this; cases this)
            (fun i j op => by
              obtain ⟨_, zero, _, _⟩ := pre.permissions.openSlot i j op
              have z1 := slotCount_subgraph_zero hSgDet Array.size_setIfInBounds zero
              exact slotCount_push_zero z1 fun u hu pt => by
                have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this)
            (fun i j ci op cell => by
              obtain ⟨_, _, old, _⟩ := pre.opened i j op
              have ltI := (Array.getElem?_eq_some_iff.mp old).1
              have neL : l ≠ i := fun e => by
                have := closed l (.root hArrMem rfl) j; rw [e, op] at this; cases this
              rw [Array.getElem?_push_lt (by simpa using ltI), ← Array.getElem?_eq_getElem (by simpa using ltI),
                Array.getElem?_setIfInBounds_ne (h := neL)] at cell
              exact cell)
        · intro p mem k pt
          exact (hSgDet.perm k (pre.global p mem k pt)).push
      exact
        { bounds := fun b => by rw [noBounds] at b; cases b
          loan := noLoan
          typed := heapValue_matchesType tyDisj
          monotone := by simp
          privateWorld := fun _ => rfl
          preserved := by rw [modeEq, Array.size_setIfInBounds]; exact hOwnFinal
          frame := fun x lt far => by
            have neL : l ≠ x := fun e => far (.root hArrMem (by subst e; rfl))
            rw [Array.getElem?_push_lt (by simpa using lt), ← Array.getElem?_eq_getElem (by simpa using lt),
              Array.getElem?_setIfInBounds_ne (h := neL)]
          immutable := fun x cx cellX liveX prot => hStay x cx (Protected.owned backed prot) cellX liveX }
    | false =>
      simp only [hExcl, Bool.false_eq_true, ite_false] at hexec
      cases hRet : retainsList rt.heap xs.toList with
      | error => rw [hRet] at hexec; cases hexec
      | ok h₁ =>
        rw [hRet] at hexec
        simp only [Spec.alloc, Reply.ok.injEq] at hexec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
        exact shared_alloc_preserves pre closed backed callerBorrowSub hOpenEq
          hArrMem hCell hLive hObj hExcl hReqShares
          (fun u hu => Array.mem_toList_iff.mp hu) hNewReach
          (by funext x; simp [give, pay, hits, Array.toList_push, List.countP_append]; omega)
          hWF_xs hRet modeEq tyDisj noBounds
  | pop arr sz excl =>
    obtain ⟨rfl, p0, v0, p1, hz, hv0, hp1, hArrRd⟩ := planWrite_pop hplan
    obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
    cases hPairEq
    obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
    have hArrMem : Value.object (.heap l) ∈ q.args := by
      have : (p1, Value.object (.heap l)) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hReqShares : (requestRoots caller q).shares =
        pay caller.shares (.object (.heap l) : Value .bits32) := by
      rw [eqFold, hz]
      simp only [List.foldl_cons, List.foldl_nil, roots_add_noHeap hv0, hp1, roots_shares_add_owned]
    have hOpenEq : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x := by
      intro x notCl
      have neL : x ≠ l := fun e => notCl (e ▸ closed l (.root hArrMem rfl))
      change (requestRoots caller q).shares x = caller.shares x
      rw [hReqShares]; simp [pay, Value.loc?, neL.symm]
    have hPopSub : ∀ u ∈ xs.pop, u ∈ xs := fun u hu => by
      have : u ∈ xs.pop.toList := Array.mem_toList_iff.mpr hu
      rw [Array.toList_pop] at this
      exact Array.mem_toList_iff.mp (List.dropLast_subset _ this)
    have hWF_pop : ObjectWF m (.array xs.pop) := by
      have wfOld := (pre.coherent l c hCell hLive).1
      rw [hObj] at wfOld
      exact fun u hu => wfOld u (hPopSub u hu)
    have hNewReach : ∀ u ∈ xs.pop, ∀ x, pointsTo u x → Reachable rt.heap q.args x :=
      fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hPopSub u hu) pt
    simp only [execWrite, hCellAt] at hexec
    cases hExcl : c.exclusive with
    | true =>
      simp only [hExcl, ite_true] at hexec
      by_cases hPos : 0 < xs.size
      · simp only [hPos, ↓reduceDIte] at hexec
        let h₁ := rt.heap.setIfInBounds l { c with object := .array xs.pop }
        cases hRel : Spec.release h₁ xs[xs.size - 1] true none with
        | error => rw [hRel] at hexec; cases hexec
        | ok h₂ =>
          rw [hRel] at hexec; dsimp only at hexec
          cases hLive2 : Spec.live h₂ l with
          | error => rw [hLive2] at hexec; cases hexec
          | ok c₂ =>
            rw [hLive2] at hexec; dsimp only at hexec
            simp only [Spec.alloc, Reply.ok.injEq] at hexec
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
            have hNotOwnL : ¬ CallerOwned rt.heap o caller l := by
              refine callerOwned_not_exclusive_consumed (m := m) (r_extra := fun x => if l = x then 1 else 0) ?_ hCell hExcl (by simp)
              have eqS : (fun x => caller.shares x + if l = x then 1 else 0) = (requestRoots caller q).shares := by
                funext x; rw [hReqShares]; simp [pay, Value.loc?]
              rw [eqS]; exact pre.account
            have hClL : Closed o l := closed l (.root hArrMem rfl)
            -- Step 1: in-place `Maintained.row` shrinking `xs` to `xs.pop`
            have hRow : RowChange m l c { c with object := .array xs.pop } o o
                (requestRoots caller q).shares
                (pay (pay caller.shares (.object (.heap l) : Value .bits32)) xs[xs.size - 1]) := by
              refine ⟨fun _ _ => rfl, hWF_pop, fun x => ?_⟩
              rw [outgoing_array_closed (c := { c with object := .array xs.pop }) hLive rfl hClL,
                outgoing_array_closed hLive hObj hClL, hReqShares]
              have hp := hits_pop hPos x
              simp only [pay]; omega
            have hAtt : Attaches rt.heap o o l (.array xs.pop) := by
              obtain ⟨rank, edges⟩ := pre.maintained.forest
              refine ⟨rank, edges, fun k u child hfld _ hpt => ?_⟩
              simp only [HeapObject.fields] at hfld
              have ltK : k < xs.size - 1 := by
                have := (Array.getElem?_eq_some_iff.mp hfld).1; rw [Array.size_pop] at this; exact this
              rw [Array.getElem?_pop, ite_eq_left ltK] at hfld
              exact (edges l c k u child hCell hLive (by rw [hObj]; exact hfld) (hClL k) hpt).1
            have hMaint1 : Maintained m h₁ o
                (pay (pay caller.shares (.object (.heap l) : Value .bits32)) xs[xs.size - 1]) :=
              pre.maintained.row hCell hExcl hRow hAtt
            -- Step 2: `Spec.release h₁ xs[xs.size - 1] true none = .ok h₂`
            have hResCaller : Reserved o caller.shares :=
              reserved_of_closed_owned pre (fun x => by
                by_cases cl : Closed o x
                · exact .inl cl
                · exact .inr (hOpenEq x cl).symm)
            have hRes1 : Reserved o (pay caller.shares (.object (.heap l) : Value .bits32)) :=
              fun x notCl => Nat.add_pos_left (hResCaller x notCl) _
            have hMaint2 : Maintained m h₂ o (pay caller.shares (.object (.heap l) : Value .bits32)) :=
              hMaint1.release hRes1 hRel
            -- Because `l` is exclusive and `h₁` is acyclic (`hMaint1.forest`), `xs[xs.size - 1]` cannot reach `l`!
            have hNoReachL : ¬ Reachable h₁ #[xs[xs.size - 1]] l := by
              obtain ⟨rank, edges⟩ := pre.maintained.forest
              have hLtL : ∀ y, Reachable h₁ #[xs[xs.size - 1]] y → rank y < rank l := by
                intro y ry
                induction ry with
                | root mem pt =>
                  have hEq : _ = xs[xs.size - 1] := Array.mem_singleton.mp mem
                  rw [hEq] at pt
                  exact (edges l c (xs.size - 1) xs[xs.size - 1] _ hCell hLive
                    (by rw [hObj]; simp only [HeapObject.fields]; exact Array.getElem?_eq_getElem (by omega)) (hClL _) pt).1
                | field prev cellK liveK fldK ptK ihR =>
                  rename_i k ck u _
                  by_cases eqK : k = l
                  · subst eqK; exact absurd rfl (Nat.ne_of_lt ihR)
                  · rw [Array.getElem?_setIfInBounds_ne (h := Ne.symm eqK)] at cellK
                    obtain ⟨j, hj, eqj⟩ := Array.getElem_of_mem fldK
                    have clK : Closed o k := by
                      have lift : ∀ {z}, Reachable h₁ #[xs[xs.size - 1]] z → Reachable rt.heap q.args z := by
                        intro z rz; induction rz with
                        | root m0 pt0 =>
                          have e0 : _ = xs[xs.size - 1] := Array.mem_singleton.mp m0; rw [e0] at pt0
                          exact .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact Array.getElem_mem _) pt0
                        | field _prev cellM liveM fldM ptM ihM =>
                          rename_i km cm um _
                          by_cases eqM : km = l
                          · subst eqM
                            rw [Array.getElem?_setIfInBounds, ite_eq_left (Array.getElem?_eq_some_iff.mp hCell).1] at cellM
                            simp only [↓reduceIte] at cellM; cases cellM
                            exact hNewReach um fldM _ ptM
                          · rw [Array.getElem?_setIfInBounds_ne (h := Ne.symm eqM)] at cellM
                            exact .field ihM cellM liveM fldM ptM
                      exact closed k (lift prev)
                    have ltStep := (edges k ck j u _ cellK liveK
                      (by rw [Array.getElem?_eq_getElem hj, eqj]) (clK j) ptK).1
                    omega
              intro rL; exact Nat.lt_irrefl _ (hLtL l rL)
            have hCell2Eq : h₂[l]? = some { c with object := .array xs.pop } := by
              rw [release_frame hRel hNoReachL]
              simp [h₁, (Array.getElem?_eq_some_iff.mp hCell).1]
            have hC2Eq : c₂ = { c with object := .array xs.pop } := by
              simp only [Spec.live, Spec.need, Spec.ensure, hCell2Eq, bind, Except.bind, pure, Except.pure, hLive,
                ↓reduceIte, Except.ok.injEq] at hLive2
              simpa [hLive] using hLive2.symm
            subst hC2Eq
            -- Step 3: detach `l` and allocate `h₂.size` with `.array xs.pop`!
            have hAccDet := hMaint2.account.detach hCell2Eq hExcl hResCaller
            have hSgDet := Subgraph.set (d := { c with object := .array xs.pop, live := false, rc := 0 })
              hCell2Eq hLive (by simp [HeapCell.exclusive] at hExcl; simp [hExcl.1.1.2]) (by simp)
            let h₃ := h₂.setIfInBounds l { c with object := .array xs.pop, live := false, rc := 0 }
            have hMaintDet : Maintained m h₃ o (give caller.shares xs.pop.toList) :=
              ⟨hAccDet, hSgDet.forest hMaint2.forest⟩
            have hSz2 : h₂.size = rt.heap.size := (release_size hRel).trans Array.size_setIfInBounds
            have hSz3 : h₃.size = rt.heap.size := Array.size_setIfInBounds.trans hSz2
            have hClNew : Closed o h₃.size := by rw [hSz3]; exact open_slots_closed_at_new pre
            have hMaintFinal := Maintained.alloc (obj := .array xs.pop) hMaintDet hWF_pop hClNew
            have hStay1 : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
                ∃ d, h₁[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
                  (cx.persistent = true → d.persistent = true) ∧
                  (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
              intro x cx ownX cellX liveX
              have neX : l ≠ x := fun e => hNotOwnL (e ▸ ownX)
              exact ⟨cx, by rw [Array.getElem?_setIfInBounds_ne (h := neX), cellX], liveX, rfl, id, .inl⟩
            have hSubOwn : ∀ x, x ∈ caller.owned → 0 < (pay caller.shares (.object (.heap l) : Value .bits32)) x :=
              fun x hx => Nat.add_pos_left (List.count_pos_iff.mpr hx) _
            have hStayFinal : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
                ∃ d, (h₃.push { object := .array xs.pop })[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
                  (cx.persistent = true → d.persistent = true) ∧
                  (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
              intro x cx ownX cellX liveX
              have neX : l ≠ x := fun e => hNotOwnL (e ▸ ownX)
              have ltX := (Array.getElem?_eq_some_iff.mp cellX).1
              have own1 := callerOwned_preserved_of_untouched hStay1 ownX
              obtain ⟨c₁, cell1, live1, obj1, pers1, froz1⟩ := hStay1 x cx ownX cellX liveX
              obtain ⟨_, stayR⟩ := release_preserves_callerOwned hMaint2.account hSubOwn hRel own1
              obtain ⟨d, cell', live', obj', pers', froz'⟩ := stayR c₁ cell1 live1
              refine ⟨d, ?_, live', obj'.trans obj1, pers' ∘ pers1, fun f => ?_⟩
              · rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega),
                  Array.getElem?_setIfInBounds_ne (h := neX), cell']
              · rcases froz1 f with f1 | p1
                · exact froz' f1
                · exact .inr (pers' p1)
            have hFarRel : ∀ x, x < rt.heap.size → ¬ Reachable rt.heap q.args x →
                ¬ Reachable h₁ #[xs[xs.size - 1]] x := by
              intro x _ far r1
              have lift : ∀ {y}, Reachable h₁ #[xs[xs.size - 1]] y → Reachable rt.heap q.args y := by
                intro y ry
                induction ry with
                | root mem pt =>
                  have hEq : _ = xs[xs.size - 1] := Array.mem_singleton.mp mem; rw [hEq] at pt
                  exact .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact Array.getElem_mem _) pt
                | field _prev cellK liveK fldK ptK ihR =>
                  rename_i k ck u _
                  by_cases eqL : l = k
                  · subst eqL
                    have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
                    simp only [h₁, Array.getElem?_setIfInBounds, ltL, ↓reduceIte] at cellK
                    cases cellK; exact hNewReach u fldK _ ptK
                  · simp only [h₁, Array.getElem?_setIfInBounds_ne (h := eqL)] at cellK
                    exact .field ihR cellK liveK fldK ptK
              exact far (lift r1)
            have hFrameFinal : ∀ x, x < rt.heap.size → ¬ Reachable rt.heap q.args x →
                (h₃.push { object := .array xs.pop })[x]? = rt.heap[x]? := by
              intro x lt far
              have neL : l ≠ x := fun e => far (.root hArrMem (by subst e; rfl))
              rw [Array.getElem?_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega),
                Array.getElem?_setIfInBounds_ne (h := neL), release_frame hRel (hFarRel x lt far),
                Array.getElem?_setIfInBounds_ne (h := neL)]
            have hOwnFinal : Ownership m { rt with heap := h₃.push { object := .array xs.pop } }
                (caller.add (.object (.heap h₃.size) : Value .bits32) false) o := by
              refine Maintained.ownership (by rw [roots_shares_add_owned]; exact hMaintFinal) ?_ ?_
              · refine permissions_of_callerBacked (by rw [roots_shares_add_owned]; exact hMaintFinal.account)
                  (fun x hx => callerOwned_preserved_of_untouched hStayFinal (callerLoansIn x hx)) ?_
                refine open_slots_unchanged_after_owned_op pre hOpenEq callerBorrowSub
                  (fun i j op pt => by cases pt; have := open_slots_closed_at_new pre j; rw [← hSz3, op] at this; cases this)
                  (fun i j op => by
                    obtain ⟨_, zero, _, _⟩ := pre.permissions.openSlot i j op
                    have z1 := slotCount_set_zero (l := l) (c := c) (obj := .array xs.pop) zero fun u hu pt => by
                      have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this
                    have z2 := slotCount_subgraph_zero (Subgraph.release_run hRel) (release_size hRel) z1
                    have z3 := slotCount_subgraph_zero hSgDet Array.size_setIfInBounds z2
                    exact slotCount_push_zero (obj := .array xs.pop) z3 fun u hu pt => by
                      have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this)
                  (fun i j ci op cell => by
                    obtain ⟨_, _, old, _⟩ := pre.opened i j op
                    have ltI := (Array.getElem?_eq_some_iff.mp old).1
                    have farI : ¬ Reachable rt.heap q.args i := fun r => by
                      have := closed i r j; rw [op] at this; cases this
                    rw [hFrameFinal i ltI farI] at cell; exact cell)
              · intro p mem k pt
                obtain ⟨ck, hck, hlvk, hpersk⟩ := pre.global p mem k pt
                have neL : l ≠ k := by
                  rintro rfl; rw [hCell] at hck; cases hck
                  simp [HeapCell.exclusive, hpersk] at hExcl
                have p1 : ∃ d, h₁[k]? = some d ∧ d.live = true ∧ d.persistent = true :=
                  ⟨ck, by rwa [Array.getElem?_setIfInBounds_ne (h := neL)], hlvk, hpersk⟩
                exact (hSgDet.perm k ((Subgraph.release_run hRel).perm k p1)).push
            exact
              { bounds := fun b => by rw [noBounds] at b; cases b
                loan := noLoan
                typed := heapValue_matchesType tyDisj
                monotone := by simp [hSz2]
                privateWorld := fun _ => rfl
                preserved := by rw [modeEq]; exact hOwnFinal
                frame := hFrameFinal
                immutable := fun x cx cellX liveX prot => hStayFinal x cx (Protected.owned backed prot) cellX liveX }
      · simp only [hPos, ↓reduceDIte, Reply.ok.injEq] at hexec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
        have hOwnFinal : Ownership m rt (caller.add (.object (.heap l) : Value .bits32) false) o := by
          refine Maintained.ownership (by rw [roots_shares_add_owned, ← hReqShares]; exact pre.maintained) ?_ pre.global
          refine permissions_of_callerBacked (by rw [roots_shares_add_owned, ← hReqShares]; exact pre.account)
            callerLoansIn ?_
          intro i j op
          obtain ⟨one, zero, unlent, cells⟩ := pre.permissions.openSlot i j op
          exact ⟨by rw [roots_shares_add_owned, ← hReqShares]; exact one, zero,
            fun mem => unlent (callerBorrowSub i mem), cells⟩
        exact
          { bounds := fun b => by rw [noBounds] at b; cases b
            loan := noLoan
            typed := heapValue_matchesType tyDisj
            monotone := Nat.le_refl _
            privateWorld := fun _ => rfl
            preserved := by rw [modeEq]; exact hOwnFinal
            frame := fun _ _ _ => rfl
            immutable := fun _ c cell live _ => ⟨c, cell, live, rfl, id, .inl⟩ }
    | false =>
      simp only [hExcl, Bool.false_eq_true, ite_false] at hexec
      cases hRet : retainsList rt.heap xs.pop.toList with
      | error => rw [hRet] at hexec; cases hexec
      | ok h₁ =>
        rw [hRet] at hexec
        simp only [Spec.alloc, Reply.ok.injEq] at hexec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
        exact shared_alloc_preserves pre closed backed callerBorrowSub hOpenEq
          hArrMem hCell hLive hObj hExcl hReqShares
          (fun u hu => hPopSub u (Array.mem_toList_iff.mp hu)) hNewReach rfl
          hWF_pop hRet modeEq tyDisj noBounds
  | set arr idx val excl =>
    obtain ⟨_, p0, v0, p1, p2, idxV, p3, p4, v4, sz, hz, hv0, hp1, hp2, hp3, hValWord, hv4, hArrRd, hLtSz⟩ :=
      planWrite_set hplan
    obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
    cases hPairEq
    obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
    have hArrMem : Value.object (.heap l) ∈ q.args := by
      have : (p1, Value.object (.heap l)) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hValMem : val ∈ q.args := by
      have : (p3, val) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hReqShares : (requestRoots caller q).shares =
        pay (pay caller.shares val) (.object (.heap l) : Value .bits32) := by
      funext x; rw [eqFold, hz]
      simp only [List.foldl_cons, List.foldl_nil, roots_add_noHeap hv0, roots_add_noHeap hv4, hp1, hp3]
      obtain ⟨hOwnIdx, _⟩ := roots_add_lent_owned (r := caller.add (.object (.heap l)) false) hp2
      change (((caller.add (.object (.heap l)) false).add idxV p2.borrow).add val false).owned.count x = _
      have hAddVal : ∀ (r : Roots), (r.add val false).owned.count x = r.owned.count x + if val.loc? = some x then 1 else 0 := by
        intro r; cases e : val.loc? <;> simp [Roots.add, e, List.count_cons]
      rw [hAddVal, hOwnIdx]
      change (caller.add (.object (.heap l)) false).shares x + _ = _
      rw [roots_shares_add_owned]; simp [pay]; omega
    have hOpenEq : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x := by
      intro x notCl
      have neL : x ≠ l := fun e => notCl (e ▸ closed l (.root hArrMem rfl))
      have neVal : val.loc? ≠ some x := fun pt => notCl (closed x (.root hValMem pt))
      change (requestRoots caller q).shares x = caller.shares x
      rw [hReqShares]; simp only [pay, neVal, ite_false, Nat.add_zero]; simp [Value.loc?, neL.symm]
    have hWF_set : ObjectWF m (.array (xs.set idx val hLtSz)) := by
      have wfOld := (pre.coherent l c hCell hLive).1
      rw [hObj] at wfOld
      intro u hu
      obtain ⟨k, hlt, rfl⟩ := Array.getElem_of_mem hu
      rw [Array.size_set] at hlt
      by_cases eq : idx = k
      · subst eq; simp only [Array.getElem_set_self]; exact hValWord
      · rw [Array.getElem_set_ne (h := eq) (pj := hlt)]; exact wfOld _ (Array.getElem_mem hlt)
    have hNewReach : ∀ u ∈ xs.set idx val hLtSz, ∀ x, pointsTo u x → Reachable rt.heap q.args x := by
      intro u hu x pt
      obtain ⟨k, hlt, rfl⟩ := Array.getElem_of_mem hu
      rw [Array.size_set] at hlt
      by_cases eq : idx = k
      · subst eq; simp only [Array.getElem_set_self] at pt; exact .root hValMem pt
      · rw [Array.getElem_set_ne (h := eq) (pj := hlt)] at pt
        exact .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact Array.getElem_mem hlt) pt
    simp only [execWrite, hCellAt, hLtSz, ↓reduceDIte] at hexec
    cases hExcl : c.exclusive with
    | true =>
      simp only [hExcl, ite_true] at hexec
      let xs' := xs.set idx val hLtSz
      let h₁ := rt.heap.setIfInBounds l { c with object := .array xs' }
      cases hRel : Spec.release h₁ xs[idx] true none with
      | error => rw [hRel] at hexec; cases hexec
      | ok h' =>
        rw [hRel] at hexec
        cases hexec
        have hNotOwnL : ¬ CallerOwned rt.heap o caller l := by
          refine callerOwned_not_exclusive_consumed (m := m) (r_extra := fun x =>
            (if l = x then 1 else 0) + (if val.loc? = some x then 1 else 0)) ?_ hCell hExcl (by simp; omega)
          have eqS : (fun x => caller.shares x + ((if l = x then 1 else 0) + (if val.loc? = some x then 1 else 0))) =
              (requestRoots caller q).shares := by
            funext x; rw [hReqShares]; simp [pay, Value.loc?]; omega
          rw [eqS]; exact pre.account
        have hClL : Closed o l := closed l (.root hArrMem rfl)
        -- Step 1: in-place `Maintained.row` replacing `xs[idx]` with `val`.
        have hRow : RowChange m l c { c with object := .array xs' } o o
            (requestRoots caller q).shares (pay (pay caller.shares (.object (.heap l) : Value .bits32)) xs[idx]) := by
          refine ⟨fun _ _ => rfl, hWF_set, fun x => ?_⟩
          rw [outgoing_array_closed (c := { c with object := .array xs' }) hLive rfl hClL,
            outgoing_array_closed hLive hObj hClL, hReqShares]
          have hs := hits_set (val := val) hLtSz x
          simp only [pay, xs']; omega
        have hPerm0 : (requestRoots caller q).shares =
            pay (pay caller.shares (.object (.heap l) : Value .bits32)) val := by
          funext x; rw [hReqShares]; simp [pay]; omega
        have hAtt : Attaches rt.heap o o l (.array xs') :=
          attaches_exclusive_array_set hLtSz (by rw [← hPerm0]; exact pre.maintained) hCell hExcl hObj hClL
        have hMaint1 : Maintained m h₁ o (pay (pay caller.shares (.object (.heap l) : Value .bits32)) xs[idx]) :=
          pre.maintained.row hCell hExcl hRow hAtt
        -- Step 2: `Spec.release h₁ xs[idx] true none`.
        have hRes1 : Reserved o (pay caller.shares (.object (.heap l) : Value .bits32)) :=
          reserved_of_closed_owned pre (fun x => by
            by_cases cl : Closed o x
            · exact .inl cl
            · right
              have neVal : val.loc? ≠ some x := fun pt => cl (closed x (.root hValMem pt))
              rw [hReqShares]; simp only [pay, neVal, ite_false, Nat.add_zero])
        have hMaintFinal : Maintained m h o (pay caller.shares (.object (.heap l) : Value .bits32)) :=
          hMaint1.release hRes1 hRel
        have hStay1 : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
            ∃ d, h₁[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
              (cx.persistent = true → d.persistent = true) ∧
              (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
          intro x cx ownX cellX liveX
          have neX : l ≠ x := fun e => hNotOwnL (e ▸ ownX)
          exact ⟨cx, by rw [Array.getElem?_setIfInBounds_ne (h := neX), cellX], liveX, rfl, id, .inl⟩
        have hSubOwn : ∀ x, x ∈ caller.owned → 0 < (pay caller.shares (.object (.heap l) : Value .bits32)) x :=
          fun x hx => Nat.add_pos_left (List.count_pos_iff.mpr hx) _
        have hStayFinal : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
            ∃ d, h[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
              (cx.persistent = true → d.persistent = true) ∧
              (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
          intro x cx ownX cellX liveX
          have own1 := callerOwned_preserved_of_untouched hStay1 ownX
          obtain ⟨c₁, cell1, live1, obj1, pers1, froz1⟩ := hStay1 x cx ownX cellX liveX
          obtain ⟨_, stayR⟩ := release_preserves_callerOwned hMaintFinal.account hSubOwn hRel own1
          obtain ⟨d, cell', live', obj', pers', froz'⟩ := stayR c₁ cell1 live1
          refine ⟨d, cell', live', obj'.trans obj1, pers' ∘ pers1, fun f => ?_⟩
          rcases froz1 f with f1 | p1
          · exact froz' f1
          · exact .inr (pers' p1)
        have hFarRel : ∀ x, x < rt.heap.size → ¬ Reachable rt.heap q.args x → ¬ Reachable h₁ #[xs[idx]] x := by
          intro x _ far r1
          have lift : ∀ {y}, Reachable h₁ #[xs[idx]] y → Reachable rt.heap q.args y := by
            intro y ry
            induction ry with
            | root mem pt =>
              have eqU := Array.mem_singleton.mp mem; subst eqU
              exact .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact Array.getElem_mem hLtSz) pt
            | field prev cellK liveK fldK ptK ihR =>
              rename_i k ck u _
              by_cases eqL : l = k
              · subst eqL
                have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
                simp only [h₁, Array.getElem?_setIfInBounds, ltL, ↓reduceIte] at cellK
                cases cellK; exact hNewReach u fldK _ ptK
              · simp only [h₁, Array.getElem?_setIfInBounds_ne (h := eqL)] at cellK
                exact .field ihR cellK liveK fldK ptK
          exact far (lift r1)
        have hFrameFinal : ∀ x, x < rt.heap.size → ¬ Reachable rt.heap q.args x → h[x]? = rt.heap[x]? := by
          intro x lt far
          have neL : l ≠ x := fun e => far (.root hArrMem (by subst e; rfl))
          rw [release_frame hRel (hFarRel x lt far)]
          exact Array.getElem?_setIfInBounds_ne (h := neL)
        have hOwnFinal : Ownership m { rt with heap := h } (caller.add (.object (.heap l) : Value .bits32) false) o := by
          refine Maintained.ownership (by rw [roots_shares_add_owned]; exact hMaintFinal) ?_ ?_
          · refine permissions_of_callerBacked (by rw [roots_shares_add_owned]; exact hMaintFinal.account)
              (fun x hx => (release_preserves_callerOwned hMaintFinal.account hSubOwn hRel
                (callerOwned_preserved_of_untouched hStay1 (callerLoansIn x hx))).1) ?_
            refine open_slots_unchanged_after_owned_op pre hOpenEq callerBorrowSub
              (fun i j op pt => by cases pt; have := hClL j; rw [op] at this; cases this)
              (fun i j op => by
                obtain ⟨_, zero, _, _⟩ := pre.permissions.openSlot i j op
                have z1 := slotCount_set_zero (l := l) (c := c) (obj := .array xs') zero fun u hu pt => by
                  have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this
                exact slotCount_subgraph_zero (Subgraph.release_run hRel) (release_size hRel) z1)
              (fun i j ci op cell => by
                obtain ⟨_, _, old, _⟩ := pre.opened i j op
                have ltI := (Array.getElem?_eq_some_iff.mp old).1
                have farI : ¬ Reachable rt.heap q.args i := fun r => by
                  have := closed i r j; rw [op] at this; cases this
                rw [hFrameFinal i ltI farI] at cell; exact cell)
          · intro p mem k pt
            obtain ⟨ck, hck, hlvk, hpersk⟩ := pre.global p mem k pt
            have neL : l ≠ k := by
              rintro rfl; rw [hCell] at hck; cases hck
              simp [HeapCell.exclusive, hpersk] at hExcl
            exact (Subgraph.release_run hRel).perm k
              ⟨ck, by rwa [Array.getElem?_setIfInBounds_ne (h := neL)], hlvk, hpersk⟩
        exact
          { bounds := fun b => by rw [noBounds] at b; cases b
            loan := noLoan
            typed := heapValue_matchesType tyDisj
            monotone := by rw [release_size hRel]; simp [h₁]
            privateWorld := fun _ => rfl
            preserved := by rw [modeEq]; exact hOwnFinal
            frame := hFrameFinal
            immutable := fun x cx cellX liveX prot => hStayFinal x cx (Protected.owned backed prot) cellX liveX }
    | false =>
      simp only [hExcl, Bool.false_eq_true, ite_false] at hexec
      cases hRet : retainsList rt.heap (xs.toList.eraseIdx idx) with
      | error => rw [hRet] at hexec; cases hexec
      | ok h₁ =>
        rw [hRet] at hexec
        simp only [Spec.alloc, Reply.ok.injEq] at hexec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
        exact shared_alloc_preserves pre closed backed callerBorrowSub hOpenEq
          hArrMem hCell hLive hObj hExcl hReqShares
          (fun u hu => Array.mem_toList_iff.mp (List.mem_of_mem_eraseIdx hu)) hNewReach
          (by
            funext x
            have h1 := hits_set (val := val) hLtSz x
            have h2 := hits_eraseIdx hLtSz x
            simp only [give, pay]; omega)
          hWF_set hRet modeEq tyDisj noBounds
  | swap arr ki kj excl =>
    obtain ⟨rfl, p0, v0, p1, p2, iV, p3, jV, p4, v4, p5, v5, sz, hz, hv0, hp1, hp2, hp3, hv4, hv5, hArrRd, hki, hkj⟩ :=
      planWrite_swap hplan
    obtain ⟨⟨l, c, xs⟩, hCellAt, hPairEq⟩ := Option.map_eq_some_iff.mp hArrRd
    cases hPairEq
    obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some hCellAt
    have hArrMem : Value.object (.heap l) ∈ q.args := by
      have : (p1, Value.object (.heap l)) ∈ q.params.toList.zip q.args.toList := by rw [hz]; simp
      exact Array.mem_toList_iff.mp (List.of_mem_zip this).2
    have hReqShares : (requestRoots caller q).shares =
        pay caller.shares (.object (.heap l) : Value .bits32) := by
      funext x; rw [eqFold, hz]
      simp only [List.foldl_cons, List.foldl_nil, roots_add_noHeap hv0, roots_add_noHeap hv4,
        roots_add_noHeap hv5, hp1]
      obtain ⟨hOwnI, _⟩ := roots_add_lent_owned (r := caller.add (.object (.heap l)) false) hp2
      obtain ⟨hOwnJ, _⟩ := roots_add_lent_owned (r := (caller.add (.object (.heap l)) false).add iV p2.borrow) hp3
      change (((caller.add (.object (.heap l)) false).add iV p2.borrow).add jV p3.borrow).owned.count x = _
      rw [hOwnJ, hOwnI]
      change (caller.add (.object (.heap l)) false).shares x = _
      rw [roots_shares_add_owned]
    have hOpenEq : ∀ x, ¬ Closed o x → (requestRoots caller q).owned.count x = caller.owned.count x := by
      intro x notCl
      have neL : x ≠ l := fun e => notCl (e ▸ closed l (.root hArrMem rfl))
      change (requestRoots caller q).shares x = caller.shares x
      rw [hReqShares]; simp [pay, Value.loc?, neL.symm]
    have hSwapSub : ∀ u ∈ xs.swap ki kj hki hkj, u ∈ xs := by
      intro u hu
      obtain ⟨k, hlt, rfl⟩ := Array.getElem_of_mem hu
      rw [Array.size_swap] at hlt
      rw [Array.getElem_swap]
      split
      · exact Array.getElem_mem hkj
      · split
        · exact Array.getElem_mem hki
        · exact Array.getElem_mem hlt
    have hWF_swap : ObjectWF m (.array (xs.swap ki kj hki hkj)) := by
      have wfOld := (pre.coherent l c hCell hLive).1
      rw [hObj] at wfOld
      exact fun u hu => wfOld u (hSwapSub u hu)
    have hNewReach : ∀ u ∈ xs.swap ki kj hki hkj, ∀ x, pointsTo u x → Reachable rt.heap q.args x :=
      fun u hu x pt => .field (.root hArrMem rfl) hCell hLive (by rw [hObj]; exact hSwapSub u hu) pt
    simp only [execWrite, hCellAt, hki, hkj, ↓reduceDIte] at hexec
    cases hExcl : c.exclusive with
    | true =>
      simp only [hExcl, ite_true, Reply.ok.injEq] at hexec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
      have hNotOwnL : ¬ CallerOwned rt.heap o caller l := by
        refine callerOwned_not_exclusive_consumed (m := m) (r_extra := fun x => if l = x then 1 else 0) ?_ hCell hExcl (by simp)
        have eqS : (fun x => caller.shares x + if l = x then 1 else 0) = (requestRoots caller q).shares := by
          funext x; rw [hReqShares]; simp [pay, Value.loc?]
        rw [eqS]; exact pre.account
      have hClL : Closed o l := closed l (.root hArrMem rfl)
      let xs' := xs.swap ki kj hki hkj
      let h' := rt.heap.setIfInBounds l { c with object := .array xs' }
      have hRow : RowChange m l c { c with object := .array xs' } o o
          (requestRoots caller q).shares (pay caller.shares (.object (.heap l) : Value .bits32)) := by
        refine ⟨fun _ _ => rfl, hWF_swap, fun x => ?_⟩
        rw [outgoing_array_closed (c := { c with object := .array xs' }) hLive rfl hClL,
          outgoing_array_closed hLive hObj hClL, hReqShares]
        simp only [xs', hits_swap hki hkj x]
      have hAtt := attaches_exclusive_array_swap hki hkj pre.maintained hCell hLive hObj hClL
      have hMaintFinal := pre.maintained.row hCell hExcl hRow hAtt
      have hStay : ∀ x cx, CallerOwned rt.heap o caller x → rt.heap[x]? = some cx → cx.live = true →
          ∃ d, h'[x]? = some d ∧ d.live = true ∧ d.object = cx.object ∧
            (cx.persistent = true → d.persistent = true) ∧
            (cx.frozen = true → d.frozen = true ∨ d.persistent = true) := by
        intro x cx ownX cellX liveX
        have neX : l ≠ x := fun e => hNotOwnL (e ▸ ownX)
        exact ⟨cx, by rw [Array.getElem?_setIfInBounds_ne (h := neX), cellX], liveX, rfl, id, .inl⟩
      have hOwnFinal : Ownership m { rt with heap := h' } (caller.add (.object (.heap l) : Value .bits32) false) o := by
        refine Maintained.ownership (by rw [roots_shares_add_owned]; exact hMaintFinal) ?_ ?_
        · refine permissions_of_callerBacked (by rw [roots_shares_add_owned]; exact hMaintFinal.account)
            (fun x hx => callerOwned_preserved_of_untouched hStay (callerLoansIn x hx)) ?_
          refine open_slots_unchanged_after_owned_op pre hOpenEq callerBorrowSub
            (fun i j op pt => by cases pt; have := hClL j; rw [op] at this; cases this)
            (fun i j op => by
              obtain ⟨_, zero, _, _⟩ := pre.permissions.openSlot i j op
              exact slotCount_set_zero (l := l) (c := c) (obj := .array xs') zero fun u hu pt => by
                have := closed i (hNewReach u hu i pt) j; rw [op] at this; cases this)
            (fun i j ci op cell => by
              have neL : l ≠ i := fun e => by have := hClL j; rw [e, op] at this; cases this
              rw [Array.getElem?_setIfInBounds_ne (h := neL)] at cell; exact cell)
        · intro p mem k pt
          obtain ⟨ck, hck, hlvk, hpersk⟩ := pre.global p mem k pt
          have neL : l ≠ k := by
            rintro rfl; rw [hCell] at hck; cases hck
            simp [HeapCell.exclusive, hpersk] at hExcl
          exact ⟨ck, by rwa [Array.getElem?_setIfInBounds_ne (h := neL)], hlvk, hpersk⟩
      exact
        { bounds := fun b => by rw [noBounds] at b; cases b
          loan := noLoan
          typed := heapValue_matchesType tyDisj
          monotone := by simp
          privateWorld := fun _ => rfl
          preserved := by rw [modeEq]; exact hOwnFinal
          frame := fun x _ far => by
            have neL : l ≠ x := fun e => far (.root hArrMem (by subst e; rfl))
            exact Array.getElem?_setIfInBounds_ne (h := neL)
          immutable := fun x cx cellX liveX prot => hStay x cx (Protected.owned backed prot) cellX liveX }
    | false =>
      simp only [hExcl, Bool.false_eq_true, ite_false] at hexec
      cases hRet : retainsList rt.heap xs.toList with
      | error => rw [hRet] at hexec; cases hexec
      | ok h₁ =>
        rw [hRet] at hexec
        simp only [Spec.alloc, Reply.ok.injEq] at hexec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
        exact shared_alloc_preserves pre closed backed callerBorrowSub hOpenEq
          hArrMem hCell hLive hObj hExcl hReqShares
          (fun u hu => Array.mem_toList_iff.mp hu) hNewReach
          (by funext x; simp only [give, hits_swap hki hkj x])
          hWF_swap hRet modeEq tyDisj noBounds

/-! ## 5. Content-only purity (`Same`) -/

private theorem same_writeReader {h k : Heap .bits32} :
    WriteAgreeSame (fun _ => Same h k) (Same h k) (sourceWriteReader h) (sourceWriteReader k) where
  noHeap rel := by cases rel <;> rfl
  array {p v w} rel := by
    simp only [sourceWriteReader]
    cases rel with
    | erased | scalar | tagged => exact .inl ⟨rfl, rfl⟩
    | @heap i j c d hi hj live live' shapes _ =>
      simp only [arrayCellAt, hi, hj, live, live']
      cases ho : c.object <;> cases hp : d.object <;>
        simp only [ho, hp, Contract.shape, reduceCtorEq, HeapObject.array.injEq] at shapes
      all_goals first
        | exact .inl ⟨rfl, rfl⟩
        | (next xs ys =>
            have hSz : ys.size = xs.size := by simpa using (congrArg Array.size shapes).symm
            exact .inr ⟨xs.size, c.exclusive, d.exclusive, rfl, by simp [hSz]⟩)
  nat rel := by simp only [sourceWriteReader, content_same rel]
  usize rel := by simp only [sourceWriteReader, content_same rel]
  isWord rel := by cases rel <;> rfl
  same rel := rel

private theorem same_push_array {h k : Heap .bits32} {xs ys : Array (Value .bits32)}
    (rel : TraceRel (Same h k) xs ys) :
    Same (h.push { object := .array xs }) (k.push { object := .array ys })
      (.object (.heap h.size)) (.object (.heap k.size)) := by
  have lift : ∀ {v w}, Same h k v w → Same (h.push { object := .array xs }) (k.push { object := .array ys }) v w := by
    intro v w s
    exact same_retained s
      (fun {i c} hc => have lt := (Array.getElem?_eq_some_iff.mp hc).1;
        ⟨c, by rw [Array.getElem?_push_lt lt, ← hc, Array.getElem?_eq_getElem lt], rfl, rfl⟩)
      (fun {i c} hc => have lt := (Array.getElem?_eq_some_iff.mp hc).1;
        ⟨c, by rw [Array.getElem?_push_lt lt, ← hc, Array.getElem?_eq_getElem lt], rfl, rfl⟩)
  refine .heap (c := { object := .array xs }) (d := { object := .array ys })
    (by simp) (by simp) rfl rfl ?_ ?_
  · simp only [Contract.shape, HeapObject.array.injEq]
    apply Array.ext
    · simpa using rel.1
    · intro i hi hj; simp
  · intro n v w hv hw
    simp only [HeapObject.fields] at hv hw
    have hi := (Array.getElem?_eq_some_iff.mp hv).1
    have hj := (Array.getElem?_eq_some_iff.mp hw).1
    rw [Array.getElem?_eq_getElem hi] at hv
    rw [Array.getElem?_eq_getElem hj] at hw
    cases hv; cases hw
    exact lift (rel.2 n hi hj)

/-- Unconditional purity (`Same`-preservation) for `Array.mkEmpty` and
`Array.emptyWithCapacity`. -/
theorem arrayAlloc_pure (q : Request .bits32) (ys : Array (Value .bits32)) (h k : Heap .bits32)
    (w z : Nat) (related : TraceRel (Same h k) q.args ys) :
    match arrayAllocMeaning q h w, arrayAllocMeaning { q with args := ys } k z with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = w ∧ z' = z
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  unfold arrayAllocMeaning
  cases ha : isArrayAlloc q.name with
  | false => rfl
  | true =>
    simp only [ite_true, arrayWriteMeaning]
    cases fine : admitsWrite q.resultMode q.result with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases hop : writeOp q.name with
      | none => rfl
      | some op =>
        simp only [Option.bind_some]
        have both := planWrite_agree_same (ag := same_writeReader (h := h) (k := k)) op
          (pairs_of q.params.toList related)
        generalize hp1 : planWrite (sourceWriteReader h) op (q.params.toList.zip q.args.toList) = px at both
        generalize hp2 : planWrite (sourceWriteReader k) op (q.params.toList.zip ys.toList) = py at both
        have onlyAlloc := (isArrayAlloc_op hop).mp ha
        cases both with
        | none => rfl
        | alloc cap =>
          simp only [execWrite, Spec.alloc]
          exact ⟨same_push_array (xs := #[]) (ys := #[]) ⟨rfl, fun _ hi _ => by simp at hi⟩, trivial, trivial, trivial⟩
        | push => rcases onlyAlloc with rfl | rfl <;> exact nomatch (planWrite_push hp1).1
        | pop => rcases onlyAlloc with rfl | rfl <;> exact nomatch (planWrite_pop hp1).1
        | set => rcases onlyAlloc with rfl | rfl <;> rcases (planWrite_set hp1).1 with h | h <;> cases h
        | swap => rcases onlyAlloc with rfl | rfl <;> exact nomatch (planWrite_swap hp1).1

private theorem reachable_live_of_ownership {m : Spec.Module} {rt : Runtime .bits32} {r : Roots}
    {o : OpenSlots} (own : Ownership m rt r o) {v : Value .bits32}
    (rootLive : ∀ l, pointsTo v l → LiveAt rt.heap l)
    (closedV : ∀ l, Reachable rt.heap #[v] l → Closed o l) :
    ∀ x, Reachable rt.heap #[v] x → LiveAt rt.heap x := by
  intro x rx
  induction rx with
  | root mem pt =>
    have eq := Array.mem_singleton.mp mem; subst eq
    exact rootLive _ pt
  | field prev cell live fld pt _ =>
    obtain ⟨j, lt, eq⟩ := Array.getElem_of_mem fld
    obtain ⟨rank, edges⟩ := own.graph
    obtain ⟨d, hd, hld, _, _⟩ := edges _ _ j _ _ cell live
      (by rw [Array.getElem?_eq_getElem lt, eq]) (closedV _ prev j) pt
    exact ⟨d, hd, hld⟩

private theorem reachable_closed_of_no_open_in_res {m : Spec.Module} {rt : Runtime .bits32}
    {r : Roots} {o : OpenSlots} (own : Ownership m rt r o) {v : Value .bits32}
    (rootClosed : ∀ l, pointsTo v l → Closed o l) :
    ∀ x, Reachable rt.heap #[v] x → Closed o x := by
  intro x rx
  induction rx with
  | root mem pt =>
    have eq := Array.mem_singleton.mp mem; subst eq
    exact rootClosed _ pt
  | field prev cell live fld pt ih =>
    obtain ⟨j, lt, eq⟩ := Array.getElem_of_mem fld
    exact own.edgeClosed _ (edge_count cell live (by rw [Array.getElem?_eq_getElem lt, eq]) (ih j) pt)

/-- Transport `Same h k a b` to `Same h' k' a b` whenever all cells reachable
from `a` in `h'` (and `b` in `k'`) stay live and keep their `object` from `h`
(and `k`). -/
private theorem same_lift_reachable {h k h' k' : Heap .bits32} {a b : Value .bits32}
    (s : Same h k a b)
    (keep₁ : ∀ x, Reachable h' #[a] x → ∃ c c', h[x]? = some c ∧ h'[x]? = some c' ∧ c'.live = true ∧ c'.object = c.object)
    (keep₂ : ∀ y, Reachable k' #[b] y → ∃ d d', k[y]? = some d ∧ k'[y]? = some d' ∧ d'.live = true ∧ d'.object = d.object) :
    Same h' k' a b := by
  induction s with
  | erased => exact .erased
  | scalar x => exact .scalar x
  | tagged n p q => exact .tagged n p q
  | @heap i j c d hi hj _ _ shapes flds ih =>
    obtain ⟨c₀, c', hc₀, hc', hlv', hobj'⟩ := keep₁ i (.root (Array.mem_singleton.mpr rfl) rfl)
    rw [hi] at hc₀; cases hc₀
    obtain ⟨d₀, d', hd₀, hd', hlv₂', hobj₂'⟩ := keep₂ j (.root (Array.mem_singleton.mpr rfl) rfl)
    rw [hj] at hd₀; cases hd₀
    refine .heap hc' hd' hlv' hlv₂' (by rw [hobj', hobj₂']; exact shapes) fun n v w hv hw => ?_
    have hv₀ : c.object.fields[n]? = some v := by rwa [hobj'] at hv
    have hw₀ : d.object.fields[n]? = some w := by rwa [hobj₂'] at hw
    refine ih n v w hv₀ hw₀ (fun x rx => keep₁ x ?_) (fun y ry => keep₂ y ?_)
    · induction rx with
      | root mem pt =>
        have eq := Array.mem_singleton.mp mem; subst eq
        exact .field (.root (Array.mem_singleton.mpr rfl) rfl) hc' hlv' (Array.mem_of_getElem? hv) pt
      | field _ cellK liveK fldK ptK ihR => exact .field ihR cellK liveK fldK ptK
    · induction ry with
      | root mem pt =>
        have eq := Array.mem_singleton.mp mem; subst eq
        exact .field (.root (Array.mem_singleton.mpr rfl) rfl) hd' hlv₂' (Array.mem_of_getElem? hw) pt
      | field _ cellK liveK fldK ptK ihR => exact .field ihR cellK liveK fldK ptK

private theorem reachable_elem_from_array {h : Heap .bits32} {l : Location} {c : HeapCell .bits32}
    {xs : Array (Value .bits32)} {u : Value .bits32}
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs) (mem : u ∈ xs)
    {x : Location} (rx : Reachable h #[u] x) : Reachable h #[.object (.heap l)] x := by
  induction rx with
  | root m pt =>
    have eq := Array.mem_singleton.mp m; subst eq
    exact .field (.root (Array.mem_singleton.mpr rfl) rfl) cell live (by rw [obj]; exact mem) pt
  | field _ cellK liveK fldK ptK ih => exact .field ih cellK liveK fldK ptK

private theorem arrayWrite_result_elems_subgraph {m : Spec.Module} {rt : Runtime .bits32}
    {caller : Roots} {q : Request .bits32} {o : OpenSlots} {v : Value .bits32} {h' : Heap .bits32}
    (post : LeafPost m rt caller q o v h' rt.world none)
    {lRes : Location} {cRes : HeapCell .bits32} {xsRes : Array (Value .bits32)}
    (hCellRes : h'[lRes]? = some cRes) (hLiveRes : cRes.live = true) (hObjRes : cRes.object = .array xsRes)
    (hBackElem : ∀ x c', h'[x]? = some c' → c'.live = true → x ≠ lRes →
      ∃ c, rt.heap[x]? = some c ∧ c.live = true ∧ c'.object = c.object)
    (hRootClosed : Closed o lRes) :
    ∀ u ∈ xsRes, ∀ x, Reachable h' #[u] x →
      ∃ c c', rt.heap[x]? = some c ∧ h'[x]? = some c' ∧ c'.live = true ∧ c'.object = c.object := by
  intro u hu x rx
  have ownPost := post.preserved
  have hResLive : LiveAt h' lRes := ⟨cRes, hCellRes, hLiveRes⟩
  have hClosedAll : ∀ y, Reachable h' #[.object (.heap lRes)] y → Closed o y :=
    reachable_closed_of_no_open_in_res ownPost (fun l pt => by cases pt; exact hRootClosed)
  have hLiveAll : ∀ y, Reachable h' #[.object (.heap lRes)] y → LiveAt h' y :=
    reachable_live_of_ownership ownPost (fun l pt => by cases pt; exact hResLive) hClosedAll
  have rxFromRes := reachable_elem_from_array hCellRes hLiveRes hObjRes hu rx
  obtain ⟨c', hc', hlv'⟩ := hLiveAll x rxFromRes
  obtain ⟨rank, edges⟩ := ownPost.graph
  have hStrict : ∀ y, Reachable h' #[u] y → rank y < rank lRes := by
    intro y ry
    induction ry with
    | root m pt =>
      have hEq : _ = u := Array.mem_singleton.mp m
      rw [hEq] at pt
      obtain ⟨j, lt, eqj⟩ := Array.getElem_of_mem hu
      obtain ⟨_, _, _, ltR, _⟩ := edges lRes cRes j u _ hCellRes hLiveRes
        (by rw [hObjRes]; simp only [HeapObject.fields]; rw [Array.getElem?_eq_getElem lt, eqj]) (hRootClosed j) pt
      exact ltR
    | field prev cellK liveK fldK ptK ih =>
      obtain ⟨j, lt, eqj⟩ := Array.getElem_of_mem fldK
      have clK := hClosedAll _ (reachable_elem_from_array hCellRes hLiveRes hObjRes hu prev) j
      obtain ⟨_, _, _, ltStep, _⟩ := edges _ _ j _ _ cellK liveK (by rw [Array.getElem?_eq_getElem lt, eqj]) clK ptK
      omega
  have xNe : x ≠ lRes := fun e => Nat.lt_irrefl _ (e ▸ hStrict x rx)
  obtain ⟨c, hc, _, hobj⟩ := hBackElem x c' hc' hlv' xNe
  exact ⟨c, c', hc, hc', hlv', hobj⟩

private theorem execWrite_shape {h h' : Heap .bits32} {w w' : Nat} {v : Value .bits32} {r : Option String}
    {plan : WritePlan (Value .bits32)} (ok : execWrite h w plan = .ok v h' w' r)
    (resLive : ∀ l, v = .object (.heap l) → LiveAt h' l) :
    w' = w ∧ r = none ∧
    ∃ lRes cRes xsRes, v = .object (.heap lRes) ∧ h'[lRes]? = some cRes ∧ cRes.live = true ∧
      cRes.object = .array xsRes ∧
      (∀ x c', h'[x]? = some c' → c'.live = true → x ≠ lRes →
        ∃ c, h[x]? = some c ∧ c.live = true ∧ c'.object = c.object) ∧
      (lRes = h.size ∨ ∃ l, lRes = l ∧ match plan with
        | .alloc _ => False
        | .push arr _ _ | .pop arr _ _ | .set arr _ _ _ | .swap arr _ _ _ => arr = .object (.heap l)) ∧
      match plan with
      | .alloc _ => xsRes = #[]
      | .push arr val _ => ∃ l c xs, arrayCellAt h arr = some (l, c, xs) ∧ xsRes = xs.push val
      | .pop arr _ _ => ∃ l c xs, arrayCellAt h arr = some (l, c, xs) ∧ xsRes = xs.pop
      | .set arr idx val _ => ∃ l c xs, arrayCellAt h arr = some (l, c, xs) ∧ ∃ hLt : idx < xs.size, xsRes = xs.set idx val hLt
      | .swap arr ki kj _ => ∃ l c xs, arrayCellAt h arr = some (l, c, xs) ∧ ∃ (hi : ki < xs.size) (hj : kj < xs.size), xsRes = xs.swap ki kj hi hj := by
  have sgRetains : ∀ (vs : List (Value .bits32)) (hA hB : Heap .bits32),
      retainsList hA vs = .ok hB → Subgraph hA hB := by
    intro vs
    induction vs with
    | nil => intro _ _ e; cases e; exact .refl _
    | cons u us ih =>
      intro hA hB e
      simp only [retainsList, bind, Except.bind] at e
      cases step : retains hA u with
      | error => rw [step] at e; cases e
      | ok mid => rw [step] at e; exact (Subgraph.retain_run step).trans (ih mid hB e)
  have sgConsume : ∀ (hA : Heap .bits32) (l : Location), Subgraph hA (consumeSharedCell hA l) := by
    intro hA l
    unfold consumeSharedCell
    cases hl : hA[l]? with
    | none => exact .refl _
    | some cl =>
      dsimp only
      split
      · exact .refl _
      · next notG =>
        have hLive : cl.live = true := by
          cases hcl : cl.live <;> simp [hcl] at notG ⊢
        exact Subgraph.set hl hLive (fun p => by simp [p, hLive]) (fun _ => ⟨rfl, rfl⟩)
  have backPush : ∀ {hA hB : Heap .bits32} {obj : HeapObject .bits32},
      Subgraph hA hB →
      ∀ x c', (hB.push { object := obj })[x]? = some c' → c'.live = true → x ≠ hB.size →
      ∃ c, hA[x]? = some c ∧ c.live = true ∧ c'.object = c.object := by
    intro hA hB obj sg x c' hc' hlv' ne
    have lt : x < hB.size := by
      have := (Array.getElem?_eq_some_iff.mp hc').1; rw [Array.size_push] at this; omega
    rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at hc'
    obtain ⟨c, hc, hlv, hobj, _⟩ := sg.back x c' hc' hlv'
    exact ⟨c, hc, hlv, hobj⟩
  cases plan with
  | alloc cap =>
    simp only [execWrite, Spec.alloc, Reply.ok.injEq] at ok
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
    exact ⟨rfl, rfl, h.size, { object := .array #[] }, #[], rfl, by simp, rfl, rfl,
      backPush (.refl h), .inl rfl, rfl⟩
  | push arr val excl =>
    cases ca : arrayCellAt h arr with
    | none => simp [execWrite, ca] at ok
    | some p =>
      rcases p with ⟨l, c, xs⟩
      obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some ca
      cases excl with
      | true =>
        simp only [execWrite, ca, ↓reduceIte, Spec.alloc, Reply.ok.injEq] at ok
        obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
        refine ⟨rfl, rfl, _, { object := .array (xs.push val) }, xs.push val, rfl, Array.getElem?_push_size, rfl, rfl, ?_,
          .inl Array.size_setIfInBounds, l, c, xs, ca, rfl⟩
        intro x c' hc' hlv' ne
        have lt : x < (h.setIfInBounds l { c with live := false, rc := 0 }).size := by
          have hlt := (Array.getElem?_eq_some_iff.mp hc').1
          rw [Array.size_push] at hlt
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ne
        rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at hc'
        by_cases eq : l = x
        · subst eq
          have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
          rw [Array.getElem?_setIfInBounds, ite_eq_left ltL] at hc'
          simp only [↓reduceIte] at hc'
          cases hc'; cases hlv'
        · rw [Array.getElem?_setIfInBounds_ne (h := eq)] at hc'
          exact ⟨c', hc', hlv', rfl⟩
      | false =>
        simp only [execWrite, ca, Bool.false_eq_true, ↓reduceIte] at ok
        cases hRet : retainsList h xs.toList with
        | error => rw [hRet] at ok; cases ok
        | ok h₁ =>
          rw [hRet] at ok; simp only [Spec.alloc, Reply.ok.injEq] at ok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
          exact ⟨rfl, rfl, _, { object := .array (xs.push val) }, xs.push val, rfl, Array.getElem?_push_size, rfl, rfl,
            backPush ((sgRetains _ _ _ hRet).trans (sgConsume h₁ l)),
            .inl ((consumeSharedCell_size h₁ l).trans (retainsList_size hRet)), l, c, xs, ca, rfl⟩
  | pop arr sz excl =>
    simp only [execWrite] at ok
    cases ca : arrayCellAt h arr with
    | none => rw [ca] at ok; cases ok
    | some p =>
      rcases p with ⟨l, c, xs⟩
      rw [ca] at ok
      obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some ca
      cases excl with
      | true =>
        simp only [ite_true] at ok
        by_cases hPos : 0 < xs.size
        · simp only [hPos, ↓reduceDIte] at ok
          let h₁ := h.setIfInBounds l { c with object := .array xs.pop }
          cases hRel : Spec.release h₁ xs[xs.size - 1] true none with
          | error => rw [hRel] at ok; cases ok
          | ok h₂ =>
            rw [hRel] at ok; dsimp only at ok
            cases hL2 : Spec.live h₂ l with
            | error => rw [hL2] at ok; cases ok
            | ok c₂ =>
              rw [hL2] at ok; dsimp only at ok
              simp only [Spec.alloc, Reply.ok.injEq] at ok
              obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
              have sgRel := Subgraph.release_run hRel
              have hSz2 : h₂.size = h.size := (release_size hRel).trans Array.size_setIfInBounds
              have hSz3 : (h₂.setIfInBounds l { c₂ with live := false, rc := 0 }).size = h.size :=
                Array.size_setIfInBounds.trans hSz2
              refine ⟨rfl, rfl, _, { object := .array xs.pop }, xs.pop, rfl, Array.getElem?_push_size, rfl, rfl, ?_,
                .inl hSz3, l, c, xs, ca, rfl⟩
              intro x c' hc' hlv' ne
              have lt : x < (h₂.setIfInBounds l { c₂ with live := false, rc := 0 }).size := by
                have hlt := (Array.getElem?_eq_some_iff.mp hc').1
                rw [Array.size_push] at hlt
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) ne
              rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at hc'
              by_cases eq : l = x
              · subst eq
                have ltL : l < h₂.size := hSz2 ▸ (Array.getElem?_eq_some_iff.mp hCell).1
                rw [Array.getElem?_setIfInBounds, ite_eq_left ltL] at hc'
                simp only [↓reduceIte] at hc'; cases hc'; cases hlv'
              · rw [Array.getElem?_setIfInBounds_ne (h := eq)] at hc'
                obtain ⟨c1x, hc1x, hlv1x, hobjx, _⟩ := sgRel.back x c' hc' hlv'
                simp only [h₁, Array.getElem?_setIfInBounds_ne (h := eq)] at hc1x
                exact ⟨c1x, hc1x, hlv1x, hobjx⟩
        · simp only [hPos, ↓reduceDIte, Reply.ok.injEq] at ok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
          have hEmpty : xs.pop = xs := by
            have : xs.size = 0 := by omega
            apply Array.ext
            · simp [this]
            · intro i hi; simp [this] at hi
          exact ⟨rfl, rfl, l, c, xs, rfl, hCell, hLive, hObj, fun x c' hc' hlv' _ => ⟨c', hc', hlv', rfl⟩,
            .inr ⟨l, rfl, rfl⟩, l, c, xs, ca, hEmpty.symm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at ok
        cases hRet : retainsList h xs.pop.toList with
        | error => rw [hRet] at ok; cases ok
        | ok h₁ =>
          rw [hRet] at ok; simp only [Spec.alloc, Reply.ok.injEq] at ok
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
          exact ⟨rfl, rfl, _, { object := .array xs.pop }, xs.pop, rfl, by simp, rfl, rfl,
            backPush ((sgRetains _ _ _ hRet).trans (sgConsume h₁ l)),
            .inl ((consumeSharedCell_size h₁ l).trans (retainsList_size hRet)), l, c, xs, ca, rfl⟩
  | set arr idx val excl =>
    simp only [execWrite] at ok
    cases ca : arrayCellAt h arr with
    | none => rw [ca] at ok; cases ok
    | some p =>
      rcases p with ⟨l, c, xs⟩
      rw [ca] at ok
      obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some ca
      by_cases hLt : idx < xs.size
      · simp only [hLt, ↓reduceDIte] at ok
        cases excl with
        | true =>
          simp only [ite_true] at ok
          let h₁ := h.setIfInBounds l { c with object := .array (xs.set idx val hLt) }
          cases hRel : Spec.release h₁ xs[idx] true none with
          | error => rw [hRel] at ok; cases ok
          | ok hRes =>
            rw [hRel] at ok; cases ok
            have sgRel := Subgraph.release_run hRel
            obtain ⟨cRes, hcRes, hlvRes⟩ := resLive l rfl
            obtain ⟨c1, hc1, _, hobjRes, _⟩ := sgRel.back l cRes hcRes hlvRes
            simp only [h₁, Array.getElem?_setIfInBounds, ite_eq_left (Array.getElem?_eq_some_iff.mp hCell).1] at hc1
            cases hc1
            refine ⟨rfl, rfl, l, cRes, xs.set idx val hLt, rfl, hcRes, hlvRes, hobjRes, ?_,
              .inr ⟨l, rfl, rfl⟩, l, c, xs, ca, hLt, rfl⟩
            intro x c' hc' hlv' ne
            obtain ⟨c1x, hc1x, hlv1x, hobjx, _⟩ := sgRel.back x c' hc' hlv'
            simp only [h₁, Array.getElem?_setIfInBounds_ne (h := ne.symm)] at hc1x
            exact ⟨c1x, hc1x, hlv1x, hobjx⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at ok
          cases hRet : retainsList h (xs.toList.eraseIdx idx) with
          | error => rw [hRet] at ok; cases ok
          | ok h₁ =>
            rw [hRet] at ok; simp only [Spec.alloc, Reply.ok.injEq] at ok
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
            exact ⟨rfl, rfl, _, { object := .array (xs.set idx val hLt) }, xs.set idx val hLt,
              rfl, by simp, rfl, rfl, backPush ((sgRetains _ _ _ hRet).trans (sgConsume h₁ l)),
              .inl ((consumeSharedCell_size h₁ l).trans (retainsList_size hRet)), l, c, xs, ca, hLt, rfl⟩
      · simp only [hLt, ↓reduceDIte] at ok; cases ok
  | swap arr ki kj excl =>
    simp only [execWrite] at ok
    cases ca : arrayCellAt h arr with
    | none => rw [ca] at ok; cases ok
    | some p =>
      rcases p with ⟨l, c, xs⟩
      rw [ca] at ok
      obtain ⟨rfl, hCell, hLive, hObj⟩ := arrayCellAt_some ca
      by_cases hki : ki < xs.size
      · by_cases hkj : kj < xs.size
        · simp only [hki, hkj, ↓reduceDIte] at ok
          cases excl with
          | true =>
            simp only [ite_true, Reply.ok.injEq] at ok
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
            have ltL := (Array.getElem?_eq_some_iff.mp hCell).1
            exact ⟨rfl, rfl, l, { c with object := .array (xs.swap ki kj hki hkj) }, xs.swap ki kj hki hkj,
              rfl, by simp [ltL], hLive, rfl,
              fun x c' hc' hlv' ne => ⟨c', by rwa [Array.getElem?_setIfInBounds_ne (h := ne.symm)] at hc', hlv', rfl⟩,
              .inr ⟨l, rfl, rfl⟩, l, c, xs, ca, hki, hkj, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false] at ok
            cases hRet : retainsList h xs.toList with
            | error => rw [hRet] at ok; cases ok
            | ok h₁ =>
              rw [hRet] at ok; simp only [Spec.alloc, Reply.ok.injEq] at ok
              obtain ⟨rfl, rfl, rfl, rfl⟩ := ok
              exact ⟨rfl, rfl, _, { object := .array (xs.swap ki kj hki hkj) }, xs.swap ki kj hki hkj,
                rfl, by simp, rfl, rfl, backPush ((sgRetains _ _ _ hRet).trans (sgConsume h₁ l)),
                .inl ((consumeSharedCell_size h₁ l).trans (retainsList_size hRet)), l, c, xs, ca, hki, hkj, rfl⟩
        · simp only [hki, hkj, ↓reduceDIte] at ok; cases ok
      · simp only [hki, ↓reduceDIte] at ok; cases ok

/-- Content-only purity for ALL 7 array write ops on well-owned (`Ownership`)
heaps where both sides satisfy `CallerBacked`. -/
theorem arrayWrite_pure_owned {m : Spec.Module} {rt₁ rt₂ : Runtime .bits32}
    {caller₁ caller₂ : Roots} {q : Request .bits32} {ys : Array (Value .bits32)}
    {o₁ o₂ : OpenSlots}
    (wf₁ : q.wellFormed m) (wf₂ : { q with args := ys }.wellFormed m)
    (pre₁ : Ownership m rt₁ (requestRoots caller₁ q) o₁)
    (pre₂ : Ownership m rt₂ (requestRoots caller₂ { q with args := ys }) o₂)
    (cl₁ : ∀ l, Reachable rt₁.heap q.args l → Closed o₁ l)
    (cl₂ : ∀ l, Reachable rt₂.heap ys l → Closed o₂ l)
    (bk₁ : CallerBacked rt₁.heap o₁ caller₁ q)
    (bk₂ : CallerBacked rt₂.heap o₂ caller₂ { q with args := ys })
    (related : TraceRel (Same rt₁.heap rt₂.heap) q.args ys)
    {v u : Value .bits32} {h' k' : Heap .bits32} {w' z' : Nat} {r s : Option String}
    (ok₁ : arrayWriteMeaning q rt₁.heap rt₁.world = .ok v h' w' r)
    (ok₂ : arrayWriteMeaning { q with args := ys } rt₂.heap rt₂.world = .ok u k' z' s) :
    Same h' k' v u ∧ r = s ∧ w' = rt₁.world ∧ z' = rt₂.world := by
  have post₁ := arrayWrite_preserves m rt₁ caller₁ q o₁ wf₁ pre₁ cl₁ bk₁ v h' w' r ok₁
  have post₂ := arrayWrite_preserves m rt₂ caller₂ { q with args := ys } o₂ wf₂ pre₂ cl₂ bk₂ u k' z' s ok₂
  obtain ⟨fine, op₁, plan₁, hop₁, hplan₁, hexec₁⟩ := arrayWriteMeaning_ok ok₁
  obtain ⟨_, op₂, plan₂, hop₂, hplan₂, hexec₂⟩ := arrayWriteMeaning_ok ok₂
  have opEq : op₁ = op₂ := Option.some.inj (hop₁.symm.trans hop₂)
  subst opEq
  have resLive₁ : ∀ l, v = .object (.heap l) → LiveAt h' l := fun l hv =>
    post₁.preserved.rootsLive l (Roots.add_live (by simp [hv, pointsTo, Value.loc?]))
  have resLive₂ : ∀ l, u = .object (.heap l) → LiveAt k' l := fun l hu =>
    post₂.preserved.rootsLive l (Roots.add_live (by simp [hu, pointsTo, Value.loc?]))
  obtain ⟨rfl, rfl, l₁, c₁, xs₁, rfl, hc₁, hlv₁, hobj₁, hback₁, hloc₁, hdesc₁⟩ := execWrite_shape hexec₁ resLive₁
  obtain ⟨rfl, rfl, l₂, c₂, xs₂, rfl, hc₂, hlv₂, hobj₂, hback₂, hloc₂, hdesc₂⟩ := execWrite_shape hexec₂ resLive₂
  have hClosed₁ : Closed o₁ l₁ := by
    rcases hloc₁ with rfl | ⟨l, rfl, hArr⟩
    · exact open_slots_closed_at_new pre₁
    · cases plan₁ with
      | alloc => exact hArr.elim
      | push arr _ _ =>
        obtain ⟨_, _, _, p1, _, _, hz, _⟩ := planWrite_push hplan₁
        have mem : arr ∈ q.args := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₁ l₁ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | pop arr _ _ =>
        obtain ⟨_, _, _, p1, hz, _⟩ := planWrite_pop hplan₁
        have mem : arr ∈ q.args := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₁ l₁ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | set arr _ _ _ =>
        obtain ⟨_, _, _, p1, _, _, _, _, _, _, hz, _⟩ := planWrite_set hplan₁
        have mem : arr ∈ q.args := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₁ l₁ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | swap arr _ _ _ =>
        obtain ⟨_, _, _, p1, _, _, _, _, _, _, _, _, _, hz, _⟩ := planWrite_swap hplan₁
        have mem : arr ∈ q.args := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₁ l₁ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
  have hClosed₂ : Closed o₂ l₂ := by
    rcases hloc₂ with rfl | ⟨l, rfl, hArr⟩
    · exact open_slots_closed_at_new pre₂
    · cases plan₂ with
      | alloc => exact hArr.elim
      | push arr _ _ =>
        obtain ⟨_, _, _, p1, _, _, hz, _⟩ := planWrite_push hplan₂
        have mem : arr ∈ ys := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₂ l₂ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | pop arr _ _ =>
        obtain ⟨_, _, _, p1, hz, _⟩ := planWrite_pop hplan₂
        have mem : arr ∈ ys := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₂ l₂ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | set arr _ _ _ =>
        obtain ⟨_, _, _, p1, _, _, _, _, _, _, hz, _⟩ := planWrite_set hplan₂
        have mem : arr ∈ ys := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₂ l₂ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
      | swap arr _ _ _ =>
        obtain ⟨_, _, _, p1, _, _, _, _, _, _, _, _, _, hz, _⟩ := planWrite_swap hplan₂
        have mem : arr ∈ ys := Array.mem_toList_iff.mp (List.of_mem_zip (a := p1) (by rw [hz]; simp)).2
        exact cl₂ l₂ (.root mem (by simp [hArr, pointsTo, Value.loc?]))
  have hKeep₁ := arrayWrite_result_elems_subgraph post₁ hc₁ hlv₁ hobj₁ hback₁ hClosed₁
  have hKeep₂ := arrayWrite_result_elems_subgraph post₂ hc₂ hlv₂ hobj₂ hback₂ hClosed₂
  -- Show `TraceRel (Same rt₁.heap rt₂.heap) xs₁ xs₂`, then lift to `Same h' k'`.
  have hElems : TraceRel (Same rt₁.heap rt₂.heap) xs₁ xs₂ := by
    have both := planWrite_agree_same (ag := same_writeReader (h := rt₁.heap) (k := rt₂.heap)) op₁
      (pairs_of q.params.toList related)
    rw [hplan₁, hplan₂] at both
    have arrElems : ∀ {a b : Value .bits32} {la lb ca cb xsa xsb},
        Same rt₁.heap rt₂.heap a b →
        arrayCellAt rt₁.heap a = some (la, ca, xsa) →
        arrayCellAt rt₂.heap b = some (lb, cb, xsb) →
        TraceRel (Same rt₁.heap rt₂.heap) xsa xsb := by
      intro a b la lb ca cb xsa xsb sAB caA cbB
      obtain ⟨rfl, ha, _, hoa⟩ := arrayCellAt_some caA
      obtain ⟨rfl, hb, _, hob⟩ := arrayCellAt_some cbB
      cases sAB with
      | heap hi hj _ _ shapes flds =>
        rw [ha] at hi; cases hi; rw [hb] at hj; cases hj
        simp only [hoa, hob, Contract.shape, HeapObject.array.injEq] at shapes
        refine ⟨by simpa using congrArg Array.size shapes, fun i hi' hj' =>
          flds i xsa[i] xsb[i] (by rw [hoa]; exact Array.getElem?_eq_getElem hi')
            (by rw [hob]; exact Array.getElem?_eq_getElem hj')⟩
    cases both with
    | alloc =>
      rw [hdesc₁, hdesc₂]; exact ⟨rfl, fun i hi => by simp at hi⟩
    | push _ _ sAB sVW =>
      obtain ⟨_, _, _, caA, rfl⟩ := hdesc₁
      obtain ⟨_, _, _, cbB, rfl⟩ := hdesc₂
      exact traceRel_push (arrElems sAB caA cbB) sVW
    | pop _ _ _ sAB =>
      obtain ⟨_, _, _, caA, rfl⟩ := hdesc₁
      obtain ⟨_, _, _, cbB, rfl⟩ := hdesc₂
      exact traceRel_pop (arrElems sAB caA cbB)
    | set _ _ _ sAB sVW =>
      obtain ⟨_, _, _, caA, hlt₁, rfl⟩ := hdesc₁
      obtain ⟨_, _, _, cbB, hlt₂, rfl⟩ := hdesc₂
      exact traceRel_set (arrElems sAB caA cbB) sVW hlt₁ hlt₂
    | swap _ _ _ _ sAB =>
      obtain ⟨_, _, _, caA, hi₁, hj₁, rfl⟩ := hdesc₁
      obtain ⟨_, _, _, cbB, hi₂, hj₂, rfl⟩ := hdesc₂
      exact traceRel_swap (arrElems sAB caA cbB) hi₁ hj₁ hi₂ hj₂
  refine ⟨.heap hc₁ hc₂ hlv₁ hlv₂ ?_ ?_, rfl, rfl, rfl⟩
  · rw [hobj₁, hobj₂]
    simp only [Contract.shape, HeapObject.array.injEq]
    apply Array.ext
    · simpa using hElems.1
    · intro i hi hj; simp
  · intro n x y hx hy
    rw [hobj₁] at hx; rw [hobj₂] at hy
    simp only [HeapObject.fields] at hx hy
    have hi := (Array.getElem?_eq_some_iff.mp hx).1
    have hj := (Array.getElem?_eq_some_iff.mp hy).1
    rw [Array.getElem?_eq_getElem hi] at hx; cases hx
    rw [Array.getElem?_eq_getElem hj] at hy; cases hy
    exact same_lift_reachable (hElems.2 n hi hj)
      (hKeep₁ xs₁[n] (Array.getElem_mem hi)) (hKeep₂ xs₂[n] (Array.getElem_mem hj))

/-- A plan for a push into an owned heap cannot fail. An array has no
open fields, so ownership supplies all the live references the copy retains. -/
private theorem pushPlan_ok {m : Spec.Module} {rt : Runtime .bits32}
    {r : Roots} {o : OpenSlots} {zs : List (Spec.Param × Value .bits32)}
    {plan : WritePlan (Value .bits32)} (own : Ownership m rt r o)
    (planned : planWrite (sourceWriteReader rt.heap) .push zs = some plan) :
    ∃ v h', execWrite rt.heap rt.world plan = .ok v h' rt.world none := by
  obtain ⟨a, val, ex, rfl⟩ := planWrite_of_push planned
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rd⟩ := planWrite_push planned
  obtain ⟨⟨l, c, xs⟩, at_, _⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨_, cell, live, obj⟩ := arrayCellAt_some at_
  apply execWrite_push_ok rt.world val ex at_
  have valid := (own.coherent l c cell live).1
  rw [obj] at valid
  intro u mem
  refine ⟨valid u mem, fun x points => ?_⟩
  obtain ⟨i, lt, rfl⟩ := Array.getElem_of_mem mem
  have closed : o l i = false := by
    apply Bool.eq_false_iff.mpr
    intro open_
    obtain ⟨d, _, found, _, _, _, ctor, _⟩ := own.opened l i open_
    cases cell.symm.trans found
    cases obj.symm.trans ctor
  obtain ⟨_, graph⟩ := own.graph
  obtain ⟨d, atD, alive, _⟩ := graph l c i xs[i] x cell live
    (by rw [obj]; exact Array.getElem?_eq_getElem lt) closed points
  exact ⟨d, atD, alive⟩

/-- Different sharing can change the array plan. On call states it cannot
change either the answer or whether the primitive refuses the request. -/
theorem arrayWrite_pure_push {m : Spec.Module} {rt rt' : Runtime .bits32}
    {caller caller' : Roots} {q : Request .bits32} {ys : Array (Value .bits32)}
    {o o' : OpenSlots} (name : q.name = ``Array.push)
    (wf : q.wellFormed m) (wf' : { q with args := ys }.wellFormed m)
    (call : CallState m rt caller q o) (call' : CallState m rt' caller' { q with args := ys } o')
    (rel : TraceRel (Same rt.heap rt'.heap) q.args ys) :
    match arrayWriteMeaning q rt.heap rt.world, arrayWriteMeaning { q with args := ys } rt'.heap rt'.world with
    | .ok v h' w' r, .ok u k' z' s => Same h' k' v u ∧ r = s ∧ w' = rt.world ∧ z' = rt'.world
    | .refuse a, .refuse b | .panic a, .panic b => a = b
    | _, _ => False := by
  have results := @arrayWrite_pure_owned m rt rt' caller caller' q ys o o'
    wf wf' call.owned call'.owned call.closed call'.closed call.backed call'.backed rel
  have op : writeOp q.name = some .push := by rw [name]; rfl
  simp only [arrayWriteMeaning, op, Option.bind_some] at results ⊢
  cases fine : admitsWrite q.resultMode q.result with
  | false => rfl
  | true =>
    simp only [fine, ite_true] at results ⊢
    have both := planWrite_agree_same (ag := same_writeReader (h := rt.heap) (k := rt'.heap))
      .push (pairs_of q.params.toList rel)
    generalize hp : planWrite (sourceWriteReader rt.heap) .push (q.params.toList.zip q.args.toList) = p at both results ⊢
    generalize hp' : planWrite (sourceWriteReader rt'.heap) .push (q.params.toList.zip ys.toList) = p' at both results ⊢
    cases p with
    | none => cases both; rfl
    | some plan =>
      cases p' with
      | none => cases both
      | some plan' =>
        obtain ⟨v, h, done1⟩ := pushPlan_ok call.owned hp
        obtain ⟨u, k, done2⟩ := pushPlan_ok call'.owned hp'
        simpa only [done1, done2] using results done1 done2

/-! ## 6. Unconditional `Primitives` for array allocations -/

/-- Unconditional `Contract.Primitives` for `Array.mkEmpty` and
`Array.emptyWithCapacity` (both all-lent). -/
def arrayAllocPrimitives : Primitives where
  meaning := arrayAllocMeaning
  admissible m :=
    ⟨fun rt caller q o _ pre v h w r => arrayAlloc_preserves m rt caller q o pre.owned v h w r,
     fun ρ q args h k w => arrayAlloc_equivariant ρ q args h k w⟩
  pure _ q ys := fun _ _ _ _ rel => arrayAlloc_pure q ys _ _ _ _ rel

end Fir.Compiler.Primitives
