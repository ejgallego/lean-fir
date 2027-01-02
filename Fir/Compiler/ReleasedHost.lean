module

public import Fir.Compiler.ArrayHost
public import Fir.Compiler.ReuseBoundary

/-!
# The host that allocates from the released blocks

The linked module takes a released block before it moves its frontier. The host
of the binary contract has to use the same memory, so an allocating primitive
needs this host. `tableHostIn` is `tableHost` with one change: a new object goes
through `allocateIn`. The answers are the same, only the place of the object differs.

| | `tableHost` | `tableHostIn` |
| --- | --- | --- |
| Scalar, erased or tagged answer | keeps the memory | the same call, `tableHostIn_eq` |
| Array read | may count a reference | the same call, `tableHostIn_read` |
| New object | at the frontier | `place`, in a released block if one fits |

## What an allocating primitive proves

`Fresh`: its allocator makes one block for the object, on every related heap of
the same size. The proof never looks at the released blocks, at `Free` or at the
numbers. `Fresh.place` gives everything else: exhaustion with the bound, or the
related heap, the new value, the cursor and the cost.

The primitives of `scalarTable` need not even prove that. `leaf_fresh` is `Fresh`
for all strings, naturals, integers, boxes and byte arrays, and
`tableHostIn_related` is the refinement for the whole table.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap

variable {tables : ClosureTables} {s t : MemoryState} {m am : AddrMap} {h : Heap .bits32} {a : Word32}
  {blocks : ReleasedBlockIndex}

/-! ## One allocation -/

/-- An operation that allocates one block of `bytes` bytes for `obj`. A family proves this about
every related heap and never looks at the released blocks. -/
structure Fresh (tables : ClosureTables) (m : AddrMap) (size : Nat) (bytes : Nat) (obj : HeapObject .bits32)
    (op : MemoryState → Except ConcreteError (MemoryState × Word32)) : Prop where
  known : ∀ v ∈ obj.fields, ∃ w, SpecObjectRel m w v
  made : ∀ {h₀ s₀ t₀ a₀}, HeapRel tables h₀ s₀ m → h₀.size = size → op s₀ = .ok (t₀, a₀) →
    Allocates tables s₀ t₀ (m.extend size a₀) a₀ bytes obj ∧
      ∀ hdr, t₀.readLiveHeader a₀ = .ok hdr → hdr.ExactWords t₀.memory a₀ ∧
        (hdr.persistent = true → hdr.refCount = 0) ∧ NumberShape obj hdr
  enough : ∀ {h₀ s₀}, HeapRel tables h₀ s₀ m → bytes ≤ wordModulus - s₀.heapCursor → ∃ r, op s₀ = .ok r

/-- The answer of a primitive that has to allocate. -/
def place (what : String) (bytes : Nat) (op : MemoryState → Except ConcreteError (MemoryState × Word32))
    (s : MemoryState) (w : Nat) : TargetReply :=
  match allocateIn op s.released s with
  | .ok (t, rest, a) => .ok (.word32 a) { t with released := rest } w none
  | .error _ =>
    if lack : wordModulus - s.heapCursor < bytes then .exhausted ⟨.heapMemory, what, 0, _, _, lack⟩
    else .refuse "allocation failed"

theorem allocateIn_enough {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    (ok : ∃ r, op s = .ok r) : ∃ r, allocateIn op blocks s = .ok r := by
  obtain ⟨⟨t, a⟩, ok⟩ := ok
  unfold allocateIn
  simp only [ok, Except.map]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩

/-- The general lemma. `extra` is the capacity that the request pays for. -/
theorem Fresh.place {bytes extra : Nat} {obj : HeapObject .bits32} {what : String}
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    (fresh : Fresh tables m h.size bytes obj op) (rel : MemRel true tables h s m)
    (charge : bytes ≤ objectBytes obj + extra) (w : Nat) :
    (∃ e, Primitives.place what bytes op s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes (Spec.alloc h obj).1 + extra) ∨
    ∃ t a, Primitives.place what bytes op s w = .ok (.word32 a) t w none ∧ m.Extends (m.extend h.size a) ∧
      MemRel true tables (Spec.alloc h obj).1 t (m.extend h.size a) ∧
      SpecValueRel (m.extend h.size a) (.word32 a) (Spec.alloc h obj).2 ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes (Spec.alloc h obj).1 + extra := by
  obtain ⟨heap, free⟩ := rel
  have cost : heapBytes (Spec.alloc h obj).1 = heapBytes h + objectBytes obj := heapBytes_alloc obj
  unfold Primitives.place
  cases ran : allocateIn op s.released s with
  | error e =>
    have lack : wordModulus - s.heapCursor < bytes := by
      refine Nat.lt_of_not_le fun room => ?_
      obtain ⟨r, ok⟩ := allocateIn_enough (blocks := s.released) (fresh.enough heap room)
      rw [ok] at ran; cases ran
    exact .inl ⟨_, by simp only [lack, ↓reduceDIte]; rfl, by omega⟩
  | ok r =>
    obtain ⟨t, rest, a⟩ := r
    obtain ⟨ext, next, val, left, grow, spent⟩ := heap.alloc_in free.blocks (fun v mem _ _ => fresh.known v mem)
      (fun rel size ok => (fresh.made rel size ok).1) ran
    have headers := free.headers.alloc_in (obj := obj) heap free.blocks (fun {h₀ s₀ t₀ a₀} rel₀ size inv ok => by
      obtain ⟨new, shape⟩ := fresh.made rel₀ size ok
      obtain ⟨hdr, read, _⟩ := new.cell
      obtain ⟨words, zero, _⟩ := shape hdr read
      rw [← size]
      exact ⟨inv.alloc rel₀ (m.extend_extends _ _ rel₀.fresh) (m.extend_self _ _) new.growth new.fresh read words zero,
        hdr, read⟩) ran next
    have shapes := free.numbers.alloc_in heap free.blocks (obj := obj) (bytes := bytes) (fun rel size ok =>
      have made := fresh.made rel size ok
      ⟨made.1, fun hdr read => (made.2 hdr read).2.2⟩) ran
    exact .inr ⟨_, a, rfl, ext, ⟨next.withReleased rest, Free.withReleased ⟨left, headers, shapes⟩ rest⟩, val, grow, by
      change t.heapCursor + _ ≤ _; omega⟩

/-- Every leaf of the table: strings, naturals, integers, boxes and byte arrays. -/
theorem leaf_fresh (tables : ClosureTables) (m : AddrMap) (size : Nat) {o : HeapObject .bits32}
    (fine : answerable (.leaf o) = true) : Fresh tables m size (cellBytes o) o (allocateLeaf · o) where
  known v mem := by
    have leaf := answerable_isLeaf fine
    cases o <;> first | (cases leaf; done) | exact absurd mem (Array.not_mem_empty _)
  made {h₀ s₀ t₀ a₀} rel at_ ok := by
    have p := allocateLeaf_placed rel fine ok
    refine ⟨⟨p.frontier, p.growth, p.fresh, p.heap, p.cell _, p.spent⟩, fun hdr read => ?_⟩
    refine ⟨?_, ?_, leaf_number rel fine ok hdr read⟩
    all_goals
      have dead : HeapRel tables (allDead h₀) s₀ m := {
        frontier := rel.frontier
        cursorPos := rel.cursorPos
        domainBound := fun l w map => by simpa [allDead] using rel.domainBound l w map
        live := fun l c cell live => by
          simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
          obtain ⟨_, _, rfl⟩ := cell
          cases live
        disjoint := fun l₁ l₂ c₁ c₂ _ _ _ _ _ cell live => by
          simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
          obtain ⟨_, _, rfl⟩ := cell
          cases live }
      have start : CanonicalFrom 0 (allDead h₀) s₀ m := ⟨Nat.zero_le _, fun l c a hdr cell live => by
        simp only [allDead, Array.getElem?_map, Option.map_eq_some_iff] at cell
        obtain ⟨_, _, rfl⟩ := cell
        cases live⟩
      have canon := leaf_canonical dead start fine ok
      have here := canon.header (allDead h₀).size { object := o } a₀ hdr (by simp [Spec.alloc]) rfl (m.extend_self _ _) read
      first | exact here.2.1 | exact here.2.2
  enough rel room := by
    obtain ⟨t, a, ok⟩ := allocateLeaf_enough rel fine room
    exact ⟨_, ok⟩

/-! ## The host for leaf primitives -/

def answerIn (s : MemoryState) (w : Nat) : Content → TargetReply
  | .leaf o => place "allocate a primitive result" (cellBytes o) (allocateLeaf · o) s w
  | c => answer s w c

/-- The content that `leafHost` returns for a call, or its refusal. `leafHost` never sees the
released blocks, so it stays as it is. -/
def leafHostIn (m : Spec.Module) (table : Name → List Content → Option Content) : TargetOracle :=
  fun f args s w =>
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if allLentAt d.params args && (m.metaOf f).resultMode == .owned then
        match (contentsAt s d.params args).bind (table f) with
        | none => .refuse "unsupported arguments"
        | some c =>
          if answerable c && ((ImpureType.ofExpr? d.type).any (hasType c)) then answerIn s w c
          else .refuse "unsupported result"
      else .refuse "unsupported ownership"

/-- The proof of `leafHost_agrees`, word for word: it never looks at `answer`. -/
theorem leafHostIn_agrees (m : Spec.Module) (table : Name → List Content → Option Content)
    {q : Request .bits32} {args : Array ConcreteValue} (w : Nat) (wf : q.wellFormed m)
    (live : LiveArgs h q.args) (rel : HeapRel tables h s am) (vals : TraceRel (SpecValueRel am) args q.args) :
    (∃ r, (leafPrimitives table).meaning q h w = .refuse r ∧
      leafHostIn m table q.name args s w = .refuse r) ∨
    ∃ c, answerable c = true ∧
      (leafPrimitives table).meaning q h w = .ok (build h c).2 (build h c).1 w ∧
      leafHostIn m table q.name args s w = answerIn s w c := by
  obtain ⟨_, d, found, _, params, type, _, mode, env, typed⟩ := wf
  obtain ⟨same, lent⟩ := arguments_eq rel (fun _ mem => LiveArgs.value live mem) typed vals
  have fits (c : Content) : (build h c).2.matchesType q.result = hasType c q.result := by
    cases c <;> rfl
  change (∃ r, leafMeaning (table q.name) q h w = _ ∧ _) ∨ ∃ c, _ ∧ leafMeaning (table q.name) q h w = _ ∧ _
  unfold leafMeaning leafHostIn
  simp only [found, ← params, type, mode, same, lent, fits, Option.any_some]
  split
  · cases (contents h q.args).bind (table q.name) with
    | none => exact .inl ⟨_, rfl, rfl⟩
    | some c =>
      simp only
      split
      · next fine =>
        rw [Bool.and_eq_true] at fine
        exact .inr ⟨c, fine.1, rfl, rfl⟩
      · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩

theorem answerIn_related (rel : MemRel true tables h s am) (w : Nat) {c : Content} (fine : answerable c = true) :
    (∃ e, answerIn s w c = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes (build h c).1) ∨
    ∃ x t am', answerIn s w c = .ok x t w none ∧ h.size ≤ (build h c).1.size ∧ am.Extends am' ∧
      MemRel true tables (build h c).1 t am' ∧ SpecValueRel am' x (build h c).2 ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes (build h c).1 := by
  cases c with
  | erased => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, .erased, Nat.le_refl _, Nat.le_refl _⟩
  | scalar x => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, lane_rel x, Nat.le_refl _, Nat.le_refl _⟩
  | tagged n p => exact .inr ⟨_, s, am, rfl, Nat.le_refl _, .refl _, rel, .tagged n p, Nat.le_refl _, Nat.le_refl _⟩
  | leaf o =>
    rcases (leaf_fresh tables am h.size fine).place (extra := 0) (what := "allocate a primitive result")
      rel (cellBytes_le o) w with ⟨e, out, short⟩ | ⟨t, a, out, ext, next, val, grow, cost⟩
    · exact .inl ⟨e, out, short⟩
    · exact .inr ⟨_, t, _, out, by simp [build, Spec.alloc], ext, next, val, grow, cost⟩

/-- `Served.related` for every primitive of a leaf table, with nothing left for a family. -/
theorem leafHostIn_related (m : Spec.Module) (table : Name → List Content → Option Content)
    {q : Request .bits32} {args : Array ConcreteValue} {w : Nat} {v : Spec.Value .bits32} {h' : Heap .bits32}
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : MemRel true tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : (leafPrimitives table).meaning q h w = .ok v h' w none) :
    (∃ e, leafHostIn m table q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', leafHostIn m table q.name args s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  rcases leafHostIn_agrees m table w wf live rel.heap vals with ⟨r, src, _⟩ | ⟨c, fine, src, same⟩
  · rw [src] at ok; cases ok
  rw [src] at ok
  cases ok
  rw [same]
  rcases answerIn_related rel w fine with ⟨e, out, short⟩ | ⟨x, t, am', out, size, ext, next, val, grow, cost⟩
  · exact .inl ⟨e, out, Nat.lt_of_lt_of_le short (Nat.le_add_right ..)⟩
  · exact .inr ⟨x, t, am', out, size, ext, next, val, grow, Nat.le_trans cost (Nat.le_add_right ..)⟩

/-! ## The whole table -/

def tableHostIn (m : Spec.Module) : TargetOracle := fun f args s w =>
  if isArrayRead f then arrayHost m f args s w else leafHostIn m scalarTable f args s w

theorem tableHostIn_read {m : Spec.Module} {f : Name} (read : isArrayRead f = true) :
    tableHostIn m f = tableHost m f := by
  funext args s w
  simp [tableHostIn, tableHost, read]

/-- The two hosts give the same answer whenever `tableHost` returns the memory
that it got. This is the case for every answer that is no new object. -/
theorem tableHostIn_eq {m : Spec.Module} {f : Name} {args : Array ConcreteValue} {w : Nat} {x : ConcreteValue}
    (rel : HeapRel tables h s am)
    (same : tableHost m f args s w = .ok x s w none) : tableHostIn m f args s w = tableHost m f args s w := by
  unfold tableHostIn
  cases read : isArrayRead f with
  | true => simp [tableHost, read]
  | false =>
    simp only [tableHost, read, Bool.false_eq_true, ite_false] at same ⊢
    unfold leafHost at same
    unfold leafHostIn leafHost
    cases decl : m.program.findDecl? f with
    | none => rfl
    | some d =>
      simp only [decl] at same ⊢
      split at same
      case isFalse => cases same
      next lent =>
      rw [ite_eq_left lent, ite_eq_left lent]
      cases found : (contentsAt s d.params args).bind (scalarTable f) with
      | none => rfl
      | some c =>
        simp only [found] at same ⊢
        split at same
        case isFalse => cases same
        next fine =>
        rw [ite_eq_left fine, ite_eq_left fine]
        cases c with
        | leaf o =>
          simp only [answer] at same
          split at same
          · cases same
          split at same
          case h_2 => cases same
          next t a ok =>
          cases same
          rw [Bool.and_eq_true] at fine
          have spent := (allocateLeaf_placed rel fine.1 ok).spent
          have := align8_ge (headerBytes + payloadBytes o)
          simp only [cellBytes, headerBytes] at *
          omega
        | _ => rfl

/-- **What moves a family from `tableHost` to `tableHostIn`.** The primitive is an
array read, or it leaves the source heap as it is. No fact about a host is needed. -/
theorem tableHostIn_still {m : Spec.Module} {q : Request .bits32} {args : Array ConcreteValue} {w : Nat}
    (wf : q.wellFormed m) (live : LiveArgs h q.args) (rel : HeapRel tables h s am)
    (vals : TraceRel (SpecValueRel am) args q.args)
    (still : isArrayRead q.name = true ∨ ∃ v, tablePrimitives.meaning q h w = .ok v h w none) :
    tableHostIn m q.name args s w = tableHost m q.name args s w := by
  cases read : isArrayRead q.name with
  | true => rw [tableHostIn_read read]
  | false =>
    obtain ⟨v, ok⟩ := still.resolve_left (by simp [read])
    have ok : scalarPrimitives.meaning q h w = .ok v h w none := by
      simpa only [tablePrimitives, Contract.Primitives.select, read, Bool.false_eq_true, ite_false] using ok
    rcases leafHost_agrees m scalarTable w wf live rel vals with ⟨r, src, _⟩ | ⟨c, _, src, tgt⟩
    · exact nomatch src.symm.trans ok
    have out : tableHost m q.name args s w = answer s w c := by
      simpa only [tableHost, read, Bool.false_eq_true, ite_false] using tgt
    cases c with
    | leaf o =>
      have same : (build h (.leaf o)).1 = h := by
        have := src.symm.trans ok
        injection this
      have := congrArg Array.size same
      simp [build, Spec.alloc] at this
    | _ => exact tableHostIn_eq rel out

/-- Array reads keep the released blocks, the headers and the numbers. -/
theorem arrayHost_related (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} {w : Nat}
    {v : Spec.Value .bits32} {h' : Heap .bits32} (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : arrayPrimitives.meaning q h w = .ok v h' w none) :
    ∃ x t, arrayHost m q.name args s w = .ok x t w none ∧ h'.size = h.size ∧ MemRel true tables h' t am ∧
      SpecValueRel am x v ∧ t.heapCursor = s.heapCursor ∧ heapBytes h' = heapBytes h := by
  rcases arrayHost_agrees_with m w (Free.stable (blocks := s.released)) rel.2 wf live rel.1 vals with
    ⟨r, src, _⟩ | ⟨v', k, r, x, t, src, tgt, size, next, val, cursor, bytes, free, list⟩
  · exact nomatch src.symm.trans ok
  · cases src.symm.trans ok
    exact ⟨x, t, tgt, size, ⟨next, list ▸ free⟩, val, cursor, bytes⟩

/-- **The refinement for every primitive of the table.** This is the field
`related` of `Served` for all families at once. -/
theorem tableHostIn_related (m : Spec.Module) {q : Request .bits32} {args : Array ConcreteValue} {w : Nat}
    {v : Spec.Value .bits32} {h' : Heap .bits32} (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : tablePrimitives.meaning q h w = .ok v h' w none) :
    (∃ e, tableHostIn m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', tableHostIn m q.name args s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  cases read : isArrayRead q.name with
  | true =>
    have ok' : arrayPrimitives.meaning q h w = .ok v h' w none := by
      simpa only [tablePrimitives, Contract.Primitives.select, read, ite_true] using ok
    obtain ⟨x, t, tgt, size, next, val, cursor, bytes⟩ := arrayHost_related m wf live rel vals ok'
    refine .inr ⟨x, t, am, by simpa only [tableHostIn, read, ite_true] using tgt, Nat.le_of_eq size.symm, .refl _,
      next, val, Nat.le_of_eq cursor.symm, ?_⟩
    rw [cursor, bytes]
    exact Nat.le_add_right ..
  | false =>
    have ok' : scalarPrimitives.meaning q h w = .ok v h' w none := by
      simpa only [tablePrimitives, Contract.Primitives.select, read, Bool.false_eq_true, ite_false] using ok
    simpa only [tableHostIn, read, Bool.false_eq_true, ite_false] using
      leafHostIn_related m scalarTable wf live rel vals ok'

end Fir.Compiler.Primitives
