module

public import FirTalos.Binary.ArraySlotRead
public import Fir.Compiler.ArrayWriteHost

/-!
# Source cells and resident slots across an array copy

Between allocation and release both arrays are live. Extend the address
map by the fresh allocation, and use the same heap relation throughout
the retain loop. The old receiver can itself occur among the retained words.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushAlloc

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking
open FirTalos.Binary.ArraySlotRead

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {s t : MemoryState}
    {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32} {xs : Array (Spec.Value .bits32)}
    {source dst : Word32} {blocks : ReleasedBlockIndex} {words : Array Word32}
    {v : Spec.Value .bits32} {w : Word32}

/-- A relation on a prefix of element words extends to the new last slot. -/
theorem push_words
    (count : words.size = xs.size)
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (val : SpecObjectRel am w v) :
    ∀ (i : Nat) x, (xs.push v)[i]? = some x →
      ∃ p, (words.push w)[i]? = some p ∧ SpecObjectRel am p x := by
  intro i x at_
  by_cases eq : i = xs.size
  · subst i
    rw [Array.getElem?_push_size] at at_
    cases at_
    exact ⟨w, by rw [← count, Array.getElem?_push_size], val⟩
  have lt : i < xs.size := by
    have := (Array.getElem?_eq_some_iff.mp at_).1
    rw [Array.size_push] at this
    omega
  rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt] at at_
  obtain ⟨p, read, rel⟩ := each i x at_
  have lt' : i < words.size := count.symm ▸ lt
  exact ⟨p, by rw [Array.getElem?_push_lt lt', ← Array.getElem?_eq_getElem lt']; exact read, rel⟩

/-- At the start of copying, the host heap already represents every element
of the result. The old array is still available for the copy loop. -/
theorem mem_of_allocated {cap : Nat}
    (mem : MemRel true tables h s am)
    (count : words.size = xs.size)
    (fits : xs.size ≤ cap)
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (ok : allocateIn (allocateResidentArray · words cap) s.released s = .ok (t, blocks, dst)) :
    am.Extends (am.extend h.size dst) ∧
    MemRel true tables (h.push { object := .array xs }) { t with released := blocks }
      (am.extend h.size dst) := by
  have fresh := array_fresh tables am h.size count fits each
  rcases fresh.place (extra := residentArrayAllocationBytes cap) (what := "copy array")
      mem (Nat.le_add_left _ _) 0 with
    ⟨_, exhausted, _⟩ | ⟨_, _, out, ext, heap, _⟩
  · simp [Primitives.place, ok] at exhausted
  · simp only [Primitives.place, ok] at out
    cases out
    exact ⟨ext, heap⟩

/-- Every originally live and shared cell is still shared after any number
of retains, including the transition to the sticky reference count. -/
theorem still_shared {vs : List (Spec.Value .bits32)}
    (mem : HeapRel tables h s am) (run : retainsList h vs = .ok h')
    (cell : h[l]? = some c) (live : c.live = true) (shared : c.exclusive = false) :
    ∃ d, h'[l]? = some d ∧ d.live = true ∧ d.object = c.object ∧ d.exclusive = false := by
  obtain ⟨d, there, alive, obj, pers, frozen, many⟩ := retainsList_preserveCell run cell
  refine ⟨d, there, alive.trans live, obj, ?_⟩
  obtain ⟨_, _, _, _, _, _, rc, _⟩ := mem.live _ _ cell live
  have before : c.persistent = true ∨ c.frozen = true ∨ 1 < c.rc := by
    rcases rc.2.2 with ⟨p, _⟩ | ⟨_, f⟩ | ⟨p, f, pos, _⟩
    · exact .inl p
    · exact .inr (.inl f)
    · simp [Spec.HeapCell.exclusive, live, p, f] at shared
      exact .inr (.inr (by omega))
  have after : d.persistent = true ∨ d.frozen = true ∨ 1 < d.rc :=
    before.elim (fun p => .inl (pers p)) (fun cond =>
      cond.elim (fun f => .inr (.inl (frozen f))) many)
  rcases after with p | f | big
  · simp [Spec.HeapCell.exclusive, p]
  · simp [Spec.HeapCell.exclusive, f]
  · simp [Spec.HeapCell.exclusive, show d.rc ≠ 1 by omega]

/-- The used payload fits inside the allocation. The physical capacity
can exceed the number of source elements. -/
theorem used_bound {hdr : Header} (mem : HeapRel tables h s am)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some source) (read : s.readLiveHeader source = .ok hdr) :
    headerBytes + 4 * xs.size ≤ hdr.allocationBytes.toNat := by
  obtain ⟨header, read', _, _, body⟩ := mem.at_live cell live map
  cases read'.symm.trans read
  simp only [ObjectRel, obj] at body
  obtain ⟨_, _, _, cap, _, bytes, _⟩ := body
  have fit : headerBytes + 4 * hdr.aux2.toNat ≤ hdr.allocationBytes.toNat := by
    rw [bytes]
    exact align8_ge _
  omega

variable {vs : List (Spec.Value .bits32)} {new : Spec.Location}
    {d : Spec.HeapCell .bits32} {ys : Array (Spec.Value .bits32)}

/-- Any retained prefix preserves readback of *every* destination slot.
No distinctness assumption on the list of retained values is needed. -/
theorem retained_slot {start g i : Nat} {a : Store Host} {b : Store Unit}
    (sv : StoreView start g a b) (mem : MemRel true tables h' a.host.runtime.heap am)
    (run : retainsList h vs = .ok h')
    (cell : h[new]? = some d) (live : d.live = true) (obj : d.object = .array ys)
    (map : am new = some dst) (at_ : ys[i]? = some v) (val : SpecObjectRel am w v) :
    b.mem.read32 (UInt32.ofNat (dst.value + headerBytes + 4 * i)) = UInt32.ofNat w.value := by
  obtain ⟨_, there, alive, same, _⟩ := retainsList_preserveCell run cell
  exact readSlot sv mem there (alive.trans live) (same.trans obj) map at_ val

/-- After any number of retains, an old object's entire extent is
disjoint from the destination header and all of its used slots. -/
theorem retained_apart {hdr : Header}
    (mem : HeapRel tables h' s am) (run : retainsList h vs = .ok h')
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some source)
    (targetCell : h[new]? = some d) (targetLive : d.live = true)
    (obj : d.object = .array ys) (targetMap : am new = some dst)
    (ne : l ≠ new) (read : s.readLiveHeader source = .ok hdr) :
    source.value + hdr.allocationBytes.toNat ≤ dst.value ∨
      dst.value + headerBytes + 4 * ys.size ≤ source.value := by
  obtain ⟨_, there, alive, _, _⟩ := retainsList_preserveCell run cell
  obtain ⟨_, there', alive', same, _⟩ := retainsList_preserveCell run targetCell
  obtain ⟨_, read', _⟩ := mem.at_live there' (alive'.trans targetLive) targetMap
  have fits := used_bound mem there' (alive'.trans targetLive) (same.trans obj) targetMap read'
  have apart := mem.disjoint _ _ _ _ _ _ _ _ ne there (alive.trans live)
    there' (alive'.trans targetLive) map targetMap read read'
  omega

/-- Mapped live inputs retain a canonical, non-released region. -/
theorem retained_region
    (mem : MemRel true tables h' s am) (run : retainsList h vs = .ok h')
    (cell : h[l]? = some c) (live : c.live = true) (map : am l = some source) :
    ∃ hdr, ClosureRegion s source hdr := by
  obtain ⟨_, there, alive, _⟩ := retainsList_preserveCell run cell
  obtain ⟨hdr, read, _⟩ := mem.1.at_live there (alive.trans live) map
  exact ⟨hdr, region_of_live mem there (alive.trans live) map read⟩

end FirTalos.Binary.ArrayPushAlloc
