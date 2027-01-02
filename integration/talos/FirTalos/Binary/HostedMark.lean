module

public import FirTalos.Binary.HostedIncrement

/-!
# Marking a value permanent in both memories

Marking a value changes headers all over the heap. `Marked` says which: the header of an object that the source marks becomes the
old header with the mark, and every other byte stays. The source heap after the marking says for each object whether it is marked.
So the marking has the same effect in the hosted and in the linked memory.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking
open Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Lean Wasm FirTalos.HostedSteps FirTalos.Concrete FirTalos.Correctness Fir.Compiler.Primitives FirTalos.Resident.Reuse

variable {start : Nat} {tables : ClosureTables} {h₀ h h' : Spec.Heap .bits32} {am : AddrMap} {s₀ s t u : MemoryState}

/-- The header with the mark. -/
def marked (hdr : Header) : Header := { hdr with persistent := true, refCount := 0 }

theorem writes_header (a : Word32) (hdr : Header) : Writes a.value (a.value + headerBytes) (hdr.write · a) :=
  writes_words (Nat.le_refl _) (by
    have : headerBytes = 32 := rfl
    simp only [Header.words, List.length_cons, List.length_nil]; omega)

/-- `s` is `s₀` with a mark in the headers of the objects that are persistent in `h` and not in `h₀`. -/
structure Marked (h₀ : Spec.Heap .bits32) (s₀ : MemoryState) (am : AddrMap) (h : Spec.Heap .bits32) (s : MemoryState) : Prop where
  size : s.memory.size = s₀.memory.size
  cursor : s.heapCursor = s₀.heapCursor
  released : s.released = s₀.released
  back : ∀ (l : Spec.Location) d, h[l]? = some d → d.live = true → ∃ c, h₀[l]? = some c ∧ c.live = true
  cells : ∀ (l : Spec.Location) c a hdr, h₀[l]? = some c → c.live = true → am l = some a → s₀.readLiveHeader a = .ok hdr →
    ∃ d, h[l]? = some d ∧
      ((d.persistent = c.persistent ∧ ∀ x, a.value ≤ x → x < a.value + headerBytes → s.memory[x]? = s₀.memory[x]?) ∨
        (d.persistent = true ∧ c.persistent = false ∧ ∃ r, (marked hdr).write s₀.memory a = .ok r ∧
          ∀ x, a.value ≤ x → x < a.value + headerBytes → s.memory[x]? = r[x]?))
  frame : ∀ x, (∀ (l : Spec.Location) c a, h₀[l]? = some c → c.live = true → am l = some a → x < a.value ∨ a.value + headerBytes ≤ x) →
    s.memory[x]? = s₀.memory[x]?

theorem Marked.refl : Marked h₀ s₀ am h₀ s₀ :=
  ⟨rfl, rfl, rfl, fun _ d at_ live => ⟨d, at_, live⟩, fun _ c _ _ at_ _ _ _ => ⟨c, at_, .inl ⟨rfl, fun _ _ _ => rfl⟩⟩, fun _ _ => rfl⟩

theorem Marked.step (rel₀ : HeapRel tables h₀ s₀ am) {l : Spec.Location} {c : Spec.HeapCell .bits32} {a : Word32} {hdr : Header}
    (cell : h[l]? = some c) (live : c.live = true) (plain : c.persistent = false) (map : am l = some a) (read : s.readLiveHeader a = .ok hdr)
    (ok : writeLiveHeader s a (marked hdr) = .ok t) (inv : Marked h₀ s₀ am h s) :
    Marked h₀ s₀ am (h.setIfInBounds l { c with persistent := true, rc := 0, frozen := false }) t := by
  have inside : l < h.size := (Array.getElem?_eq_some_iff.mp cell).1
  obtain ⟨c₀, cell₀, live₀⟩ := inv.back l c cell live
  obtain ⟨hdr₀, read₀, limit₀, _⟩ := rel₀.at_live cell₀ live₀ map
  have facts₀ := MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr₀ read₀
  have in₀ := rel₀.frontier.cursorInBounds
  obtain ⟨d, at_, which⟩ := inv.cells l c₀ a hdr₀ cell₀ live₀ map read₀
  cases cell.symm.trans at_
  rcases which with ⟨same, bytes⟩ | ⟨bad, _⟩
  swap
  · rw [plain] at bad; cases bad
  have eq : hdr = hdr₀ := by
    have := readLiveHeader_of_bytes_eq (s₂ := s) (Nat.le_of_eq inv.size.symm) read₀ fun off lo hi =>
      readByte_of_get (bytes off lo hi) (by have := facts₀.2.2.2.1; omega)
    exact Except.ok.inj (read.symm.trans this)
  subst eq
  obtain ⟨r, wrote, rfl⟩ : ∃ r, (marked hdr).write s.memory a = .ok r ∧ t = { s with memory := r } := by
    simp only [writeLiveHeader, bind, Except.bind, pure, Except.pure] at ok
    split at ok
    · cases ok
    next r wrote => cases ok; exact ⟨r, FirTalos.Linking.lifted wrote, rfl⟩
  let P := fun x => a.value ≤ x ∧ x < a.value + headerBytes
  obtain ⟨_, again, _, keeps⟩ := writes_header a (marked hdr) (P := P) (fun x lo hi => ⟨lo, hi⟩) (fun _ _ => rfl) wrote
  cases wrote.symm.trans again
  obtain ⟨r₀, wrote₀, shares, _⟩ := writes_header a (marked hdr) (P := P) (m' := s₀.memory) (fun x lo hi => ⟨lo, hi⟩)
    (fun x p => (bytes x p.1 p.2).symm) wrote
  refine ⟨keeps.size.trans inv.size, inv.cursor, inv.released, fun i d at_ alive => ?_, fun i d w head cell' live' map' read' => ?_, fun x out => ?_⟩
  · by_cases e : i = l
    · subst e; exact ⟨c₀, cell₀, live₀⟩
    · rw [Array.getElem?_setIfInBounds_ne (Ne.symm e)] at at_; exact inv.back i d at_ alive
  · by_cases e : i = l
    · subst e
      cases cell₀.symm.trans cell'
      cases map.symm.trans map'
      cases read₀.symm.trans read'
      exact ⟨_, by rw [Array.getElem?_setIfInBounds_self_of_lt inside], .inr ⟨rfl, same.symm.trans plain, r₀, wrote₀, fun x lo hi => (shares x ⟨lo, hi⟩).symm⟩⟩
    · obtain ⟨d', at', which⟩ := inv.cells i d w head cell' live' map' read'
      have apart := rel₀.disjoint _ _ _ _ _ _ _ _ e cell' live' cell₀ live₀ map' map read' read₀
      have small := (MemoryState.PrefixExtension.readLiveHeader_facts _ w head read').2.2.2.1
      have least := facts₀.2.2.2.1
      have still : ∀ x, w.value ≤ x → x < w.value + headerBytes → r[x]? = s.memory[x]? := fun x lo hi => keeps.same x (by
        show ¬ (_ ∧ _)
        rcases apart with apart | apart <;> omega)
      refine ⟨d', by rw [Array.getElem?_setIfInBounds_ne (Ne.symm e)]; exact at', ?_⟩
      rcases which with ⟨p, b⟩ | ⟨p, q, r', wr, b⟩
      · exact .inl ⟨p, fun x lo hi => (still x lo hi).trans (b x lo hi)⟩
      · exact .inr ⟨p, q, r', wr, fun x lo hi => (still x lo hi).trans (b x lo hi)⟩
  · exact (keeps.same x (by show ¬ (_ ∧ _); have := out l c₀ a cell₀ live₀ map; omega)).trans (inv.frame x out)

/-- The same marking in two memories. -/
theorem Marked.shares {u₀ u : MemoryState} (mirrors : Mirrors start s₀ u₀) (rel : HeapRel tables h₀ s₀ am) (free : Blocks s₀.released h₀ s₀ am)
    (one : Marked h₀ s₀ am h s) (two : Marked h₀ u₀ am h u) : Shares (Mine start s₀) s.memory u.memory := by
  intro x mine
  by_cases out : ∀ (l : Spec.Location) c a, h₀[l]? = some c → c.live = true → am l = some a → x < a.value ∨ a.value + headerBytes ≤ x
  · rw [one.frame x out, two.frame x out]; exact mirrors.bytes x mine.1 mine.2
  · simp only [not_forall, not_or, Nat.not_lt, Nat.not_le] at out
    obtain ⟨l, c, a, cell, live, map, lo, hi⟩ := out
    obtain ⟨hdr, read, _⟩ := rel.at_live cell live map
    have read' := mirrors.sameHeader free cell live map read
    have limit := (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).2.2.2.1
    have room := (rel.at_live cell live map)
    obtain ⟨d, at_, first⟩ := one.cells l c a hdr cell live map read
    obtain ⟨d', at', second⟩ := two.cells l c a hdr cell live map read'
    cases at_.symm.trans at'
    rcases first with ⟨p, b⟩ | ⟨p, q, r, wr, b⟩ <;> rcases second with ⟨p', b'⟩ | ⟨p', q', r', wr', b'⟩
    · rw [b x lo hi, b' x lo hi]; exact mirrors.bytes x mine.1 mine.2
    · rw [p, q'] at p'; cases p'
    · rw [p', q] at p; cases p
    · rw [b x lo hi, b' x lo hi]
      obtain ⟨hdr₁, read₁, bound, _⟩ := rel.at_live cell live map
      cases read.symm.trans read₁
      have cur := rel.frontier.cursorInBounds
      have own : ∀ y, a.value ≤ y → y < a.value + headerBytes → Mine start s₀ y := fun y lo hi =>
        ⟨mirrors.own free cell live map read lo (by omega), by omega⟩
      obtain ⟨r₁, again, shares, _⟩ := writes_header a (marked hdr) (P := Mine start s₀) own (fun y m => mirrors.bytes y m.1 m.2) wr
      cases wr'.symm.trans again
      exact shares x mine
theorem Marked.stable (rel₀ : HeapRel tables h₀ s₀ am) : MarkStable tables am (Marked h₀ s₀ am) :=
  fun _ cell live plain map read ok inv => Marked.step rel₀ cell live plain map read ok inv

/-- A mark is in a live object. -/
theorem Marked.spares (marked : Marked h₀ s₀ am h s) (rel : HeapRel tables h₀ s₀ am) {blocks : ReleasedBlockIndex} (free : Blocks blocks h₀ s₀ am)
    (above : ∀ (l : Spec.Location) c a, h₀[l]? = some c → c.live = true → am l = some a → start ≤ a.value) : Spares start blocks s₀ s := by
  refine ⟨marked.size, marked.cursor, marked.released, fun x out => marked.frame x fun l c a cell live map => ?_⟩
  obtain ⟨hdr, read, _⟩ := rel.at_live cell live map
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ a hdr read).2.2.2.1
  rcases out with low | ⟨b, mem, lo, hi⟩
  · have := above l c a cell live map; omega
  · rcases free.live b mem l c a hdr cell live map read with apart | apart <;> dsimp only at apart <;> omega

/-- Marking a value has the same effect in the hosted and in the linked memory. -/
theorem Mirrors.persist {a : Word32} {v : Spec.Value .bits32} (mirrors : Mirrors start s u) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (val : SpecObjectRel am a v) (step : Spec.persistAt h.size h v = .ok h') :
    ∃ t t', markPersistent s a tables.descriptors = .ok t ∧ markPersistent u a tables.descriptors = .ok t' ∧
      HeapRel tables h' t am ∧ Spares start s.released s t ∧ Spares start s.released u t' ∧
      Shares (Mine start s) t.memory t'.memory ∧ t'.FrontierInvariant := by
  have rel' := mirrors.heapRel rel free
  obtain ⟨t, ok, _, next, one⟩ := rel.persist_with (Marked.stable rel) .refl val step
  obtain ⟨t', ok', _, next', two⟩ := rel'.persist_with (Marked.stable rel') .refl val step
  have above : ∀ (l : Spec.Location) c a, h[l]? = some c → c.live = true → am l = some a → start ≤ a.value := fun l c a cell live map => by
    obtain ⟨hdr, read, _⟩ := rel.at_live cell live map
    exact mirrors.above read
  have free' : Blocks s.released h u am := by
    refine ⟨fun b mem => mirrors.cursor ▸ free.fits b mem, free.apart, fun b mem l c a hdr cell live map read => ?_⟩
    obtain ⟨old, readOld, _⟩ := rel.at_live cell live map
    cases (mirrors.sameHeader free cell live map readOld).symm.trans read
    exact free.live b mem l c a _ cell live map readOld
  exact ⟨t, t', ok, ok', next, one.spares rel free above, two.spares rel' free' above, Marked.shares mirrors rel free one two, next'.frontier⟩

end FirTalos.Linking
