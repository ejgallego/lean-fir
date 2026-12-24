import Fir.Wasm.Concrete.SpecHeapOwned

/-!
# Sticky RC on a mixed Wasm32 heap

An ownership update changes one header. Live cells retain their payload
and extent, while a released cell no longer contributes a live block.
-/

namespace Fir.Wasm.Concrete.SpecHeap

open Fir.LeanIR

variable {tables : ClosureTables} {s : MemoryState} {m : AddrMap}
  {a : Word32} {c : Spec.HeapCell .bits32} {h : Spec.Heap .bits32}
  {l : Spec.Location} {hdr : Header}

/-- A single physical header write implements either an ownership change
or a shallow release. All other live blocks keep their old extents. -/
theorem HeapRel.update_header (rel : HeapRel tables h s m)
    (atCell : h[l]? = some c) (alive : c.live = true) (map : m l = some a)
    (read : s.readLiveHeader a = .ok hdr)
    {next : Spec.HeapCell .bits32} {new : Header}
    (post : next.live = true → next.object = c.object ∧
      new = {hdr with persistent := new.persistent, refCount := new.refCount} ∧
      SpecRcRel new next) :
    ∃ t, writeLiveHeader s a new = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables (h.setIfInBounds l next) t m := by
  have lt := (Array.getElem?_eq_some_iff.mp atCell).1
  obtain ⟨old, get, limit, _, obj⟩ := rel.at_live atCell alive map
  rw [read] at get
  cases get
  obtain ⟨heap, _, live, minimum, aligned, size⟩ :=
    MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have before : a.value + headerBytes ≤ s.heapCursor := by omega
  have bound := Nat.le_trans before rel.frontier.cursorInBounds
  obtain ⟨memory, write, _⟩ := Header.write_spec s.memory a new bound
  let t := {s with memory}
  have sameSize := Header.write_preserves_size _ _ _ _ bound write
  have sizeLe : s.memory.size ≤ t.memory.size := Nat.le_of_eq sameSize.symm
  have byte := fun off => Header.readByte_of_write_eq_ok_other
    s.memory memory a new off bound write
  have other {i d w} (ne : i ≠ l)
      (atD : h[i]? = some d) (liveD : d.live = true) (mapped : m i = some w) :
      CellRel tables t m w d ∧
      ∀ r, s.readLiveHeader w = .ok r → t.readLiveHeader w = .ok r := by
    have frame : ∀ r, s.readLiveHeader w = .ok r →
        ∀ off, w.value ≤ off → off < w.value + r.allocationBytes.toNat →
          t.memory.readByte off = s.memory.readByte off := by
      intro r get off low high
      have disj := rel.disjoint _ _ _ _ _ _ _ _ ne atD liveD atCell alive mapped map get read
      exact byte off (by omega)
    refine ⟨(rel.at_live atD liveD mapped).of_bytes_eq (.refl _) (Nat.le_refl _) sizeLe frame, ?_⟩
    intro r get
    have minSize := (MemoryState.PrefixExtension.readLiveHeader_facts s w r get).2.2.2.1
    exact readLiveHeader_of_bytes_eq sizeLe get (fun off low high => frame r get off low (by omega))
  have self (isLive : next.live = true) :
      CellRel tables t m a next ∧ t.readLiveHeader a = .ok new ∧
      new.allocationBytes = hdr.allocationBytes := by
    obtain ⟨sameObj, shape, rc⟩ := post isLive
    have raw := Header.read_of_write_eq_ok _ _ _ _ bound write
    have liveNew : new.live = true := by rw [shape]; exact live
    have extent : new.allocationBytes = hdr.allocationBytes := by rw [shape]
    have newRead : t.readLiveHeader a = .ok new := by
      simp [t, MemoryState.readLiveHeader, heap, raw, bind, Except.bind, liveNew,
        extent, minimum, aligned, sameSize, size]
      rfl
    refine ⟨⟨new, newRead, ?_, rc, ?_⟩, newRead, extent⟩
    · rw [extent]
      exact limit
    · rw [shape] at rc newRead ⊢
      exact obj.of_payload_eq sameObj (.refl _) (Nat.le_refl _) read newRead rc
        (fun off lo _ => byte off (.inr lo))
  refine ⟨t, ?_, rfl, rel.frontier.writeHeader before write, rel.cursorPos, ?_, ?_, ?_⟩
  · unfold writeLiveHeader
    rw [write]
    rfl
  · intro i w mapped
    rw [array_size_setIfInBounds]
    exact rel.domainBound _ _ mapped
  · intro i d atD liveD
    by_cases eq : i = l
    · subst i
      rw [array_getElem?_setIfInBounds_same h next lt] at atD
      cases atD
      exact ⟨a, map, heap, (self liveD).1⟩
    · rw [array_getElem?_setIfInBounds_other h next eq] at atD
      obtain ⟨w, mapped, class_, _⟩ := rel.live i d atD liveD
      exact ⟨w, mapped, class_, (other eq atD liveD mapped).1⟩
  · intro i j d e w v r q ne atD liveD atE liveE mapD mapE readD readE
    have prev {i d w r} (atD : (h.setIfInBounds l next)[i]? = some d)
        (liveD : d.live = true) (mapped : m i = some w) (get : t.readLiveHeader w = .ok r) :
        ∃ cell head, h[i]? = some cell ∧ cell.live = true ∧
          s.readLiveHeader w = .ok head ∧ r.allocationBytes = head.allocationBytes := by
      by_cases eq : i = l
      · subst i
        rw [array_getElem?_setIfInBounds_same h next lt] at atD
        cases atD
        rw [map] at mapped
        cases mapped
        obtain ⟨_, newRead, extent⟩ := self liveD
        rw [get] at newRead
        cases newRead
        exact ⟨c, hdr, atCell, alive, read, extent⟩
      · rw [array_getElem?_setIfInBounds_other h next eq] at atD
        obtain ⟨head, oldRead, _⟩ := rel.at_live atD liveD mapped
        have same := (other eq atD liveD mapped).2 head oldRead
        rw [get] at same
        cases same
        exact ⟨_, _, atD, liveD, oldRead, rfl⟩
    obtain ⟨_, _, atI, liveI, getI, sizeI⟩ := prev atD liveD mapD readD
    obtain ⟨_, _, atJ, liveJ, getJ, sizeJ⟩ := prev atE liveE mapE readE
    rw [sizeI, sizeJ]
    exact rel.disjoint _ _ _ _ _ _ _ _ ne atI liveI atJ liveJ mapD mapE getI getJ

private theorem set_existing {α : Type} {xs : Array α} {i : Nat} {x : α}
    (atX : xs[i]? = some x) : xs.setIfInBounds i x = xs := by
  have lt := (Array.getElem?_eq_some_iff.mp atX).1
  apply Array.ext
  · simp
  intro j hj hk
  have same : (xs.setIfInBounds i x)[j]? = xs[j]? := by
    by_cases eq : j = i
    · subst j
      rw [array_getElem?_setIfInBounds_same xs x lt, atX]
    · exact array_getElem?_setIfInBounds_other xs x eq
  rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hk] at same
  exact Option.some.inj same

private theorem exact_count {n : Nat}
    (p : hdr.persistent = false) (cp : c.persistent = false) (cf : c.frozen = false)
    (pos : 1 ≤ n) (fits : n ≤ stickyRefCountThreshold) :
    SpecRcRel { hdr with refCount := UInt32.ofNat n } { c with rc := n } := by
  have exactN := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt fits stickyRefCountThreshold_lt_uint32_size)
  refine ⟨p.trans cp.symm, ?_, Or.inr (Or.inr ⟨cp, cf, pos, fits, exactN⟩)⟩
  change Header.isFrozen _ = c.frozen
  rw [cf, Header.isFrozen_eq_false_iff]
  simpa only [exactN] using fits

/-- A property of related heaps that survives every header write by which counts
change, objects become persistent, or a block is released. -/
def CountStable (tables : ClosureTables) (m : AddrMap)
    (I : Spec.Heap .bits32 → MemoryState → Prop) : Prop :=
  ∀ {h s l c a hdr next new t}, HeapRel tables h s m → h[l]? = some c → c.live = true → m l = some a →
    s.readLiveHeader a = .ok hdr →
    (next.live = true → next.object = c.object ∧
      new = {hdr with persistent := new.persistent, refCount := new.refCount} ∧ SpecRcRel new next) →
    (next.live = true → new.persistent = true → new.refCount = 0) →
    writeLiveHeader s a new = .ok t → I h s → I (h.setIfInBounds l next) t

theorem HeapRel.update_with (rel : HeapRel tables h s m)
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    (atCell : h[l]? = some c) (alive : c.live = true) (map : m l = some a)
    (read : s.readLiveHeader a = .ok hdr)
    {next : Spec.HeapCell .bits32} {new : Header}
    (post : next.live = true → next.object = c.object ∧
      new = {hdr with persistent := new.persistent, refCount := new.refCount} ∧
      SpecRcRel new next)
    (counted : next.live = true → new.persistent = true → new.refCount = 0) :
    ∃ t, writeLiveHeader s a new = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables (h.setIfInBounds l next) t m ∧ I (h.setIfInBounds l next) t := by
  obtain ⟨t, ok, cursor, next⟩ := rel.update_header atCell alive map read post
  exact ⟨t, ok, cursor, next, stable rel atCell alive map read post counted ok inv⟩

/-- Bulk increment on any live object. Saturation is sticky and does not
allocate, even when the increment is larger than the word size. -/
theorem HeapRel.inc_with (rel : HeapRel tables h s m)
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    {ref : Spec.ObjectRef .bits32} (val : SpecObjectRel m a (.object ref))
    {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (step : Spec.retains h (.object ref) n check = .ok h') :
    ∃ t, incrementReference s a n check = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ I h' t := by
  unfold Spec.retains Spec.ensure at step
  split at step
  · simp only [bind, Except.bind] at step
    cases val with
    | tagged v fit =>
      cases check with
      | false => simp at step
      | true =>
        simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
        subst h'
        refine ⟨s, ?_, rfl, rel, inv⟩
        rw [incrementReference, classify_encodeImmediate_bits32]
        rfl
    | heap l w map heap =>
      cases live : Spec.live h l with
      | error => simp [live] at step
      | ok cell =>
        simp only [live, pure, Except.pure, Except.ok.injEq] at step
        subst h'
        obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
        obtain ⟨head, read, _, ⟨pers, frozen, rc⟩, obj⟩ := rel.at_live atCell alive map
        rw [incrementReference, heap]
        simp only [read, liftMemory, bind, Except.bind, obj.not_promoted read, Bool.false_eq_true,
          ↓reduceIte]
        by_cases keep : head.persistent || head.isFrozen
        · have retained : cell.retain n = cell := by
            rw [pers, frozen] at keep
            rcases Bool.or_eq_true_iff.mp keep with p | f
            · simp [Spec.HeapCell.retain, p]
            · simp [Spec.HeapCell.retain, f]
          rw [retained, set_existing atCell, ite_eq_left keep]
          exact ⟨s, rfl, rfl, rel, inv⟩
        rw [ite_eq_right keep]
        have flags := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr keep)
        have cp := pers.symm.trans flags.1
        have cf := frozen.symm.trans flags.2
        rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, _, eq⟩
        · rw [cp] at p
          contradiction
        · rw [cf] at f
          contradiction
        rw [eq]
        unfold Spec.HeapCell.retain
        have guard : (!cell.live || cell.frozen || cell.persistent) = false := by simp [alive, cf, cp]
        simp only [guard, Bool.false_eq_true, ↓reduceIte]
        by_cases fit : cell.rc + n ≤ stickyRefCountThreshold
        · have small : ¬cell.rc + n > Spec.maxExactRC := by rw [bits32_maxExactRC_eq]; omega
          rw [ite_eq_left fit, ite_eq_right small]
          exact rel.update_with stable inv atCell alive map read (fun _ =>
            ⟨rfl, rfl, exact_count flags.1 cp cf (by omega) fit⟩) fun _ p => Bool.noConfusion (flags.1.symm.trans p)
        · have large : cell.rc + n > Spec.maxExactRC := by rw [bits32_maxExactRC_eq]; omega
          rw [ite_eq_right fit, ite_eq_left large]
          exact rel.update_with stable inv atCell alive map read (fun _ =>
            ⟨rfl, rfl, pers, Header.isFrozen_frozenRefCount head, Or.inr (Or.inl ⟨cp, rfl⟩)⟩) fun _ p => Bool.noConfusion (flags.1.symm.trans p)
  · simp [bind, Except.bind] at step

theorem CountStable.trivial : CountStable tables m fun _ _ => True :=
  fun _ _ _ _ _ _ _ _ _ => True.intro

theorem HeapRel.inc (rel : HeapRel tables h s m)
    {ref : Spec.ObjectRef .bits32} (val : SpecObjectRel m a (.object ref))
    {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (step : Spec.retains h (.object ref) n check = .ok h') :
    ∃ t, incrementReference s a n check = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m := by
  obtain ⟨t, ok, cursor, next, _⟩ := rel.inc_with (I := fun _ _ => True) CountStable.trivial True.intro val step
  exact ⟨t, ok, cursor, next⟩

/-- Bulk increment on any related object-or-erased value. Checked retains of
`.erased` (physical zero sentinel) and tagged immediates are no-ops; heap
objects update their header or freeze at `2^31 - 1`. -/
theorem HeapRel.inc_value_with (rel : HeapRel tables h s m)
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (step : Spec.retains h v n check = .ok h') :
    ∃ t, incrementReference s a n check = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ I h' t := by
  cases val with
  | erased =>
    unfold Spec.retains Spec.ensure at step
    split at step
    · cases check with
      | false => simp [bind, Except.bind] at step
      | true =>
        simp only [↓reduceIte, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at step
        subst h'
        refine ⟨s, ?_, rfl, rel, inv⟩
        rw [incrementReference, Word32.classify_zero]
        rfl
    · simp [bind, Except.bind] at step
  | tagged v fit =>
    exact rel.inc_with stable inv (.tagged v fit) step
  | heap l a map heap =>
    exact rel.inc_with stable inv (.heap l a map heap) step

theorem HeapRel.inc_value (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    {n : Nat} {check : Bool} {h' : Spec.Heap .bits32}
    (step : Spec.retains h v n check = .ok h') :
    ∃ t, incrementReference s a n check = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m := by
  obtain ⟨t, ok, cursor, next, _⟩ := rel.inc_value_with (I := fun _ _ => True) CountStable.trivial True.intro val step
  exact ⟨t, ok, cursor, next⟩

private theorem release_at (depth : Nat)
    {fuel : Nat} {h' : Spec.Heap .bits32} {v : Spec.Value .bits32} {check : Bool}
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I)
    (rel : HeapRel tables h s m) (inv : I h s) (val : SpecObjectRel m a v)
    (enough : liveCount h ≤ fuel)
    (checks : (v = .erased ∨ ∃ p b, v = .object (.tagged p b)) → check = true)
    (step : Spec.releaseAt depth h v = .ok h') :
    ∃ t, decrementReferenceOnceFuel fuel s a check tables.descriptors = .ok t ∧
      t.heapCursor = s.heapCursor ∧ liveCount h' ≤ liveCount h ∧
      HeapRel tables h' t m ∧ I h' t := by
  induction depth using Nat.strongRecOn generalizing h h' s a fuel v check with
  | ind depth ih =>
    cases val with
    | erased =>
      have chk := checks (.inl rfl)
      simp [Spec.releaseAt] at step
      subst h'
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [decrementReferenceOnceFuel, Word32.classify_zero, chk]; rfl)
    | tagged p b =>
      have chk := checks (.inr ⟨p, b, rfl⟩)
      simp [Spec.releaseAt] at step
      subst h'
      refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
      cases fuel <;> (rw [decrementReferenceOnceFuel, classify_encodeImmediate_bits32, chk]; rfl)
    | heap loc word map heap =>
      cases depth with
      | zero => simp [Spec.releaseAt] at step
      | succ depth =>
        rw [Spec.releaseAt] at step
        cases live : Spec.live h loc with
        | error => simp [live, bind, Except.bind] at step
        | ok cell =>
          obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
          obtain ⟨head, read, _, ⟨pers, frozen, rc⟩, obj⟩ := rel.at_live atCell alive map
          let dead := h.setIfInBounds loc {cell with live := false, rc := 0}
          have drop : liveCount dead + 1 = liveCount h := liveCount_markDead atCell alive
          cases fuel with
          | zero => omega
          | succ fuel =>
            simp only [live, bind, Except.bind] at step
            rw [decrementReferenceOnceFuel, heap]
            simp only [read, liftMemory, bind, Except.bind, obj.not_promoted read,
              Bool.false_eq_true, ↓reduceIte]
            by_cases keep : cell.persistent || cell.frozen
            · simp only [keep, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
              subst h'
              refine ⟨s, ?_, rfl, Nat.le_refl _, rel, inv⟩
              simp [pers, frozen, keep, pure, Except.pure]
            rw [ite_eq_right keep] at step
            rw [ite_eq_right (by rw [pers, frozen]; exact keep)]
            have flags := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr keep)
            rcases rc with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, pos, max, eq⟩
            · rw [flags.1] at p
              contradiction
            · rw [flags.2] at f
              contradiction
            have nonzero : (head.refCount == 0) = false := by
              apply beq_eq_false_iff_ne.mpr
              intro zero
              rw [zero] at eq
              have : (0 : UInt32).toNat = 0 := rfl
              omega
            rw [nonzero, eq]
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [Spec.ensure, show cell.rc > 0 from pos, decide_true, ↓reduceIte] at step
            by_cases many : 1 < cell.rc
            · simp only [many, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at step
              subst h'
              rw [ite_eq_left many]
              obtain ⟨t, ok, cursor, result⟩ := rel.update_with stable inv atCell alive map read
                (next := {cell with rc := cell.rc - 1})
                (new := {head with refCount := UInt32.ofNat (cell.rc - 1)}) (fun _ =>
                  ⟨rfl, rfl, exact_count (pers.trans flags.1) flags.1 flags.2 (by omega) (by omega)⟩)
                  fun _ p => Bool.noConfusion ((pers.trans flags.1).symm.trans p)
              exact ⟨t, ok, cursor, Nat.le_of_eq (liveCount_update_live atCell rfl), result⟩
            · rw [ite_eq_right many]
              have fold : cell.object.fields.toList.foldlM (Spec.releaseAt depth) dead = .ok h' := by
                simpa [dead, many, Array.foldlM_toList] using step
              obtain ⟨words, owned, len, children⟩ := obj.owned read
              obtain ⟨mid, marked, cursor, related⟩ := rel.update_with stable inv atCell alive map read
                (next := {cell with live := false, rc := 0}) (new := head.forRelease)
                (fun impossible => by cases impossible) (fun impossible => by cases impossible)
              obtain ⟨t, ok, cursor', count, result⟩ :=
                release_children (addrMap := m) (depth := depth) (fuel := fuel)
                  tables.descriptors (fun h s => HeapRel tables h s m ∧ I h s)
                  (fun r child size released =>
                    ih depth (Nat.lt_succ_self depth) r.1 r.2 child size (fun _ => rfl) released)
                  words cell.object.fields.toList dead h' mid (by simpa using len)
                  (fun i w v hw hv => children i w v hw (by simpa using hv))
                  related (by omega) fold
              refine ⟨t, ?_, cursor'.trans cursor, by omega, result⟩
              rw [owned, marked]
              exact ok

/-- Recursive decrement on heterogeneous heaps, including closure captures
and the initialized prefix of arrays. No fuel or layout premise is needed
from the caller beyond the existing heap and operand relations. -/
theorem HeapRel.dec_with (rel : HeapRel tables h s m)
    {I : Spec.Heap .bits32 → MemoryState → Prop} (stable : CountStable tables m I) (inv : I h s)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    {check : Bool} {known : Option Nat} {h' : Spec.Heap .bits32}
    (step : Spec.release h v check known = .ok h') :
    ∃ t, decrementReferenceOnce s a check tables.descriptors = .ok t ∧
      t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m ∧ I h' t := by
  obtain ⟨checks, release⟩ := spec_release_decompose step
  obtain ⟨t, ok, cursor, _, result⟩ :=
    release_at h.size stable rel inv val (Nat.le_trans rel.liveCount_le_fuel (Nat.le_succ _)) checks release
  exact ⟨t, ok, cursor, result⟩

theorem HeapRel.dec (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    {check : Bool} {known : Option Nat} {h' : Spec.Heap .bits32}
    (step : Spec.release h v check known = .ok h') :
    ∃ t, decrementReferenceOnce s a check tables.descriptors = .ok t ∧
      t.heapCursor = s.heapCursor ∧ HeapRel tables h' t m := by
  obtain ⟨t, ok, cursor, next, _⟩ := rel.dec_with (I := fun _ _ => True) CountStable.trivial True.intro val step
  exact ⟨t, ok, cursor, next⟩

end Fir.Wasm.Concrete.SpecHeap
