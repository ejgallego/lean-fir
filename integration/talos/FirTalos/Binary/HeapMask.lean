module

public import Fir.Wasm.Concrete.HeapRefinement

/-!
# Memory with private data

The linked module keeps data of its own in memory: the links between released
blocks and the panic report. The hosted model does not have them. So the two
memories agree only on the bytes `P` that belong to the program.

The proofs of the helpers compare a whole memory with a model memory. They
still apply: a hosted operation gives the same result on any memory that
agrees on `P`, and it leaves the private bytes as they were.
-/

@[expose] public section

set_option autoImplicit false
namespace Fir.Wasm.Concrete

/-- The two memories agree on the bytes of the program. -/
def Shares (P : Nat → Prop) (m m' : LinearMemory) : Prop := ∀ x, P x → m'[x]? = m[x]?

/-- The private bytes have not changed. -/
structure KeepsPrivate (P : Nat → Prop) (m m' : LinearMemory) : Prop where
  size : m'.size = m.size
  same : ∀ x, ¬ P x → m'[x]? = m[x]?

variable {P : Nat → Prop} {m m' r : LinearMemory}

theorem KeepsPrivate.refl : KeepsPrivate P m m := ⟨rfl, fun _ _ => rfl⟩

theorem KeepsPrivate.trans {m₁ m₂ m₃ : LinearMemory} (a : KeepsPrivate P m₁ m₂) (b : KeepsPrivate P m₂ m₃) : KeepsPrivate P m₁ m₃ :=
  ⟨b.size.trans a.size, fun x h => (b.same x h).trans (a.same x h)⟩

/-- A write into the bytes of the program has the same effect on both memories. -/
def Carries (P : Nat → Prop) (write : LinearMemory → Except MemoryError LinearMemory) : Prop :=
  ∀ {m m' r}, Shares P m m' → write m = .ok r → ∃ r', write m' = .ok r' ∧ Shares P r r' ∧ KeepsPrivate P m' r'

theorem Carries.bind {f g : LinearMemory → Except MemoryError LinearMemory} (first : Carries P f) (second : Carries P g) :
    Carries P (fun m => f m >>= g) := by
  intro m m' r shares ran
  cases h : f m with
  | error e => simp only [h] at ran; cases ran
  | ok k =>
    simp only [h] at ran
    obtain ⟨k', h', shares', keeps⟩ := first shares h
    obtain ⟨r', h'', shares'', keeps'⟩ := second shares' ran
    exact ⟨r', by simp only [h']; exact h'', shares'', keeps.trans keeps'⟩

theorem carries_byte {a : Nat} (v : UInt8) (inside : P a) : Carries P (·.writeByte a v) := by
  intro m m' r shares ran
  simp only [LinearMemory.writeByte] at ran ⊢
  split at ran
  · next lt =>
    cases ran
    have lt' : a < m'.size := by
      have := shares a inside
      rw [Array.getElem?_eq_getElem lt] at this
      exact (Array.getElem?_eq_some_iff.mp this).1
    refine ⟨_, dite_eq_left lt', fun x px => ?_, by simp, fun x px => ?_⟩
    · by_cases eq : a = x
      · subst eq; simp [lt, lt']
      · simp only [Array.getElem?_set, eq, ite_false]; exact shares x px
    · have : a ≠ x := fun eq => px (eq ▸ inside)
      simp [this]
  · cases ran

theorem carries_word {a : Nat} (v : UInt32) (inside : ∀ i, i < 4 → P (a + i)) : Carries P (·.writeUInt32 a v) :=
  Carries.bind (carries_byte _ (inside 0 (by omega))) (Carries.bind (carries_byte _ (inside 1 (by omega)))
    (Carries.bind (carries_byte _ (inside 2 (by omega))) (carries_byte _ (inside 3 (by omega)))))

theorem carries_words (vs : List UInt32) : ∀ {a : Nat}, (∀ i, i < 4 * vs.length → P (a + i)) → Carries P (·.writeUInt32s a vs) := by
  induction vs with
  | nil => intro a _ m m' r shares ran; cases ran; exact ⟨m', rfl, shares, .refl⟩
  | cons v vs ih =>
    intro a inside
    refine Carries.bind (carries_word v fun i lt => inside i (by rw [List.length_cons]; omega)) (ih fun i lt => ?_)
    have := inside (4 + i) (by rw [List.length_cons]; omega)
    rwa [← Nat.add_assoc] at this

/-! ## Reads -/

/-- A read of the bytes of the program gives the same value in both memories. -/
def Sees {α : Type} (P : Nat → Prop) (read : LinearMemory → Except MemoryError α) : Prop :=
  ∀ {m m' v}, Shares P m m' → read m = .ok v → read m' = .ok v

theorem sees_byte {a : Nat} (inside : P a) : Sees P (·.readByte a) := by
  intro m m' v shares read
  simp only [LinearMemory.readByte] at read ⊢
  rw [shares a inside]
  split at read
  · exact read
  · cases read

/-- One read of the first memory, repeated on the second one. -/
local macro "see " h:ident read:term : tactic =>
  `(tactic| (split at $h:ident
             · cases $h:ident
             rename_i got $h:ident
             have here := ($read) got
             dsimp only [Nat.add_zero] at here
             rw [here]
             dsimp only at $h:ident ⊢
             clear here))

theorem sees_word {a : Nat} (inside : ∀ i, i < 4 → P (a + i)) : Sees P (·.readUInt32 a) := by
  intro m m' v shares read
  simp only [LinearMemory.readUInt32, bind, Except.bind] at read ⊢
  see read (sees_byte (inside 0 (by omega)) shares)
  see read (sees_byte (inside 1 (by omega)) shares)
  see read (sees_byte (inside 2 (by omega)) shares)
  see read (sees_byte (inside 3 (by omega)) shares)
  exact read

theorem sees_header {a : Word32} (inside : ∀ i, i < headerBytes → P (a.value + i)) : Sees P (Header.read · a) := by
  have at_ (o : Nat) (le : o + 4 ≤ headerBytes) : Sees P (·.readUInt32 (a.value + o)) :=
    sees_word fun i lt => by rw [Nat.add_assoc]; exact inside _ (by omega)
  intro m m' v shares read
  simp only [Header.read, bind, Except.bind] at read ⊢
  see read (at_ headerKindOffset (by decide) shares)
  split at read
  · see read (at_ headerFlagsOffset (by decide) shares)
    see read (at_ headerRefCountOffset (by decide) shares)
    see read (at_ headerAllocationBytesOffset (by decide) shares)
    see read (at_ headerAux0Offset (by decide) shares)
    see read (at_ headerAux1Offset (by decide) shares)
    see read (at_ headerAux2Offset (by decide) shares)
    see read (at_ headerAux3Offset (by decide) shares)
    exact read
  · cases read

/-! ## The heap -/

/-- The two heaps agree on the bytes of the program and on the frontier. -/
structure SharesHeap (P : Nat → Prop) (s s' : MemoryState) : Prop where
  bytes : Shares P s.memory s'.memory
  size : s.memory.size ≤ s'.memory.size
  cursor : s'.heapCursor = s.heapCursor

variable {s s' t : MemoryState}

theorem SharesHeap.header (shares : SharesHeap P s s') {a : Word32} {hdr : Header}
    (inside : ∀ i, i < headerBytes → P (a.value + i)) (read : s.readLiveHeader a = .ok hdr) : s'.readLiveHeader a = .ok hdr := by
  unfold MemoryState.readLiveHeader at read ⊢
  split at read
  · next heap =>
    rw [ite_eq_left heap]
    cases h : Header.read s.memory a with
    | error e => rw [h] at read; cases read
    | ok hdr' =>
      rw [h] at read
      rw [show Header.read s'.memory a = _ from sees_header inside shares.bytes h]
      have := shares.size
      simp only [bind, Except.bind, pure, Except.pure] at read ⊢
      repeat' split at read
      all_goals first
        | cases read; done
        | skip
      all_goals simp_all <;> omega
  · cases read

/-- A write of a header, on both sides. -/
theorem SharesHeap.write (shares : SharesHeap P s s') {a : Word32} {hdr : Header}
    (inside : ∀ i, i < headerBytes → P (a.value + i)) (ran : writeLiveHeader s a hdr = .ok t) :
    ∃ t', writeLiveHeader s' a hdr = .ok t' ∧ SharesHeap P t t' ∧ KeepsPrivate P s'.memory t'.memory := by
  unfold writeLiveHeader at ran ⊢
  cases h : hdr.write s.memory a with
  | error e => rw [h] at ran; cases e <;> cases ran
  | ok m =>
    rw [h] at ran
    cases ran
    obtain ⟨m', h', shares', keeps⟩ := carries_words hdr.words inside shares.bytes h
    have same := (carries_words (P := fun _ => True) hdr.words (fun _ _ => trivial) (fun _ _ => rfl) h)
    obtain ⟨_, h'', _, keeps'⟩ := same
    cases (show hdr.write s.memory a = _ from h'').symm.trans h
    refine ⟨{ s' with memory := m' }, ?_, ⟨shares', ?_, shares.cursor⟩, keeps⟩
    · rw [show hdr.write s'.memory a = _ from h']; rfl
    · rw [show m'.size = _ from keeps.size, show m.size = _ from keeps'.size]; exact shares.size

/-- The increment, on both sides. The header of a live object is among the bytes of the program. -/
theorem SharesHeap.increment (shares : SharesHeap P s s') {a : Word32} {amount : Nat} {check : Bool}
    (inside : ∀ hdr, s.readLiveHeader a = .ok hdr → ∀ i, i < headerBytes → P (a.value + i))
    (ran : incrementReference s a amount check = .ok t) :
    ∃ t', incrementReference s' a amount check = .ok t' ∧ SharesHeap P t t' ∧ KeepsPrivate P s'.memory t'.memory := by
  unfold incrementReference at ran ⊢
  split at ran
  case h_2 =>
    cases h : s.readLiveHeader a with
    | error e => rw [h] at ran; cases e <;> cases ran
    | ok hdr =>
      rw [h] at ran
      rw [shares.header (inside hdr h) h]
      simp only [liftMemory, bind, Except.bind, pure, Except.pure] at ran ⊢
      split
      · next c =>
        rw [ite_eq_left c] at ran
        split
        · next c' => rw [ite_eq_left c'] at ran; cases ran; exact ⟨s', rfl, shares, .refl⟩
        · next c' => rw [ite_eq_right c'] at ran; cases ran
      · next c =>
        rw [ite_eq_right c] at ran
        split
        · next c' => rw [ite_eq_left c'] at ran; cases ran; exact ⟨s', rfl, shares, .refl⟩
        · next c' =>
          rw [ite_eq_right c'] at ran
          split
          · next c'' => rw [ite_eq_left c''] at ran; exact shares.write (inside hdr h) ran
          · next c'' => rw [ite_eq_right c''] at ran; exact shares.write (inside hdr h) ran
  case h_4 => cases ran
  all_goals
    split at ran
    · next c => cases ran; exact ⟨s', ite_eq_left c, shares, .refl⟩
    · cases ran

end Fir.Wasm.Concrete
