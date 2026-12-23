import Fir.Wasm.Bits32.Layout

/-!
# Pure Wasm32 Single-Threaded Sticky Reference Counting (`m_rc : i32`)

Mathematical model and refinement proofs for Lean `v4.37.0-rc2`'s 32-bit signed
header reference-count word (`m_rc`) matching `ObjectLayoutLimits.leanC`
(`stickyThreshold = 2^31 - 1 = INT_MAX`):

- `m_rc = 0`: persistent (`persistent = true, frozen = false, rc = 0`)
- `1 ≤ m_rc ≤ 2^31 - 1`: live finite positive count (`persistent = false, frozen = false`)
- `2^31 ≤ m_rc < 2^32` (signed 32-bit `< 0`, canonical word `0x80000000`):
  sticky frozen (`persistent = false, frozen = true`, non-exclusive and never freed)

Bulk increments past `2^31 - 1` transition permanently to the sticky frozen state
without 32-bit wraparound or trapping.
-/

namespace Fir.Wasm.Bits32

open Fir.LeanIR

/-- Maximum finite positive single-threaded RC (`INT_MAX = 2^31 - 1`), matching
`ObjectLayoutLimits.leanC.rcPolicy`. -/
def stickyThreshold : Nat := 2 ^ 31 - 1

theorem stickyThreshold_eq : stickyThreshold = 2147483647 := rfl

theorem stickyThreshold_eq_leanC :
    ObjectLayoutLimits.leanC.rcPolicy = .stickyFreeze stickyThreshold := rfl

/-- Persistent header RC word (`m_rc = 0`). -/
def persistentWord : Word32 := Word32.zero

/-- Freshly allocated exclusive header RC word (`m_rc = 1`). -/
def exclusiveWord : Word32 := ⟨1, by decide⟩

/-- Canonical sticky-frozen header RC word (`0x80000000 = 2^31`, signed `INT32_MIN`). -/
def frozenWord : Word32 := ⟨2 ^ 31, by decide⟩

@[simp] theorem persistentWord_value : persistentWord.value = 0 := rfl
@[simp] theorem exclusiveWord_value : exclusiveWord.value = 1 := rfl
@[simp] theorem frozenWord_value : frozenWord.value = 2 ^ 31 := rfl

/-! ## Concrete Word-Level RC Operations -/

/-- Whether a header RC word encodes a persistent object (`m_rc == 0`). -/
def isPersistent (word : Word32) : Bool :=
  decide (word.value = 0)

/-- Whether a header RC word encodes a sticky-frozen object (`m_rc < 0` as signed
`i32`, i.e., `word.value > 2^31 - 1`). -/
def isFrozen (word : Word32) : Bool :=
  decide (stickyThreshold < word.value)

/-- Whether a header RC word encodes an exclusive live object (`m_rc == 1`). -/
def isExclusive (word : Word32) : Bool :=
  decide (word.value = 1)

/-- Whether a header RC word is shared (`!isExclusive`, matching `EmitC.lean`). -/
def isSharedWord (word : Word32) : Bool :=
  !isExclusive word

/-- Whether a header RC word carries a live finite positive count (`1 ≤ m_rc ≤ 2^31 - 1`). -/
def isFiniteLive (word : Word32) : Bool :=
  !isPersistent word && !isFrozen word

@[simp] theorem isPersistent_persistentWord : isPersistent persistentWord = true := rfl
@[simp] theorem isFrozen_persistentWord : isFrozen persistentWord = false := rfl
@[simp] theorem isExclusive_persistentWord : isExclusive persistentWord = false := rfl

@[simp] theorem isPersistent_exclusiveWord : isPersistent exclusiveWord = false := rfl
@[simp] theorem isFrozen_exclusiveWord : isFrozen exclusiveWord = false := rfl
@[simp] theorem isExclusive_exclusiveWord : isExclusive exclusiveWord = true := rfl

@[simp] theorem isPersistent_frozenWord : isPersistent frozenWord = false := rfl
@[simp] theorem isFrozen_frozenWord : isFrozen frozenWord = true := rfl
@[simp] theorem isExclusive_frozenWord : isExclusive frozenWord = false := rfl

theorem isPersistent_iff (word : Word32) :
    isPersistent word = true ↔ word.value = 0 := by
  simp [isPersistent]

theorem isFrozen_iff (word : Word32) :
    isFrozen word = true ↔ stickyThreshold < word.value := by
  simp [isFrozen]

theorem isExclusive_iff (word : Word32) :
    isExclusive word = true ↔ word.value = 1 := by
  simp [isExclusive]

theorem isFiniteLive_iff (word : Word32) :
    isFiniteLive word = true ↔ 1 ≤ word.value ∧ word.value ≤ stickyThreshold := by
  unfold isFiniteLive isPersistent isFrozen
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem rcWord_trichotomy (word : Word32) :
    isPersistent word = true ∨ isFrozen word = true ∨ isFiniteLive word = true := by
  by_cases h0 : word.value = 0
  · exact Or.inl (by simp [isPersistent, h0])
  · by_cases hF : stickyThreshold < word.value
    · exact Or.inr (Or.inl (by simp [isFrozen, hF]))
    · exact Or.inr (Or.inr ((isFiniteLive_iff word).mpr (by omega)))

theorem isPersistent_not_frozen {word : Word32} (h : isPersistent word = true) :
    isFrozen word = false := by
  have h0 := (isPersistent_iff word).mp h
  simp [isFrozen, h0, stickyThreshold]

theorem isFrozen_not_persistent {word : Word32} (h : isFrozen word = true) :
    isPersistent word = false := by
  have hF := (isFrozen_iff word).mp h
  unfold stickyThreshold at hF
  simp only [isPersistent, decide_eq_false_iff_not]
  omega

theorem isFrozen_not_exclusive {word : Word32} (h : isFrozen word = true) :
    isExclusive word = false := by
  have hF := (isFrozen_iff word).mp h
  unfold stickyThreshold at hF
  simp only [isExclusive, decide_eq_false_iff_not]
  omega

theorem isPersistent_not_exclusive {word : Word32} (h : isPersistent word = true) :
    isExclusive word = false := by
  have h0 := (isPersistent_iff word).mp h
  simp [isExclusive, h0]

/-- Concrete word-level sticky increment by `amount : Nat`.
No-op on persistent or frozen words; saturates to `frozenWord` (`0x80000000`)
whenever `word.value + amount > stickyThreshold`, never wrapping or trapping. -/
def incWord (word : Word32) (amount : Nat) : Word32 :=
  if isPersistent word || isFrozen word then
    word
  else if h : word.value + amount ≤ stickyThreshold then
    ⟨word.value + amount, by
      unfold stickyThreshold at h
      unfold wordModulus
      omega⟩
  else
    frozenWord

/-- Result of a decrement operation: either retain an updated state or release. -/
inductive RcDecResult (α : Type) where
  | keep (state : α)
  | release
  deriving DecidableEq, BEq, Repr, Inhabited

def RcDecResult.isRelease {α : Type} : RcDecResult α → Bool
  | .keep _  => false
  | .release => true

/-- Concrete word-level sticky decrement.
No-op on persistent or frozen words; signals `.release` iff `word.value = 1`;
otherwise decrements by 1. -/
def decWord (word : Word32) : RcDecResult Word32 :=
  if isPersistent word || isFrozen word then
    .keep word
  else if word.value = 1 then
    .release
  else
    .keep ⟨word.value - 1, by
      have hLt := word.isLt
      omega⟩

/-- Concrete word-level `markPersistent` (transitions any live object to `m_rc = 0`). -/
def markPersistentWord (_word : Word32) : Word32 :=
  persistentWord

/-! ## Concrete Algebraic Properties & Wasm32 Lowering Equivalences -/

@[simp] theorem incWord_zero (word : Word32) : incWord word 0 = word := by
  unfold incWord
  split
  · rfl
  · rename_i hNot
    have hNotP : isPersistent word = false := by
      cases hP : isPersistent word <;> simp [hP] at hNot ⊢
    have hNotF : isFrozen word = false := by
      cases hF : isFrozen word <;> simp [hNotP, hF] at hNot ⊢
    have hLe : word.value + 0 ≤ stickyThreshold := by
      simp only [isFrozen, decide_eq_false_iff_not] at hNotF
      omega
    simp only [hLe, ↓reduceDIte]
    exact Word32.ext (Nat.add_zero _)

theorem incWord_persistent {word : Word32} (h : isPersistent word = true) (amount : Nat) :
    incWord word amount = word := by
  simp [incWord, h]

theorem incWord_frozen {word : Word32} (h : isFrozen word = true) (amount : Nat) :
    incWord word amount = word := by
  simp [incWord, h]

theorem decWord_persistent {word : Word32} (h : isPersistent word = true) :
    decWord word = .keep word := by
  simp [decWord, h]

theorem decWord_frozen {word : Word32} (h : isFrozen word = true) :
    decWord word = .keep word := by
  simp [decWord, h]

theorem decWord_isRelease_eq_isExclusive (word : Word32) :
    (decWord word).isRelease = isExclusive word := by
  unfold decWord
  by_cases hP : isPersistent word = true
  · simp [hP, RcDecResult.isRelease, isPersistent_not_exclusive hP]
  · by_cases hF : isFrozen word = true
    · simp [hF, RcDecResult.isRelease, isFrozen_not_exclusive hF]
    · have hPf : isPersistent word = false := Bool.eq_false_iff.mpr hP
      have hFf : isFrozen word = false := Bool.eq_false_iff.mpr hF
      simp only [hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : word.value = 1
      · simp [h1, RcDecResult.isRelease, isExclusive]
      · simp [h1, RcDecResult.isRelease, isExclusive]

/-- Bulk increment is associative across the sticky-freeze boundary: incrementing
by `a` and then by `b` yields the exact same word as incrementing by `a + b`. -/
theorem incWord_add (word : Word32) (a b : Nat) :
    incWord (incWord word a) b = incWord word (a + b) := by
  by_cases hP : isPersistent word = true
  · simp [incWord_persistent hP]
  · by_cases hF : isFrozen word = true
    · simp [incWord_frozen hF]
    · have hPf : isPersistent word = false := Bool.eq_false_iff.mpr hP
      have hFf : isFrozen word = false := Bool.eq_false_iff.mpr hF
      have ⟨hPos, hLe⟩ := (isFiniteLive_iff word).mp (by simp [isFiniteLive, hPf, hFf])
      unfold incWord
      simp only [hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases ha : word.value + a ≤ stickyThreshold
      · simp only [ha, ↓reduceDIte]
        have hMidP : isPersistent ⟨word.value + a, by unfold stickyThreshold at ha; unfold wordModulus; omega⟩ = false := by
          simp only [isPersistent, decide_eq_false_iff_not]; omega
        have hMidF : isFrozen ⟨word.value + a, by unfold stickyThreshold at ha; unfold wordModulus; omega⟩ = false := by
          simp only [isFrozen, decide_eq_false_iff_not]; omega
        simp only [hMidP, hMidF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        by_cases hab : word.value + a + b ≤ stickyThreshold
        · have hab' : word.value + (a + b) ≤ stickyThreshold := by omega
          simp only [hab, hab', ↓reduceDIte]
          exact Word32.ext (by simp only; omega)
        · have hab' : ¬ (word.value + (a + b) ≤ stickyThreshold) := by omega
          simp only [hab, hab', ↓reduceDIte]
      · have hab' : ¬ (word.value + (a + b) ≤ stickyThreshold) := by omega
        simp only [ha, hab', ↓reduceDIte, isPersistent_frozenWord, isFrozen_frozenWord,
          Bool.false_or, ↓reduceIte]

/-- For a single increment (`amount = 1`) on a live finite word, sticky
increment agrees identically with wrapping 32-bit `i32.add word 1`: adding 1 to
`0x7FFFFFFF` wraps cleanly to `0x80000000 = frozenWord`. -/
theorem incWord_one_eq_wrapping_add {word : Word32}
    (hFinite : isFiniteLive word = true) :
    incWord word 1 = Word32.ofNatMod (word.value + 1) := by
  have ⟨hPos, hLe⟩ := (isFiniteLive_iff word).mp hFinite
  have hPf : isPersistent word = false := by
    simp only [isPersistent, decide_eq_false_iff_not]; omega
  have hFf : isFrozen word = false := by
    simp only [isFrozen, decide_eq_false_iff_not]; omega
  unfold incWord
  simp only [hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  apply Word32.ext
  by_cases hSat : word.value + 1 ≤ stickyThreshold
  · simp only [hSat, ↓reduceDIte, Word32.ofNatMod_value]
    have hLt : word.value + 1 < wordModulus := by
      unfold stickyThreshold at hSat; unfold wordModulus; omega
    exact (Nat.mod_eq_of_lt hLt).symm
  · simp only [hSat, ↓reduceDIte, frozenWord_value, Word32.ofNatMod_value]
    have hEq : word.value + 1 = 2 ^ 31 := by
      unfold stickyThreshold at hLe hSat; omega
    rw [hEq]
    decide

/-- Overflow-free Wasm32 `i32` subtraction check for bulk increment: on any
finite live word, `amount ≤ stickyThreshold - word.value` is equivalent to
`word.value + amount ≤ stickyThreshold`. -/
theorem bulk_inc_overflow_free_check {word : Word32}
    (hFinite : isFiniteLive word = true) (amount : Nat) :
    amount ≤ stickyThreshold - word.value ↔ word.value + amount ≤ stickyThreshold := by
  have ⟨_, hLe⟩ := (isFiniteLive_iff word).mp hFinite
  omega

/-- Decrementing immediately after a non-saturating increment restores the
original finite live word. -/
theorem decWord_incWord_one {word : Word32}
    (hFinite : isFiniteLive word = true)
    (hRoom : word.value + 1 ≤ stickyThreshold) :
    decWord (incWord word 1) = .keep word := by
  have ⟨hPos, _⟩ := (isFiniteLive_iff word).mp hFinite
  have hPf : isPersistent word = false := by
    simp only [isPersistent, decide_eq_false_iff_not]; omega
  have hFf : isFrozen word = false := by
    simp only [isFrozen, decide_eq_false_iff_not]; omega
  unfold incWord
  simp only [hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hRoom, ↓reduceDIte]
  unfold decWord
  have hNextP : isPersistent ⟨word.value + 1, by unfold stickyThreshold at hRoom; unfold wordModulus; omega⟩ = false := by
    simp only [isPersistent, decide_eq_false_iff_not]; omega
  have hNextF : isFrozen ⟨word.value + 1, by unfold stickyThreshold at hRoom; unfold wordModulus; omega⟩ = false := by
    simp only [isFrozen, decide_eq_false_iff_not]; omega
  have hNe1 : word.value + 1 ≠ 1 := by omega
  simp only [hNextP, hNextF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNe1]
  exact congrArg RcDecResult.keep (Word32.ext (by simp only; omega))

/-! ## Abstract RC State and Refinement Relation -/

/-- Abstract single-cell RC state matching `HeapCell` in Final Impure LCNF. -/
structure RcState where
  rc : Nat
  persistent : Bool
  frozen : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

def RcState.isExclusive (st : RcState) : Bool :=
  !st.persistent && !st.frozen && decide (st.rc = 1)

def RcState.isShared (st : RcState) : Bool :=
  !st.isExclusive

/-- Abstract sticky RC increment matching `ObjectLayoutLimits.leanC`. -/
def RcState.inc (st : RcState) (amount : Nat) : RcState :=
  if st.persistent || st.frozen then
    st
  else if st.rc + amount ≤ stickyThreshold then
    { st with rc := st.rc + amount }
  else
    { st with frozen := true }

/-- Abstract sticky RC decrement matching `ObjectLayoutLimits.leanC`. -/
def RcState.dec (st : RcState) : RcDecResult RcState :=
  if st.persistent || st.frozen then
    .keep st
  else if st.rc ≤ 1 then
    .release
  else
    .keep { st with rc := st.rc - 1 }

/-- Abstract `markPersistent`: transitions any live state to `(rc = 0, persistent = true, frozen = false)`. -/
def RcState.markPersistent (_st : RcState) : RcState where
  rc := 0
  persistent := true
  frozen := false

/-- Abstraction relation connecting a concrete 32-bit signed header RC word to
an abstract live cell's `(rc, persistent, frozen)` state.

- `persistent`: `word = 0`, `rc = 0`, `persistent = true`, `frozen = false`.
- `frozen`: `word.value > 2^31 - 1` (signed `i32 < 0`), `persistent = false`,
  `frozen = true` (`rc` is unobservable once frozen).
- `finite`: `1 ≤ word.value ≤ 2^31 - 1`, `rc = word.value`, `persistent = false`,
  `frozen = false`. -/
inductive RcWordRefines : Word32 → Nat → Bool → Bool → Prop where
  | persistent :
      RcWordRefines persistentWord 0 true false
  | frozen (word : Word32) (rc : Nat) (hFrozen : isFrozen word = true) :
      RcWordRefines word rc false true
  | finite (word : Word32) (hPos : 1 ≤ word.value) (hLe : word.value ≤ stickyThreshold) :
      RcWordRefines word word.value false false

theorem rcWordRefines_iff (word : Word32) (rc : Nat) (persistent frozen : Bool) :
    RcWordRefines word rc persistent frozen ↔
      (persistent = true ∧ frozen = false ∧ rc = 0 ∧ word = persistentWord) ∨
      (persistent = false ∧ frozen = true ∧ isFrozen word = true) ∨
      (persistent = false ∧ frozen = false ∧ 1 ≤ rc ∧ rc ≤ stickyThreshold ∧ word.value = rc) := by
  constructor
  · intro h
    cases h with
    | persistent => exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    | frozen w r hF => exact Or.inr (Or.inl ⟨rfl, rfl, hF⟩)
    | finite w hPos hLe => exact Or.inr (Or.inr ⟨rfl, rfl, hPos, hLe, rfl⟩)
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, hF⟩ | ⟨rfl, rfl, hPos, hLe, hVal⟩)
    · exact RcWordRefines.persistent
    · exact RcWordRefines.frozen word rc hF
    · subst hVal
      exact RcWordRefines.finite word hPos hLe

/-- Once frozen, the abstract `rc` counter is irrelevant to refinement. -/
theorem RcWordRefines.frozen_irrelevant_rc {word : Word32} {rc : Nat}
    (h : RcWordRefines word rc false true) (rc' : Nat) :
    RcWordRefines word rc' false true := by
  cases h with
  | frozen _ _ hF => exact RcWordRefines.frozen word rc' hF

/-- Freshly allocated live objects refine `(rc = 1, persistent = false, frozen = false)`. -/
theorem freshCell_refines : RcWordRefines exclusiveWord 1 false false :=
  RcWordRefines.finite exclusiveWord (by decide) (by decide)

theorem isPersistent_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    isPersistent word = persistent := by
  cases hRef with
  | persistent => rfl
  | frozen w _ hF => exact isFrozen_not_persistent hF
  | finite w hPos _ =>
    simp only [isPersistent, decide_eq_false_iff_not]
    omega

theorem isFrozen_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    isFrozen word = frozen := by
  cases hRef with
  | persistent => rfl
  | frozen _ _ hF => exact hF
  | finite w _ hLe =>
    simp only [isFrozen, decide_eq_false_iff_not]
    omega

/-- Concrete `isExclusive` agrees identically with `!persistent && !frozen && rc == 1`. -/
theorem isExclusive_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    isExclusive word = (!persistent && !frozen && decide (rc = 1)) := by
  cases hRef with
  | persistent => rfl
  | frozen w _ hF =>
    simp [isFrozen_not_exclusive hF]
  | finite w _ _ =>
    simp [isExclusive]

/-- Concrete `isSharedWord` agrees identically with `persistent || frozen || rc != 1`. -/
theorem isShared_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    isSharedWord word = (persistent || frozen || decide (rc ≠ 1)) := by
  unfold isSharedWord
  rw [isExclusive_refines hRef]
  cases persistent <;> cases frozen <;> by_cases h1 : rc = 1 <;> simp [h1]

/-- Concrete `incWord` refines abstract sticky increment for every `amount : Nat`,
transitioning cleanly to the sticky-frozen state past `2^31 - 1` without
wraparound or trap. -/
theorem incWord_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) (amount : Nat) :
    let next := (RcState.mk rc persistent frozen).inc amount
    RcWordRefines (incWord word amount) next.rc next.persistent next.frozen := by
  cases hRef with
  | persistent =>
    simp [RcState.inc, incWord]
    exact RcWordRefines.persistent
  | frozen _ _ hF =>
    simp [RcState.inc, incWord, hF]
    exact RcWordRefines.frozen word rc hF
  | finite _ hPos hLe =>
    have hPf : isPersistent word = false := by
      simp only [isPersistent, decide_eq_false_iff_not]; omega
    have hFf : isFrozen word = false := by
      simp only [isFrozen, decide_eq_false_iff_not]; omega
    simp only [RcState.inc, incWord, hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hSat : word.value + amount ≤ stickyThreshold
    · simp only [hSat, ↓reduceDIte, ↓reduceIte]
      exact RcWordRefines.finite
        ⟨word.value + amount, by unfold stickyThreshold at hSat; unfold wordModulus; omega⟩
        (by simp only; omega) (by simp only; exact hSat)
    · simp only [hSat, ↓reduceDIte, ↓reduceIte]
      exact RcWordRefines.frozen frozenWord word.value isFrozen_frozenWord

/-- Relation lifting `RcWordRefines` to `RcDecResult`. -/
inductive RcDecResultRefines : RcDecResult Word32 → RcDecResult RcState → Prop where
  | keep {word : Word32} {st : RcState}
      (hRef : RcWordRefines word st.rc st.persistent st.frozen) :
      RcDecResultRefines (.keep word) (.keep st)
  | release :
      RcDecResultRefines .release .release

/-- Concrete `decWord` refines abstract sticky decrement: no-op on persistent
or frozen words, exact decrement for `rc > 1`, and `.release` iff
`!persistent && !frozen && rc = 1`. -/
theorem decWord_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    RcDecResultRefines (decWord word) (RcState.mk rc persistent frozen).dec := by
  cases hRef with
  | persistent =>
    simp only [decWord, RcState.dec, isPersistent_persistentWord, Bool.true_or, ↓reduceIte]
    exact RcDecResultRefines.keep RcWordRefines.persistent
  | frozen _ _ hF =>
    simp only [decWord, RcState.dec, hF, Bool.or_true, ↓reduceIte]
    exact RcDecResultRefines.keep (RcWordRefines.frozen word rc hF)
  | finite _ hPos hLe =>
    have hPf : isPersistent word = false := by
      simp only [isPersistent, decide_eq_false_iff_not]; omega
    have hFf : isFrozen word = false := by
      simp only [isFrozen, decide_eq_false_iff_not]; omega
    simp only [decWord, RcState.dec, hPf, hFf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : word.value = 1
    · simp only [h1, ↓reduceIte, Nat.le_refl]
      exact RcDecResultRefines.release
    · have hNotLe1 : ¬ (word.value ≤ 1) := by omega
      simp only [h1, hNotLe1, ↓reduceIte]
      exact RcDecResultRefines.keep
        (RcWordRefines.finite ⟨word.value - 1, by have := word.isLt; omega⟩
          (by simp only; omega) (by simp only; omega))

theorem decWord_isRelease_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    (decWord word).isRelease = (!persistent && !frozen && decide (rc = 1)) := by
  rw [decWord_isRelease_eq_isExclusive, isExclusive_refines hRef]

/-- Concrete `markPersistentWord` transitions any live state (finite, frozen,
or already persistent) to `(rc = 0, persistent = true, frozen = false)`. -/
theorem markPersistent_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (_hRef : RcWordRefines word rc persistent frozen) :
    let next := (RcState.mk rc persistent frozen).markPersistent
    RcWordRefines (markPersistentWord word) next.rc next.persistent next.frozen :=
  RcWordRefines.persistent

/-! ## Absorbing-State Theorems for Sticky Frozen and Persistent Words -/

/-- Single RC operation (`inc amount` or `dec`). -/
inductive RcOp where
  | inc (amount : Nat)
  | dec
  deriving DecidableEq, BEq, Repr

/-- Apply one concrete RC operation to a live word. -/
def applyRcOp (word : Word32) : RcOp → RcDecResult Word32
  | .inc amount => .keep (incWord word amount)
  | .dec        => decWord word

/-- Execute a finite sequence of RC operations on a live word, stopping upon `.release`. -/
def runRcOps (word : Word32) : List RcOp → RcDecResult Word32
  | []        => .keep word
  | op :: ops =>
    match applyRcOp word op with
    | .release   => .release
    | .keep next => runRcOps next ops

/-- Frozen words are absorbing under both `incWord` and `decWord`: they remain
identical, stay frozen, are never exclusive, and never release. -/
theorem frozen_absorbing {word : Word32} (hFrozen : isFrozen word = true) :
    (∀ amount : Nat, incWord word amount = word ∧ isFrozen (incWord word amount) = true) ∧
    decWord word = .keep word ∧
    (decWord word).isRelease = false ∧
    isExclusive word = false := by
  refine ⟨fun amount => ?_, decWord_frozen hFrozen, ?_, isFrozen_not_exclusive hFrozen⟩
  · rw [incWord_frozen hFrozen amount]
    exact ⟨rfl, hFrozen⟩
  · rw [decWord_frozen hFrozen]
    rfl

/-- Any finite sequence of `inc` and `dec` operations on a frozen word leaves it
unchanged and never releases it. -/
theorem frozen_absorbing_ops {word : Word32} (hFrozen : isFrozen word = true)
    (ops : List RcOp) :
    runRcOps word ops = .keep word := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | inc amount =>
      simp [runRcOps, applyRcOp, incWord_frozen hFrozen, ih]
    | dec =>
      simp [runRcOps, applyRcOp, decWord_frozen hFrozen, ih]

/-- Persistent words are likewise absorbing under all `inc` and `dec` sequences
and never release. -/
theorem persistent_absorbing_ops {word : Word32} (hPers : isPersistent word = true)
    (ops : List RcOp) :
    runRcOps word ops = .keep word := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | inc amount =>
      simp [runRcOps, applyRcOp, incWord_persistent hPers, ih]
    | dec =>
      simp [runRcOps, applyRcOp, decWord_persistent hPers, ih]

end Fir.Wasm.Bits32
