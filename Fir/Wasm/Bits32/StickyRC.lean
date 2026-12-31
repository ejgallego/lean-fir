module

public import Fir.Wasm.Bits32.Layout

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

@[expose] public section

namespace Fir.Wasm.Bits32

open Fir.LeanIR

/-- Maximum finite positive single-threaded RC (`INT_MAX = 2^31 - 1`), matching
`ObjectLayoutLimits.leanC.rcPolicy`. -/
def stickyThreshold : Nat := 2 ^ 31 - 1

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

@[simp] theorem isPersistent_persistentWord : isPersistent persistentWord = true := rfl
@[simp] theorem isFrozen_persistentWord : isFrozen persistentWord = false := rfl
@[simp] theorem isExclusive_persistentWord : isExclusive persistentWord = false := rfl

@[simp] theorem isPersistent_exclusiveWord : isPersistent exclusiveWord = false := rfl
@[simp] theorem isFrozen_exclusiveWord : isFrozen exclusiveWord = false := rfl
@[simp] theorem isExclusive_exclusiveWord : isExclusive exclusiveWord = true := rfl

@[simp] theorem isPersistent_frozenWord : isPersistent frozenWord = false := rfl
@[simp] theorem isFrozen_frozenWord : isFrozen frozenWord = true := rfl
@[simp] theorem isExclusive_frozenWord : isExclusive frozenWord = false := rfl

theorem isFrozen_iff (word : Word32) :
    isFrozen word = true ↔ stickyThreshold < word.value := by
  simp [isFrozen]

theorem isFrozen_not_exclusive {word : Word32} (h : isFrozen word = true) :
    isExclusive word = false := by
  have hF := (isFrozen_iff word).mp h
  unfold stickyThreshold at hF
  simp only [isExclusive, decide_eq_false_iff_not]
  omega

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

theorem incWord_frozen {word : Word32} (h : isFrozen word = true) (amount : Nat) :
    incWord word amount = word := by
  simp [incWord, h]

theorem decWord_frozen {word : Word32} (h : isFrozen word = true) :
    decWord word = .keep word := by
  simp [decWord, h]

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

/-- Freshly allocated live objects refine `(rc = 1, persistent = false, frozen = false)`. -/
theorem freshCell_refines : RcWordRefines exclusiveWord 1 false false :=
  RcWordRefines.finite exclusiveWord (by decide) (by decide)

theorem isFrozen_refines {word : Word32} {rc : Nat} {persistent frozen : Bool}
    (hRef : RcWordRefines word rc persistent frozen) :
    isFrozen word = frozen := by
  cases hRef with
  | persistent => rfl
  | frozen _ _ hF => exact hF
  | finite w _ hLe =>
    simp only [isFrozen, decide_eq_false_iff_not]
    omega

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

end Fir.Wasm.Bits32
