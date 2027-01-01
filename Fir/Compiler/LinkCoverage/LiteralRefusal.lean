module

public import Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Compiler.LinkCoverage.FirstFailure
import all Fir.Wasm.Emit.ResidentLiteral
import Fir.Wasm.Concrete.NaturalAllocationCorrectness

/-! # The rejected literal in a planning batch

The length is computed in Nat before truncation. For a natural, the allocation
check is reached only after the limb count fits in a word.
-/

namespace Fir.Compiler.LinkCoverageGeneral.Metadata
open Fir.Wasm

public theorem limbs (n : Nat) : (Concrete.naturalLimbs n).length = n.log2 / 64 + 1 := by
  by_cases z : n = 0
  · subst n
    rw [Concrete.naturalLimbs, dite_eq_left (by decide)]
    rfl
  obtain ⟨lo, hi⟩ := Concrete.naturalLimbs_pow_bounds n (Nat.pos_of_ne_zero z)
  rw [show UInt64.size = 2 ^ 64 from rfl, ← Nat.pow_mul] at lo hi
  have := (Nat.le_log2 z).mpr lo
  have := (Nat.log2_lt z).mpr hi
  omega

end Fir.Compiler.LinkCoverageGeneral.Metadata

namespace Fir.Compiler.LinkCoverageGeneral.FirstFailure
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Compiler.Contract
open ResidentLiteral

section
variable {α β ε : Type} {e : ε}

theorem bindError {x : Except ε α} {f : α → Except ε β} (h : (x >>= f) = .error e) :
    x = .error e ∨ ∃ a, x = .ok a ∧ f a = .error e := by
  cases x <;> simp_all [Bind.bind, Except.bind]

theorem mapErrorAt {xs : Array α} {f : α → Except ε β} (h : xs.mapM f = .error e) :
    ∃ a ∈ xs, f a = .error e := by
  have aux {l : List α} (hl : l.mapM f = .error e) : ∃ a ∈ l, f a = .error e := by
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      rw [List.mapM_cons] at hl
      rcases bindError hl with fail | ⟨_,_,fail⟩
      · exact ⟨_, List.mem_cons_self, fail⟩
      rcases bindError fail with fail | ⟨_,_,fail⟩
      · obtain ⟨a,ma,eq⟩ := ih fail
        exact ⟨a,List.mem_cons_of_mem _ ma,eq⟩
      cases fail
  rw [Array.mapM_eq_mapM_toList] at h
  cases eq : xs.toList.mapM f with
  | error =>
    rw [eq] at h; cases h
    simpa using aux eq
  | ok => rw [eq] at h; cases h

theorem foldErrorAt {xs : Array α} {f : β → α → Except ε β} {init : β}
    (h : xs.foldlM f init = .error e) : ∃ a ∈ xs, ∃ b, f b a = .error e := by
  rw [← Array.foldlM_toList] at h
  simp only [← Array.mem_toList_iff (xs := xs)]
  generalize xs.toList = l at *
  induction l generalizing init with
  | nil => cases h
  | cons hd tl ih =>
    rw [List.foldlM_cons] at h
    rcases bindError h with fail | ⟨_,_,fail⟩
    · exact ⟨_,List.mem_cons_self,_,fail⟩
    obtain ⟨a,ma,b,eq⟩ := ih fail
    exact ⟨a,List.mem_cons_of_mem _ ma,b,eq⟩

end

variable {k : TargetSizeLimit} {n : Nat} {e : ResidentLiteral.LinkError}

private theorem rejected {m : Fir.Wasm.Module} {pred : RuntimeOp → Bool}
    (h : internalizeMatching pred m false = .error e) (hk : literalCheck e k n) :
    ∃ op ∈ m.runtimeOperations, ∃ i, literalFunction i op = .error e := by
  unfold internalizeMatching at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  case isFalse => rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases h
  split at h
  case isFalse => rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases h
  rcases bindError h with h | ⟨_,_,h⟩
  · obtain ⟨⟨op,i⟩,mem,err⟩ := mapErrorAt h
    refine ⟨op, ?_, i, ?_⟩
    · simp only [List.mem_toArray] at mem
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
      rw [List.getElem_zipIdx] at he
      have hm := List.getElem_mem (l := (m.runtimeOperations.filter pred).toList) (n := j) (by simpa using hj)
      rw [(Prod.mk.inj he).1] at hm
      exact (Array.mem_filter.mp (Array.mem_toList_iff.mp hm)).1
    · dsimp only at err
      split at err
      · rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases err
      rcases bindError err with bad | ⟨_,_,bad⟩
      · exact bad
      cases bad
  · rcases bindError h with h | ⟨_,_,h⟩
    · obtain ⟨b,_,fs,h⟩ := foldErrorAt h
      unfold installBinding at h
      split at h
      · rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases h
      cases h
    cases h

/-- Exact operand and precedence within each builder. -/
public def LiteralWitness (v : LCNF.LitValue) (k : TargetSizeLimit) (n : Nat) : Prop :=
  k.maximum < n ∧ match v, k with
  | .str s, .stringBytes => n = s.utf8ByteSize
  | .nat x, .naturalLimbs => n = (naturalLimbs x).length
  | .nat x, .naturalBytes =>
      (naturalLimbs x).length < UInt32.size ∧ n = 32 + 8 * (naturalLimbs x).length
  | _, _ => False

private theorem stringError {s : String} {name : Name} {result : AbiKind}
    (h : stringFunction name s result = .error e) (hk : literalCheck e k n) :
    LiteralWitness (.str s) k n := by
  unfold stringFunction at h
  split at h
  case isFalse => cases h; simp [literalCheck] at hk
  rcases bindError h with h | ⟨_,_,h⟩
  · unfold checkedByteCount at h
    split at h <;> cases h
    simp [literalCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    exact ⟨Nat.lt_of_not_ge (by assumption), by simp⟩
  · rcases bindError h with h | ⟨_,_,h⟩
    · unfold checkedWord at h
      split at h <;> cases h
      simp [literalCheck] at hk
    cases h

private theorem natError {x : Nat} {name : Name} {result : AbiKind}
    (h : naturalFunction name x result = .error e) (hk : literalCheck e k n) :
    LiteralWitness (.nat x) k n := by
  unfold naturalFunction at h
  dsimp only at h
  split at h
  case isFalse => cases h; simp [literalCheck] at hk
  split at h
  · rcases bindError h with h | ⟨_,_,h⟩
    · unfold checkedWord at h
      split at h <;> cases h
      simp [literalCheck] at hk
    cases h
  rcases bindError h with h | ⟨_,limbs,h⟩
  · unfold checkedWord at h
    split at h <;> cases h
    simp [literalCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    refine ⟨?_,rfl⟩
    change UInt32.size - 1 < _
    have : UInt32.size > 0 := by decide
    omega
  unfold checkedWord at limbs
  split at limbs
  case isFalse => cases limbs
  rcases bindError h with h | ⟨_,_,h⟩
  · unfold checkedWord at h
    split at h <;> cases h
    simp [literalCheck] at hk
    obtain ⟨rfl,rfl⟩ := hk
    refine ⟨?_, by assumption, ?_⟩
    · change UInt32.size - 1 < align8 (headerBytes + naturalLimbBytes * (naturalLimbs x).length)
      have : UInt32.size > 0 := by decide
      omega
    · unfold align8 headerBytes; omega
  cases h

public theorem literalOperand {m : Fir.Wasm.Module} {step : ResidentLinker.Step}
    (which : step = .immediateNaturals ∨ step = .stringLiterals)
    (h : NativeRejection step m k n) :
    ∃ v kind, RuntimeOp.literal v kind ∈ m.runtimeOperations ∧ LiteralWitness v k n := by
  have bad : ∃ e, literalCheck e k n ∧
      ∃ op ∈ m.runtimeOperations, ∃ i, literalFunction i op = .error e := by
    rcases which with rfl | rfl
    · obtain ⟨e,he,hk⟩ := h
      exact ⟨e,hk,rejected (pred := isNaturalLiteral) he hk⟩
    · obtain ⟨e,he,hk⟩ := h
      exact ⟨e,hk,rejected (pred := isStringLiteral) he hk⟩
  obtain ⟨e,hk,op,mem,i,err⟩ := bad
  unfold literalFunction at err
  by_cases ok : op.abiWellFormed = true
  case neg => simp only [ok] at err; cases err; simp [literalCheck] at hk
  simp only [ok, ↓reduceIte] at err
  split at err
  · exact ⟨_,_,mem,natError err hk⟩
  · exact ⟨_,_,mem,stringError err hk⟩
  · cases err; simp [literalCheck] at hk


public theorem literalExceeds {p : Fir.LeanIR.ImpureProgram} {m : Fir.Wasm.Module}
    {step : ResidentLinker.Step} (which : step = .immediateNaturals ∨ step = .stringLiterals)
    (origin : ∀ v kind, RuntimeOp.literal v kind ∈ m.runtimeOperations → BinarySource.HasLiteral p v)
    (h : NativeRejection step m k n) : Exceeds p k n := by
  obtain ⟨v,kind,mem,high,eq⟩ := literalOperand which h
  have src := origin v kind mem
  refine ⟨high,?_⟩
  cases v <;> cases k <;> simp only [Metadata.limbs] at eq ⊢ <;> try contradiction
  all_goals first | exact ⟨_,src,eq⟩ | exact ⟨_,src,eq.2⟩

end Fir.Compiler.LinkCoverageGeneral.FirstFailure
