module

public import Fir.LeanIR.CoreBodies
public import FirTalos.Binary.DecrementCount
public import FirTalos.Binary.DecrementHeld
public import FirTalos.Binary.DecrementLinker

/-!
# Positions in a straight list of instructions

What the analysis of `ResidentCallSite` says about positions: a matching call
follows reads of its arguments (`match_gets`), and a literal is known until its
local is written (`lit_succ`).
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.DecrementPass

open Fir.Wasm Fir.Wasm.Emit
open Lean (FVarId)
open Fir.Wasm.Emit.ResidentCallSite (occurrenceCount refinedResultLocals assignedLocals
  callArgumentsMatch writesLocal positiveNaturalLiteral literalFactAt hasFact factConditionAt)
open Fir.Wasm.Emit.ResidentCallSite (LocalFacts)

theorem Good.mono {σ : Type} {m : Wasm.Module} {env : Wasm.HostEnv σ} {I : Wasm.Store σ → Prop} {φ : Nat → Option Shape} {d : Nat → Prop}
    {B : Nat → Prop} {n : Prop} {A K K₂ : List Nat} {p : Wasm.Program} (h : Good m env I φ d B n A K p) (sub : K ⊆ K₂) :
    Good m env I φ d B n A K₂ p := by
  induction h generalizing K₂ with
  | nil h => exact .nil h
  | flat a b _ ih => exact .flat a b (ih sub)
  | stop => exact .stop
  | call _ ih => exact .call (ih sub)
  | br h => exact .br h
  | ret => exact .ret
  | set a b c s h _ => exact .set a b c (s.trans sub) h
  | literal a b c e s h _ => exact .literal a b c e (s.trans sub) h
  | group g a b s h _ =>
    refine .group ?_ a b (s.trans sub) h
    obtain ⟨imp, h, a, b, c, e, sound⟩ := g
    exact ⟨imp, h, a, b, c, e, fun ls st args vs st' inv slots known => sound ls st args vs st' inv slots (known.sub sub)⟩
  | block s a b _ _ => exact .block (s.trans sub) a b
  | loop s a b _ _ => exact .loop (s.trans sub) a b
  | iff s a b c _ _ _ => exact .iff (s.trans sub) a b c

theorem var_eq {x y : FVarId} (h : (x == y) = true) : x = y :=
  haveI := Fir.LeanIR.CoreBodies.fvarId_lawfulBEq
  eq_of_beq h

theorem var_refl (x : FVarId) : (x == x) = true :=
  haveI := Fir.LeanIR.CoreBodies.fvarId_lawfulBEq
  beq_self_eq_true x

/-- At this position, the local holds a positive literal. -/
def lit (p : List Instruction) (n : Nat) (a : FVarId) : Bool := literalFactAt p.toArray n a .positiveTaggedNat

theorem lit_zero (p : List Instruction) (a : FVarId) : lit p 0 a = false := by
  simp only [lit, literalFactAt]
  unfold literalFactAt.search
  rfl

theorem lit_succ {p : List Instruction} {n : Nat} {a : FVarId} {i : Instruction} (at_ : p[n]? = some i) :
    lit p (n + 1) a = match (motive := Instruction → Bool) i with
      | .localSet y => if y == a then decide (n > 0) && (p[n - 1]?).any positiveNaturalLiteral else lit p n a
      | i => if writesLocal a i then false else lit p n a := by
  have same : (ResidentCallSite.ValueFact.positiveTaggedNat != .positiveTaggedNat) = false := rfl
  simp only [lit, literalFactAt, same]
  rw [show literalFactAt.search p.toArray a (n + 1) = match p.toArray[n]? with
    | some (.localSet actual) =>
        if actual == a then n > 0 && (p.toArray[n - 1]?).any positiveNaturalLiteral
        else literalFactAt.search p.toArray a n
    | some instruction => if writesLocal a instruction then false else literalFactAt.search p.toArray a n
    | none => false from rfl]
  simp only [List.getElem?_toArray, at_]
  cases i <;> rfl

/-- Nothing is written at this position. -/
theorem lit_quiet {p : List Instruction} {n : Nat} {a : FVarId} {i : Instruction} (at_ : p[n]? = some i)
    (h : lit p (n + 1) a = true) (other : ∀ y, i ≠ .localSet y) : writesLocal a i = false ∧ lit p n a = true := by
  rw [lit_succ at_] at h
  split at h
  · exact absurd rfl (other _)
  · split at h
    · cases h
    · next no => exact ⟨by simpa using no, h⟩

theorem lit_set {p : List Instruction} {n : Nat} {a x : FVarId} (at_ : p[n]? = some (.localSet x))
    (h : lit p (n + 1) a = true) : (a = x ∧ 0 < n ∧ (p[n - 1]?).any positiveNaturalLiteral = true) ∨
      (a ≠ x ∧ lit p n a = true) := by
  rw [lit_succ at_] at h
  dsimp only at h
  split at h
  · next e => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact .inl ⟨(var_eq e).symm, h⟩
  · next e => exact .inr ⟨fun e' => e (e' ▸ var_refl a), h⟩

variable {L : LocalKinds} {F : LocalFacts} {r : ResidentCallSite.ConditionalResultRefinement}

/-- What the analysis asks of argument number `j`, read at position `s + j`. -/
def ArgOk (L : LocalKinds) (F : LocalFacts) (r : ResidentCallSite.ConditionalResultRefinement) (p : List Instruction)
    (s j : Nat) (a : FVarId) : Prop :=
  (∀ k, r.argumentKinds[j]? = some (some k) → findLocalKind? L a = some k) ∧
    ∀ e, factConditionAt r.argumentFacts j = some e →
      hasFact F a e = true ∨ literalFactAt p.toArray (s + j) a e = true

theorem kind_beq {a b : AbiKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem match_gets {p : List Instruction} {c : Nat} (h : callArgumentsMatch L F r p.toArray c = true) :
    ∃ (s : Nat) (as : List FVarId), c = s + r.argumentKinds.size ∧ as.length = r.argumentKinds.size ∧
      ∀ j a, as[j]? = some a → p[s + j]? = some (.localGet a) ∧ ArgOk L F r p s j a := by
  unfold callArgumentsMatch at h
  split at h
  · cases h
  next enough =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨size, all⟩ := h
  refine ⟨c - r.argumentKinds.size, ?_⟩
  have each : ∀ j, j < r.argumentKinds.size → ∃ a, p[c - r.argumentKinds.size + j]? = some (.localGet a) ∧
      ArgOk L F r p (c - r.argumentKinds.size) j a := by
    intro j low
    rw [Array.all_eq_true] at all
    have := all j (by rw [Array.size_zipIdx, size]; exact low)
    simp only [Array.getElem_zipIdx, Array.getElem_extract, Nat.zero_add] at this
    split at this
    · next a at_ =>
      refine ⟨a, ?_, ?_⟩
      · have bound : c - r.argumentKinds.size + j < p.length := by
          simp only [Array.size_extract, List.size_toArray] at size; omega
        rw [List.getElem?_eq_getElem bound]
        simpa using at_
      · simp only [Bool.and_eq_true] at this
        obtain ⟨kind, fact⟩ := this
        constructor
        · intro k e
          rw [e] at kind
          dsimp only at kind
          cases found : findLocalKind? L a with
          | none => rw [found] at kind; cases kind
          | some k' => rw [found] at kind; exact congrArg some (kind_beq kind)
        · intro e he
          rw [he] at fact
          simpa using fact
    · cases this
  let as := (List.finRange r.argumentKinds.size).map fun j => Classical.choose (each j.1 j.2)
  refine ⟨as, by omega, by simp [as], fun j a at_ => ?_⟩
  have low : j < r.argumentKinds.size := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    simpa [as] using this
  have eq : a = Classical.choose (each j low) := by
    simp only [as, List.getElem?_map] at at_
    rw [List.getElem?_eq_getElem (by simpa using low)] at at_
    simpa using at_.symm
  rw [eq]
  exact Classical.choose_spec (each j low)

end FirTalos.DecrementPass
