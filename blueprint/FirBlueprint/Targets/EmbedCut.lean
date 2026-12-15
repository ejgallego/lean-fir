import FirBlueprint.Targets.EmbedBase

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem embedRow?_cut_length {heap after : MemoryState}
    {ks : List AbiKind} {vs : List Value} {tail out : List Wasm.Value}
    (h : embedRow? heap ks vs tail = some (after, out)) :
    out.length = ks.length + tail.length := by
  induction ks generalizing heap vs tail out with
  | nil =>
    cases vs with
    | nil =>
      simp only [embedRow?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp
    | cons _ _ =>
      simp [embedRow?] at h
  | cons k ks ih =>
    cases vs with
    | nil =>
      simp [embedRow?] at h
    | cons v vs =>
      simp only [embedRow?] at h
      cases hl : embedLane? heap k v with
      | none =>
        simp [hl] at h
      | some pair =>
        obtain ⟨next, x⟩ := pair
        rw [hl] at h
        change embedRow? next ks vs (x :: tail) = some (after, out) at h
        have hlen := ih h
        simp only [List.length_cons] at hlen ⊢
        omega

/-- Appending two aligned parameter rows sequences the first row's resulting heap
and operand stack directly into the second row. -/
theorem embedRow?_append (heap : MemoryState)
    (ks₁ ks₂ : List AbiKind) (vs₁ vs₂ : List Value)
    (tail : List Wasm.Value) (hlen : ks₁.length = vs₁.length) :
    embedRow? heap (ks₁ ++ ks₂) (vs₁ ++ vs₂) tail =
      (embedRow? heap ks₁ vs₁ tail).bind fun (mid, stack) =>
        embedRow? mid ks₂ vs₂ stack := by
  induction ks₁ generalizing heap vs₁ tail with
  | nil =>
    cases vs₁ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons k ks₁ ih =>
    cases vs₁ with
    | nil => simp at hlen
    | cons v vs₁ =>
      simp only [List.cons_append, embedRow?]
      cases embedLane? heap k v with
      | none => rfl
      | some pair =>
        obtain ⟨next, x⟩ := pair
        exact ih next vs₁ (x :: tail) (Nat.succ.inj hlen)

/-- Uniqueness of the intermediate heap and pushed prefix produced by a prefix
embedding over a fixed caller stack suffix. -/
theorem embedRow?_cut_unique {heap mid₁ mid₂ : MemoryState}
    {ks : List AbiKind} {vs : List Value}
    {pre₁ pre₂ tail : List Wasm.Value}
    (h₁ : embedRow? heap ks vs tail = some (mid₁, pre₁ ++ tail))
    (h₂ : embedRow? heap ks vs tail = some (mid₂, pre₂ ++ tail)) :
    mid₁ = mid₂ ∧ pre₁ = pre₂ := by
  rw [h₁, Option.some.injEq, Prod.mk.injEq] at h₂
  exact ⟨h₂.1, List.append_cancel_right h₂.2⟩

/-- A successful composite embedding factors uniquely through an intermediate heap
and a pushed prefix extending `tail`, whose length equals the prefix arity and
from which the suffix row reaches the final state. -/
theorem embedRow?_cut {heap after : MemoryState}
    {ks₁ ks₂ : List AbiKind} {vs₁ vs₂ : List Value}
    {tail out : List Wasm.Value}
    (hlen : ks₁.length = vs₁.length)
    (h : embedRow? heap (ks₁ ++ ks₂) (vs₁ ++ vs₂) tail = some (after, out)) :
    ∃ mid pre,
      embedRow? heap ks₁ vs₁ tail = some (mid, pre ++ tail) ∧
      pre.length = ks₁.length ∧
      embedRow? mid ks₂ vs₂ (pre ++ tail) = some (after, out) := by
  rw [embedRow?_append heap ks₁ ks₂ vs₁ vs₂ tail hlen] at h
  cases h₁ : embedRow? heap ks₁ vs₁ tail with
  | none =>
    simp [h₁] at h
  | some pair =>
    obtain ⟨mid, stack⟩ := pair
    simp only [h₁, Option.bind_some] at h
    have hsuf := embedRow?_suffix heap ks₁ vs₁ tail
    rw [h₁] at hsuf
    obtain ⟨⟨mid₀, pre⟩, hnil, hpair⟩ := Option.map_eq_some_iff.mp hsuf.symm
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    have hpreLen := embedRow?_cut_length hnil
    simp only [List.length_nil, Nat.add_zero] at hpreLen
    exact ⟨mid₀, pre, rfl, hpreLen, h⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
