module

public import Fir.Compiler.HeapResult

/-! Facts for direct returns that leave the source heap untouched. -/

@[expose] public section

namespace Fir.Compiler.Contract

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Simulation

variable {m : Spec.Module} {entry : Lean.Name} {n : Nat}
  {src : Spec.ExternalOracle .bits32} {input : SourceInput}
  {v : Spec.Value .bits32} {mode : Spec.ResultMode}
  {rt : Spec.Runtime .bits32}

private theorem roots_add_count_ge (roots : Spec.Roots) (value : Spec.Value .bits32)
    (borrow : Bool) (l : Spec.Location) :
    roots.owned.count l ≤ (roots.add value borrow).owned.count l := by
  cases locEq : value.loc? with
  | none => simp [Spec.Roots.add, locEq]
  | some i =>
      cases borrow with
      | true => simp [Spec.Roots.add, locEq]
      | false =>
          simp only [Spec.Roots.add, locEq, Bool.false_eq_true, ite_false]
          rw [List.count_cons]
          split <;> omega

private theorem foldl_roots_count_ge {α : Type} (f : Spec.Roots → α → Spec.Roots)
    (step : ∀ roots item l, roots.owned.count l ≤ (f roots item).owned.count l)
    (items : List α) (roots : Spec.Roots) (l : Spec.Location) :
    roots.owned.count l ≤ (items.foldl f roots).owned.count l := by
  induction items generalizing roots with
  | nil => simp
  | cons item items ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (step roots item l) (ih (f roots item))

private theorem roots_arguments_count_ge (roots : Spec.Roots) (entry : Lean.Name)
    (args : Array (Spec.Value .bits32)) (l : Spec.Location) :
    roots.owned.count l ≤ (Spec.Roots.arguments roots m entry args).owned.count l := by
  unfold Spec.Roots.arguments
  split
  · rw [← Array.foldl_toList]
    apply foldl_roots_count_ge
    intro acc value loc
    exact roots_add_count_ge acc value false loc
  · rw [← Array.foldl_toList, Array.toList_zip]
    apply foldl_roots_count_ge
    intro acc arg loc
    exact roots_add_count_ge acc arg.2 arg.1.borrow loc

private theorem outgoing_le_noSlots (heap : Spec.Heap .bits32)
    (slots : Spec.OpenSlots) (i l : Spec.Location) :
    Spec.outgoing slots i l heap[i]? ≤ Spec.outgoing Spec.noSlots i l heap[i]? := by
  cases cell : heap[i]? with
  | none => simp [Spec.outgoing]
  | some c =>
      by_cases live : c.live = true
      · simp only [Spec.outgoing, live, ite_eq_left]
        apply List.countP_mono_left
        intro j _ present
        exact Bool.right_eq_true_of_and_eq_true present
      · simp [Spec.outgoing, live]

private theorem sum_map_mono (indices : List Nat) (f g : Nat → Nat)
    (step : ∀ i, f i ≤ g i) :
    (indices.map f).sum ≤ (indices.map g).sum := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (step i) ih

private theorem slotCount_le_noSlots (heap : Spec.Heap .bits32)
    (slots : Spec.OpenSlots) (l : Spec.Location) :
    Spec.slotCount heap slots l ≤ Spec.slotCount heap Spec.noSlots l := by
  unfold Spec.slotCount
  exact sum_map_mono (List.range heap.size)
    (fun i => Spec.outgoing slots i l heap[i]?)
    (fun i => Spec.outgoing Spec.noSlots i l heap[i]?)
    (fun i => outgoing_le_noSlots heap slots i l)

/-- If returned roots are covered by entry roots and the runtime is
unchanged, the final cut's open slots carry no extra RC balance. Closing
them recovers ownership of the final roots. -/
theorem owned_return_noSlots_of_covered_roots
    (evidence : Tier1Evidence m entry src (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (sameRuntime : rt = input.rt)
    (covered : ∀ l,
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ m
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l ≤
      (Spec.State.roots (Spec.start m entry input.args input.rt) m
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l) :
    Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base := by
  subst rt
  have initialAt : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) 0 =
      .inr (Spec.start m entry input.args input.rt) := rfl
  have initial := evidence.preserved.owned 0 _ initialAt
  rw [evidence.preserved.initial] at initial
  change Spec.Owned m (Spec.start m entry input.args input.rt) [] Spec.noSlots input.base at initial
  have final := evidence.preserved.owned n _ reached
  have noVars : (evidence.cuts n).vars = [] := by
    simpa [Spec.Aligned, Spec.bindings] using final.aligned
  rw [noVars] at final
  have initialHeap : Spec.Ownership m input.rt
      (Spec.State.roots (Spec.start m entry input.args input.rt) m
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)) Spec.noSlots := by
    simpa [Spec.locals, Spec.start] using initial.heap
  have finalHeap : Spec.Ownership m input.rt
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ m
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base))
      (evidence.cuts n).slots := by
    simpa [Spec.locals] using final.heap
  have heap : Spec.Ownership m input.rt
      (Spec.State.roots ⟨.ret v mode, [], input.rt⟩ m
        (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base))
      Spec.noSlots := by
    refine {
      rootsLive := ?_
      loans := ?_
      global := finalHeap.global
      coherent := ?_
      opened := ?_
      graph := ?_
    }
    · simpa using finalHeap.rootsLive
    · intro l present
      obtain ⟨cell, found, condition⟩ := finalHeap.loans l present
      refine ⟨cell, found, ?_⟩
      rcases condition with owned | edge | persistent | frozen
      · exact Or.inl owned
      · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le edge
          (slotCount_le_noSlots input.rt.heap (evidence.cuts n).slots l)))
      · exact Or.inr (Or.inr (Or.inl persistent))
      · exact Or.inr (Or.inr (Or.inr frozen))
    · intro l c present live
      obtain ⟨wellFormed, finalBalance⟩ := finalHeap.coherent l c present live
      refine ⟨wellFormed, ?_⟩
      rcases finalBalance with persistent | frozen | ordinary
      · exact Or.inl persistent
      · exact Or.inr (Or.inl frozen)
      · obtain ⟨notPersistent, notFrozen, positive, bounded, finalEq⟩ := ordinary
        obtain ⟨_, initialBalance⟩ := initialHeap.coherent l c present live
        have initialEq : c.rc =
            (Spec.State.roots (Spec.start m entry input.args input.rt) m
              (Spec.locals (a := .bits32) ([] : Spec.Locals .bits32) input.base)).owned.count l +
              Spec.slotCount input.rt.heap Spec.noSlots l := by
          rcases initialBalance with persistent | frozen | normal
          · simp [persistent.1] at notPersistent
          · simp [frozen.2.1] at notFrozen
          · exact normal.2.2.2.2
        have countLe := covered l
        have slotsLe := slotCount_le_noSlots input.rt.heap (evidence.cuts n).slots l
        have slotsEq : Spec.slotCount input.rt.heap Spec.noSlots l =
            Spec.slotCount input.rt.heap (evidence.cuts n).slots l := by
          omega
        exact Or.inr (Or.inr ⟨notPersistent, notFrozen, positive, bounded, by
          rw [slotsEq]
          exact finalEq⟩)
    · intro l j opened
      simp [Spec.noSlots] at opened
    · obtain ⟨rank, ordered⟩ := initialHeap.graph
      refine ⟨rank, ?_⟩
      intro l c j value child cell live get closed points
      exact ordered l c j value child cell live get (by simp [Spec.noSlots]) points
  refine ⟨final.aligned, ?_⟩
  simpa [Spec.State.roots, Spec.savedRoots, Spec.locals] using heap

/-- A scalar return adds no result root, so its roots are covered by the
ownership already represented by entry arguments. -/
theorem owned_scalar_return
    (evidence : Tier1Evidence m entry src (Spec.stickyRcPolicy .bits32)
      input.args input.base input.rt)
    (reached : Spec.atTime m (Spec.stickyRcPolicy .bits32) src
      (Spec.start m entry input.args input.rt) n = .inr ⟨.ret v mode, [], rt⟩)
    (sameRuntime : rt = input.rt)
    (scalar : v.loc? = none) :
    Spec.Owned m ⟨.ret v mode, [], rt⟩ [] Spec.noSlots input.base := by
  apply owned_return_noSlots_of_covered_roots evidence reached sameRuntime
  intro l
  simpa [Spec.State.roots, Spec.savedRoots, Spec.locals, Spec.start,
    Spec.Roots.add, scalar] using
    (roots_arguments_count_ge (m := m) {owned := input.base} entry input.args l)

end Fir.Compiler.Contract
