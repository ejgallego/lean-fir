module

public import FirTalos.Binary.ExternalEmbeddingHeap
public import FirTalos.Binary.ExternalEmbeddingMono

/-!
# Heap operations commute with an embedding into a larger heap

Release and persistence walk the owned object graph. A successful walk in the
smaller heap is also a successful walk in the larger heap; extra target cells
are left untouched.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec
variable {ρ : Renaming}

private theorem values_pairs {ρ : Renaming} {xs ys : Array Val}
    (related : Vs ρ xs ys) : Pairs (V ρ) xs.toList ys.toList := by
  obtain ⟨size, each⟩ := related
  obtain ⟨xs⟩ := xs
  obtain ⟨ys⟩ := ys
  simp only [List.size_toArray, List.getElem_toArray] at size each
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact .nil
      | cons y ys => simp at size
  | cons x xs ih =>
      cases ys with
      | nil => simp at size
      | cons y ys =>
          exact .cons (each 0 (by simp) (by simp))
            (ih ys (by simpa using size) fun i left right =>
              by simpa using each (i + 1) (by simpa using left) (by simpa using right))

private theorem ObjRel.fields_pairs {ρ : Renaming} {o p : Obj}
    (related : ObjRel ρ o p) : Pairs (V ρ) o.fields.toList p.fields.toList := by
  cases related with
  | ctor fields => simpa [HeapObject.fields] using values_pairs fields.fields
  | closure f n fields => simpa [HeapObject.fields] using values_pairs fields
  | array fields => simpa [HeapObject.fields] using values_pairs fields
  | boxed s => exact .nil
  | string s => exact .nil
  | natural n => exact .nil
  | integer i => exact .nil
  | byteArray b => exact .nil
  | opaque_ n => exact .nil

private theorem Pairs.foldlM_success {α β γ δ : Type}
    {R : α → β → Prop} {S : γ → δ → Prop} {xs : List α} {ys : List β}
    {f : γ → α → Spec.Exec γ} {g : δ → β → Spec.Exec δ}
    (paired : Pairs R xs ys)
    (step : ∀ x y a b, R x y → S a b → ∀ a', f a x = .ok a' →
      ∃ b', g b y = .ok b' ∧ S a' b')
    {a : γ} {b : δ} (initial : S a b) {a' : γ}
    (run : xs.foldlM f a = .ok a') :
    ∃ b', ys.foldlM g b = .ok b' ∧ S a' b' := by
  induction paired generalizing a b a' with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at run
      subst a'
      exact ⟨b, rfl, initial⟩
  | @cons x y xs ys head tail ih =>
      have runHead : ∃ next, f a x = .ok next ∧ xs.foldlM f next = .ok a' := by
        rw [List.foldlM_cons] at run
        cases source : f a x with
        | error err =>
            simp only [source, Bind.bind, Except.bind] at run
            cases run
        | ok next =>
            simp only [source, Bind.bind, Except.bind] at run
            exact ⟨next, rfl, run⟩
      obtain ⟨a1, first, rest⟩ := runHead
      obtain ⟨b1, second, rel⟩ := step x y a b head initial a1 first
      obtain ⟨b', finish, finalRel⟩ := ih (b := b1) rel rest
      refine ⟨b', ?_, finalRel⟩
      simp only [List.foldlM_cons, Bind.bind, Except.bind, second, finish]

private theorem releaseCell_rc {ρ : Renaming} {c d : Cell}
    (related : CellRel ρ c d) (_more : 1 < c.rc) :
    CellRel ρ {c with rc := c.rc - 1} {d with rc := d.rc - 1} := by
  rcases related with ⟨rc, live, persistent, frozen, charge, obj⟩
  constructor <;> simp_all

private theorem releaseCell_dead {ρ : Renaming} {c d : Cell}
    (related : CellRel ρ c d) :
    CellRel ρ {c with live := false, rc := 0} {d with live := false, rc := 0} := by
  rcases related with ⟨rc, live, persistent, frozen, charge, obj⟩
  refine ⟨by simp, by simp, by simp [persistent], by simp [frozen], charge, ?_⟩
  intro dead
  cases dead

private theorem persistCell_marked {ρ : Renaming} {c d : Cell}
    (related : CellRel ρ c d) :
    CellRel ρ {c with persistent := true, rc := 0, frozen := false}
      {d with persistent := true, rc := 0, frozen := false} := by
  rcases related with ⟨rc, live, persistent, frozen, charge, obj⟩
  refine ⟨by simp, live, by simp, by simp, charge, ?_⟩
  intro alive
  exact obj alive

private theorem release_success_ctor {h : H} {i : Location} {c : Cell}
    {n : Nat} {check : Bool} {h' : H}
    (live : Spec.live h i = .ok c)
    (run : Spec.release h (.object (.heap i)) check (some n) = .ok h') :
    ∃ obj, c.object = .ctor obj ∧ n = obj.objectFields.size := by
  cases shape : c.object with
  | ctor obj =>
      cases checked : (n == obj.objectFields.size) with
      | false =>
          simp [Spec.release, Value.loc?, live, shape, checked,
            need, ensure, Bind.bind, Except.bind] at run
      | true => exact ⟨obj, rfl, beq_iff_eq.mp checked⟩
  | _ => simp [Spec.release, Value.loc?, live, shape,
      need, Bind.bind, Except.bind] at run

theorem releaseAt_more : ∀ (d e : Nat) (h k : H) (v w : Val) (h' : H),
    d ≤ e → Heaps ρ h k → V ρ v w →
    Spec.releaseAt d h v = .ok h' →
    ∃ k', Spec.releaseAt e k w = .ok k' ∧ Heaps ρ h' k' := by
  intro d
  induction d with
  | zero =>
      intro e h k v w h' depth heaps values run
      cases values with
      | erased =>
          simp only [Spec.releaseAt] at run
          cases run
          exact ⟨k, by simp [Spec.releaseAt], heaps⟩
      | scalar x => simp [Spec.releaseAt] at run
      | tagged n bound =>
          simp only [Spec.releaseAt] at run
          cases run
          exact ⟨k, by simp [Spec.releaseAt], heaps⟩
      | @heap i j pair => simp [Spec.releaseAt] at run
  | succ d ih =>
      intro e h k v w h' depth heaps values run
      cases e with
      | zero => omega
      | succ e' =>
          have depth' : d ≤ e' := by omega
          cases values with
          | erased =>
              simp only [Spec.releaseAt] at run
              cases run
              exact ⟨k, by simp [Spec.releaseAt], heaps⟩
          | scalar x => simp [Spec.releaseAt] at run
          | tagged n bound =>
              simp only [Spec.releaseAt] at run
              cases run
              exact ⟨k, by simp [Spec.releaseAt], heaps⟩
          | @heap i j pair =>
          obtain ⟨c, dCell, atH, atK, cells⟩ := heaps.atPair pair
          cases cLive : c.live with
          | false =>
              simp [Spec.releaseAt, Spec.live, atH, cLive, need, ensure,
                Bind.bind, Except.bind] at run
          | true =>
              have dLive : dCell.live = true := by rw [← cells.live, cLive]
              have liveH : Spec.live h i = .ok c := by
                simp [Spec.live, atH, cLive, need, ensure, Bind.bind, Except.bind,
                  pure, Except.pure]
              have liveK : Spec.live k j = .ok dCell := by
                simp [Spec.live, atK, dLive, need, ensure, Bind.bind, Except.bind,
                  pure, Except.pure]
              have rcEq : c.rc = dCell.rc := cells.rc
              by_cases skip : c.persistent || c.frozen = true
              · have outH : h' = h := by
                  symm
                  have stopped : c.persistent = true ∨ c.frozen = true := by
                    simpa [Bool.or_eq_true] using skip
                  simpa [Spec.releaseAt, liveH, stopped, Bind.bind, Except.bind,
                    pure, Except.pure, ensure] using run
                subst h'
                refine ⟨k, ?_, heaps⟩
                have stopped : c.persistent = true ∨ c.frozen = true := by
                  simpa [Bool.or_eq_true] using skip
                have stoppedK : dCell.persistent = true ∨ dCell.frozen = true := by
                  rcases stopped with p | f
                  · exact Or.inl (cells.persistent.symm.trans p)
                  · exact Or.inr (cells.frozen.symm.trans f)
                simp [Spec.releaseAt, liveK, stoppedK, Bind.bind, Except.bind,
                  pure, Except.pure]
              · have pFalse : c.persistent = false := by
                  cases p : c.persistent
                  · rfl
                  · apply False.elim
                    apply skip
                    simp [p]
                have fFalse : c.frozen = false := by
                  cases f : c.frozen
                  · rfl
                  · apply False.elim
                    apply skip
                    simp [f]
                have dPFalse : dCell.persistent = false := cells.persistent.symm ▸ pFalse
                have dFFalse : dCell.frozen = false := cells.frozen.symm ▸ fFalse
                by_cases positive : c.rc > 0
                · have positiveK : dCell.rc > 0 := by omega
                  by_cases many : c.rc > 1
                  · have manyK : dCell.rc > 1 := by omega
                    have runEq : (Except.ok (h.setIfInBounds i {c with rc := c.rc - 1}) :
                        Spec.Exec H) = Except.ok h' := by
                      simpa [Spec.releaseAt, liveH, pFalse, fFalse, positive, many,
                        Bind.bind, Except.bind, pure, Except.pure, ensure] using run
                    cases runEq
                    refine ⟨k.setIfInBounds j {dCell with rc := dCell.rc - 1}, ?_, ?_⟩
                    · simp [Spec.releaseAt, liveK, dPFalse, dFFalse,
                        positiveK, manyK, Bind.bind, Except.bind, pure, Except.pure, ensure]
                    · exact heaps.set pair (releaseCell_rc cells many)
                  · have one : c.rc = 1 := by omega
                    have manyFalse : ¬ c.rc > 1 := by omega
                    have oneK : dCell.rc = 1 := by omega
                    have positiveK' : dCell.rc > 0 := by omega
                    have manyK : ¬ dCell.rc > 1 := by omega
                    let cDead : Cell := {c with live := false, rc := 0}
                    let dDead : Cell := {dCell with live := false, rc := 0}
                    have deadRel : CellRel ρ cDead dDead := by
                      simpa [cDead, dDead] using releaseCell_dead cells
                    have startRel : Heaps ρ
                        (h.setIfInBounds i cDead) (k.setIfInBounds j dDead) :=
                      heaps.set pair deadRel
                    have objectRel : ObjRel ρ c.object dCell.object := cells.obj cLive
                    have fieldsRel := ObjRel.fields_pairs objectRel
                    have sourceFold : c.object.fields.foldlM (Spec.releaseAt d)
                        (h.setIfInBounds i cDead) = .ok h' := by
                      simpa [Spec.releaseAt, liveH, pFalse, fFalse, positive, manyFalse,
                        cDead, one, Bind.bind, Except.bind, pure, Except.pure, ensure] using run
                    rw [← Array.foldlM_toList] at sourceFold
                    obtain ⟨k', targetFold, finalRel⟩ := Pairs.foldlM_success
                      fieldsRel
                      (fun x y a b valueRel heapRel out stepRun =>
                        ih e' a b x y out depth' heapRel valueRel stepRun)
                      startRel sourceFold
                    refine ⟨k', ?_, finalRel⟩
                    simpa [Spec.releaseAt, liveK, dPFalse, dFFalse,
                      positiveK', manyK, dDead, oneK, Bind.bind, Except.bind,
                      pure, Except.pure, ensure] using targetFold
                · simp [Spec.releaseAt, liveH, pFalse, fFalse, positive, Bind.bind,
                    Except.bind, ensure] at run

theorem persistAt_more : ∀ (d e : Nat) (h k : H) (v w : Val) (h' : H),
    d ≤ e → Heaps ρ h k → V ρ v w →
    Spec.persistAt d h v = .ok h' →
    ∃ k', Spec.persistAt e k w = .ok k' ∧ Heaps ρ h' k' := by
  intro d
  induction d with
  | zero =>
      intro e h k v w h' depth heaps values run
      cases values with
      | erased =>
          simp only [Spec.persistAt] at run
          cases run
          exact ⟨k, by simp [Spec.persistAt], heaps⟩
      | scalar x =>
          simp only [Spec.persistAt] at run
          cases run
          exact ⟨k, by simp [Spec.persistAt], heaps⟩
      | tagged n bound =>
          simp only [Spec.persistAt] at run
          cases run
          exact ⟨k, by simp [Spec.persistAt], heaps⟩
      | @heap i j pair => simp [Spec.persistAt] at run
  | succ d ih =>
      intro e h k v w h' depth heaps values run
      cases e with
      | zero => omega
      | succ e' =>
          have depth' : d ≤ e' := by omega
          cases values with
          | erased =>
              simp only [Spec.persistAt] at run
              cases run
              exact ⟨k, by simp [Spec.persistAt], heaps⟩
          | scalar x =>
              simp only [Spec.persistAt] at run
              cases run
              exact ⟨k, by simp [Spec.persistAt], heaps⟩
          | tagged n bound =>
              simp only [Spec.persistAt] at run
              cases run
              exact ⟨k, by simp [Spec.persistAt], heaps⟩
          | @heap i j pair =>
              obtain ⟨c, dCell, atH, atK, cells⟩ := heaps.atPair pair
              cases cLive : c.live with
              | false =>
                  simp [Spec.persistAt, Spec.live, atH, cLive, need, ensure,
                    Bind.bind, Except.bind] at run
              | true =>
                  have dLive : dCell.live = true := by rw [← cells.live, cLive]
                  have liveH : Spec.live h i = .ok c := by
                    simp [Spec.live, atH, cLive, need, ensure, Bind.bind, Except.bind,
                      pure, Except.pure]
                  have liveK : Spec.live k j = .ok dCell := by
                    simp [Spec.live, atK, dLive, need, ensure, Bind.bind, Except.bind,
                      pure, Except.pure]
                  by_cases already : c.persistent = true
                  · have outH : h' = h := by
                      symm
                      simpa [Spec.persistAt, liveH, already, Bind.bind, Except.bind,
                        pure, Except.pure, ensure] using run
                    subst h'
                    refine ⟨k, ?_, heaps⟩
                    have alreadyK : dCell.persistent = true := cells.persistent.symm ▸ already
                    simp [Spec.persistAt, liveK, alreadyK, Bind.bind, Except.bind,
                      pure, Except.pure]
                  · have notAlready : c.persistent = false := by
                      cases p : c.persistent
                      · rfl
                      · exact False.elim (already p)
                    have notAlreadyK : dCell.persistent = false :=
                      cells.persistent.symm ▸ notAlready
                    let cMarked : Cell := {c with persistent := true, rc := 0, frozen := false}
                    let dMarked : Cell := {dCell with persistent := true, rc := 0, frozen := false}
                    have markedRel : CellRel ρ cMarked dMarked := by
                      simpa [cMarked, dMarked] using persistCell_marked cells
                    have startRel : Heaps ρ
                        (h.setIfInBounds i cMarked) (k.setIfInBounds j dMarked) :=
                      heaps.set pair markedRel
                    have objectRel : ObjRel ρ c.object dCell.object := cells.obj cLive
                    have fieldsRel := ObjRel.fields_pairs objectRel
                    have sourceFold : c.object.fields.foldlM (Spec.persistAt d)
                        (h.setIfInBounds i cMarked) = .ok h' := by
                      simpa [Spec.persistAt, liveH, notAlready, cMarked,
                        Bind.bind, Except.bind, pure, Except.pure, ensure] using run
                    rw [← Array.foldlM_toList] at sourceFold
                    obtain ⟨k', targetFold, finalRel⟩ := Pairs.foldlM_success
                      fieldsRel
                      (fun x y a b valueRel heapRel out stepRun =>
                        ih e' a b x y out depth' heapRel valueRel stepRun)
                      startRel sourceFold
                    refine ⟨k', ?_, finalRel⟩
                    simpa [Spec.persistAt, liveK, notAlreadyK, dMarked,
                      Bind.bind, Except.bind, pure, Except.pure, ensure] using targetFold

/-- Whatever a value reaches stays live and free of cycles in a related heap. -/
theorem deepLive_more : ∀ (d e : Nat) (h k : H) (v w : Val),
    d ≤ e → Heaps ρ h k → V ρ v w →
    Spec.deepLive d h v = true → Spec.deepLive e k w = true := by
  intro d
  induction d with
  | zero =>
      intro e h k v w _ _ values run
      cases values with
      | erased | scalar | tagged => simp [Spec.deepLive]
      | heap => simp [Spec.deepLive] at run
  | succ d ih =>
      intro e h k v w depth heaps values run
      obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
      cases values with
      | erased | scalar | tagged => simp [Spec.deepLive]
      | heap pair =>
          obtain ⟨c, dCell, atH, atK, cells⟩ := heaps.atPair pair
          simp only [Spec.deepLive, atH, Bool.and_eq_true] at run
          simp only [Spec.deepLive, atK, Bool.and_eq_true]
          refine ⟨cells.live ▸ run.1, ?_⟩
          have fields := ObjRel.fields_pairs (cells.obj run.1)
          have all := run.2
          generalize c.object.fields.toList = xs at fields all
          generalize dCell.object.fields.toList = ys at fields
          induction fields with
          | nil => rfl
          | cons head _ tail =>
              simp only [List.all_cons, Bool.and_eq_true] at all ⊢
              exact ⟨ih e h k _ _ (by omega) heaps head all.1, tail all.2⟩

theorem release_more {h k : H} {v w : Val} {h' : H}
    (related : Heaps ρ h k) (values : V ρ v w) (check : Bool) (known : Option Nat)
    (run : Spec.release h v check known = .ok h') :
    ∃ k', Spec.release k w check known = .ok k' ∧ Heaps ρ h' k' := by
  cases known with
  | none =>
      cases check with
      | true =>
          have source : Spec.releaseAt h.size h v = .ok h' := by
            simpa [Spec.release] using run
          obtain ⟨k', target, heaps'⟩ :=
            releaseAt_more h.size k.size h k v w h' related.size related values source
          exact ⟨k', by simpa [Spec.release] using target, heaps'⟩
      | false =>
          cases values with
          | erased => simp [Spec.release, Value.loc?, ensure, Bind.bind, Except.bind] at run
          | scalar x => simp [Spec.release, Value.loc?, ensure, Bind.bind, Except.bind] at run
          | tagged n bound => simp [Spec.release, Value.loc?, ensure, Bind.bind, Except.bind] at run
          | @heap i j pair =>
              have source : Spec.releaseAt h.size h (.object (.heap i)) = .ok h' := by
                simpa [Spec.release, Value.loc?, ensure, Bind.bind, Except.bind] using run
              obtain ⟨k', target, heaps'⟩ :=
                releaseAt_more h.size k.size h k
                  (.object (.heap i)) (.object (.heap j)) h' related.size related
                  (.heap pair) source
              exact ⟨k', by simpa [Spec.release, Value.loc?, ensure, Bind.bind, Except.bind]
                using target, heaps'⟩
  | some count =>
      cases values with
      | erased => simp [Spec.release, Value.loc?, need, Bind.bind, Except.bind] at run
      | scalar x => simp [Spec.release, Value.loc?, need, Bind.bind, Except.bind] at run
      | tagged n bound => simp [Spec.release, Value.loc?, need, Bind.bind, Except.bind] at run
      | @heap i j pair =>
          obtain ⟨c, dCell, atH, atK, cells⟩ := related.atPair pair
          cases cLive : c.live with
          | false =>
              simp [Spec.release, Value.loc?, Spec.live, atH, cLive,
                need, ensure, Bind.bind, Except.bind] at run
          | true =>
              have dLive : dCell.live = true := by rw [← cells.live, cLive]
              have liveH : Spec.live h i = .ok c := by
                simp [Spec.live, atH, cLive, need, ensure, Bind.bind, Except.bind, pure] <;> rfl
              have liveK : Spec.live k j = .ok dCell := by
                simp [Spec.live, atK, dLive, need, ensure, Bind.bind, Except.bind, pure] <;> rfl
              obtain ⟨leftCtor, leftObject, countEq⟩ :=
                release_success_ctor liveH run
              have objectRel : ObjRel ρ c.object dCell.object := cells.obj cLive
              rw [leftObject] at objectRel
              generalize rightObjEq : dCell.object = rightObj at objectRel
              cases objectRel with
              | @ctor sourceCtor targetCtor ctorRel =>
                  have targetObject : dCell.object = .ctor targetCtor := by
                    simpa using rightObjEq
                  have targetCountEq : count = targetCtor.objectFields.size := by
                    rw [countEq, ctorRel.fields.1]
                  have targetChecked : (count == targetCtor.objectFields.size) = true :=
                    beq_iff_eq.mpr targetCountEq
                  have source : Spec.releaseAt h.size h (.object (.heap i)) = .ok h' := by
                    simpa [Spec.release, Value.loc?, liveH, leftObject,
                      countEq, need, ensure, Bind.bind, Except.bind, pure] using run
                  obtain ⟨k', target, heaps'⟩ :=
                    releaseAt_more h.size k.size h k
                      (.object (.heap i)) (.object (.heap j)) h'
                      related.size related (.heap pair) source
                  refine ⟨k', ?_, heaps'⟩
                  simpa [Spec.release, Value.loc?, liveK, targetObject,
                    targetChecked, need, ensure, Bind.bind, Except.bind, pure] using target

end FirTalos.Binary.ExternalEmbedding
