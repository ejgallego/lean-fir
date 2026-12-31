module

public import Fir.Compiler.HeapClosureSteps
public import Fir.Wasm.Concrete.SpecHeapCanonical

/-!
# Closure application and capture transfer

The projection prefix reads a snapshot. Deleting an exclusive closure may
invalidate its header before those reads. On a shared closure the spec retains
captures first and the runtime decrements the parent first. The heap ranking
prevents a captured reference to the parent, so the two orders agree.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.SpecHeap

open Lean Fir.LeanIR Fir.Compiler

variable {tables : ClosureTables} {s t : MemoryState} {m : AddrMap} {a : Word32}
  {h h' : Spec.Heap .bits32} {f : Name} {arity : Nat} {xs : Array (Spec.Value .bits32)}
  {l : Spec.Location} {c : Spec.HeapCell .bits32} {md : ClosureMetadata}

theorem Decoded.snapshot (view : Decoded tables s m a c f arity xs md) :
    ∃ lanes, readClosureCaptures s a 0 md.captureKinds.toList = .ok lanes ∧
      Captures m md.captureKinds xs lanes.toArray := by
  let R := fun (k : AbiKind) (v : LaneValue) (x : Spec.Value .bits32) =>
    k.isObjectField = true ∧ ∃ w, v = .word32 w ∧ CaptureRel m k w x
  obtain ⟨lanes, read, len, slots⟩ := readClosureCaptures_of_each s R a 0
    md.captureKinds.toList xs.toList (by simpa using view.count) (by
      intro i k x hk hx
      obtain ⟨obj, w, word, related⟩ := view.slot i k x (by simpa using hk) (by simpa using hx)
      exact ⟨_, by simpa using word, obj, w, rfl, related⟩)
  refine ⟨lanes, read, view.count, by simpa using len, ?_⟩
  intro i k x hk hx
  obtain ⟨lane, atLane, obj, w, rfl, related⟩ := slots i k x (by simpa using hk) (by simpa using hx)
  exact ⟨obj, w, by simpa using atLane, related⟩

/-- The continuation uses its snapshot without a premise about the old heap. -/
theorem Captures.project {ks : Array AbiKind} {lanes : Array LaneValue}
    (caps : Captures m ks xs lanes) (a : Word32) (f : Name) (arity : Nat)
    {i : Nat} {k expected : AbiKind} {v : Spec.Value .bits32}
    (atKind : ks[i]? = some k) (atValue : xs[i]? = some v)
    (fits : k.refines expected = true) (kept : k ≠ .erased) :
    ∃ w, ClosureApplication.project ⟨a, f, arity, ks, lanes⟩ a f arity xs.size i expected =
      .ok (.word32 w) ∧ SpecValueRel m (.word32 w) v := by
  obtain ⟨_, w, read, related⟩ := caps.slot i k v atKind atValue
  have lt := (Array.getElem?_eq_some_iff.mp atValue).1
  refine ⟨w, ?_, (related.kept kept).toValueRel⟩
  have same : (a == a) = true := by change (a.value == a.value) = true; simp
  simp [ClosureApplication.project, caps.size, lt, same, atKind, fits]
  rw [(Array.getElem?_eq_some_iff.mp read).2]
  rfl

private theorem retain_one (rel : HeapRel tables h s m)
    {v : Spec.Value .bits32} (val : SpecObjectRel m a v)
    (ok : Spec.retains h v = .ok h') :
    ∃ t, retainClosureCapture s a = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m := by
  cases v with
  | erased =>
    cases val
    have same : h = h' := by injection ok
    subst h'
    exact ⟨_, retainClosureCapture_zero s, rfl, rel⟩
  | scalar => cases val
  | object ref =>
    have ne : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      have eq : a.classify = .sentinel := by simp [Word32.classify, zero]
      cases val with
      | heap _ _ _ heap => rw [heap] at eq; contradiction
      | tagged => rw [classify_encodeImmediate_bits32] at eq; contradiction
    rw [retainClosureCapture, ne, ite_eq_right (by decide)]
    exact rel.inc val ok

private theorem retain_many (words : List Word32) (vs : List (Spec.Value .bits32))
    (rel : HeapRel tables h s m) (len : words.length = vs.length)
    (each : ∀ (i : Nat) w v, words[i]? = some w → vs[i]? = some v → SpecObjectRel m w v)
    (ok : vs.foldlM (fun mem x => Spec.retains mem x) h = .ok h') :
    ∃ t, words.foldlM retainClosureCapture s = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m := by
  induction words generalizing h s vs with
  | nil =>
    cases vs with
    | nil => cases ok; exact ⟨s, rfl, rfl, rel⟩
    | cons => simp at len
  | cons w ws ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      rw [List.foldlM_cons] at ok
      cases step : Spec.retains h v with
      | error => simp [step, bind, Except.bind] at ok
      | ok mid =>
        simp only [step, bind, Except.bind] at ok
        obtain ⟨u, first, cursor, image⟩ := retain_one rel (each 0 w v rfl rfl) step
        obtain ⟨t, rest, endCursor, result⟩ := ih vs image (by simpa using len)
          (fun i => each (i + 1)) ok
        refine ⟨t, ?_, endCursor.trans cursor, result⟩
        rw [List.foldlM_cons, first]
        exact rest

/-- Retaining a child commutes with replacing a distinct parent. -/
private theorem retain_away {v : Spec.Value .bits32}
    (away : v.loc? ≠ some l) (step : Spec.retains h v = .ok h') :
    h'[l]? = h[l]? ∧ ∀ d, Spec.retains (h.setIfInBounds l d) v =
      .ok (h'.setIfInBounds l d) := by
  cases v with
  | scalar => contradiction
  | erased => cases step; exact ⟨rfl, fun _ => rfl⟩
  | object ref =>
    cases ref with
    | tagged => cases step; exact ⟨rfl, fun _ => rfl⟩
    | heap i =>
      have ne : i ≠ l := by simpa [Spec.Value.loc?] using away
      simp only [Spec.retains, Spec.ensure, show decide (1 > 0) = true from rfl,
        ↓reduceIte, pure, Except.pure,
        bind, Except.bind] at step ⊢
      cases live : Spec.live h i with
      | error => simp [live] at step
      | ok child =>
        simp [live] at step
        subst h'
        refine ⟨array_getElem?_setIfInBounds_other _ _ ne.symm, ?_⟩
        intro d
        have live' : Spec.live (h.setIfInBounds l d) i = .ok child := by
          rw [spec_live_iff, array_getElem?_setIfInBounds_other _ _ ne]
          exact spec_live_iff.mp live
        rw [live']
        apply congrArg Except.ok
        apply Array.ext_getElem?
        intro j
        by_cases eq : j = i
        · subst j; simp [Array.getElem?_setIfInBounds, ne.symm]
        · simp only [array_getElem?_setIfInBounds_other _ _ eq,
            Array.getElem?_setIfInBounds, Array.size_setIfInBounds]

private theorem retains_away (vs : List (Spec.Value .bits32))
    (away : ∀ v ∈ vs, v.loc? ≠ some l)
    (ok : vs.foldlM (fun mem x => Spec.retains mem x) h = .ok h') :
    h'[l]? = h[l]? ∧ ∀ d, vs.foldlM (fun mem x => Spec.retains mem x)
      (h.setIfInBounds l d) = .ok (h'.setIfInBounds l d) := by
  induction vs generalizing h with
  | nil => cases ok; exact ⟨rfl, fun _ => rfl⟩
  | cons v vs ih =>
    rw [List.foldlM_cons] at ok
    cases step : Spec.retains h v with
    | error => simp [step, bind, Except.bind] at ok
    | ok mid =>
      simp only [step, bind, Except.bind] at ok
      obtain ⟨first, swap⟩ := retain_away (away _ (by simp)) step
      obtain ⟨rest, swapRest⟩ := ih (fun x mem => away x (by simp [mem])) ok
      refine ⟨rest.trans first, ?_⟩
      intro d
      rw [List.foldlM_cons, swap d]
      exact swapRest d

private theorem persistent_retains (vs : List (Spec.Value .bits32))
    (closed : ∀ v ∈ vs, ∀ i, v.loc? = some i →
      ∃ child, Spec.live h i = .ok child ∧ child.persistent = true)
    (ok : vs.foldlM (fun mem x => Spec.retains mem x) h = .ok h') :
    h' = h := by
  induction vs with
  | nil => cases ok; rfl
  | cons v vs ih =>
    apply ih (fun x mem => closed x (by simp [mem]))
    rw [List.foldlM_cons] at ok
    have step : Spec.retains h v = .ok h := by
      cases v with
      | erased => rfl
      | scalar => contradiction
      | object ref =>
        cases ref with
        | tagged => rfl
        | heap i =>
          obtain ⟨child, live, pers⟩ := closed (.object (.heap i)) (by simp) i rfl
          have current := (spec_live_iff.mp live).1
          simp [Spec.retains, Spec.ensure, live, Spec.HeapCell.retain, pers,
            bind, Except.bind, pure, Except.pure]
          apply Array.ext_getElem?
          intro j
          by_cases eq : j = i
          · subst j; rw [array_getElem?_setIfInBounds_same h _ (Array.getElem?_eq_some_iff.mp current).1,
              current]
          · exact array_getElem?_setIfInBounds_other _ _ eq
    rw [step] at ok
    exact ok

/-- One reference of a shared (possibly frozen or persistent) parent. -/
private theorem release_shared (live : Spec.live h l = .ok c)
    (shared : (c.persistent || c.frozen) = true ∨ 1 < c.rc) :
    Spec.release h (.object (.heap l)) =
      .ok (if c.persistent || c.frozen then h
        else h.setIfInBounds l {c with rc := c.rc - 1}) := by
  have lt := (Array.getElem?_eq_some_iff.mp (spec_live_iff.mp live).1).1
  have depth : h.size = (h.size - 1) + 1 := by omega
  change Spec.releaseAt h.size h (.object (.heap l)) = _
  rw [depth, Spec.releaseAt]
  simp only [live, bind, Except.bind]
  split
  · rfl
  next ordinary =>
    have many := shared.resolve_left ordinary
    have pos : 0 < c.rc := by omega
    simp [Spec.ensure, many, pos, pure, Except.pure]

private theorem transfer_order {ys : List (Spec.Value .bits32)} {mid : Spec.Heap .bits32}
    (live : Spec.live h l = .ok c) (shared : (c.persistent || c.frozen) = true ∨ 1 < c.rc)
    (away : ∀ v ∈ ys, v.loc? ≠ some l)
    (retained : ys.foldlM (fun mem x => Spec.retains mem x) h = .ok mid)
    (drop : Spec.release mid (.object (.heap l)) = .ok h') :
    ∃ first, Spec.release h (.object (.heap l)) = .ok first ∧
      ys.foldlM (fun mem x => Spec.retains mem x) first = .ok h' := by
  obtain ⟨same, swap⟩ := retains_away ys away retained
  have after : Spec.live mid l = .ok c := by rw [spec_live_iff, same]; exact spec_live_iff.mp live
  refine ⟨_, release_shared live shared, ?_⟩
  rw [release_shared after shared] at drop
  injection drop with eq
  rw [← eq]
  split
  · exact retained
  · exact swap _

/-- The address graph excludes a direct self-edge. A persistent parent
also certifies the persistence of each capture. -/
private theorem closure_children {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots}
    (wf : Spec.HeapWF mod rt roots)
    (live : Spec.live rt.heap l = .ok c) (shape : c.object = .closure f arity xs) :
    ∀ v ∈ xs.toList, ∀ i, v.loc? = some i → i ≠ l ∧
      ∃ child, Spec.live rt.heap i = .ok child ∧ (c.persistent → child.persistent) := by
  obtain ⟨o, ok⟩ := wf
  obtain ⟨rank, graph⟩ := ok.graph
  obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
  intro v mem i atLoc
  obtain ⟨j, get⟩ := List.mem_iff_getElem?.mp mem
  have field : c.object.fields[j]? = some v := by
    rw [shape]
    change xs[j]? = some v
    simpa using get
  have closed : o l j = false := by
    cases e : o l j with
    | false => rfl
    | true =>
      obtain ⟨_, _, found, _, _, _, ctor, _⟩ := ok.opened l j e
      rw [atCell] at found
      cases found
      rw [shape] at ctor
      contradiction
  obtain ⟨child, found, childLive, smaller, pers⟩ :=
    graph l c j v i atCell alive field closed atLoc
  refine ⟨?_, child, spec_live_iff.mpr ⟨found, childLive⟩, pers⟩
  intro eq
  exact Nat.lt_irrefl _ (by simpa only [eq] using smaller)

private theorem count_cases {hdr : Header} (rc : SpecRcRel hdr c) (live : c.live = true) :
    (c.persistent = true ∧ hdr.persistent = true ∧ c.exclusive = false) ∨
    (hdr.persistent = false ∧ hdr.refCount ≠ 0 ∧
      ((c.exclusive = true ∧ hdr.refCount = 1) ∨
       (c.exclusive = false ∧ hdr.refCount ≠ 1 ∧ ((c.persistent || c.frozen) = true ∨ 1 < c.rc)))) := by
  obtain ⟨p, frozen, cases⟩ := rc
  rcases cases with ⟨cp, _, _⟩ | ⟨cp, cf⟩ | ⟨cp, cf, pos, _, eq⟩
  · exact .inl ⟨cp, p.trans cp, by simp [Spec.HeapCell.exclusive, cp]⟩
  · have ice := frozen.trans cf
    exact .inr ⟨p.trans cp, Header.refCount_ne_zero_of_isFrozen ice,
      .inr ⟨by simp [Spec.HeapCell.exclusive, cf], Header.refCount_ne_one_of_isFrozen ice,
        .inl (by simp [cf])⟩⟩
  have nonzero : hdr.refCount ≠ 0 := by
    intro zero
    rw [zero] at eq
    have : (0 : UInt32).toNat = 0 := rfl
    omega
  refine .inr ⟨p.trans cp, nonzero, ?_⟩
  by_cases one : c.rc = 1
  · exact .inl ⟨by simp [Spec.HeapCell.exclusive, live, cp, cf, one],
      UInt32.toNat_inj.mp (eq.trans one)⟩
  refine .inr ⟨by simp [Spec.HeapCell.exclusive, one], ?_, .inr (by omega)⟩
  intro single
  apply one
  rw [← eq, single]
  rfl

/-- An exclusive parent is retired in place. None of its children are
recursively released at this point. -/
theorem HeapRel.delete (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c) :
    ∃ t, deleteObject s a = .ok t ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables (h.setIfInBounds l {c with live := false, rc := 0}) t m := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    obtain ⟨t, write, cursor, image⟩ := rel.update_header atCell alive map read
      (next := {c with live := false, rc := 0}) (new := hdr.forRelease) (by simp)
    have nonzero : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      simp [Word32.classify, zero] at heap
    refine ⟨t, ?_, cursor, image⟩
    simp [deleteObject, nonzero, heap, read, liftMemory, bind, Except.bind,
      obj.not_promoted read, write]

theorem CanonicalFrom.delete {low : Nat} (inv : CanonicalFrom low h s m) (rel : HeapRel tables h s m)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live h l = .ok c)
    (run : deleteObject s a = .ok t) :
    CanonicalFrom low (h.setIfInBounds l {c with live := false, rc := 0}) t m := by
  cases val with
  | heap _ _ map heap =>
    obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
    obtain ⟨hdr, read, _, _, obj⟩ := rel.at_live atCell alive map
    obtain ⟨u, write, _, _, next⟩ := rel.update_with (I := fun h s => CanonicalFrom low h s m) stable inv
      atCell alive map read (next := {c with live := false, rc := 0}) (new := hdr.forRelease)
      (by simp) (by simp)
    have nonzero : (a == Word32.zero) = false := by
      change (a.value == 0) = false
      apply beq_eq_false_iff_ne.mpr
      intro zero
      simp [Word32.classify, zero] at heap
    have same : deleteObject s a = .ok u := by
      simp [deleteObject, nonzero, heap, read, liftMemory, bind, Except.bind,
        obj.not_promoted read, write]
    cases run.symm.trans same
    exact next

/-- Heap effect of the capture transfer in `Spec.applyClosure`. -/
def Transferred (h : Spec.Heap .bits32) (l : Spec.Location) (c : Spec.HeapCell .bits32)
    (xs : Array (Spec.Value .bits32)) (h' : Spec.Heap .bits32) : Prop :=
  if c.exclusive then h' = h.setIfInBounds l {c with live := false, rc := 0}
  else ∃ mid, xs.toList.foldlM (fun mem x => Spec.retains mem x) h = .ok mid ∧
    Spec.release mid (.object (.heap l)) = .ok h'

/-- Snapshot, then transfer the captured shares on every live application.
The proof uses the source graph for persistence and absence of self-capture,
and covers repeated references to the same child and sticky counts. -/
theorem HeapRel.take {mod : Spec.Module} {rt : Spec.Runtime .bits32} {roots}
    (rel : HeapRel tables rt.heap s m) (wf : Spec.HeapWF mod rt roots)
    (val : SpecValueRel m (.word32 a) (.object (.heap l))) (live : Spec.live rt.heap l = .ok c)
    (shape : c.object = .closure f arity xs) (lt : xs.size < arity)
    (transfer : Transferred rt.heap l c xs h') :
    ∃ t ks lanes, takeClosureApplication s tables.dispatch tables.descriptors a =
      .ok (t, ⟨a, f, arity, ks, lanes⟩) ∧ t.heapCursor = s.heapCursor ∧
      HeapRel tables h' t m ∧ Captures m ks xs lanes := by
  obtain ⟨md, view⟩ := rel.read_closure val live shape lt
  obtain ⟨lanes, read, caps⟩ := view.snapshot
  have children := closure_children wf live shape
  unfold Transferred at transfer
  rcases count_cases view.rc (spec_live_iff.mp live).2 with ⟨pers, hp, shared⟩ | ⟨hp, nz, count⟩
  · simp only [shared, Bool.false_eq_true, ↓reduceIte] at transfer
    obtain ⟨mid, kept, dropped⟩ := transfer
    have closed : ∀ v ∈ xs.toList, ∀ i, v.loc? = some i →
        ∃ child, Spec.live rt.heap i = .ok child ∧ child.persistent = true := by
      intro x mem i loc
      obtain ⟨_, child, alive, keep⟩ := children x mem i loc
      exact ⟨child, alive, keep pers⟩
    have same := persistent_retains xs.toList closed kept
    subst mid
    have flag : (c.persistent || c.frozen) = true := by simp [pers]
    rw [release_shared live (.inl flag), ite_eq_left flag] at dropped
    cases dropped
    refine ⟨s, _, _, ?_, rfl, rel, caps⟩
    simp only [takeClosureApplication, view.read, read, view.function, view.total, hp,
      bind, Except.bind, ↓reduceIte]
    rfl
  rcases count with ⟨ex, one⟩ | ⟨shared, ne, many⟩
  · rw [ite_eq_left ex] at transfer
    subst h'
    obtain ⟨t, deleted, cursor, image⟩ := rel.delete val live
    refine ⟨t, _, _, ?_, cursor, image, caps⟩
    simp [takeClosureApplication, view.read, read, view.function, view.total, hp, one,
      deleted, bind, Except.bind, pure, Except.pure]
  · simp only [shared, Bool.false_eq_true, ↓reduceIte] at transfer
    obtain ⟨mid, kept, dropped⟩ := transfer
    obtain ⟨first, release, retained⟩ := transfer_order live many
      (fun v mem yes => (children v mem l yes).1 rfl) kept dropped
    obtain ⟨words, stored, owned, size, each, stands⟩ :=
      closure_words (s := s) (m := m) (a := a) (start := 0) (kinds := md.captureKinds.toList)
        (xs := xs.toList) (by simpa using view.count) (by
          intro i k v hk hv
          simpa only [Nat.zero_add] using view.slot i k v (by simpa using hk) (by simpa using hv))
    have obj : SpecObjectRel m a (.object (.heap l)) := val.toObjectRel (by simp)
    obtain ⟨u, decr, cursor, pre⟩ := rel.dec obj release
    obtain ⟨t, held, endCursor, image⟩ := retain_many words stored pre (size.trans stands.length_eq.symm) each
      (foldlM_stored retains_idle stands retained)
    refine ⟨t, _, _, ?_, endCursor.trans cursor, image, caps⟩
    simp [takeClosureApplication, view.read, read, view.function, view.total, hp, nz, ne,
      owned, decr, held, bind, Except.bind, pure, Except.pure]

/-- One actual source `.apply` step supplies all transfer premises. The
target snapshot and heap precede either the new partial application or
the saturated call, including the frame for any excess arguments. -/
theorem HeapRel.step_apply {mod : Spec.Module} {st next : Spec.State .bits32} {roots}
    {policy : Spec.ExclusivityPolicy .bits32} {oracle : Spec.ExternalOracle .bits32}
    {fn : Spec.Value .bits32} {args : Array (Spec.Value .bits32)}
    (rel : HeapRel tables st.rt.heap s m) (wf : Spec.HeapWF mod st.rt roots)
    (val : SpecValueRel m (.word32 a) fn)
    (ctrl : st.control = .apply fn args) (step : Spec.step mod policy oracle st = .inr next) :
    ∃ t f arity ks lanes fixed heap,
      takeClosureApplication s tables.dispatch tables.descriptors a =
        .ok (t, ⟨a, f, arity, ks, lanes⟩) ∧
      t.heapCursor = s.heapCursor ∧ HeapRel tables heap t m ∧ Captures m ks fixed lanes ∧
      fixed.size < arity ∧
      let all := fixed ++ args
      next = if all.size < arity then
          let (out, v) := Spec.alloc heap (.closure f arity all)
          {st with control := .ret v, rt.heap := out}
        else
          let frames := if arity < all.size then .apply (all.extract arity all.size) :: st.frames
            else st.frames
          {st with control := .call f (all.extract 0 arity), frames, rt.heap := heap} := by
  have run : Spec.applyClosure mod st fn args = .ok next := by
    have advance : Spec.advance mod policy oracle st = .ok (.inr next) := by
      unfold Spec.step at step
      split at step <;> cases step; assumption
    simp only [Spec.advance, ctrl] at advance
    cases op : Spec.applyClosure mod st fn args with
    | error => simp [op, bind, Except.bind] at advance
    | ok out =>
      simp only [op, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at advance
      rw [advance]
  unfold Spec.applyClosure at run
  obtain ⟨loc, ptr, run⟩ := Spec.bind_ok run
  have someLoc := Spec.need_ok ptr
  have name : fn = .object (.heap loc) := by
    cases fn with
    | object ref => cases ref <;> simp [Spec.Value.loc?] at someLoc <;> simp [someLoc]
    | _ => contradiction
  subst fn
  obtain ⟨cell, live, run⟩ := Spec.bind_ok run
  split at run
  next f arity fixed shape =>
    obtain ⟨decl, _, run⟩ := Spec.bind_ok run
    obtain ⟨_, guard, run⟩ := Spec.bind_ok run
    have lt := Spec.ensure_ok guard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at lt
    obtain ⟨_, _, run⟩ := Spec.bind_ok run
    have pull {α β γ : Type} (b : Prop) [Decidable b] (x : Spec.Exec α) (y : Spec.Exec β)
        (z : β → Spec.Exec α) (j : α → Spec.Exec γ) :
        (if b then x >>= j else y >>= fun v => z v >>= j) =
        ((if b then x else y >>= z) >>= j) := by split <;> simp [bind_assoc]
    dsimp only at run
    rw [pull] at run
    obtain ⟨heap, consume, run⟩ := Spec.bind_ok run
    have effect : Transferred st.rt.heap loc cell fixed heap := by
      unfold Transferred
      split at consume
      next ex => rw [ite_eq_left ex]; cases consume; rfl
      next shared =>
        rw [ite_eq_right shared]
        obtain ⟨mid, keep, drop⟩ := Spec.bind_ok consume
        rw [← Array.foldlM_toList] at keep
        exact ⟨mid, keep, drop⟩
    obtain ⟨t, ks, lanes, took, cursor, image, caps⟩ :=
      rel.take wf val live shape lt.2 effect
    refine ⟨t, f, arity, ks, lanes, fixed, heap, took, cursor, image, caps, lt.2, ?_⟩
    dsimp only
    split at run
    next under => rw [ite_eq_left under]; cases run; rfl
    next full => rw [ite_eq_right full]; cases run; rfl
  next => contradiction

end Fir.Wasm.Concrete.SpecHeap
