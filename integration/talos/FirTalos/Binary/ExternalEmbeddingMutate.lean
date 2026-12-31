module

public import FirTalos.Binary.ExternalEmbeddingAlloc
public import FirTalos.Binary.ExternalEmbeddingMono
public import FirTalos.Binary.ExternalEmbeddingHeap
public import FirTalos.Binary.ExternalEmbeddingRead
public import FirTalos.Binary.ExternalEmbeddingEnv
public import FirTalos.Binary.ExternalEmbeddingCode

/-!
# Paired constructor mutation

A successful constructor update changes one paired cell. The heap relation is
preserved by updating both cells at the same related indices.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler
open Lean (FVarId)

private theorem Both.map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {left : Spec.Exec α} {right : Spec.Exec β} (run : Both R left right)
    (f : α → γ) (g : β → δ) (mapRel : ∀ {a b}, R a b → S (f a) (g b)) :
    Both S (f <$> left) (g <$> right) := by
  cases run with
  | error e => exact .error e
  | ok related => exact .ok (mapRel related)

private theorem Both.invalid {α β : Type} {R : α → β → Prop} :
    Both R (throw Fault.invalid : Spec.Exec α) (throw Fault.invalid : Spec.Exec β) := by
  change Both R (.error Fault.invalid) (.error Fault.invalid)
  exact .error Fault.invalid

private theorem cell_ctor_update {ρ : Renaming} {c d : Cell}
    {x y : Constructor .bits32} (old : CellRel ρ c d) (updated : Ctor ρ x y) :
    CellRel ρ {c with object := .ctor x} {d with object := .ctor y} := by
  refine ⟨old.rc, old.live, old.persistent, old.frozen, ?_, ?_⟩
  · exact ObjRel.bytes (.ctor updated)
  · intro live
    exact .ctor updated

/-- Updating a paired constructor with related transformations gives a
related pair of heaps, including matching failures from the specification. -/
theorem Heaps.modifyCtor {ρ : Renaming} {h k : H} {v w : Val}
    (heaps : Heaps ρ h k) (values : V ρ v w)
    {f g : Constructor .bits32 → Spec.Exec (Constructor .bits32)}
    (modify : ∀ {c d}, Ctor ρ c d → Both (Ctor ρ) (f c) (g d)) :
    Both (Heaps ρ) (Spec.modifyCtor h v f) (Spec.modifyCtor k w g) := by
  unfold Spec.modifyCtor
  cases values with
  | erased => exact .error .invalid
  | scalar x => exact .error .invalid
  | tagged n bound => exact .error .invalid
  | @heap i j pair =>
    have locs : Both (fun i j => ρ.pairs i j)
        (Spec.need (Value.loc? (a := .bits32) (.object (.heap i))))
          (Spec.need (Value.loc? (a := .bits32) (.object (.heap j)))) := by
      simpa [Value.loc?, Spec.need] using (Both.ok pair)
    apply locs.bind
    intro i j pair
    apply (heaps.live pair).bind
    intro c d live
    rcases live with ⟨cell, liveLeft⟩
    rcases c with ⟨cObj, cRc, cPersistent, cFrozen, cLive⟩
    rcases d with ⟨dObj, dRc, dPersistent, dFrozen, dLive⟩
    have liveEq : cLive = dLive := cell.live
    have liveRight : dLive = true := by rw [← liveEq]; exact liveLeft
    let cCell : Cell := ⟨cObj, cRc, cPersistent, cFrozen, cLive⟩
    let dCell : Cell := ⟨dObj, dRc, dPersistent, dFrozen, dLive⟩
    have exclusiveEq : cCell.exclusive = dCell.exclusive := CellRel.exclusive cell
    by_cases ex : cCell.exclusive = true
    · have exRight : dCell.exclusive = true := by
        rw [← exclusiveEq]
        exact ex
      have objRel := cell.obj liveLeft
      cases objRel with
      | ctor ctorRel =>
        simpa [ensure, cCell, dCell, ex, exRight, Bind.bind, Except.bind,
          Functor.map, Except.map, pure, Except.pure] using
          (Both.map (modify ctorRel)
            (fun cNew => h.setIfInBounds i { cCell with object := .ctor cNew })
            (fun dNew => k.setIfInBounds j { dCell with object := .ctor dNew })
            (fun updated => heaps.set pair (cell_ctor_update cell updated)))
      | closure | array | boxed | string | natural | integer | byteArray | opaque_ =>
        simpa [ensure, cCell, dCell, ex, exRight, Bind.bind, Except.bind] using
          (Both.invalid : Both (Heaps ρ) _ _)
    · have exLeft : cCell.exclusive = false := by
        cases value : cCell.exclusive <;> simp_all
      have exRight : dCell.exclusive = false := by
        rw [← exclusiveEq, exLeft]
      simpa [ensure, exLeft, exRight, cCell, dCell, Bind.bind, Except.bind] using
        (Both.error (R := Heaps ρ) Fault.invalid)

private theorem Vs.setIfInBounds {ρ : Renaming} {xs ys : Array Val}
    (values : Vs ρ xs ys) (i : Nat) {x y : Val} (value : V ρ x y) :
    Vs ρ (xs.setIfInBounds i x) (ys.setIfInBounds i y) := by
  rcases values with ⟨size, pointwise⟩
  refine ⟨by simp [size], ?_⟩
  intro j left right
  by_cases same : i = j
  · subst j
    simpa using value
  · have leftOld : j < xs.size := by simpa using left
    have rightOld : j < ys.size := by simpa using right
    have old := pointwise j leftOld rightOld
    rw [Array.getElem_setIfInBounds (xs := xs) (i := i) (a := x) (j := j) leftOld,
      Array.getElem_setIfInBounds (xs := ys) (i := i) (a := y) (j := j) rightOld]
    simpa [same] using old

theorem Ctor.oset {ρ : Renaming} {c d : Constructor .bits32}
    (ctor : Ctor ρ c d) (i : Nat) {v w : Val} (values : V ρ v w) :
    Both (Ctor ρ)
      (do ensure .cUB (i < c.objectFields.size)
          pure { c with objectFields := c.objectFields.setIfInBounds i v })
      (do ensure .cUB (i < d.objectFields.size)
          pure { d with objectFields := d.objectFields.setIfInBounds i w }) := by
  have sameSize := ctor.fields.1
  by_cases within : i < c.objectFields.size
  · have withinRight : i < d.objectFields.size := by omega
    simp [ensure, within, withinRight]
    exact .ok ⟨ctor.tag, ctor.fields.setIfInBounds i values, ctor.usize, ctor.bytes⟩
  · have outsideRight : ¬ i < d.objectFields.size := by omega
    simp [ensure, within, outsideRight]
    exact .error .invalid

theorem Ctor.setUsize {ρ : Renaming} {c d : Constructor .bits32}
    (ctor : Ctor ρ c d) (i : Nat) (value : USizeVal .bits32) :
    Both (Ctor ρ)
      (do let index ← c.usizeIndex i
          pure { c with usizeFields := c.usizeFields.setIfInBounds index (some value) })
      (do let index ← d.usizeIndex i
          pure { d with usizeFields := d.usizeFields.setIfInBounds index (some value) }) := by
  exact (ctor.usizeIndex i).bind fun left right same => by
    subst right
    exact .ok ⟨ctor.tag, ctor.fields, by rw [ctor.usize], ctor.bytes⟩

theorem Ctor.write {ρ : Renaming} {c d : Constructor .bits32}
    (ctor : Ctor ρ c d) (slot off : Nat) (value : ScalarValue .bits32) :
    Both (Ctor ρ) (c.write slot off value) (d.write slot off value) := by
  have width : c.width slot off value.type = d.width slot off value.type := by
    simp [Constructor.width, ctor.fields.1, ctor.usize, ctor.bytes]
  unfold Constructor.write
  rw [width]
  cases result : d.width slot off value.type with
  | error error =>
      exact .error error
  | ok count =>
      have bytesEq : c.scalarBytes = d.scalarBytes := ctor.bytes
      rw [bytesEq]
      let updates : Spec.Exec (Array (Option UInt8)) :=
        forIn [:count] d.scalarBytes fun i bytes =>
          .ok (ForInStep.yield (bytes.setIfInBounds (off + i)
            (some (value.bits / 256 ^ i).toUInt8)))
      simpa [updates, Bind.bind, Except.bind, pure, Except.pure] using
        ((Both.refl updates).bind fun leftBytes rightBytes same => by
          subst rightBytes
          exact .ok (show Ctor ρ { c with scalarBytes := leftBytes }
            { d with scalarBytes := leftBytes } from
            ⟨ctor.tag, ctor.fields, ctor.usize, rfl⟩))

theorem Ctor.setTag {ρ : Renaming} {c d : Constructor .bits32}
    (ctor : Ctor ρ c d) (tag : Nat) :
    Ctor ρ { c with tag := tag } { d with tag := tag } :=
  ⟨rfl, ctor.fields, ctor.usize, ctor.bytes⟩

theorem oset_both {ρ : Renaming} {s t : St} {a b : Sc}
    (m : Spec.Module) (states : States ρ s t) (scopes : Scopes ρ a b)
    (x : FVarId) (i : Nat) (y : Arg) (body : Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.oset x i y body))
      (runCode m (stickyRcPolicy .bits32) t b (.oset x i y body)) := by
  have finish (value other : Val) (values : V ρ value other) :
      Both Next
        (do let target ← a.get x
            let heap ← Spec.modifyCtor s.rt.heap target (fun c => do
              ensure .cUB (i < c.objectFields.size)
              pure { c with objectFields := c.objectFields.setIfInBounds i value })
            pure { s with rt.heap := heap, control := .code a body })
        (do let target ← b.get x
            let heap ← Spec.modifyCtor t.rt.heap target (fun d => do
              ensure .cUB (i < d.objectFields.size)
              pure { d with objectFields := d.objectFields.setIfInBounds i other })
            pure { t with rt.heap := heap, control := .code b body }) := by
    apply (scopes.get x).bind
    intro target otherTarget targets
    have changed := states.rt.heap.modifyCtor targets
      (f := fun c => do
        ensure .cUB (i < c.objectFields.size)
        pure { c with objectFields := c.objectFields.setIfInBounds i value })
      (g := fun d => do
        ensure .cUB (i < d.objectFields.size)
        pure { d with objectFields := d.objectFields.setIfInBounds i other })
      (by intro c d ctor; exact ctor.oset i values)
    exact changed.bind fun h k heaps => .ok (code_next states scopes heaps body)
  simp only [runCode]
  apply (scopes.arg y).bind
  intro value other values
  cases values with
  | scalar => exact .error .invalid
  | erased => simpa using finish .erased .erased .erased
  | tagged n bound => simpa using finish (.object (.tagged n bound)) (.object (.tagged n bound)) (.tagged n bound)
  | heap pair => simpa using finish (.object (.heap _)) (.object (.heap _)) (.heap pair)

theorem uset_both {ρ : Renaming} {s t : St} {a b : Sc}
    (m : Spec.Module) (states : States ρ s t) (scopes : Scopes ρ a b)
    (x y : FVarId) (i : Nat) (body : Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.uset x i y body))
      (runCode m (stickyRcPolicy .bits32) t b (.uset x i y body)) := by
  have finish (value : USizeVal .bits32) :
      Both Next
        (do let target ← a.get x
            let heap ← Spec.modifyCtor s.rt.heap target (fun c => do
              let index ← c.usizeIndex i
              pure { c with usizeFields := c.usizeFields.setIfInBounds index (some value) })
            pure { s with rt.heap := heap, control := .code a body })
        (do let target ← b.get x
            let heap ← Spec.modifyCtor t.rt.heap target (fun d => do
              let index ← d.usizeIndex i
              pure { d with usizeFields := d.usizeFields.setIfInBounds index (some value) })
            pure { t with rt.heap := heap, control := .code b body }) := by
    apply (scopes.get x).bind
    intro target otherTarget targets
    have changed := states.rt.heap.modifyCtor targets
      (f := fun c => do
        let index ← c.usizeIndex i
        pure { c with usizeFields := c.usizeFields.setIfInBounds index (some value) })
      (g := fun d => do
        let index ← d.usizeIndex i
        pure { d with usizeFields := d.usizeFields.setIfInBounds index (some value) })
      (by intro c d ctor; exact ctor.setUsize i value)
    exact changed.bind fun h k heaps => .ok (code_next states scopes heaps body)
  simp only [runCode]
  apply (scopes.get y).bind
  intro left right values
  cases values with
  | erased | tagged | heap => exact .error .invalid
  | scalar value =>
    cases value with
    | usize value => simpa using finish value
    | uint8 _ | uint16 _ | uint32 _ | uint64 _ | float32 _ | float _ =>
        exact .error .invalid

theorem sset_both {ρ : Renaming} {s t : St} {a b : Sc}
    (m : Spec.Module) (states : States ρ s t) (scopes : Scopes ρ a b)
    (x y : FVarId) (i off : Nat) (ty : Lean.Expr) (body : Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.sset x i off y ty body))
      (runCode m (stickyRcPolicy .bits32) t b (.sset x i off y ty body)) := by
  have finish (value : ScalarValue .bits32) :
      Both Next
        (do ensure .fir (ImpureType.ofExpr? ty == some (.scalar value.type))
            let target ← a.get x
            let heap ← Spec.modifyCtor s.rt.heap target (·.write i off value)
            pure { s with rt.heap := heap, control := .code a body })
        (do ensure .fir (ImpureType.ofExpr? ty == some (.scalar value.type))
            let target ← b.get x
            let heap ← Spec.modifyCtor t.rt.heap target (·.write i off value)
            pure { t with rt.heap := heap, control := .code b body }) := by
    by_cases valid : ImpureType.ofExpr? ty == some (.scalar value.type)
    · simp [ensure, valid]
      apply (scopes.get x).bind
      intro target otherTarget targets
      have changed := states.rt.heap.modifyCtor targets
        (f := fun c => c.write i off value)
        (g := fun d => d.write i off value)
        (by intro c d ctor; exact ctor.write i off value)
      exact changed.bind fun h k heaps => .ok (code_next states scopes heaps body)
    · simp [ensure, valid]
      exact .error .invalid
  simp only [runCode]
  apply (scopes.get y).bind
  intro left right values
  cases values with
  | erased | tagged | heap => exact .error .invalid
  | scalar value =>
    cases value with
    | uint8 value => simpa using finish (.uint8 value)
    | uint16 value => simpa using finish (.uint16 value)
    | uint32 value => simpa using finish (.uint32 value)
    | uint64 value => simpa using finish (.uint64 value)
    | usize value => simpa using finish (.usize value)
    | float32 value => simpa using finish (.float32 value)
    | float value => simpa using finish (.float value)

theorem setTag_both {ρ : Renaming} {s t : St} {a b : Sc}
    (m : Spec.Module) (states : States ρ s t) (scopes : Scopes ρ a b)
    (x : FVarId) (tag : Nat) (body : Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.setTag x tag body))
      (runCode m (stickyRcPolicy .bits32) t b (.setTag x tag body)) := by
  have finish :
      Both Next
        (do ensure .fir (tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag)
            let target ← a.get x
            let heap ← Spec.modifyCtor s.rt.heap target
              (fun c => .ok { c with tag := tag })
            pure { s with rt.heap := heap, control := .code a body })
        (do ensure .fir (tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag)
            let target ← b.get x
            let heap ← Spec.modifyCtor t.rt.heap target
              (fun d => .ok { d with tag := tag })
            pure { t with rt.heap := heap, control := .code b body }) := by
    by_cases valid : tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag
    · simp [ensure, valid]
      apply (scopes.get x).bind
      intro target otherTarget targets
      have changed := states.rt.heap.modifyCtor targets
        (f := fun c => .ok { c with tag := tag })
        (g := fun d => .ok { d with tag := tag })
        (by intro c d ctor; exact .ok (ctor.setTag tag))
      exact changed.bind fun h k heaps => .ok (code_next states scopes heaps body)
    · simp [ensure, valid]
      exact .error .invalid
  simpa only [runCode] using finish

end FirTalos.Binary.ExternalEmbedding
