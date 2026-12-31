module

public import FirTalos.Binary.ExternalEmbedding

/-!
# Read operations preserve related constructor data

The embedding relation records identical constructor metadata and fields, and
keeps paired live heap cells synchronized. The source read operations therefore
produce related results or the same fault on both heaps.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Fir.LeanIR Fir.LeanIR.Spec

private theorem ctorAt_lookup {h : Spec.Heap .bits32} {i : Nat}
    {cell : Spec.HeapCell .bits32} (lookup : h[i]? = some cell) :
    Spec.ctorAt h (.object (.heap i)) =
      if cell.live then
        (match cell.object with
         | .ctor ctor => Except.ok ctor
         | _ => Except.error .invalid)
      else Except.error .invalid := by
  rcases cell with ⟨object, rc, persistent, frozen, live⟩
  cases live <;> cases object <;>
    simp [Spec.ctorAt, Value.loc?, Fir.LeanIR.Spec.live, lookup, need,
      ensure, Bind.bind, Except.bind] <;> rfl

private theorem unbox_lookup {h : Spec.Heap .bits32} {i : Nat}
    {cell : Spec.HeapCell .bits32} (lookup : h[i]? = some cell) (ty : ScalarType) :
    Spec.unbox h (.object (.heap i)) ty =
      if cell.live then
        (match cell.object with
         | .boxed scalar =>
             if scalar.type == ty then Except.ok scalar else Except.error .invalid
         | _ => Except.error .invalid)
      else Except.error .invalid := by
  rcases cell with ⟨object, rc, persistent, frozen, live⟩
  cases live <;> cases object <;>
    simp [Spec.unbox, Fir.LeanIR.Spec.live, lookup, need, ensure,
      Bind.bind, Except.bind, pure, Except.pure]
  all_goals
    first
    | rfl
    | rename_i scalar
      cases scalar.type == ty <;> simp

private theorem discriminator_lookup {h : Spec.Heap .bits32} {i : Nat}
    {cell : Spec.HeapCell .bits32} (lookup : h[i]? = some cell) :
    Spec.discriminator h (.object (.heap i)) =
      if cell.live then
        (match cell.object with
         | .ctor ctor => Except.ok ctor.tag
         | _ => Except.error .invalid)
      else Except.error .invalid := by
  rcases cell with ⟨object, rc, persistent, frozen, live⟩
  cases live <;> cases object <;>
    simp [Spec.discriminator, Spec.ctorAt, Value.loc?, Fir.LeanIR.Spec.live,
      lookup, need, ensure, Bind.bind, Except.bind] <;> rfl

theorem Ctor.usizeIndex {ρ : Renaming} {c d : Constructor .bits32}
    (rel : Ctor ρ c d) (i : Nat) :
    Both Eq (c.usizeIndex i) (d.usizeIndex i) := by
  simpa [Constructor.usizeIndex, rel.fields.1, rel.usize, ensure] using
    (Both.refl (c.usizeIndex i))

theorem Ctor.read {ρ : Renaming} {c d : Constructor .bits32}
    (rel : Ctor ρ c d) (slot off : Nat) (ty : ScalarType) :
    Both Eq (c.read slot off ty) (d.read slot off ty) := by
  simpa [Constructor.read, Constructor.width, rel.fields.1, rel.usize,
    rel.bytes, ensure, need] using (Both.refl (c.read slot off ty))

theorem Heaps.ctorAt {ρ : Renaming} {h k : Spec.Heap .bits32}
    {v w : Spec.Value .bits32}
    (rel : Heaps ρ h k) (vals : V ρ v w) :
    Both (Ctor ρ) (Spec.ctorAt h v) (Spec.ctorAt k w) := by
  cases vals with
  | erased => exact .error .invalid
  | scalar x => exact .error .invalid
  | tagged n bound => exact .error .invalid
  | @heap i j pair =>
    obtain ⟨c, d, hc, hd, cellRel⟩ := rel.atPair pair
    have left := ctorAt_lookup hc
    have right := ctorAt_lookup hd
    cases c with
    | mk cObj cRc cPersistent cFrozen cLive =>
      cases d with
      | mk dObj dRc dPersistent dFrozen dLive =>
        have liveEq : cLive = dLive := cellRel.live
        cases cLive <;> cases dLive
        · simpa [left, right] using (Both.error (R := Ctor ρ) .invalid)
        · simp_all
        · simp_all
        · have objects := cellRel.obj rfl
          cases objects with
          | ctor ctorRel =>
            simpa [left, right] using (Both.ok ctorRel)
          | closure | array | boxed | string | natural | integer | byteArray | opaque_ =>
            simpa [left, right] using (Both.error (R := Ctor ρ) .invalid)

theorem Heaps.unbox {ρ : Renaming} {h k : Spec.Heap .bits32}
    {v w : Spec.Value .bits32}
    (rel : Heaps ρ h k) (vals : V ρ v w) (ty : ScalarType) :
    Both Eq (Spec.unbox h v ty) (Spec.unbox k w ty) := by
  cases vals with
  | erased => exact .error .invalid
  | scalar x => exact .error .invalid
  | tagged n bound =>
      exact Both.refl (Spec.unbox h (.object (.tagged n bound)) ty)
  | @heap i j pair =>
    obtain ⟨c, d, hc, hd, cellRel⟩ := rel.atPair pair
    have left := unbox_lookup hc ty
    have right := unbox_lookup hd ty
    cases c with
    | mk cObj cRc cPersistent cFrozen cLive =>
      cases d with
      | mk dObj dRc dPersistent dFrozen dLive =>
        have liveEq : cLive = dLive := cellRel.live
        cases cLive <;> cases dLive
        · simpa [left, right] using (Both.error (R := Eq) .invalid)
        · simp_all
        · simp_all
        · have objects := cellRel.obj rfl
          cases objects with
          | boxed scalar =>
            by_cases typed : scalar.type == ty
            · simpa [left, right, typed] using (Both.ok (show scalar = scalar from rfl))
            · simpa [left, right, typed] using (Both.error (R := Eq) .invalid)
          | ctor | closure | string | natural | integer | byteArray | array | opaque_ =>
            simpa [left, right] using (Both.error (R := Eq) .invalid)

theorem Heaps.discriminator {ρ : Renaming} {h k : Spec.Heap .bits32}
    (rel : Heaps ρ h k) (v w : Spec.Value .bits32) (vals : V ρ v w) :
    Both Eq (Spec.discriminator h v) (Spec.discriminator k w) := by
  cases vals with
  | erased => exact .error .invalid
  | scalar x =>
    cases x <;> first
      | exact .ok rfl
      | exact .error .invalid
  | tagged n bound => exact Both.refl _
  | @heap i j pair =>
    obtain ⟨c, d, hc, hd, cellRel⟩ := rel.atPair pair
    have left := discriminator_lookup hc
    have right := discriminator_lookup hd
    cases c with
    | mk cObj cRc cPersistent cFrozen cLive =>
      cases d with
      | mk dObj dRc dPersistent dFrozen dLive =>
        have liveEq : cLive = dLive := cellRel.live
        cases cLive <;> cases dLive
        · simpa [left, right] using (Both.error (R := Eq) .invalid)
        · simp_all
        · simp_all
        · have objects := cellRel.obj rfl
          cases objects with
          | ctor ctorRel =>
            simpa [left, right] using (Both.ok ctorRel.tag)
          | closure | array | boxed | string | natural | integer | byteArray | opaque_ =>
            simpa [left, right] using (Both.error (R := Eq) .invalid)

end FirTalos.Binary.ExternalEmbedding
