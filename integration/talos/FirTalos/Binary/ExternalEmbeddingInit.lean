module

public import FirTalos.Binary.ExternalEmbeddingStep
public import FirTalos.Binary.ExternalEmbeddingRelease

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalEmbedding

open Lean (Name)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

variable {ρ : Renaming}

private theorem erasedValues (n : Nat) :
    Vs ρ (Array.replicate n (.erased : Val)) (Array.replicate n .erased) := by
  refine ⟨by simp, ?_⟩
  intro i _ _
  simpa using (V.erased : V ρ (.erased : Val) .erased)

theorem init_more {m : Spec.Module} {s t s' : St}
    (related : States ρ s t) {names : List Name} {entry : Name}
    {xs ys : Array Val} (args : Vs ρ xs ys)
    (run : Spec.initNext m s names entry xs = .ok s') :
    ∃ t', Spec.initNext m t names entry ys = .ok t' ∧ States ρ s' t' := by
  suffices both : Both (States ρ) (Spec.initNext m s names entry xs)
      (Spec.initNext m t names entry ys) from both.left_ok run
  cases names with
  | nil => exact .ok ⟨.call entry args, related.frames, related.rt⟩
  | cons n rest =>
    simp only [Spec.initNext]
    cases (m.metaOf n).initClass
    case regular => exact .error .invalid
    all_goals
      apply Both.bind (Both.refl _)
      rintro fn _ rfl
      apply Both.bind (Both.refl _)
      rintro d _ rfl
      apply Both.bind (Both.refl _)
      intro _ _ _
      exact .ok ⟨.call fn (erasedValues d.params.size),
        .cons (.init n _ rest entry args) related.frames, related.rt⟩

theorem cache_more {a b a' : Runtime .bits32} {v w : Val} {n : Name}
    (related : Runtimes ρ a b) (values : V ρ v w)
    (run : Spec.cache a n v = .ok a') :
    ∃ b', Spec.cache b n w = .ok b' ∧ Runtimes ρ a' b' := by
  cases whole : Spec.deepLive a.heap.size a.heap v with
  | false => simp [Spec.cache, Spec.ensure, whole, Bind.bind, Except.bind] at run
  | true =>
  have wholeRight := deepLive_more a.heap.size b.heap.size a.heap b.heap v w
    related.heap.size related.heap values whole
  cases persisted : Spec.persistAt a.heap.size a.heap v with
  | error err =>
      simp [Spec.cache, Spec.ensure, whole, persisted, Bind.bind, Except.bind] at run
  | ok h' =>
      simp [Spec.cache, Spec.ensure, whole, persisted, Bind.bind, Except.bind, Pure.pure, Except.pure] at run
      cases run
      obtain ⟨k', persistedRight, heaps⟩ :=
        persistAt_more a.heap.size b.heap.size a.heap b.heap v w h'
          related.heap.size related.heap values persisted
      refine ⟨{ b with heap := k', globals := (n, w) :: b.globals }, ?_, ?_⟩
      · simp [Spec.cache, Spec.ensure, wholeRight, persistedRight, Bind.bind, Except.bind, pure, Pure.pure, Except.pure]
      · exact ⟨heaps, .cons ⟨rfl, values⟩ related.globals, related.world, related.trace⟩

private theorem ctorAt_more {h k : H} {v w : Val} {c : Constructor .bits32}
    (related : Heaps ρ h k) (values : V ρ v w)
    (left : Spec.ctorAt h v = .ok c) :
    ∃ d, Spec.ctorAt k w = .ok d ∧ Ctor ρ c d := by
  cases right : Spec.ctorAt k w with
  | error err =>
      have both := related.ctorAt values
      rw [left, right] at both
      cases both
  | ok d =>
      have both := related.ctorAt values
      rw [left, right] at both
      cases both with
      | ok pair => exact ⟨d, rfl, pair⟩

private theorem runtimesWithHeap {a b : Runtime .bits32} {h k : H}
    (related : Runtimes ρ a b) (heaps : Heaps ρ h k) :
    Runtimes ρ { a with heap := h } { b with heap := k } :=
  ⟨heaps, related.globals, related.world, related.trace⟩

private theorem ctorCheckEq {c d : Constructor .bits32} (related : Ctor ρ c d) :
    (c.objectFields.size == 1 && decide (c.tag ≤ 1)) =
      (d.objectFields.size == 1 && decide (d.tag ≤ 1)) := by
  rw [related.fields.1, related.tag]

private theorem ctorTagOneEq {c d : Constructor .bits32} (related : Ctor ρ c d) :
    (c.tag == 1) = (d.tag == 1) := by rw [related.tag]

private theorem ctorFieldZero {c d : Constructor .bits32} (related : Ctor ρ c d)
    (size : c.objectFields.size = 1) :
    ∃ x y, c.objectFields[0]? = some x ∧ d.objectFields[0]? = some y ∧ V ρ x y := by
  have dSize : d.objectFields.size = 1 := by rw [← related.fields.1]; exact size
  let x := c.objectFields[0]'(by omega)
  let y := d.objectFields[0]'(by omega)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · exact Array.getElem?_eq_getElem (by omega)
  · exact Array.getElem?_eq_getElem (by omega)
  · exact related.fields.2 0 (by omega) (by omega)

private theorem V.matchesType_eq {x y : Val} (related : V ρ x y) (ty : ImpureType) :
    x.matchesType ty = y.matchesType ty := by
  cases related <;> rfl

private theorem unbox_more {h k : H} {v w : Val} {ty : ScalarType} {x : ScalarValue .bits32}
    (related : Heaps ρ h k) (values : V ρ v w)
    (left : Spec.unbox h v ty = .ok x) :
    ∃ y, Spec.unbox k w ty = .ok y ∧ x = y := by
  cases right : Spec.unbox k w ty with
  | error err =>
      have both := related.unbox values ty
      rw [left, right] at both
      cases both
  | ok y =>
      have both := related.unbox values ty
      rw [left, right] at both
      cases both with
      | ok eq => exact ⟨y, rfl, eq⟩

private theorem cacheRelease_more {a b a' : Runtime .bits32} {n : Name}
    {x y v w : Val} {ty : ImpureType}
    (related : Runtimes ρ a b) (cachedValues : V ρ x y) (resultValues : V ρ v w)
    (run : (do
      ensure .fir (x.matchesType ty)
      let cached ← Spec.cache a n x
      let heap ← Spec.release cached.heap v
      pure { cached with heap }) = .ok a') :
    ∃ b', (do
      ensure .fir (y.matchesType ty)
      let cached ← Spec.cache b n y
      let heap ← Spec.release cached.heap w
      pure { cached with heap }) = .ok b' ∧ Runtimes ρ a' b' := by
  have checkEq := V.matchesType_eq cachedValues ty
  cases check : x.matchesType ty with
  | false => simp [check, Spec.ensure, Bind.bind, Except.bind] at run
  | true =>
      have rightCheck : y.matchesType ty = true := by rw [← checkEq]; exact check
      cases cached : Spec.cache a n x with
      | error err =>
          simp [check, cached, Spec.ensure, Bind.bind, Except.bind] at run
      | ok c =>
          cases released : Spec.release c.heap v with
          | error err =>
              simp [check, cached, released, Spec.ensure, Bind.bind, Except.bind] at run
          | ok h' =>
              simp [check, cached, released, Spec.ensure, Bind.bind, Except.bind,
                Except.pure, pure] at run
              cases run
              obtain ⟨d, cachedRight, runtimes⟩ := cache_more related cachedValues cached
              obtain ⟨k', releasedRight, heaps⟩ :=
                release_more runtimes.heap resultValues true none released
              refine ⟨{ d with heap := k' }, ?_, ?_⟩
              · simp [rightCheck, cachedRight, releasedRight, Spec.ensure, Bind.bind,
                  Except.bind, Except.pure, pure]
              · exact runtimesWithHeap runtimes heaps

theorem finishInit_more {m : Spec.Module} {a b a' : Runtime .bits32} {n : Name}
    {kind : DeclInitClass} {v w : Val}
    (related : Runtimes ρ a b) (values : V ρ v w)
    (run : Spec.finishInit m a n kind v = .ok a') :
    ∃ b', Spec.finishInit m b n kind w = .ok b' ∧ Runtimes ρ a' b' := by
  cases kind with
  | simpleGround | closedLazy =>
      cases run
      exact ⟨b, rfl, related⟩
  | regular => simp [Spec.finishInit] at run
  | initEffect | moduleInit =>
      have kindIo : (DeclInitClass.initEffect == DeclInitClass.ioInit) = false ∧
          (DeclInitClass.moduleInit == DeclInitClass.ioInit) = false := by decide
      cases obj : Spec.ctorAt a.heap v with
      | error err =>
          simp [Spec.finishInit, obj, Bind.bind, Except.bind] at run
      | ok c =>
          obtain ⟨d, objRight, ctorRel⟩ := ctorAt_more related.heap values obj
          have checkEq := ctorCheckEq ctorRel
          have tagEq := ctorTagOneEq ctorRel
          cases check : (c.objectFields.size == 1 && decide (c.tag ≤ 1)) with
          | false =>
              simp [Spec.finishInit, obj, check, Spec.ensure,
                Bind.bind, Except.bind] at run
          | true =>
              cases tagOne : (c.tag == 1) with
              | true =>
                  simp [Spec.finishInit, obj, check, tagOne, Spec.need, Spec.ensure,
                    Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at run
              | false =>
                  have rightCheck : (d.objectFields.size == 1 && decide (d.tag ≤ 1)) = true := by
                    rw [← checkEq]
                    exact check
                  have rightTag : (d.tag == 1) = false := by rw [← tagEq]; exact tagOne
                  cases released : Spec.release a.heap v with
                  | error err =>
                      simp [Spec.finishInit, obj, check, tagOne, released, kindIo,
                        Spec.ensure, Bind.bind, Except.bind] at run
                  | ok h' =>
                      simp [Spec.finishInit, obj, check, tagOne, released, kindIo,
                        Spec.ensure, Bind.bind, Except.bind,
                        pure, Pure.pure, Except.pure] at run
                      obtain ⟨k', releasedRight, heaps⟩ :=
                        release_more related.heap values true none released
                      cases run
                      refine ⟨{ b with heap := k' }, ?_, ?_⟩
                      · simp [Spec.finishInit, objRight, rightCheck, rightTag, kindIo,
                          releasedRight, Spec.ensure, Bind.bind, Except.bind,
                          pure, Pure.pure, Except.pure]
                      · exact runtimesWithHeap related heaps
  | ioInit =>
      have kindIo : (DeclInitClass.ioInit == DeclInitClass.ioInit) = true := by decide
      cases obj : Spec.ctorAt a.heap v with
      | error err =>
          simp [Spec.finishInit, obj, Bind.bind, Except.bind] at run
      | ok c =>
          obtain ⟨d, objRight, ctorRel⟩ := ctorAt_more related.heap values obj
          have checkEq := ctorCheckEq ctorRel
          have tagEq := ctorTagOneEq ctorRel
          cases check : (c.objectFields.size == 1 && decide (c.tag ≤ 1)) with
          | false =>
              simp [Spec.finishInit, obj, check, Spec.ensure,
                Bind.bind, Except.bind] at run
          | true =>
              have checkParts : (c.objectFields.size == 1) = true ∧ decide (c.tag ≤ 1) = true := by
                simpa only [Bool.and_eq_true] using check
              have cSize : c.objectFields.size = 1 := beq_iff_eq.mp checkParts.1
              cases tagOne : (c.tag == 1) with
              | true =>
                  simp [Spec.finishInit, obj, kindIo, check, tagOne, Spec.need, Spec.ensure,
                    Bind.bind, Except.bind, pure, Pure.pure, Except.pure] at run
              | false =>
                  have rightCheck : (d.objectFields.size == 1 && decide (d.tag ≤ 1)) = true := by
                    rw [← checkEq]
                    exact check
                  have rightTag : (d.tag == 1) = false := by rw [← tagEq]; exact tagOne
                  obtain ⟨x, y, fieldLeft, fieldRight, fieldRel⟩ :=
                    ctorFieldZero ctorRel cSize
                  cases decl : m.program.findDecl? n with
                  | none =>
                      simp [Spec.finishInit, obj, kindIo, check, tagOne, decl, Spec.need, Spec.ensure, Bind.bind, Except.bind] at run
                  | some entryDecl =>
                      cases tyResult : ImpureType.ofExpr? entryDecl.type with
                      | none =>
                          simp [Spec.finishInit, obj, kindIo, check, tagOne, decl, fieldLeft,
                            tyResult, Spec.need, Spec.ensure, Bind.bind, Except.bind] at run
                      | some ty =>
                          cases ty with
                          | scalar scalarTy =>
                              cases unboxed : Spec.unbox a.heap x scalarTy with
                              | error err =>
                                  simp [Spec.finishInit, obj, kindIo, check, tagOne, decl,
                                    fieldLeft, tyResult, unboxed, Spec.need, Spec.ensure,
                                    Bind.bind, Except.bind] at run
                              | ok scalarValue =>
                                  obtain ⟨targetScalar, unboxedRight, scalarEq⟩ :=
                                    unbox_more related.heap fieldRel unboxed
                                  cases scalarEq
                                  have tailRun : (do
                                      ensure .fir ((Value.scalar scalarValue).matchesType (.scalar scalarTy))
                                      let cached ← Spec.cache a n (.scalar scalarValue)
                                      let heap ← Spec.release cached.heap v
                                      pure { cached with heap }) = .ok a' := by
                                    simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                      decl, fieldLeft, tyResult, unboxed, Spec.need,
                                      Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                      Except.map, pure, Pure.pure, Except.pure] using run
                                  obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                    cacheRelease_more related (.scalar scalarValue) values tailRun
                                  refine ⟨targetRuntime, ?_, runtimes⟩
                                  simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                    rightTag, decl, fieldRight, tyResult, unboxedRight,
                                    Spec.need, Spec.ensure, Bind.bind, Except.bind,
                                    Functor.map, Except.map, pure, Pure.pure, Except.pure] using tailRight
                          | object =>
                              have tailRun : (do
                                  ensure .fir (x.matchesType .object)
                                  let cached ← Spec.cache a n x
                                  let heap ← Spec.release cached.heap v
                                  pure { cached with heap }) = .ok a' := by
                                simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                  decl, fieldLeft, tyResult, Spec.need, Spec.ensure,
                                  Bind.bind, Except.bind, Functor.map, Except.map,
                                  Pure.pure, Except.pure] using run
                              obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                cacheRelease_more related fieldRel values tailRun
                              refine ⟨targetRuntime, ?_, runtimes⟩
                              simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                rightTag, decl, fieldRight, tyResult, Spec.need,
                                Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                Except.map, pure, Pure.pure, Except.pure] using tailRight
                          | tagged =>
                              have tailRun : (do
                                  ensure .fir (x.matchesType .tagged)
                                  let cached ← Spec.cache a n x
                                  let heap ← Spec.release cached.heap v
                                  pure { cached with heap }) = .ok a' := by
                                simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                  decl, fieldLeft, tyResult, Spec.need, Spec.ensure,
                                  Bind.bind, Except.bind, Functor.map, Except.map,
                                  Pure.pure, Except.pure] using run
                              obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                cacheRelease_more related fieldRel values tailRun
                              refine ⟨targetRuntime, ?_, runtimes⟩
                              simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                rightTag, decl, fieldRight, tyResult, Spec.need,
                                Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                Except.map, pure, Pure.pure, Except.pure] using tailRight
                          | tobject =>
                              have tailRun : (do
                                  ensure .fir (x.matchesType .tobject)
                                  let cached ← Spec.cache a n x
                                  let heap ← Spec.release cached.heap v
                                  pure { cached with heap }) = .ok a' := by
                                simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                  decl, fieldLeft, tyResult, Spec.need, Spec.ensure,
                                  Bind.bind, Except.bind, Functor.map, Except.map,
                                  Pure.pure, Except.pure] using run
                              obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                cacheRelease_more related fieldRel values tailRun
                              refine ⟨targetRuntime, ?_, runtimes⟩
                              simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                rightTag, decl, fieldRight, tyResult, Spec.need,
                                Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                Except.map, pure, Pure.pure, Except.pure] using tailRight
                          | erased =>
                              have tailRun : (do
                                  ensure .fir (x.matchesType .erased)
                                  let cached ← Spec.cache a n x
                                  let heap ← Spec.release cached.heap v
                                  pure { cached with heap }) = .ok a' := by
                                simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                  decl, fieldLeft, tyResult, Spec.need, Spec.ensure,
                                  Bind.bind, Except.bind, Functor.map, Except.map,
                                  Pure.pure, Except.pure] using run
                              obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                cacheRelease_more related fieldRel values tailRun
                              refine ⟨targetRuntime, ?_, runtimes⟩
                              simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                rightTag, decl, fieldRight, tyResult, Spec.need,
                                Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                Except.map, pure, Pure.pure, Except.pure] using tailRight
                          | void =>
                              have tailRun : (do
                                  ensure .fir (x.matchesType .void)
                                  let cached ← Spec.cache a n x
                                  let heap ← Spec.release cached.heap v
                                  pure { cached with heap }) = .ok a' := by
                                simpa [Spec.finishInit, obj, kindIo, check, tagOne,
                                  decl, fieldLeft, tyResult, Spec.need, Spec.ensure,
                                  Bind.bind, Except.bind, Functor.map, Except.map,
                                  Pure.pure, Except.pure] using run
                              obtain ⟨targetRuntime, tailRight, runtimes⟩ :=
                                cacheRelease_more related fieldRel values tailRun
                              refine ⟨targetRuntime, ?_, runtimes⟩
                              simpa [Spec.finishInit, objRight, kindIo, rightCheck,
                                rightTag, decl, fieldRight, tyResult, Spec.need,
                                Spec.ensure, Bind.bind, Except.bind, Functor.map,
                                Except.map, pure, Pure.pure, Except.pure] using tailRight

end FirTalos.Binary.ExternalEmbedding
