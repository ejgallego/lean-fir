import FirBlueprint.Targets.OriginRelease

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem releaseResetField_safe
    {rule : ClosureRule} {s t : RuntimeState} {field : Value}
    (valid : ClosureHeap rule s.heap)
    (ok : releaseResetField s field = .ok t) :
    ClosureHeap rule t.heap := by
  cases field with
  | erased =>
    cases ok
    exact valid
  | object ref =>
    cases ref with
    | tagged _ =>
      simp [releaseResetField, decValueOnce] at ok
      cases ok
      exact valid
    | heap loc =>
      simp [releaseResetField, decValueOnce] at ok
      exact valid.decLocationSafe ok
  | usize _ | scalar _ | reuseToken _ =>
    simp [releaseResetField, decValueOnce] at ok

theorem ClosureHeap.resetSafe
    {rule : ClosureRule} {rt after : RuntimeState}
    {count : Nat} {value token : Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : reset rt count value = .ok (after, token)) :
    ClosureHeap rule after.heap := by
  cases value with
  | usize _ | scalar _ | erased | reuseToken _ =>
    simp [reset] at ok
  | object ref =>
    cases ref with
    | tagged _ =>
      simp [reset] at ok
      cases ok.1
      exact valid
    | heap loc =>
      unfold reset at ok
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at ok
      cases hCell : getLiveCell rt loc with
      | error _ =>
        simp [hCell] at ok
      | ok cell =>
        simp only [hCell] at ok
        cases hShared : (cell.persistent || cell.rc != 1) with
        | true =>
          simp only [hShared, ↓reduceIte] at ok
          cases hDec : decLocation rt loc with
          | error _ =>
            simp [hDec] at ok
          | ok mid =>
            simp only [hDec, Except.ok.injEq, Prod.mk.injEq] at ok
            cases ok.1
            exact valid.decLocationSafe hDec
        | false =>
          simp only [hShared, Bool.false_eq_true, ↓reduceIte] at ok
          cases hObj : cell.object with
          | ctor object =>
            simp only [hObj] at ok
            by_cases hGt : count > object.objectFields.size
            · simp [hGt] at ok
            · simp only [hGt, ↓reduceIte] at ok
              cases hSet : setCell rt loc
                { cell with
                    object := .ctor
                      { object with
                          objectFields := object.objectFields.mapIdx fun index field =>
                            if index < count then .object (.tagged 0) else field } } with
              | error _ =>
                simp [hSet] at ok
              | ok mid =>
                simp only [hSet] at ok
                have hMid : ClosureHeap rule mid.heap :=
                  valid.set (liveCell_lookup hCell).1 hSet fun _ _ _ _ payload => by
                    cases payload
                cases hFold : (object.objectFields.extract 0 count).foldlM (init := mid)
                    (fun runtime field => releaseResetField runtime field) with
                | error _ =>
                  simp only [hFold] at ok
                  cases ok
                | ok final =>
                  simp only [hFold, Except.ok.injEq, Prod.mk.injEq] at ok
                  cases ok.1
                  rw [← Array.foldlM_toList] at hFold
                  exact ClosureHeap.fold hMid
                    (fun _ hS hStep => releaseResetField_safe hS hStep) hFold
          | _ =>
            simp [hObj] at ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
