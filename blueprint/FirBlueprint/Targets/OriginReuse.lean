import FirBlueprint.Targets.ClosureOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

theorem ClosureHeap.ctorSafe
    {rule : ClosureRule} {rt after : RuntimeState}
    {info : LCNF.CtorInfo} {args : Array Value} {result : Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : allocCtor rt info args = .ok (after, result)) :
    ClosureHeap rule after.heap := by
  unfold allocCtor at ok
  by_cases hSize : (args.size != info.size) = true
  · rw [ite_eq_left hSize] at ok
    cases ok
  · rw [ite_eq_right hSize] at ok
    dsimp only at ok
    by_cases hTag : (info.size == 0 && info.usize == 0 && info.ssize == 0) = true
    · rw [ite_eq_left hTag] at ok
      cases ok
      exact valid
    · rw [ite_eq_right hTag] at ok
      cases ok
      exact valid.alloc _ false fun _ _ _ h => nomatch h

theorem ClosureHeap.reuseSafe
    {rule : ClosureRule} {rt after : RuntimeState}
    {token : Value} {info : LCNF.CtorInfo} {updateHeader : Bool}
    {args : Array Value} {result : Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : reuse rt token info updateHeader args = .ok (after, result)) :
    ClosureHeap rule after.heap := by
  unfold reuse at ok
  cases token with
  | reuseToken location? =>
    cases location? with
    | none => exact valid.ctorSafe ok
    | some location =>
      dsimp only at ok
      by_cases hSize : (args.size != info.size) = true
      · rw [ite_eq_left hSize] at ok
        cases ok
      · rw [ite_eq_right hSize] at ok
        dsimp only [Bind.bind, Except.bind] at ok
        cases hRead : getLiveCell rt location with
        | error _ =>
          rw [hRead] at ok
          cases ok
        | ok cell =>
          rw [hRead] at ok
          dsimp only at ok
          cases hObj : cell.object with
          | ctor old =>
            rw [hObj] at ok
            dsimp only at ok
            cases hSet : setCell rt location
                { cell with
                  object := .ctor {
                    tag := if updateHeader then info.cidx else old.tag
                    objectFields := args
                    usizeFields := Array.replicate info.usize 0
                    scalarFields := [] } } with
            | error _ =>
              rw [hSet] at ok
              cases ok
            | ok mid =>
              rw [hSet] at ok
              cases ok
              obtain ⟨found, _⟩ := liveCell_lookup hRead
              exact valid.set found hSet fun _ _ _ _ h => nomatch h
          | _ =>
            rw [hObj] at ok
            cases ok
  | _ => cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
