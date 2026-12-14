import FirBlueprint.Targets.ClosureOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {rule : ClosureRule} {rt after : RuntimeState}
  {type : Expr} {v result : Value}

theorem ClosureHeap.literalSafe (valid : ClosureHeap rule rt.heap)
    (lit : LCNF.LitValue) :
    ClosureHeap rule (literal rt lit).1.heap := by
  cases lit with
  | nat value =>
    simp only [literal]
    split
    · exact valid
    · exact valid.alloc (.natural value) false (fun _ _ _ h => nomatch h)
  | str value =>
    exact valid.alloc (.string value) false (fun _ _ _ h => nomatch h)
  | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
    exact valid

theorem ClosureHeap.boxSafe (valid : ClosureHeap rule rt.heap)
    (ok : box rt type v = .ok (after, result)) :
    ClosureHeap rule after.heap := by
  unfold box at ok
  cases v with
  | scalar scalar =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    · cases ok
      exact valid
    · cases ok
      exact valid.alloc (.boxed type (.scalar scalar)) false (fun _ _ _ h => nomatch h)
  | usize value =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok
    · cases ok
      exact valid
    · cases ok
      exact valid.alloc (.boxed type (.usize value)) false (fun _ _ _ h => nomatch h)
  | object _ | erased | reuseToken _ =>
    simp [Bind.bind, Except.bind] at ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
