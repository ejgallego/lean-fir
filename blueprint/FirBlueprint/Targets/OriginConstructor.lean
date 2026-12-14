import FirBlueprint.Targets.ClosureOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {rule : ClosureRule} {rt after : RuntimeState}

private theorem getConstructor_lookup {value : Value}
    {l : Location} {c : HeapCell} {obj : ConstructorObject}
    (read : getConstructor rt value = .ok (l, c, obj)) :
    findCell? rt.heap l = some c := by
  unfold getConstructor at read
  cases value with
  | object ref =>
    cases ref with
    | tagged _ => cases read
    | heap loc =>
      simp only [Bind.bind, Except.bind] at read
      cases hcell : getLiveCell rt loc with
      | error _ => simp [hcell] at read
      | ok cell =>
        simp only [hcell] at read
        cases hobj : cell.object with
        | ctor object =>
          simp only [hobj, Pure.pure, Except.pure] at read
          cases read
          exact (liveCell_lookup hcell).1
        | _ => simp [hobj] at read
  | usize _ | scalar _ | erased | reuseToken _ => cases read

theorem ClosureHeap.modifySafe {value : Value}
    {modify : ConstructorObject → Except RuntimeFault ConstructorObject}
    (valid : ClosureHeap rule rt.heap)
    (ok : modifyConstructor rt value modify = .ok after) :
    ClosureHeap rule after.heap := by
  unfold modifyConstructor at ok
  cases hget : getConstructor rt value with
  | error _ => simp [hget, Bind.bind, Except.bind] at ok
  | ok triple =>
    rcases triple with ⟨l, c, obj⟩
    simp only [hget, Bind.bind, Except.bind] at ok
    cases hmod : modify obj with
    | error _ => simp [hmod] at ok
    | ok obj' =>
      simp only [hmod] at ok
      exact valid.set (getConstructor_lookup hget) ok fun _ _ _ _ payload => by
        cases payload

theorem ClosureHeap.osetSafe {value field : Value} {index : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : setObjectField rt value index field = .ok after) :
    ClosureHeap rule after.heap :=
  valid.modifySafe ok

theorem ClosureHeap.usetSafe {value field : Value} {slot : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : setUSizeSlot rt value slot field = .ok after) :
    ClosureHeap rule after.heap := by
  cases field with
  | usize _ =>
    dsimp only [setUSizeSlot] at ok
    exact valid.modifySafe ok
  | object _ | scalar _ | erased | reuseToken _ => cases ok

theorem ClosureHeap.ssetSafe {value field : Value} {width offset : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : setScalarField rt value width offset field = .ok after) :
    ClosureHeap rule after.heap := by
  cases field with
  | scalar _ =>
    dsimp only [setScalarField] at ok
    exact valid.modifySafe ok
  | object _ | usize _ | erased | reuseToken _ => cases ok

theorem ClosureHeap.setTagSafe {value : Value} {tag : Nat}
    (valid : ClosureHeap rule rt.heap)
    (ok : setTag rt value tag = .ok after) :
    ClosureHeap rule after.heap :=
  valid.modifySafe ok

theorem ClosureHeap.deleteSafe {value : Value}
    (valid : ClosureHeap rule rt.heap)
    (ok : deleteValue rt value = .ok after) :
    ClosureHeap rule after.heap := by
  cases value with
  | erased =>
    cases ok
    exact valid
  | object ref =>
    cases ref with
    | tagged _ => cases ok
    | heap l =>
      unfold deleteValue at ok
      cases hcell : getLiveCell rt l with
      | error _ => simp [hcell, Bind.bind, Except.bind] at ok
      | ok c =>
        simp only [hcell, Bind.bind, Except.bind] at ok
        exact valid.set (liveCell_lookup hcell).1 ok fun _ _ _ live _ => by
          cases live
  | usize _ | scalar _ | reuseToken _ => cases ok

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
