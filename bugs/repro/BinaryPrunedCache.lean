import FirTalos.Binary.BinaryModel

/-! Regression for FIR-BUG-wasm-none-warm-cache-returned-list.
Only B survives pruning. The caller can supply A more than once.
The first value of B must survive, including on the next call. -/

open Lean Fir.Wasm.Concrete FirTalos.Binary.BinaryModel

namespace BinaryPrunedCache

private def readBack (store : Wasm.Store Unit) (cs : List (Name × ConcreteValue)) :=
  returnedCaches [`B] (installCaches [`B] cs {store with globals := ⟨[.i32 0, .i32 0]⟩})

private theorem one (store : Wasm.Store Unit) (cs : List (Name × ConcreteValue)) :
    readBack store cs = [`B].filterMap (fun n => (cs.lookup n).map fun v => (n, v)) := by
  unfold readBack returnedCaches installCaches
  apply readSlots_installSlots
  · simp
  · intro k _ bound
    have : k = 0 := by simp at bound; omega
    subst k
    simp

example (store : Wasm.Store Unit) (v w : ConcreteValue) :
    readBack store [(`A, v), (`B, w)] = [(`B, w)] := by rw [one]; rfl

example (store : Wasm.Store Unit) (v v' w w' : ConcreteValue) :
    readBack store [(`A, v), (`A, v'), (`B, w), (`B, w')] = [(`B, w)] := by rw [one]; rfl

example (store : Wasm.Store Unit) (v v' : ConcreteValue) :
    readBack store [(`A, v), (`A, v')] = [] := by rw [one]; rfl

example (a b : Wasm.Store Unit) (v v' w : ConcreteValue) :
    readBack b (readBack a [(`A, v), (`A, v'), (`B, w)]) = [(`B, w)] := by
  rw [one, one]
  rfl

end BinaryPrunedCache
