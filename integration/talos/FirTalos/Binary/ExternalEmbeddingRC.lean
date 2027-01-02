module

public import FirTalos.Binary.ExternalEmbeddingRetain
public import FirTalos.Binary.ExternalEmbeddingStep
public import FirTalos.Binary.ExternalEmbeddingRelease

/-! # Preservation of continuing reference count instructions

For a decrement we transport successful releases in the forward direction.
Only an incorrect static size can cause an invalid step under the source
invariant. That error is visible in the embedded heap as well.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding
open Lean (FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

variable {m : Spec.Module} {src other : ExternalOracle .bits32}
  {ρ : Renaming} {s t : St} {a b : Sc}

theorem dec_step {x : FVarId} {n : Nat} {check persistent : Bool}
    {count : Option Nat} {body : Spec.Code} (st : States ρ s t) (sc : Scopes ρ a b)
    (left : s.control = .code a (.dec x n check persistent count body))
    (right : t.control = .code b (.dec x n check persistent count body)) :
    Advances m src other s t := by
  constructor
  · intro s' more
    rw [code_step left] at more
    rw [code_step right]
    by_cases one : n = 1
    · subst n
      cases persistent with
      | true =>
        simp [runCode, ensure, Bind.bind, Except.bind, Pure.pure, Except.pure, Continue] at more
        subst s'
        exact ⟨_, rfl, code_next st sc st.rt.heap body⟩
      | false =>
        cases get : a.get x with
        | error e => cases e <;> simp [runCode, ensure, get, Bind.bind, Except.bind, Continue] at more
        | ok v =>
          obtain ⟨w, read, vals⟩ := (sc.get x).left_ok get
          cases changeHeap : release s.rt.heap v check count with
          | error e =>
            cases e <;> simp [runCode, ensure, get, changeHeap, Bind.bind, Except.bind, Continue] at more
          | ok h =>
            obtain ⟨k, rel, heaps⟩ := release_more st.rt.heap vals check count changeHeap
            simp [runCode, ensure, get, changeHeap, Bind.bind, Except.bind,
              Pure.pure, Except.pure, Continue] at more
            subst s'
            refine ⟨_, ?_, code_next st sc heaps body⟩
            simp [runCode, ensure, read, rel, Bind.bind, Except.bind,
              Pure.pure, Except.pure, Continue]
    · simp [runCode, one, ensure, Bind.bind, Except.bind, Continue] at more
  · intro guard _ _
    rw [code_step right, wrong_dec st sc left guard]
    exact ⟨_, rfl⟩

theorem inc_both (m : Spec.Module) (st : States ρ s t) (sc : Scopes ρ a b)
    (x : FVarId) (n : Nat) (check persistent : Bool) (body : Spec.Code) :
    Both Next (runCode m (stickyRcPolicy .bits32) s a (.inc x n check persistent body))
      (runCode m (stickyRcPolicy .bits32) t b (.inc x n check persistent body)) := by
  cases persistent with
  | true => exact .ok (code_next st sc st.rt.heap body)
  | false =>
    simp only [runCode, Bool.false_eq_true, ↓reduceIte]
    apply Both.bind (sc.get x)
    intro v w vals
    apply Both.bind (retains_both st.rt.heap vals n check)
    intro h k heaps
    exact .ok (code_next st sc heaps body)

end FirTalos.Binary.ExternalEmbedding
