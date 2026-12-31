module

public import FirTalos.Binary.ExternalEmbeddingEnv

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalEmbedding

open Lean (FVarId)
open Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler

/-- Captured join environments and lexical continuations are related pointwise. -/
structure JoinRel (ρ : Renaming) (left right : Join .bits32) : Prop where
  decl : left.decl = right.decl
  env : Envs ρ left.env right.env
  joins : Joins ρ left.joins right.joins

private theorem Joins.toPairs {ρ : Renaming}
    {xs ys : List (FVarId × Join .bits32)}
    (rel : Joins ρ xs ys) :
    Pairs (fun x y : FVarId × Join .bits32 => x.1 = y.1 ∧ JoinRel ρ x.2 y.2) xs ys := by
  induction rel with
  | nil => exact .nil
  | @cons x d e f innerLeft innerRight outerLeft outerRight env nested outer ihNested ihOuter =>
      exact .cons ⟨rfl, ⟨rfl, env, nested⟩⟩ ihOuter

theorem Joins.lookup {ρ : Renaming}
    {xs ys : List (FVarId × Join .bits32)}
    (rel : Joins ρ xs ys) (key : FVarId) :
    OptionRel (JoinRel ρ) (xs.lookup key) (ys.lookup key) :=
  Pairs.lookup (Joins.toPairs rel) key

theorem Joins.needLookup {ρ : Renaming}
    {xs ys : List (FVarId × Join .bits32)}
    (rel : Joins ρ xs ys) (key : FVarId) :
    Both (JoinRel ρ) (need (xs.lookup key)) (need (ys.lookup key)) :=
  Pairs.needLookup (Joins.toPairs rel) key

theorem jmp_both {ρ : Renaming} {s t : St} {sc tc : Sc}
    (m : Spec.Module) (st : States ρ s t) (scs : Scopes ρ sc tc)
    (j : FVarId) (args : Array Spec.Arg) :
    Both Next
      (Spec.runCode m (Spec.stickyRcPolicy .bits32) s sc (.jmp j args))
      (Spec.runCode m (Spec.stickyRcPolicy .bits32) t tc (.jmp j args)) := by
  change Both Next
    (do
      let jc ← need (sc.joins.lookup j)
      let env ← bindParams jc.env jc.decl.params (← args.mapM sc.arg)
      pure { s with control := .code ⟨env, jc.joins, sc.result⟩ jc.decl.value })
    (do
      let kc ← need (tc.joins.lookup j)
      let env ← bindParams kc.env kc.decl.params (← args.mapM tc.arg)
      pure { t with control := .code ⟨env, kc.joins, tc.result⟩ kc.decl.value })
  exact (Joins.needLookup scs.joins j).bind fun jc kc joinRel => by
    rw [← joinRel.decl]
    exact (scs.args args).bind fun av bv valsRel => by
      exact (bind_related joinRel.env valsRel).bind fun env env' envRel => by
        have scopes' : Scopes ρ ⟨env, jc.joins, sc.result⟩ ⟨env', kc.joins, tc.result⟩ :=
          ⟨envRel, joinRel.joins, scs.result⟩
        exact .ok ⟨ρ, ⟨.code jc.decl.value scopes', st.frames, st.rt⟩⟩

end FirTalos.Binary.ExternalEmbedding
