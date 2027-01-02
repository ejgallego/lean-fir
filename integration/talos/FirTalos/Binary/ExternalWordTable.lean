module

public import FirTalos.Binary.ExternalWordRow
public import Fir.Compiler.PrimitiveHost
import all Fir.LeanIR.FloatPrimitives
import all Fir.Compiler.PrimitiveTable

/-! # Effects determined by the primitive table

A result classified by a word row is scalar even on raw lists of contents
outside the well-typed call domain. This is the stronger quantification
needed by the headroom proof.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalWords

open Lean (Name)
open Fir.LeanIR Fir.Compiler.Primitives

variable {n : Name} {ts : List ScalarType} {r : ScalarType}

theorem WordRow.owned (row : WordRow n ts r) : Spec.resultModeFor n = .owned := by
  have known : (leafTable n).isSome = true := by
    cases row with
    | unary _ table | binary _ table => rw [table]; rfl
  unfold Spec.resultModeFor
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;>
      simp [leafTable, natTable, intTable, byteTable, word32Table, word64Table, usizeTable,
        stringTable, FloatPrimitives.find?, FloatPrimitives.all, FloatPrimitives.Op.entry] at known
  · rfl

private theorem gives_noLeaf {α : Type} [Leaf α] (out : Gives α r) (value : α)
    {c : Content} (eq : some (Leaf.give value) = some c) (o) : c ≠ .leaf o := by
  obtain ⟨v, tag, _⟩ := out value
  rw [← Option.some.inj eq, tag]
  intro h
  cases h

theorem WordRow.noLeaf (row : WordRow n ts r) (args : List Content) (c : Content)
    (ok : scalarTable n args = some c) (o) : c ≠ .leaf o := by
  unfold scalarTable at ok
  cases row with
  | @unary α β _ _ a b f table reads gives =>
    rw [table] at ok
    change fn1 f args = some c at ok
    match args with
    | [v] =>
      cases get : Leaf.read (α := α) v with
      | none => simp [fn1, fn1?, get] at ok
      | some x =>
        apply gives_noLeaf gives (f x) _ o
        simpa [fn1, fn1?, get] using ok
    | [] | _ :: _ :: _ => contradiction
  | @binary α β γ _ _ _ a b d f table left right gives =>
    rw [table] at ok
    change fn2 f args = some c at ok
    match args with
    | [v, w] =>
      cases first : Leaf.read (α := α) v with
      | none => simp [fn2, fn2?, first] at ok
      | some x =>
        cases second : Leaf.read (α := β) w with
        | none => simp [fn2, fn2?, first, second] at ok
        | some y =>
          apply gives_noLeaf gives (f x y) _ o
          simpa [fn2, fn2?, first, second] using ok
    | [] | [_] | _ :: _ :: _ :: _ => contradiction

end FirTalos.Binary.ExternalWords
